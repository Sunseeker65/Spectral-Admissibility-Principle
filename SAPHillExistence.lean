module

public import SAPHill

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal Topology MeasureTheory Matrix.Norms.L2Operator
namespace SAP

/-! S006: global Hill existence, using a bounded linear continuation
construction adapted from the FHT working source. No FHT import is needed.
The continuation is proved on nested intervals, not assumed. -/

section LinearContinuation
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

theorem hill_linear_local [CompleteSpace E] (A : ℝ → E) (s : ℝ)
    (x : E) (r : ℝ) (K : ℝ≥0) (hr : 0 < r) (hc : Continuous A)
    (hK : ∀ t, ‖A t‖ ≤ K) (hshort : (K : ℝ)*(‖x‖+1)*r ≤ 1) :
    ∃ U : ℝ → E, U s = x ∧ ∀ t ∈ Ioo (s-r) (s+r),
      HasDerivAt U (A t*U t) t := by
  let t0 : Icc (s-r) (s+r) := ⟨s, by constructor <;> linarith⟩
  let L : ℝ≥0 := K*(‖x‖₊+1)
  have hL : (L : ℝ) = (K : ℝ)*(‖x‖+1) := by simp [L]
  have hp : IsPicardLindelof (fun t y => A t*y) t0 x 1 0 L K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro y _ z _
      simp only [dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
    · intro y _
      exact (hc.mul continuous_const).continuousOn
    · intro t ht y hy
      have hy' : ‖y-x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hyn : ‖y‖ ≤ ‖x‖+1 := by
        calc
          ‖y‖ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      rw [hL]
      exact (norm_mul_le _ _).trans (mul_le_mul (hK t) hyn (norm_nonneg _) K.coe_nonneg)
    · change (L : ℝ) * max (s+r-s) (s-(s-r)) ≤ 1-0
      have h1 : s+r-s = r := by ring
      have h2 : s-(s-r) = r := by ring
      simpa only [h1, h2, max_self, sub_zero, hL] using hshort
  obtain ⟨U, hu, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨U, hu, ?_⟩
  intro t ht
  exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem hill_uniform_local [CompleteSpace E] (A : ℝ → E) (K : ℝ≥0)
    (hc : Continuous A) (hK : ∀ t, ‖A t‖ ≤ K)
    (r : ℝ) (hr : 0 < r) (hshort : (K : ℝ)*(‖(1:E)‖+1)*(2*r) ≤ 1)
    (s : ℝ) (x : E) :
    ∃ U : ℝ → E, U s = x ∧ ∀ t ∈ Icc (s-r) (s+r),
      HasDerivAt U (A t * U t) t := by
  obtain ⟨V, hv, hd⟩ := hill_linear_local
    A s (1:E) (2*r) K (by linarith) hc hK hshort
  refine ⟨fun t => V t*x, ?_, ?_⟩
  · simp [hv]
  · intro t ht
    have ht' : t ∈ Ioo (s-2*r) (s+2*r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [mul_assoc] using (hd t ht').mul_const x

-- Joining adjacent closed intervals preserves the equation, including the seam.
theorem hill_join_solution (A U V : ℝ → E) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (he : U b = V b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt U (A t*U t) (Icc a b) t)
    (hv : ∀ t ∈ Icc b c, HasDerivWithinAt V (A t*V t) (Icc b c) t) :
    ∃ W : ℝ → E, EqOn W U (Icc a b) ∧ EqOn W V (Icc b c) ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt W (A t*W t) (Icc a c) t := by
  let W : ℝ → E := fun t => if t ≤ b then U t else V t
  have hleft : EqOn W U (Icc a b) := by
    intro t ht
    simp [W, ht.2]
  have hright : EqOn W V (Icc b c) := by
    intro t ht
    by_cases h : t ≤ b
    · have htb : t = b := le_antisymm h ht.1
      subst t
      simpa [W] using he
    · simp [W, h]
  refine ⟨W, hleft, hright, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with h | h | h
  · have ht' : t ∈ Icc a b := ⟨ht.1, h.le⟩
    have hd := (hu t ht').congr_of_mem (fun y hy => hleft hy) ht'
    rw [← hleft ht'] at hd
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy hy'
    exact ⟨hy.1, hy'.le⟩
  · subst t
    have hb1 : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hb2 : b ∈ Icc b c := ⟨le_rfl, hbc⟩
    have hd1 := (hu b hb1).congr_of_mem (fun y hy => hleft hy) hb1
    have hd2 := (hv b hb2).congr_of_mem (fun y hy => hright hy) hb2
    rw [← hleft hb1] at hd1
    rw [← hright hb2] at hd2
    apply (hd1.union hd2).mono
    intro y hy
    rcases le_total y b with hyb | hby
    · exact Or.inl ⟨hy.1, hyb⟩
    · exact Or.inr ⟨hby, hy.2⟩
  · have ht' : t ∈ Icc b c := ⟨h.le, ht.2⟩
    have hd := (hv t ht').congr_of_mem (fun y hy => hright hy) ht'
    rw [← hright ht'] at hd
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy hy'
    exact ⟨hy'.le, hy.2⟩

-- Extend a solution by one uniform step at each end, keeping the old values.
theorem hill_extend_solution [CompleteSpace E] (A U : ℝ → E) (K : ℝ≥0)
    (hc : Continuous A) (hK : ∀ t, ‖A t‖ ≤ K)
    (r a b : ℝ) (hr : 0 < r) (hab : a ≤ b)
    (hshort : (K : ℝ)*(‖(1:E)‖+1)*(2*r) ≤ 1)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt U (A t*U t) (Icc a b) t) :
    ∃ W : ℝ → E, EqOn W U (Icc a b) ∧
      ∀ t ∈ Icc (a-r) (b+r), HasDerivWithinAt W (A t*W t) (Icc (a-r) (b+r)) t := by
  obtain ⟨L, hl, hdl⟩ := hill_uniform_local A K hc hK r hr hshort a (U a)
  obtain ⟨R, hR, hdR⟩ := hill_uniform_local A K hc hK r hr hshort b (U b)
  have hla : a-r ≤ a := by linarith
  have hbr : b ≤ b+r := by linarith
  obtain ⟨V, _, hvu, hdv⟩ := hill_join_solution A L U (a-r) a b hla hab hl
    (fun t ht => (hdl t ⟨ht.1, ht.2.trans (by linarith)⟩).hasDerivWithinAt) hu
  have hVb : V b = R b := (hvu ⟨hab, le_rfl⟩).trans hR.symm
  obtain ⟨W, hwv, _, hdw⟩ := hill_join_solution A V R (a-r) b (b+r)
    (hla.trans hab) hbr hVb hdv
    (fun t ht => (hdR t ⟨(by linarith [ht.1]), ht.2⟩).hasDerivWithinAt)
  refine ⟨W, ?_, hdw⟩
  intro t ht
  exact (hwv ⟨hla.trans ht.1, ht.2⟩).trans (hvu ht)

-- A nested sequence of closed intervals covers the real line. This constructs
-- the global solution rather than assuming global solutions in the hypotheses.
theorem hill_linear_global [CompleteSpace E] (A : ℝ → E) (K : ℝ≥0)
    (hc : Continuous A) (hK : ∀ t, ‖A t‖ ≤ K) (s : ℝ) (x : E) :
    ∃ U : ℝ → E, U s = x ∧ ∀ t, HasDerivAt U (A t*U t) t := by
  let d : ℝ := (K : ℝ)*(‖(1:E)‖+1)
  let r : ℝ := 1/(2*(d+1))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hshort : (K : ℝ)*(‖(1:E)‖+1)*(2*r) ≤ 1 := by
    change d*(2*r) ≤ 1
    dsimp [r]
    have hp : 0 < 2*(d+1) := by positivity
    calc
      d*(2*(1/(2*(d+1)))) = (2*d)/(2*(d+1)) := by ring
      _ ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  let J : ℕ → Set ℝ := fun n => Icc (s-(n:ℝ)*r) (s+(n:ℝ)*r)
  have hmem : ∀ n : ℕ, s ∈ J n := by
    intro n
    have hn : 0 ≤ (n:ℝ)*r := by positivity
    exact ⟨by change s - (n:ℝ)*r ≤ s; linarith, by change s ≤ s + (n:ℝ)*r; linarith⟩
  have hsub : ∀ n m : ℕ, n ≤ m → J n ⊆ J m := by
    intro n m h t ht
    have hn : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right hn hr.le
    change t ∈ Icc (s-(n:ℝ)*r) (s+(n:ℝ)*r) at ht
    change t ∈ Icc (s-(m:ℝ)*r) (s+(m:ℝ)*r)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let S : ℕ → Type _ := fun n => {U : ℝ → E // U s = x ∧
    ∀ t ∈ J n, HasDerivWithinAt U (A t*U t) (J n) t}
  have hbase : S 0 := by
    let U := Classical.choose (hill_uniform_local A K hc hK r hr hshort s x)
    have hspec := Classical.choose_spec (hill_uniform_local A K hc hK r hr hshort s x)
    have h0 : U s = x := hspec.1
    have hu : ∀ t ∈ Icc (s-r) (s+r), HasDerivAt U (A t*U t) t := hspec.2
    refine ⟨U, h0, ?_⟩
    intro t ht
    have ht0 : t = s := by
      have hh : t ∈ Icc s s := by simpa [J] using ht
      exact le_antisymm hh.2 hh.1
    subst t
    exact (hu s ⟨by linarith, by linarith⟩).hasDerivWithinAt
  have hext : ∀ (n : ℕ) (U : S n), ∃ W : S (n+1), EqOn W.val U.val (J n) := by
    intro n U
    have hn : 0 ≤ (n:ℝ)*r := by positivity
    obtain ⟨W, hw, hW⟩ := hill_extend_solution A U.val K hc hK r
      (s-(n:ℝ)*r) (s+(n:ℝ)*r) hr (by linarith) hshort U.property.2
    have hJ : J (n+1) = Icc (s-(n:ℝ)*r-r) (s+(n:ℝ)*r+r) := by
      dsimp [J]
      push_cast
      congr 1 <;> ring
    refine ⟨⟨W, (hw (hmem n)).trans U.property.1, ?_⟩, hw⟩
    rw [hJ]
    exact hW
  let step : (n : ℕ) → S n → S (n+1) := fun n U => Classical.choose (hext n U)
  let sol : (n : ℕ) → S n := Nat.rec hbase step
  have hstep : ∀ n : ℕ, EqOn (sol (n+1)).val (sol n).val (J n) := by
    intro n
    change EqOn (step n (sol n)).val (sol n).val (J n)
    exact Classical.choose_spec (hext n (sol n))
  have hnest : ∀ m n : ℕ, n ≤ m → EqOn (sol m).val (sol n).val (J n) := by
    intro m
    induction m with
    | zero =>
      intro n hn
      have : n = 0 := by omega
      subst n
      intro t _
      rfl
    | succ m ih =>
      intro n hn
      by_cases h : n ≤ m
      · intro t ht
        exact (hstep m (hsub n m h ht)).trans (ih n h ht)
      · have : n = m+1 := by omega
        subst n
        intro t _
        rfl
  have hcover : ∀ t : ℝ, ∃ n : ℕ, t ∈ Ioo (s-(n:ℝ)*r) (s+(n:ℝ)*r) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t-s|/r)
    have hh := (div_lt_iff₀ hr).1 hn
    exact ⟨n, by constructor <;> linarith [neg_abs_le (t-s), le_abs_self (t-s)]⟩
  let N : ℝ → ℕ := fun t => Classical.choose (hcover t)
  let U : ℝ → E := fun t => (sol (N t)).val t
  have hEq : ∀ n : ℕ, EqOn U (sol n).val (J n) := by
    intro n t ht
    have htN := Classical.choose_spec (hcover t)
    have htN' : t ∈ J (N t) := ⟨htN.1.le, htN.2.le⟩
    change (sol (N t)).val t = (sol n).val t
    rcases le_total n (N t) with h | h
    · exact hnest (N t) n h ht
    · exact (hnest n (N t) h htN').symm
  refine ⟨U, (hEq 0 (hmem 0)).trans (sol 0).property.1, ?_⟩
  intro t
  have ht := Classical.choose_spec (hcover t)
  have ht' : t ∈ J (N t) := ⟨ht.1.le, ht.2.le⟩
  have hder := ((sol (N t)).property.2 t ht').congr_of_mem (fun y hy => hEq (N t) hy) ht'
  rw [← hEq (N t) ht'] at hder
  exact hder.hasDerivAt (Icc_mem_nhds ht.1 ht.2)


end LinearContinuation

abbrev HillMatrix := Matrix (Fin 2) (Fin 2) ℝ

-- The coefficient matrix is an affine function of the potential.
noncomputable def hillGenerator (q : ℝ → ℝ) (E t : ℝ) : HillMatrix :=
  fun i j => if i = 0 then (if j = 1 then 1 else 0)
    else (if j = 0 then -(E+q t) else 0)

theorem hill_generator_continuous (q : ℝ → ℝ) (E : ℝ) (hq : Continuous q) :
    Continuous (hillGenerator q E) := by
  let A : HillMatrix := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : HillMatrix := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  have he : hillGenerator q E = (fun t => A + (-(E+q t)) • B) := by
    funext t
    apply Matrix.ext
    intro i j
    change hillGenerator q E t i j = A i j + (-(E+q t))*B i j
    fin_cases i <;> fin_cases j <;> simp [hillGenerator,A,B]
  rw [he]
  exact continuous_const.add ((continuous_const.add hq).neg.smul continuous_const)

theorem hill_generator_bound (q : ℝ → ℝ) (E L : ℝ) (hL : L ≠ 0)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ K : ℝ≥0, ∀ t, ‖hillGenerator q E t‖ ≤ K := by
  have hp' : Function.Periodic (hillGenerator q E) L := by
    intro t
    change hillGenerator q E (t+L) = hillGenerator q E t
    unfold hillGenerator
    rw [hp t]
  have hb := hp'.isBounded_of_continuous hL (hill_generator_continuous q E hq)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : HillMatrix)).mp hb
  refine ⟨⟨max R 0,le_max_right _ _⟩,?_⟩
  intro t
  have he := hR (Set.mem_range_self t)
  exact le_trans (by simpa [Metric.mem_closedBall,dist_zero_right] using he) (le_max_left _ _)

noncomputable def hillEntry (i j : Fin 2) : HillMatrix →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem hill_matrix_entry_derivative (q : ℝ → ℝ) (E : ℝ) (U : ℝ → HillMatrix)
    (hU : ∀ t, HasDerivAt U (hillGenerator q E t * U t) t)
    (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => U u i j) ((hillGenerator q E t * U t) i j) t := by
  exact (hillEntry i j).hasFDerivAt.comp_hasDerivAt t (hU t)

theorem hill_matrix_column (q : ℝ → ℝ) (E : ℝ) (U : ℝ → HillMatrix)
    (hU : ∀ t, HasDerivAt U (hillGenerator q E t * U t) t) (j : Fin 2) :
    HillSolution q E (fun t => U t 0 j) (fun t => U t 1 j) := by
  constructor
  · intro t
    have h := hill_matrix_entry_derivative q E U hU t 0 j
    simpa [hillGenerator,Matrix.mul_apply,Fin.sum_univ_two] using h
  · intro t
    have h := hill_matrix_entry_derivative q E U hU t 1 j
    simpa [hillGenerator,Matrix.mul_apply,Fin.sum_univ_two] using h

/-- Global existence for arbitrary continuous periodic real potentials. -/
theorem hill_periodic_frame_exists (q : ℝ → ℝ) (E L : ℝ) (hL : L ≠ 0)
    (hq : Continuous q) (hp : Function.Periodic q L) : Nonempty (HillFrame q E) := by
  obtain ⟨K,hK⟩ := hill_generator_bound q E L hL hq hp
  obtain ⟨U,h0,hU⟩ := hill_linear_global (hillGenerator q E) K
    (hill_generator_continuous q E hq) hK 0 (1 : HillMatrix)
  refine ⟨⟨fun t => U t 0 0,fun t => U t 1 0,fun t => U t 0 1,fun t => U t 1 1,
    hill_matrix_column q E U hU 0,hill_matrix_column q E U hU 1,?_,?_,?_,?_⟩⟩
  all_goals simp [h0]

noncomputable def hillPeriodicFrame (q : ℝ → ℝ) (E L : ℝ) (hL : L ≠ 0)
    (hq : Continuous q) (hp : Function.Periodic q L) : HillFrame q E :=
  Classical.choice (hill_periodic_frame_exists q E L hL hq hp)

theorem hill_periodic_potential_bound (q : ℝ → ℝ) (L : ℝ) (hL : L ≠ 0)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t, |q t| ≤ Q := by
  have hb := hp.isBounded_of_continuous hL hq
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro t
  have he := hR (Set.mem_range_self t)
  exact le_trans (by simpa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using he) (le_max_left _ _)

-- A two-sided scalar Gronwall estimate, proved by integrating factors.
theorem hill_energy_gronwall (D d : ℝ → ℝ) (K : ℝ)
    (hD : ∀ t, HasDerivAt D (d t) t) (hd : ∀ t, |d t| ≤ K*D t) (t : ℝ) :
    D t ≤ Real.exp (K*|t|)*D 0 := by
  have hpos (s : ℝ) : HasDerivAt (fun x => Real.exp (K*x))
      (Real.exp (K*s)*K) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (K*s)).comp s ((hasDerivAt_id s).const_mul K)
  have hneg (s : ℝ) : HasDerivAt (fun x => Real.exp (-(K*x)))
      (Real.exp (-(K*s))*(-K)) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(K*s))).comp s (((hasDerivAt_id s).const_mul K).neg)
  have hm (s : ℝ) : HasDerivAt (fun x => -(Real.exp (-(K*x))*D x))
      (Real.exp (-(K*s))*(K*D s-d s)) s :=
    (((hneg s).mul (hD s)).neg).congr_deriv (by ring)
  have hn (s : ℝ) : HasDerivAt (fun x => Real.exp (K*x)*D x)
      (Real.exp (K*s)*(K*D s+d s)) s :=
    ((hpos s).mul (hD s)).congr_deriv (by ring)
  have hmono : Monotone (fun x => -(Real.exp (-(K*x))*D x)) := by
    apply monotone_of_deriv_nonneg (fun x => (hm x).differentiableAt)
    intro s
    rw [(hm s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((abs_le.mp (hd s)).2))
  have hmono' : Monotone (fun x => Real.exp (K*x)*D x) := by
    apply monotone_of_deriv_nonneg (fun x => (hn x).differentiableAt)
    intro s
    rw [(hn s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hd s)).1])
  rcases le_total 0 t with ht | ht
  · have h := hmono ht
    have hb : Real.exp (-(K*t))*D t ≤ D 0 := by
      simpa using (neg_le_neg h)
    rw [abs_of_nonneg ht]
    have he : Real.exp (K*t)*Real.exp (-(K*t)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      D t = Real.exp (K*t)*(Real.exp (-(K*t))*D t) := by rw [← mul_assoc,he,one_mul]
      _ ≤ Real.exp (K*t)*D 0 := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
  · have hb : Real.exp (K*t)*D t ≤ D 0 := by simpa using hmono' ht
    rw [abs_of_nonpos ht]
    have he : Real.exp (K*(-t))*Real.exp (K*t) = 1 := by
      rw [← Real.exp_add]
      have h : K*(-t)+K*t=0 := by ring
      rw [h,Real.exp_zero]
    calc
      D t = Real.exp (K*(-t))*(Real.exp (K*t)*D t) := by rw [← mul_assoc,he,one_mul]
      _ ≤ Real.exp (K*(-t))*D 0 := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem hill_cross_bound (x y : ℝ) : |2*x*y| ≤ x^2+y^2 := by
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

theorem hill_four_energy_bound (A B x v z r K : ℝ) (hK : 0 ≤ K)
    (hA : |A| ≤ K) (hB : |B| ≤ K) :
    |A*(2*x*v) + -(2*v*z) + B*(2*z*r)| ≤ (K+1)*(x^2+v^2+z^2+r^2) := by
  have h1 : |A*(2*x*v)| ≤ K*(x^2+v^2) := by
    rw [abs_mul]
    exact mul_le_mul hA (hill_cross_bound x v) (abs_nonneg _) hK
  have h2 : |-(2*v*z)| ≤ v^2+z^2 := by rw [abs_neg]; exact hill_cross_bound v z
  have h3 : |B*(2*z*r)| ≤ K*(z^2+r^2) := by
    rw [abs_mul]
    exact mul_le_mul hB (hill_cross_bound z r) (abs_nonneg _) hK
  calc
    _ ≤ |A*(2*x*v) + -(2*v*z)| + |B*(2*z*r)| := abs_add_le _ _
    _ ≤ (|A*(2*x*v)| + |-(2*v*z)|) + |B*(2*z*r)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (K*(x^2+v^2)+(v^2+z^2))+K*(z^2+r^2) := add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by nlinarith [sq_nonneg x,sq_nonneg r]

/-- Quantitative energy-parameter dependence for any two solutions with the
same initial data. The estimate is valid on the entire real line. -/
theorem hill_energy_difference {q : ℝ → ℝ} {E F Q : ℝ} {y p z r : ℝ → ℝ}
    (hy : HillSolution q E y p) (hz : HillSolution q F z r)
    (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (h0 : y 0=z 0) (h1 : p 0=r 0) (t : ℝ) :
    (y t-z t)^2+(p t-r t)^2 ≤
      Real.exp ((2+|E|+|F|+Q)*|t|)*((E-F)^2*(z 0^2+r 0^2)) := by
  let x := fun s => y s-z s
  let v := fun s => p s-r s
  let a := fun s => (E-F)*z s
  let b := fun s => (E-F)*r s
  let K := 1+|E|+|F|+Q
  let D := fun s => (x s)^2+(v s)^2+(a s)^2+(b s)^2
  let d := fun s => (1-(E+q s))*(2*x s*v s) + -(2*v s*a s) + (1-(F+q s))*(2*a s*b s)
  have hx (s : ℝ) : HasDerivAt x (v s) s := (hy.1 s).sub (hz.1 s)
  have hv (s : ℝ) : HasDerivAt v (-(E+q s)*x s-a s) s :=
    ((hy.2 s).sub (hz.2 s)).congr_deriv (by dsimp [x,a]; ring)
  have ha (s : ℝ) : HasDerivAt a (b s) s := (hz.1 s).const_mul (E-F)
  have hb (s : ℝ) : HasDerivAt b (-(F+q s)*a s) s :=
    ((hz.2 s).const_mul (E-F)).congr_deriv (by dsimp [a]; ring)
  have hD (s : ℝ) : HasDerivAt D (d s) s :=
    (((((hx s).pow 2).add ((hv s).pow 2)).add ((ha s).pow 2)).add ((hb s).pow 2)).congr_deriv (by dsimp [d]; ring)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound (s : ℝ) : |d s| ≤ (K+1)*D s := by
    have hA : |1-(E+q s)|≤K := by
      apply abs_le.mpr
      have hqs := abs_le.mp (hq s)
      dsimp [K]
      constructor <;> linarith [neg_abs_le E,le_abs_self E,abs_nonneg F,hqs.1,hqs.2]
    have hB : |1-(F+q s)|≤K := by
      apply abs_le.mpr
      have hqs := abs_le.mp (hq s)
      dsimp [K]
      constructor <;> linarith [neg_abs_le F,le_abs_self F,abs_nonneg E,hqs.1,hqs.2]
    exact hill_four_energy_bound _ _ _ _ _ _ K hK hA hB
  have hG := hill_energy_gronwall D d (K+1) hD hbound t
  have hinit : D 0=(E-F)^2*(z 0^2+r 0^2) := by simp [D,x,v,a,b,h0,h1]; ring
  have hk : K+1=2+|E|+|F|+Q := by dsimp [K]; ring
  rw [hinit,hk] at hG
  calc
    _ ≤ D t := by dsimp [D,x,v]; nlinarith [sq_nonneg (a t),sq_nonneg (b t)]
    _ ≤ _ := hG

/-- Elementary square-root extraction, with the nonnegative branch explicit. -/
theorem hill_abs_from_square (x e B : ℝ) (hB : 0≤B) (h : x^2≤B*e^2) :
    |x| ≤ |e| * Real.sqrt B := by
  have hs : (|e| * Real.sqrt B)^2=B*e^2 := by
    rw [mul_pow,sq_abs,Real.sq_sqrt hB,mul_comm]
  have hn : 0≤|e| * Real.sqrt B := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  by_contra! hh
  have hp : 0<|x|+|e| * Real.sqrt B := by linarith [abs_nonneg x]
  have hc := mul_pos (sub_pos.mpr hh) hp
  nlinarith [sq_abs x]

/-- Separate time continuity plus the quantitative energy estimate implies
joint continuity in energy and time, not merely continuity of a selected
monodromy matrix. -/
theorem hill_joint_continuity (f : ℝ → ℝ → ℝ) (Q : ℝ) (hQ : 0≤Q)
    (htime : ∀ E, Continuous (f E))
    (hdiff : ∀ E F t, (f E t-f F t)^2 ≤ Real.exp ((2+|E|+|F|+Q)*|t|)*(E-F)^2) :
    Continuous (fun x : ℝ × ℝ => f x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let B := Real.exp ((3+2*|v.1|+Q)*(|v.2|+1))
  let C := Real.sqrt B
  have hB : 0<B := Real.exp_pos _
  have hC : 0≤C := Real.sqrt_nonneg _
  have hct : ContinuousAt (f v.1) v.2 := (htime v.1).continuousAt
  obtain ⟨δt,hδt,ht⟩ := Metric.continuousAt_iff.mp hct (ε/2) (by linarith)
  let δ := min 1 (min δt (ε/(2*(C+1))))
  have hden : 0<2*(C+1) := by linarith
  have hδ : 0<δ := lt_min (by norm_num) (lt_min hδt (div_pos hε hden))
  refine ⟨δ,hδ,?_⟩
  intro u hu
  change max (dist u.1 v.1) (dist u.2 v.2) < δ at hu
  have he := lt_of_le_of_lt (le_max_left (dist u.1 v.1) (dist u.2 v.2)) hu
  have hs := lt_of_le_of_lt (le_max_right (dist u.1 v.1) (dist u.2 v.2)) hu
  have hδ1 : δ≤1 := min_le_left _ _
  have hδt' : δ≤δt := (min_le_right _ _).trans (min_le_left _ _)
  have hδe : δ≤ε/(2*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [Real.dist_eq] at he hs
  have he1 : |u.1-v.1|<1 := he.trans_le hδ1
  have hs1 : |u.2-v.2|<1 := hs.trans_le hδ1
  have hE : |u.1|≤|v.1|+1 := by
    have h := abs_add_le (u.1-v.1) v.1
    rw [sub_add_cancel] at h
    linarith
  have hS : |u.2|≤|v.2|+1 := by
    have h := abs_add_le (u.2-v.2) v.2
    rw [sub_add_cancel] at h
    linarith
  have hcoeff : 2+|u.1|+|v.1|+Q≤3+2*|v.1|+Q := by linarith
  have hcoeff0 : 0≤3+2*|v.1|+Q := by positivity
  have hExp : Real.exp ((2+|u.1|+|v.1|+Q)*|u.2|)≤B :=
    Real.exp_le_exp.mpr (mul_le_mul hcoeff hS (abs_nonneg _) hcoeff0)
  have hsq : (f u.1 u.2-f v.1 u.2)^2≤B*(u.1-v.1)^2 :=
    (hdiff u.1 v.1 u.2).trans (mul_le_mul_of_nonneg_right hExp (sq_nonneg _))
  have hab : |f u.1 u.2-f v.1 u.2|≤|u.1-v.1| * C := hill_abs_from_square _ _ B hB.le hsq
  have hsmall := (lt_div_iff₀ hden).mp (he.trans_le hδe)
  have hsmall' : |u.1-v.1| * C<ε/2 := by nlinarith [abs_nonneg (u.1-v.1)]
  have hdist : dist u.2 v.2 < δt := by rw [Real.dist_eq]; exact hs.trans_le hδt'
  have htime' := ht hdist
  rw [Real.dist_eq] at htime'
  change dist (f u.1 u.2) (f v.1 v.2)<ε
  rw [Real.dist_eq]
  have htri := abs_add_le (f u.1 u.2-f v.1 u.2) (f v.1 u.2-f v.1 v.2)
  have hsum : f u.1 u.2-f v.1 u.2+(f v.1 u.2-f v.1 v.2)=f u.1 u.2-f v.1 v.2 := by ring
  rw [hsum] at htri
  linarith

/-- Joint continuity of both Cauchy components of any normalized solution
family, with no assumed regularity in energy. -/
theorem hill_normalized_family_joint {q : ℝ → ℝ} (y p : ℝ → ℝ → ℝ) (Q : ℝ)
    (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (h : ∀ E, HillSolution q E (y E) (p E))
    (hy : ∀ E F, y E 0=y F 0) (hp : ∀ E F, p E 0=p F 0)
    (hn : ∀ F, y F 0^2+p F 0^2=1) :
    Continuous (fun x : ℝ × ℝ => y x.1 x.2) ∧ Continuous (fun x : ℝ × ℝ => p x.1 x.2) := by
  have hbound (E F t : ℝ) : (y E t-y F t)^2+(p E t-p F t)^2 ≤
      Real.exp ((2+|E|+|F|+Q)*|t|)*(E-F)^2 := by
    have hb := hill_energy_difference (h E) (h F) hQ hq (hy E F) (hp E F) t
    simpa only [hn F,mul_one] using hb
  constructor
  · apply hill_joint_continuity y Q hQ
    · intro E
      exact continuous_iff_continuousAt.mpr (fun t => ((h E).1 t).continuousAt)
    · intro E F t
      exact (le_add_of_nonneg_right (sq_nonneg (p E t-p F t))).trans (hbound E F t)
  · apply hill_joint_continuity p Q hQ
    · intro E
      exact continuous_iff_continuousAt.mpr (fun t => ((h E).2 t).continuousAt)
    · intro E F t
      exact (le_add_of_nonneg_left (sq_nonneg (y E t-y F t))).trans (hbound E F t)

theorem hill_frame_joint_continuity {q : ℝ → ℝ} (F : ∀ E : ℝ, HillFrame q E)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) :
    Continuous (fun x : ℝ × ℝ => (F x.1).y x.2) ∧
    Continuous (fun x : ℝ × ℝ => (F x.1).p x.2) ∧
    Continuous (fun x : ℝ × ℝ => (F x.1).z x.2) ∧
    Continuous (fun x : ℝ × ℝ => (F x.1).r x.2) := by
  obtain ⟨hy,hp⟩ := hill_normalized_family_joint (fun E => (F E).y) (fun E => (F E).p) Q hQ hq
    (fun E => (F E).first) (fun E G => (F E).y0.trans (F G).y0.symm)
    (fun E G => (F E).p0.trans (F G).p0.symm) (fun E => by rw [(F E).y0,(F E).p0]; norm_num)
  obtain ⟨hz,hr⟩ := hill_normalized_family_joint (fun E => (F E).z) (fun E => (F E).r) Q hQ hq
    (fun E => (F E).second) (fun E G => (F E).z0.trans (F G).z0.symm)
    (fun E G => (F E).r0.trans (F G).r0.symm) (fun E => by rw [(F E).z0,(F E).r0]; norm_num)
  exact ⟨hy,hp,hz,hr⟩

/-- The actual periodic Hill family exists, and all four Cauchy entries are
jointly continuous in energy and time. -/
theorem hill_periodic_family_joint (q : ℝ → ℝ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun x : ℝ × ℝ => (hillPeriodicFrame q x.1 L hL hq hp).y x.2) ∧
    Continuous (fun x : ℝ × ℝ => (hillPeriodicFrame q x.1 L hL hq hp).p x.2) ∧
    Continuous (fun x : ℝ × ℝ => (hillPeriodicFrame q x.1 L hL hq hp).z x.2) ∧
    Continuous (fun x : ℝ × ℝ => (hillPeriodicFrame q x.1 L hL hq hp).r x.2) := by
  obtain ⟨Q,hQ,hb⟩ := hill_periodic_potential_bound q L hL hq hp
  exact hill_frame_joint_continuity (fun E => hillPeriodicFrame q E L hL hq hp) Q hQ hb

/-- The S005 continuity assumptions are discharged for the actual Hill
monodromy. The a.e. covariance extraction from a field state is still a
separate obligation, and no operator spectrum identity is claimed here. -/
theorem hill_periodic_nonnegative_discriminant (q : ℝ → ℝ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L)
    (hcov : ∀ᵐ E ∂(volume : Measure ℝ), 0<E →
      ∃ u v w, QuantumCovariance ((hillPeriodicFrame q E L hL hq hp).y L)
        ((hillPeriodicFrame q E L hL hq hp).z L) ((hillPeriodicFrame q E L hL hq hp).p L)
        ((hillPeriodicFrame q E L hL hq hp).r L) u v w) :
    ∀ E, 0≤E → ((hillPeriodicFrame q E L hL hq hp).y L+
      (hillPeriodicFrame q E L hL hq hp).r L)^2≤4 := by
  obtain ⟨hy,_,_,hr⟩ := hill_periodic_family_joint q L hL hq hp
  have he : Continuous (fun E : ℝ => (E,L)) := continuous_id.prodMk continuous_const
  exact hill_nonnegative_discriminant q (fun E => hillPeriodicFrame q E L hL hq hp) L
    (hy.comp he) (hr.comp he) hcov

end SAP

#print axioms SAP.hill_linear_local
#print axioms SAP.hill_uniform_local
#print axioms SAP.hill_join_solution
#print axioms SAP.hill_extend_solution
#print axioms SAP.hill_linear_global
#print axioms SAP.hill_generator_continuous
#print axioms SAP.hill_generator_bound
#print axioms SAP.hill_matrix_entry_derivative
#print axioms SAP.hill_matrix_column
#print axioms SAP.hill_periodic_frame_exists
#print axioms SAP.hill_periodic_potential_bound
#print axioms SAP.hill_energy_gronwall
#print axioms SAP.hill_cross_bound
#print axioms SAP.hill_four_energy_bound
#print axioms SAP.hill_energy_difference
#print axioms SAP.hill_abs_from_square
#print axioms SAP.hill_joint_continuity
#print axioms SAP.hill_normalized_family_joint
#print axioms SAP.hill_frame_joint_continuity
#print axioms SAP.hill_periodic_family_joint
#print axioms SAP.hill_periodic_nonnegative_discriminant
