# SAP S001 — scope and obligations

Research target: Spectral Geometry as a Determinant of Quantum State Admissibility. Programme ESGSG. Research package B with actual GLT specialization from F. This is an independent first step; no unfinished FHT results are assumed.

## Baseline

- GLT uploaded `Lemniscatic.lean`, byte-identical; SHA256 `c82512f628f4c625ca640120772942c342376f8c316cb199000173a41f93e9e9`.
- 405 previously reported GLT declarations; supplied log identifies commit `915fdf609c17f40cf078331633fdf2a21fb94dcf`. The source header mentions another documentation revision. The exact relationship between repository revisions is not independently verified; the uploaded bytes are the frozen baseline for this run.
- Lean and Mathlib v4.36.0; 27 new declarations, 432 combined expected reports.

## Candidate results

1. Complete-square identities, strict positivity and coercivity of positive precision forms; real expanding eigenvector obstruction and canonical shear obstruction.
2. Invariance of the canonical form for determinant-one real two-by-two matrices, discriminant identity, constructive existence for elliptic matrices; identity and minus identity cases; scaling to determinant one and inverse covariance matrix identity.
3. GLT transfer using actual reduced tensor ODE solutions: invariant forms imply stroboscopic boundedness. Explicit open-gap and both edge obstructions. Upper-band constructive form from GLT energy; all-curvature upper-band result. Flat nonnegative-energy exact threshold.

The phase-admissibility predicate asks for one positive quadratic form at each initial phase, common to all Cauchy solutions, invariant under every nonnegative integer period. It is deliberately distinct from a complete global quasifree state. The link to the full symplectic Cauchy monodromy, existence for arbitrary Cauchy data, a normalized pure CCR covariance and positivity of a two-point distribution remain to be assembled explicitly.

## Next obligations (no closure claims)

- S001: compile under pinned toolchain; fix all warnings/errors; audit source/statement correspondence and dependency coverage.
- General SL(2,R) converse including hyperbolic eigenvalue construction and all nontrivial parabolic conjugacy classes; normalized covariance invariance, uniqueness of pure state away from ±I, mixed states, conjugacy invariance and actual Cauchy monodromy.
- Continuum field algebra: exclusion of open physical gaps using general homogeneous covariances, without assuming a convenient smooth density; CCR and positivity; infrared including zero threshold; upper-band finite-gap squared-eigenfunction construction; full UV and Hadamard transfer.
- General Hill finite-gap implication and converse; higher-order Lamé classification including negative coefficients; compact spectra including discrete zero modes and Jordan edges; resonance/small denominators.
- Preserve entire original A–J working-paper research register: background classes, topology, FHT interface, exact renormalized observables, semiclassical consistency and anomaly obstructions. No physical crossing through the degenerate metric is inferred.
- Scientific priority remains unresolved; established linear algebra and GLT imports are not claimed as new general results.

## Verification

Not locally compiled. No assertion of 432 successful reports until CI. Existing GLT source unchanged. All new proof obligations are explicit Lean theorem statements with proof scripts, not `sorry` placeholders. No weakening of axiom policy is intended.

## S001 Fix1
First CI: 427/432 clean (405 GLT, 22 SAP), one primary parser failure in phase_admissible_bound and five dependent reports with sorryAx including the primary theorem. Three redundant sequencing sites produced six warnings. Fix1 separates the positive absolute-value sum into a typed intermediate lemma and replaces the three redundant sequencing operators. No statement changes, no new declarations, no workflow changes. Pending CI.
