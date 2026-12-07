# SAP CI – Installation

Stand: S295 Korrektur 2. Die Lean-Forschungsdatei wird nicht verändert.

## Dateien im Repository Sunseeker65/Spectral-Admissibility-Principle

- `.github/workflows/lean-verification.yml` ersetzt den gleichnamigen bisherigen Workflow.
- `.github/workflows/computational-verification.yml` ist neu.
- `audit.py` ersetzt den bisherigen Audit im Repository-Hauptverzeichnis.
- `sap-threshold.json`, `SAP_checks.py` und `requirements.txt` liegen im Hauptverzeichnis.

Alle sechs Dateien zusammen committen. Andere alte Lean-Prüfworkflows, die weiterhin bei jedem Push den vollständigen Forschungsbestand prüfen, gegebenenfalls deaktivieren, nicht zusätzlich laufen lassen. `SAPHillSpectralCompletion.lean`, `lean-toolchain`, `lakefile.toml` und die übrigen Lean-Dateien bleiben unverändert. `local-python-report.json` ist nur ein lokaler Ergebnisnachweis und muss nicht ins Repository.

## Funktionsweise

Die Schwelle stammt aus dem vollständig grünen Commit `5212c24fb3a81c1879f6cb0a38314916f5d6872a`: 23 Module, 1658 Theoreme, darunter 916 im Hauptmodul. Der erste Lauf baut und auditiert diesen Bestand neu. Erst nach grünem Grundlagen-Audit werden die Artefakte im exakten Cache gespeichert. Danach wird die aktuelle Hauptdatei nur temporär in einen importierten Grundlagenbestand und ein neu zu prüfendes Modul zerlegt. Die 139 aktiven Theoreme bleiben vollständig enthalten. Der Cache-Schlüssel bindet Schwellenregister, Audit-Skript, Toolchain, Lake-Konfiguration und Manifest. Der Cache enthält Prüfergebnisse und Hashes der kompilierten Lean-Artefakte. Änderungen am eingefrorenen Quellbestand oder neue Module führen zur vollständigen Prüfung. Änderungen der Toolchain oder Abhängigkeiten invalidieren den Cache. Der aktuelle Workflow setzt die etablierte Lean-Version 4.36.0 voraus. 

Der Audit prüft fehlende und doppelte Berichte, nicht erlaubte Axiome, Warnungen, Exitcodes und den Verlust bereits registrierter Theoreme. Die deklarationsbasierte Inventarkontrolle bezieht sich auf explizite `theorem`/`lemma`-Deklarationen und `#print axioms`, nicht auf beliebige metaprogrammatisch erzeugte Deklarationen. Ein vollständiger Lauf bleibt über Actions → SAP incremental Lean verification → Run workflow → full verfügbar. Er ist insbesondere vor Veröffentlichung und vor einer Schwellenanhebung vorgesehen. Bei erfolgreichem vollständigem Lauf wird `next-threshold.json` als Artefakt bereitgestellt. Dieses nach Kontrolle als `sap-threshold.json` übernehmen und committen. Kein automatisches Anheben nach bloss teilweise erfolgreichem Lauf.

Die Python-Suite läuft bei jedem Push, Pull Request und manuellen Start vollständig und unabhängig vom Lean-Job. Sie erzeugt einen JSON-Bericht und schlägt bei einem fehlgeschlagenen Test fehl. Sie deckt die wesentlichen mathematischen Forschungsbereiche durch unabhängige symbolische und numerische Tests ab, nicht jedes Lean-Theorem einzeln. Endlichdimensionale Operator-Modelle sind keine Verifikation der unbeschränkten Ganzgeradenoperatoren. FHT- und EBP-Tests sind Anschlussbeispiele, keine Beweise der vollständigen QFT- oder Rückwirkungstheorie.

## Lokale Kontrollen

Die Python-Suite wurde mit den angegebenen Paketversionen ausgeführt. Die Aufteilung der tatsächlichen S295-Korrektur-2-Datei wurde statisch geprüft (916 + 139 Prüfdeklarationen), das historische grüne CI-Protokoll wurde mit dem neuen Parser ausgewertet (1658/1658). Negativtests für unzulässige Axiome, doppelte Berichte und geänderten Grundlagenquelltext waren erfolgreich. Beide YAML-Dateien wurden geparst. Lean und ein vollständiger Checkout der übrigen Module waren in der lokalen Umgebung nicht verfügbar; der neue GitHub-Workflow ist daher noch nicht end-to-end verifiziert. Falls der modulare Import Unterschiede gegenüber der monolithischen Datei offenlegt, ist eine manuelle vollständige Prüfung möglich und die Modulgrenze muss korrigiert werden.
