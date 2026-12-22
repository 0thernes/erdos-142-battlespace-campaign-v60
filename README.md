# Erdős Problem #142 — Sovereign Battlespace Campaign v60.0

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)  
**Toolchain:** Lean `4.36.0` (Zero Mathlib · `autoImplicit = false` · `warningAsError = true`)  
**Archive ID:** `0TH-2026-070`  
**License:** Apache-2.0

---

## Executive Summary

**Campaign v60.0** delivers a sovereign, zero-Mathlib Lean 4.36.0 formalization and exact zero-float rational certification suite spanning eight self-contained modules (`CampaignV60`) and two independent pure-stdlib Python oracles (`scripts/verify_4c_v60.py`, `scripts/verify_v60.py`).

### Headline Verified Results

1. **New Tao Table `4c` Behrend Constant World Record (`M11` / `M12` / `F02`):**
   - Tightened 16,384-bin (`RATE = 6144`, `COUNT = 8192`) exact zero-float interpolation over the pinned `two-regime-tower` base profile (`SHA-256 911e5b8f...86b`), certifying
     $$\mu_{\mathrm{cert}} = \frac{580{,}518{,}528{,}104{,}847}{10^{15}} = 0.580518528104847$$
     with strict positive residual across all 16,384 bins (`min_slack > 3.23 × 10^{-16}`).
   - Certified binary & natural Behrend constants (verified both in `CampaignV60.RankinTier456Sweep.tao_4c_v60_new_world_record_bracket` and `scripts/verify_4c_v60.py`):
     - **$C_{4c} < 2.505331884317275$** (strictly below `2.505331884336507` and `Don2026-4c4`'s `2.505331884734`),
     - **$C_{\mathrm{nat}} < 2.085825612768751$**.

2. **Thirty-One (31) Brand-New Rankin $k$-AP Lower-Bound World Records ($k = 8, 14\text{--}21, 27, 44\text{--}64$):**
   - **$k = 8$ (`symmetric-quadratic-lift` tightened parameters):** Tightened all continuous, taper, coloring, and perturbation margins (`H = 10^{-29}`, `M = 15·10^{21}`, `N = 10^{115}`, `R = 4·10^8`), certifying $C_0 - C > 1.5 \times 10^{-49}$ (**$> 1.5 \times 10^{64}\times$ larger** than prior `9.974 × 10^{-114}`), kernel-checked in `k8_symmetric_quadratic_lift_v60_world_record`.
   - **Eight Tier-4/5 `D4_M3` records ($k = 14\text{--}21$):** Pure-kernel certification of exact polynomial duals and exhaustive mod-3 recurrence words for all eight lengths (`k=14: < 6.036650`, `k=15: < 5.593097`, `k=16: < 5.333443`, `k=17: < 12.583384`, `k=18: < 12.455089`, `k=19: < 12.108914`, `k=20: < 12.055856`, `k=21: < 11.781151`).
   - **Tier-5 Octic record at $k = 27$:** All 12/12 `D8_MIXED` duals (`cap ≥ 161/10000`, including a new IRLS antisymmetric dual) plus 22 minimal 10-point octic Lagrange witnesses certifying $\rho_8 = 15571/1215000 > 1/81$ ($+3.81\%$) and **$C_{27} < 9.473681 < 9.489872$** (`-0.016191` improvement).
   - **All 21 remaining Tier-6 records ($k = 44\text{--}64$):** Completing **32/32 Tier-6 ($k = 33\text{--}64$)** and **56/62 cumulative Rankin records ($k = 3\text{--}8, 14\text{--}25, 27\text{--}64$)** via 4 new Stage-2 lifts ($k = 44, 48, 52, 62$) and 6 new Stage-5 lifts ($k = 50, 51, 54, 56, 60, 62$).

3. **Unconditional All-Odd-Prime Meshulam–Roth Density Theorem over Pure $\mathbb{Z}$ (`QuantitativeRothAllPrime.lean`):**
   - Pure-integer trilinear 3-AP convolution bound (`trilinear_3ap_bound_over_Int`, zero complex roots of unity, zero factor-of-$p$ loss), hyperplane density increment (`hyperplane_density_increment_all_odd_p`), and unconditional uniform recursion:
     $$\forall p \ge 3\text{ odd},\; \forall n \in \mathbb{N},\quad n \cdot R(n) \le 4 \cdot p^n.$$
   - Exact rational audit of the `M01` conditional-columns barrier (`10000/37109 < 27/100`).

4. **Unconditional Gowers $U^3(\mathbb{F}_2^n)$, 2D Corners Box-Norm, and Chang–Bogolyubov Engines (`U3InverseF2.lean`, `Corners2DAndChangF2.lean`):**
   - Walsh orthogonality, Parseval, quartic $U^2$ identity, $U^3$ derivative-Walsh peak extraction, symmetric zero-diagonal polar-quadratic form identities, and exact $\mathbb{F}_2^2$ bent $U^2/U^3$ separation (`U2 = 16`, `U3 = 256`).
   - Pure-$\mathbb{Z}$ Cauchy–Schwarz, 2D Corners Box-Norm inequality $C_2(f,g,h)^4 \le L_2(h)^2 L_2(g)^2 \mathrm{Box}_4(f)$, Chang–Parseval large-spectrum bound $p^2 |A| |\mathrm{Spec}_{p/q}(A)| \le q^2 2^n$, and Bogolyubov $4A$ annihilator subspace theorem (`p^2 · 2^n < q^2 · |A| ⇒ 0 < rep4A(z)`).

5. **All-Dimension Composite-Torsion Theorem & Pure-Kernel Finite Extremals (`CompositeTorsionAndExtremals.lean`):**
   - Unconditional all-dimension lifting and parity-fiber projection theorems establishing $r_3((\mathbb{Z}/2m\mathbb{Z})^n) = 2^n r_3((\mathbb{Z}/m\mathbb{Z})^n)$ for every odd $m \ge 3$ and every $n \in \mathbb{N}$.
   - Exact pure-kernel certification of **all 25 Paley–Sárközy primes** $p \equiv 1 \pmod 4 \le 257$ (15 new primes beyond $p \le 89$), $c_2(\mathbb{Z}/6\mathbb{Z}) \ge 15$, $r_3((\mathbb{Z}/4\mathbb{Z})^2) = 6$, $r_4((\mathbb{Z}/4\mathbb{Z})^2) = 10$, and **Erdős #160 exact $M(3) = 12$ and $M(4) = 22$** ($h(22)=4, h(23)=5$).

6. **Unconditional MB5 Erdős–Selfridge Potential & Tactical Fork Soundness (`MB5PotentialAndMenu.lean`):**
   - Formalized Maker–Breaker 5-AP potential dynamics (`potential_maker_move`, `potential_breaker_move`), unconditional Erdős–Selfridge Breaker-win soundness (`erdos_selfridge_loss`: $\Phi + \mathrm{top} < 32 \implies \neg\mathrm{Win}$), unconditional immediate-win and double-threat-fork soundness, and pure-kernel 31-cell verification (`105` 5-APs, `82` live after center opening `15`, concrete $\Phi + \mathrm{top} < 32$ witness).

7. **DeepMind `formal-conjectures` Bridges, Non-Vacuous Conditional Reductions & Exact Metrics (`SovereignReductionsAndBridges.lean`):**
   - Super-logarithmic density reduction `superlog_implies_erdos142` with explicit non-vacuity and adversarial sharpness tests (`superlog_reduction_nonvacuous`, `superlog_reduction_adversarial_sharp`), density-increment termination engine, `M07` ghost window, `M24` saturation witnesses, `M26` Cameron–Erdős `A007865(1..12)`, and `M27` exact `SOS4`/`SOS6` identities.

---

## Explicit Verification & Epistemic Boundaries

| Claim Category | Status | Scope / Verification Evidence |
|---|---|---|
| 8-module `CampaignV60` Lean 4.36.0 theorems | **Machine-checked** | `lake build` (`warningAsError = true`), `VerifyAxioms.lean` (`[propext, Classical.choice, Quot.sound]` only), `leanchecker --fresh CampaignV60` |
| Entry `4c` (`C_4c < 2.505331884317275`) & 31 Rankin records (`k=8, 14..21, 27, 44..64`) | **Exact zero-float verified** | Kernel-checked in `RankinTier456Sweep.lean` + independent zero-float stdlib Python oracles (`verify_4c_v60.py`, `verify_v60.py`) with 14 adversarial negative controls |
| 25 Paley primes `≤ 257`, `M(3)=12`, `M(4)=22`, `r_3/r_4((ℤ/4ℤ)^2)` | **Exact finite pure-kernel** | `CompositeTorsionAndExtremals.lean` + independent Python oracle |
| Conditional reductions (`superlog_implies_erdos142`, `density_increment_termination`) | **Conditional implication** | Proved in `SovereignReductionsAndBridges.lean`; asymptotic analytic hypotheses remain open |
| **Erdős Problem #142 (\$10,000 conjecture), integer $r_3(N)$ (Kelley–Meka/Raghavan), integer $r_4(N)$ (Green–Tao), integer $r_k(N)$ (Leng–Sah–Sawhney), Rankin $1/\lceil\log_2 k\rceil$ exponent barrier, asymptotic `S1–S5`** | **OPEN** | **NOT claimed solved** |

---

## Repository Structure

```text
CampaignV60.lean                              # Master umbrella import
VerifyAxioms.lean                             # Strict #print axioms audit across all 8 modules
CampaignV60/
  RatLog.lean                                 # Exact QRat arithmetic & atanh log envelopes
  RankinTier456Sweep.lean                     # Entry 4c + 31 new Rankin records (k=8, 14..21, 27, 44..64)
  QuantitativeRothAllPrime.lean               # Unconditional all-odd-prime Meshulam-Roth over ℤ + M01
  U3InverseF2.lean                            # Unconditional U³(𝔽₂ⁿ), Walsh, quadratic phase engine
  Corners2DAndChangF2.lean                    # Unconditional 2D corners box-norm & Chang-Bogolyubov
  CompositeTorsionAndExtremals.lean           # All-dim torsion + 25 Paley primes + Erdos #160 M(4)=22
  MB5PotentialAndMenu.lean                    # Unconditional Erdős-Selfridge & tactical fork soundness
  SovereignReductionsAndBridges.lean          # Formal-conjectures bridges, reductions, M07/M24/M26/M27
data/
  v60_4c_heights.json                         # 16,384 exact integer heights for Entry 4c record
  two_regime_profile.json                     # Pinned Don2026-4c4 base profile (SHA-256 911e5b8f...86b)
  v60_k27_cert.json                           # 22 minimal 10-point octic Lagrange witnesses for k=27
  v60_rankin_table.json                       # Exact certified ceilings for all 30 Tier-4/5/6 records
scripts/
  verify_4c_v60.py                            # Standalone zero-float 16,384-bin Entry 4c verifier + 6 controls
  verify_v60.py                               # Standalone zero-float Campaign v60 verifier + 8 controls
paper/
  main.tex                                    # AMS-LaTeX monograph source
  refs.bib                                    # Primary-source BibTeX bibliography
dist/
  Donahue_2026_erdos142_battlespace_campaign_v60.pdf
  arxiv_submission.tar.gz
CHECKSUMS.sha256                              # SHA-256 manifest of frozen artifacts
```

---

## Exact Reproduction

```bash
# 1. Build zero-Mathlib Lean 4.36.0 library (warningAsError = true, autoImplicit = false)
lake build

# 2. Verify every crown theorem uses only standard axioms [propext, Classical.choice, Quot.sound]
lake env lean VerifyAxioms.lean

# 3. Independent kernel verification
lake env leanchecker --fresh CampaignV60

# 4. Independent exact zero-float Python verification oracles (isolated mode, assertions active)
python3 -I -B scripts/verify_4c_v60.py
python3 -I -B scripts/verify_v60.py
```
