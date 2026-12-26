# Erdős Problem #142 · Campaign v60.0

This repository contains Lean 4.36.0 proofs and exact Python calculations for finite progression problems. The **[one-page correction](dist/recurrence-note.pdf)** explains which hypotheses yield the Meshulam–Roth bound. Read it alongside the [December 22 paper](dist/Donahue_2026_erdos142_battlespace_campaign_v60.pdf). The numerical comparisons in that paper are dated to its release. They do not establish present-day priority.

[Release v1.0.0](https://github.com/0thernes/erdos-142-battlespace-campaign-v60/releases/tag/v1.0.0) · [Citation](CITATION.cff) · [Correction source](paper/recurrence-note.tex) · [Lean proof](CampaignV60/Scope.lean) · [Reproduction](#reproduction)

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [Apache-2.0](LICENSE) · Archive entry `0TH-2026-071`

## What the recurrence proves

The abstract and table in the original edition describe the Meshulam–Roth result as unconditional. The theorem in the body of the paper explicitly assumes a recurrence. The [original Lean statement](CampaignV60/QuantitativeRothAllPrime.lean) has that hypothesis too.

For an integer $p\ge3$, fix $R\colon\mathbb{N}\to\mathbb{N}$ with $R(n)<p^n$ for $n\ge1$. At every such $n$ with $R(n)>0$, assume

$$R(n)^2-p^n\le2(p^n-R(n))\bigl(pR(n-1)-R(n)\bigr).$$

Then $nR(n)\le4p^n$ for all $n$. This induction only needs $p\ge3$.

- **Sufficient input.** The new theorem `bound_of_controlled_slices` derives the recurrence from a family of `FpHyperplaneSystem` witnesses of size $R(n)$ whose slices are bounded by $R(n-1)$. Each system supplies oddness, the slice sums, Parseval and the progression energy identity. The increment lemma selects a slice. Its coefficient $2p(p^n-R(n))$ is nonnegative, so replacing that slice by its upper bound proves the required step.
- **Falsification test.** The theorem `strict_size_alone_fails` sets $R(n)=3^n-1$. The strict size bound holds. At $p=3,n=5$, the recurrence would require $58321\le-4$, and the conclusion would require $1210\le972$. This example concerns the hypothesis on a numerical sequence.
- **Remaining application.** An application to progression-free sets must construct those systems and justify the bound for every slice. A separate [integer reduction](CampaignV60/SovereignReductionsAndBridges.lean) assumes an eventual estimate $r(N)\lfloor\log_2N\rfloor^2\le KN$. Its parameter $r$ is supplied by the caller. The results here leave Erdős #142 open.

## What else is checked

| Area | Evidence and scope |
| --- | --- |
| [Entry 4c](scripts/verify_4c_v60.py) and [Rankin calculations](CampaignV60/RankinTier456Sweep.lean) | Python checks the 16,384 bins against a fixed profile. Lean checks the displayed rational, polynomial and logarithmic inequalities. Applying a construction to the supplied numbers requires the mathematical reductions in the paper. |
| [Walsh identities](CampaignV60/U3InverseF2.lean) and [corners](CampaignV60/Corners2DAndChangF2.lean) | The proofs cover orthogonality, Parseval, a derivative peak bound, quadratic phase identities, a box-norm inequality and a finite spectrum estimate. |
| [Composite torsion and finite tests](CampaignV60/CompositeTorsionAndExtremals.lean) | The two lift and fiber lemmas preserve proper three-term progression avoidance under the stated extensionality assumptions. Finite witnesses and Boolean searches cover 25 Paley primes up to 257, the stated $\mathbb Z/4\mathbb Z$ square cases and the 12- and 22-point coloring examples. The search code and its interpretation are part of what must be reviewed. |
| [Maker–Breaker](CampaignV60/MB5PotentialAndMenu.lean) | The potential inequalities and fork criteria use the game state and assumptions in their statements. The 31-point example checks 105 lines and 82 after the central move. |

## Numerical comparisons in v1.0.0

1. **Entry 4c**
   - Tightened 16,384-bin (`RATE = 6144`, `COUNT = 8192`) exact zero-float interpolation over the pinned `two-regime-tower` base profile (`SHA-256 911e5b8f...86b`), certifying
     $$\mu_{\mathrm{cert}} = \frac{580{,}518{,}528{,}104{,}847}{10^{15}} = 0.580518528104847$$
     with strict positive residual across all 16,384 bins (`min_slack > 3.23 × 10^{-16}`).
   - The binary and natural logarithm brackets for the supplied parameter are checked in `CampaignV60.RankinTier456Sweep.tao_4c_v60_new_world_record_bracket` and `scripts/verify_4c_v60.py`.
     - **$C_{4c} < 2.505331884317275$** (strictly below `2.505331884336507` and `Don2026-4c4`'s `2.505331884734`),
     - **$C_{\mathrm{nat}} < 2.085825612768751$**.

2. **31 Rankin parameter comparisons in the December 22 edition ($k = 8, 14\text{--}21, 27, 44\text{--}64$):**
   - **$k = 8$ (`symmetric-quadratic-lift` tightened parameters):** Tightened all continuous, taper, coloring, and perturbation margins (`H = 10^{-29}`, `M = 15·10^{21}`, `N = 10^{115}`, `R = 4·10^8`), certifying $C_0 - C > 1.5 \times 10^{-49}$ (**$> 1.5 \times 10^{64}\times$ larger** than prior `9.974 × 10^{-114}`), kernel-checked in `k8_symmetric_quadratic_lift_v60_world_record`.
   - **Eight Tier-4/5 `D4_M3` records ($k = 14\text{--}21$):** Pure-kernel certification of exact polynomial duals and exhaustive mod-3 recurrence words for all eight lengths (`k=14: < 6.036650`, `k=15: < 5.593097`, `k=16: < 5.333443`, `k=17: < 12.583384`, `k=18: < 12.455089`, `k=19: < 12.108914`, `k=20: < 12.055856`, `k=21: < 11.781151`).
   - **Tier-5 Octic record at $k = 27$:** All 12/12 `D8_MIXED` duals (`cap ≥ 161/10000`, including a new IRLS antisymmetric dual) plus 22 minimal 10-point octic Lagrange witnesses certifying $\rho_8 = 15571/1215000 > 1/81$ ($+3.81\%$) and **$C_{27} < 9.473681 < 9.489872$** (`-0.016191` improvement).
   - **All 21 remaining Tier-6 records ($k = 44\text{--}64$):** Completing **32/32 Tier-6 ($k = 33\text{--}64$)** and **56/62 cumulative Rankin records ($k = 3\text{--}8, 14\text{--}25, 27\text{--}64$)** via 4 new Stage-2 lifts ($k = 44, 48, 52, 62$) and 6 new Stage-5 lifts ($k = 50, 51, 54, 56, 60, 62$).


The [original paper source](paper/main.tex) and its archived distribution are retained for comparison. The correction and the two scope theorems were added after v1.0.0. Cite the Git commit as well as the release when using them.

## Reproduction

Use the [pinned Lean toolchain](lean-toolchain) and Python 3.10 or later from the repository root. The project builds without Mathlib.

~~~bash
lake build
python3 -B scripts/test_check_lean.py
python3 -I -B scripts/check_lean.py
lake env leanchecker --fresh CampaignV60
python3 -I -B scripts/verify_4c_v60.py
python3 -I -B scripts/verify_v60.py
~~~

The [audit list](VerifyAxioms.lean) names 65 original declarations and the two new scope theorems. The [checker](scripts/check_lean.py) requires a successful Lean process, exactly 67 ordered reports and dependencies drawn only from `propext`, `Classical.choice` and `Quot.sound`. It checks a clean temporary copy before inserting a placeholder, then requires exit 1 and the expected diagnostic on the inserted line. An unrelated failure fails the test. The two Python calculations include 14 additional negative controls.

The [file manifest](CHECKSUMS.sha256) uses LF text as stored in Git. On systems with GNU coreutils use `sha256sum --strict -c CHECKSUMS.sha256`. The workflow also compares the list of files with the tracked paths. These checks establish file integrity for that checkout. They cannot decide whether a formal statement expresses the intended mathematics.

To typeset the correction, run `tectonic --outdir dist paper/recurrence-note.tex`. Compare the result visually if the TeX toolchain or fonts differ. The historical preprint and its submission tarball are unchanged.
