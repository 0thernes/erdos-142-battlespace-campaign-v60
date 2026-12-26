# Erdős #142 · Campaign v60

[Paper](dist/Donahue_2026_erdos142_battlespace_campaign_v60.pdf) · [LaTeX](paper/main.tex) · [Lean sources](CampaignV60/) · [Axiom report](AXIOMS.txt) · [Checksums](CHECKSUMS.sha256)

**Software edition 1.1.0 · 26 December 2026**

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Apache 2.0](LICENSE)

This study covers finite certificates and implications related to progression-free sets. The asymptotic formula for the integer extremal function in [Erdős #142](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean) is open. The paper is AI-assisted and has not been peer reviewed. No claim of mathematical priority follows from a passing check.

## A stronger recurrence bound

Let $p\ge3$ be an integer. Suppose $R$ takes nonnegative integer values with $R(n)<p^n$ in every positive dimension. When $n\ge1$ and $R(n)>0$, require

$$R(n)^2-p^n\le2(p^n-R(n))\bigl(pR(n-1)-R(n)\bigr).$$

The [new induction](CampaignV60/ShiftedBound.lean) gives $(n+1)R(n)\le2p^n$ for every $n\ge1$. With $R(0)\le1$, the conclusion strengthens to

$$\boxed{(n+2)R(n)\le 2p^n\quad(n\ge0).}$$

The proof retains the full factor $p^n-R(n)$ in the last comparison. At $p=3$, the sequence $1,2,0,0,\ldots$ has equality in dimension one and rules out replacing $n+2$ by $n+3$ with the same numerator. This is a uniform statement for this recurrence. It makes no claim about the optimal asymptotic constant.

### From a set to the recurrence

1. **Geometry on paper.** In a prime field, count the nonzero linear forms that kill a difference $x-y$ or $x-2y+z$. A nonzero vector is killed by $p^{n-1}-1$ of them. For a progression-free set the zero differences in the second count are exactly the diagonal triples. Each fibre of a form is an affine copy of the previous dimension. [Section 2](paper/main.tex) gives the argument.
2. **Lean proof from counts.** [RawMoments.lean](CampaignV60/RawMoments.lean) takes the uncentred pair and triple counts and proves the two centred identities. [QuantitativeRothAllPrime.lean](CampaignV60/QuantitativeRothAllPrime.lean) extracts a denser slice. With the cap on slice sizes, `shifted_of_counts` in [ShiftedBound.lean](CampaignV60/ShiftedBound.lean) obtains the boxed estimate. The universal geometric construction is outside the Lean statement.
3. **Checks on concrete inputs.** Lean constructs the eight rows for $\{0,1\}^2$ over the field with three elements. The [independent check](scripts/verify_slices.py) tests all 680 subsets in the spaces below. The [recurrence checker](scripts/verify_shift.py) tests 528,530 candidate steps and 124 extremal paths through dimension 64.

| Field order | Dimension | Subsets checked | Progression-free | Maximum |
|---:|---:|---:|---:|---:|
| 3 | 1 | 8 | 7 | 2 |
| 3 | 2 | 512 | 172 | 4 |
| 5 | 1 | 32 | 16 | 2 |
| 7 | 1 | 128 | 43 | 3 |

### Relation to the earlier result

The [correction](dist/recurrence-note.pdf) and its [source](paper/recurrence-note.tex) explain the earlier $nR(n)\le4p^n$ statement. The two theorems in [Scope.lean](CampaignV60/Scope.lean) derive that bound from controlled slices and show why strict size alone is insufficient. In the latter example $R(n)=3^n-1$ at dimension five would require $58321\le-4$. The original theorem name `all_odd_prime_meshulam_roth_bound` remains available for compatibility.

## Scope of the other results

| Topic | Evidence and limits |
|---|---|
| [Entry 4c](https://teorth.github.io/optimizationproblems/constants/4c.html) | [Python](scripts/verify_4c_v60.py) checks 16,384 rational residuals against the supplied profile. At $\mu=0.580518528104847$ the binary construction parameter lies between 2.505331884317274 and 2.505331884317275. [Lean](CampaignV60/RankinTier456Sweep.lean) checks inequalities between rational expressions for the endpoints. The comparison with the optimum uses the construction in the literature. Neither endpoint proves a lower bound on the optimal constant. |
| Rankin constructions | [Data](data/v60_rankin_table.json), [Lean](CampaignV60/RankinTier456Sweep.lean) and [Python](scripts/verify_v60.py) cover the finite calculations for $k=8$, $14$ through $21$, $27$, and $44$ through $64$. The table compares 31 parameters with the recorded baselines. It does not establish global optimality or a new exponent. |
| Fourier estimates | [Walsh identities and derivative peaks](CampaignV60/U3InverseF2.lean) and [corners and spectrum estimates](CampaignV60/Corners2DAndChangF2.lean) are individual inequalities with the stated normalization and hypotheses. Peak extraction is only one step toward an inverse theorem. |
| Composite torsion | [Lean](CampaignV60/CompositeTorsionAndExtremals.lean) proves preservation of proper three-term progression freeness under lifting and restriction to parity fibres. The paper counts the fibres to deduce the extremal equality. This module also contains finite tests for Paley graphs, small groups and colourings. |
| Maker–Breaker | The [potential argument](CampaignV60/MB5PotentialAndMenu.lean) excludes the inductive `Win` predicate under line coverage, consistent representations and explicit potential bounds. Immediate finishes and forks use free cells and `allMoves`. This does not classify every board. |
| Integer bounds | [`superlog_implies_erdos142`](CampaignV60/SovereignReductionsAndBridges.lean) derives a little-oh estimate for an arbitrary sequence from the displayed stronger decay hypothesis. The local predicate leaves $k$ unused. It supplies neither the hypothesis for the integer extremal function nor an asymptotic equivalent. |

## Numerical comparisons from v1.0.0

1. **Entry 4c**
   - Tightened 16,384-bin (`RATE = 6144`, `COUNT = 8192`) exact zero-float interpolation over the pinned `two-regime-tower` base profile (`SHA-256 911e5b8f...86b`), certifying
     $$\mu_{\mathrm{cert}} = \frac{580{,}518{,}528{,}104{,}847}{10^{15}} = 0.580518528104847$$
     with strict positive residual across all 16,384 bins (`min_slack ≥ 3.23 × 10^{-16}`).
   - The binary and natural logarithm brackets for the supplied parameter are checked in `CampaignV60.RankinTier456Sweep.tao_4c_v60_new_world_record_bracket` and `scripts/verify_4c_v60.py`.
     - **$B_2(\mu) < 2.505331884317275$** (strictly below `2.505331884336507` and `Don2026-4c4`'s `2.505331884734`),
     - **$B_e(\mu) < 2.085825612768751$**.

2. **31 Rankin parameter comparisons in the December 22 edition ($k = 8, 14\text{--}21, 27, 44\text{--}64$):**
   - **$k = 8$ (`symmetric-quadratic-lift` tightened parameters):** Tightened all continuous, taper, coloring, and perturbation margins (`H = 10^{-29}`, `M = 15·10^{21}`, `N = 10^{115}`, `R = 4·10^8`), certifying $C_0 - C > 1.5 \times 10^{-49}$ (**$> 1.5 \times 10^{64}\times$ larger** than prior `9.974 × 10^{-114}`), kernel-checked in `k8_symmetric_quadratic_lift_v60_world_record`.
   - **Eight Tier-4/5 `D4_M3` comparisons ($k = 14\text{--}21$):** Pure-kernel certification of exact polynomial duals and exhaustive mod-3 recurrence words for all eight lengths (`k=14: < 6.036650`, `k=15: < 5.593097`, `k=16: < 5.333443`, `k=17: < 12.583384`, `k=18: < 12.455089`, `k=19: < 12.108914`, `k=20: < 12.055856`, `k=21: < 11.781151`).
   - **Tier-5 octic comparison at $k = 27$:** All 12/12 `D8_MIXED` duals (`cap ≥ 161/10000`, including a new IRLS antisymmetric dual) plus 22 minimal 10-point octic Lagrange witnesses certifying $\rho_8 = 15571/1215000 > 1/81$ ($+3.81\%$) and **$C_{27} < 9.473681 < 9.489872$** (`-0.016191` improvement).
   - **All 21 remaining Tier-6 comparisons ($k = 44\text{--}64$):** Completing **32/32 Tier-6 ($k = 33\text{--}64$)** and **56/62 cumulative parameter comparisons ($k = 3\text{--}8, 14\text{--}25, 27\text{--}64$)** via 4 new Stage-2 lifts ($k = 44, 48, 52, 62$) and 6 new Stage-5 lifts ($k = 50, 51, 54, 56, 60, 62$).


## Reproduction

Run the commands from the repository root with the [pinned Lean toolchain](lean-toolchain) and Python 3.10 or later. The paper check uses Poppler (`pdftotext`) or PyMuPDF. The project builds without Mathlib.

~~~bash
lake build
python3 -B scripts/test_check_lean.py
python3 -I -B scripts/check_lean.py
lake env leanchecker --fresh CampaignV60
python3 -I -B scripts/verify_4c_v60.py
python3 -I -B scripts/verify_v60.py
python3 -I -B scripts/verify_slices.py
python3 -I -B scripts/verify_shift.py
python3 -I -B scripts/check_paper.py
~~~

The [audit list](VerifyAxioms.lean) names 65 original declarations, two scope results, six incidence results and five shifted-bound results. The [checker](scripts/check_lean.py) requires a successful Lean process, exactly 78 ordered reports and dependencies drawn only from `propext`, `Classical.choice` and `Quot.sound`. It checks a clean temporary copy before inserting a placeholder, then requires exit 1 and the expected diagnostic on the inserted line. An unrelated failure fails the test. The two original numerical programs include 14 additional negative controls.

The [file manifest](CHECKSUMS.sha256) uses LF text as stored in Git. On systems with GNU coreutils use `sha256sum --strict -c CHECKSUMS.sha256`. The workflow also compares the list of files with the tracked paths. These checks establish file integrity for that checkout. They cannot decide whether a formal statement expresses the intended mathematics.

Typeset the paper with `tectonic --untrusted paper/main.tex` and the shorter correction with `tectonic --untrusted paper/recurrence-note.tex`. The [table check](scripts/check_paper.py) compares the decimal values in the PDF and LaTeX with all thirty rows of the data file. It tests a changed comparison and a duplicated row in each representation.

The [first edition](https://github.com/0thernes/erdos-142-battlespace-campaign-v60/releases/tag/v1.0.0) and its historical `dist/arxiv_submission.tar.gz` predate the corrected statements. The current sources are [main.tex](paper/main.tex) and [refs.bib](paper/refs.bib). The historical filename conveys no submission or acceptance status.
