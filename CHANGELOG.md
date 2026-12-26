# Release history

## 1.1.0 · 26 December 2026

- [Shifted recurrence](CampaignV60/ShiftedBound.lean). Under the strict size and increment hypotheses, $(n+1)R(n)\le2p^n$ in positive dimensions. If $R(0)\le1$, the denominator becomes $n+2$ in every dimension. An explicit sequence rules out $n+3$ with the same numerator.
- [Incidence counts](CampaignV60/RawMoments.lean). The formal reduction now begins at uncentred pair and triple counts. The [paper](paper/main.tex) supplies the geometric argument for prime fields. Lean checks a concrete four-point square.
- [Earlier correction](dist/recurrence-note.pdf). The controlled-slice implication and the strict-size counterexample in [Scope](CampaignV60/Scope.lean) remain available. The induction theorem in the first edition requires a recurrence.
- The audit now covers 78 named declarations. Independent checks cover four small affine spaces, the recurrence, the printed numerical table and the distinction between a construction parameter and an optimum. The integer asymptotic remains open.

## 1.0.0 · 22 December 2026

The [original distribution](https://github.com/0thernes/erdos-142-battlespace-campaign-v60/releases/tag/v1.0.0) preserves the initial paper and eight Lean modules. Its numerical comparisons refer to that date. Use the correction above for the recurrence hypotheses.
