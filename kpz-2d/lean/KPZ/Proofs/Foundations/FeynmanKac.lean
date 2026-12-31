module

public import KPZ.Proofs.Foundations.FeynmanKac.Measurability
public import KPZ.Proofs.Foundations.FeynmanKac.Duhamel
public import KPZ.Proofs.Foundations.FeynmanKac.Laws

/-!
# `Foundations.FeynmanKacMeasurability`, `FeynmanKacDuhamel`, `FeynmanKacKernelLaws`

These are statements of Lemma 8.4 and its proof. Proofs are written for the statements of
`KPZ/Statements/Foundations/Regional.lean` and `Analysis.lean`; they use only Mathlib, the
`BridgeSplit` (`KPZ.Proofs.Foundations.Split`) and the bridge measurability of
`KPZ.Proofs.Foundations.Measurability.Bridge`.

Modules (`KPZ/Proofs/Foundations/FeynmanKac/`):
* `Measurability`: parametric interval integrals, `feynmanKacMeasurability`.
* `Pathwise`: `e^{∫_0^t g} = 1 + ∫_0^t g(s) e^{∫_s^t g} ds` (absolutely continuous FTC).
* `PairLaw`, `PiSplit`: the `n`-fold `BridgeSplit` (`piSplit`) from the one-particle `bridgeSplit`.
* `Drift`: the drift cancels from the joining density.  `Shift`: time shift of bridges.
* `Duhamel`: `feynmanKacDuhamel`.  `Laws`: `feynmanKacKernelLaws`.
-/
