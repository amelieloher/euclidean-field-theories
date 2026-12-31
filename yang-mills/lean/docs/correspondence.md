# Correspondence with the paper

[The Lean library](../README.md) · [Differences from the paper](differences.md)

The table lists the 100 numbered results of the [paper](../../paper/weak-coupling-flow.pdf) in their order. The second column has the formal statement. It is a definition with the name `X.Stmt`; the table gives `X`, which is in the namespace `YMFlow`, except for the names which begin with `Bridge`. The third column has the file with its proof. A result with several parts can have several statements. Definitions have no proof.

A row does not say that the two texts agree word by word. For the main theorems the [page on differences](differences.md) says where they do not.

## Main results

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem A: Correlation length | [`M2.TheoremA`](../YMFlow/M2/Statements/Main.lean#L516) | [`TheoremA.lean`](../YMFlow/M2/Proofs/TheoremA.lean) |
| Theorem B: Flow of the coarse-grained coefficient | [`M2.TheoremB`](../YMFlow/M2/Statements/Main.lean#L338) | [`TheoremB.lean`](../YMFlow/M2/Proofs/TheoremB.lean) |
| Theorem C: The flow of the coupling | [`M2.TheoremC`](../YMFlow/M2/Statements/Main.lean#L371) | [`TheoremC.lean`](../YMFlow/M2/Proofs/TheoremC.lean) |
| Corollary 1.1: The coupling at scale $\ell_m$ | [`M2.Clock`](../YMFlow/M2/Statements/Main.lean#L384) | [`Clock.lean`](../YMFlow/M2/Proofs/Clock.lean) |
| Theorem D: The matrix near a given point | [`M456.TheoremD`](../YMFlow/M456/Statements/Typical.lean#L53) | [`TheoremD.lean`](../YMFlow/M456/Proofs/TheoremD.lean) |
| Theorem E: The energy in a cube | [`M456.TheoremE`](../YMFlow/M456/Statements/Restrict.lean#L204) | [`TheoremE.lean`](../YMFlow/M456/Proofs/TheoremE.lean) |
| Theorem F: Expansion of the inverse on local functions | [`M2.TheoremF`](../YMFlow/M2/Statements/Main.lean#L400) | [`TheoremF.lean`](../YMFlow/M2/Proofs/TheoremF.lean) |

## Section 1

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Axiom 1: The block average | [`Construction`](../YMFlow/Defs/Construction.lean#L40)<br>[`Bridge.T7`](../../bridge/YMFlowBridge/Statements/Average.lean#L94) | –<br>[`T7.lean`](../../bridge/YMFlowBridge/Proofs/T7.lean) |

## Section 2

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Definition 2.1: Admissible energy | [`AdmissibleData`](../YMFlow/Defs/Admissible.lean#L54)<br>[`IsAdmissible`](../YMFlow/Defs/Admissible.lean#L119) | –<br>– |
| Axiom 2: The blocked fields | [`Construction`](../YMFlow/Defs/Construction.lean#L40)<br>[`Bridge.T9`](../../bridge/YMFlowBridge/Statements/Flow.lean#L69)<br>[`Bridge.T9F`](../../bridge/YMFlowBridge/Statements/Flow.lean#L83)<br>[`Bridge.T11`](../../bridge/YMFlowBridge/Assembly.lean#L56) | –<br>[`T9.lean`](../../bridge/YMFlowBridge/Proofs/T9.lean)<br>[`T9F.lean`](../../bridge/YMFlowBridge/Proofs/T9F.lean)<br>[`T11.lean`](../../bridge/YMFlowBridge/Proofs/T11.lean) |
| Lemma 2.2: Variances as energies | [`M2.HSBound`](../YMFlow/M2/Statements/Linear.lean#L251) | [`HSBound.lean`](../YMFlow/M2/Proofs/HSBound.lean) |
| Proposition 2.3: The exact step | [`M2.ExactStep`](../YMFlow/M2/Statements/Linear.lean#L325) | [`ExactStep.lean`](../YMFlow/M2/Proofs/ExactStep.lean) |
| Proposition 2.4: Several steps | [`M2.Composed`](../YMFlow/M2/Statements/Linear.lean#L411) | [`Composed.lean`](../YMFlow/M2/Proofs/Composed.lean) |

## Section 3

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 3.1: The perturbative flow | [`M2.Perturbative`](../YMFlow/M2/Statements/Flow.lean#L589) | [`Perturbative.lean`](../YMFlow/M2/Proofs/Perturbative.lean) |
| Proposition 3.2: The first two coefficients | [`M2.Coefficients1`](../YMFlow/M2/Statements/Flow.lean#L602) | [`Coefficients1.lean`](../YMFlow/M2/Proofs/Coefficients1.lean) |

## Section 4

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Definition 4.1 | [`OfOrder`](../YMFlow/Paper/Defs/Contraction.lean#L139)<br>[`RemaindersOfOrder`](../YMFlow/Paper/Defs/Perturbative.lean#L344) | –<br>– |
| Theorem 4.2: The energy at every scale | [`M2.Energy`](../YMFlow/M2/Statements/OneStep.lean#L225) | [`Energy.lean`](../YMFlow/M2/Proofs/Energy.lean) |
| Corollary 4.3: The coarse-grained matrix | [`M456.CgmMatrix`](../YMFlow/M456/Statements/Matrix.lean#L79) | [`CgmMatrix.lean`](../YMFlow/M456/Proofs/CgmMatrix.lean) |
| Proposition 4.4: Large plaquettes | [`M1.Tail`](../YMFlow/M1/Statements/FlowBounds.lean#L86)<br>[`M1.SmoothEnergy`](../YMFlow/M1/Statements/Energy.lean#L132) | [`Tail.lean`](../YMFlow/M1/Proofs/Tail.lean)<br>[`SmoothEnergy.lean`](../YMFlow/M1/Proofs/SmoothEnergy.lean) |
| Lemma 4.5: The first bound | [`M2.Start`](../YMFlow/M2/Statements/OneStep.lean#L236) | [`Start.lean`](../YMFlow/M2/Proofs/Start.lean) |
| Proposition 4.6: One step | [`M2.OneStep`](../YMFlow/M2/Statements/OneStep.lean#L250) | [`OneStep.lean`](../YMFlow/M2/Proofs/OneStep.lean) |
| Proposition 4.7: Contraction | [`M2.ContractionStep`](../YMFlow/M2/Statements/Contraction.lean#L454) | [`ContractionStep.lean`](../YMFlow/M2/Proofs/ContractionStep.lean) |
| Corollary 4.8: The coefficients down to the exit radius | [`M2.Exit`](../YMFlow/M2/Statements/Main.lean#L137) | [`Exit.lean`](../YMFlow/M2/Proofs/Exit.lean) |
| Proposition 4.9: Local functions | [`M2.LocalExp`](../YMFlow/M2/Statements/Main.lean#L216) | [`LocalExp.lean`](../YMFlow/M2/Proofs/LocalExp.lean) |

## Section 5

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 5.1: The coarse-grained coefficient on the torus | [`M2.TorusMoment`](../YMFlow/M2/Statements/Linear.lean#L456) | [`TorusMoment.lean`](../YMFlow/M2/Proofs/TorusMoment.lean) |
| Lemma 5.2: Maxwell covariance at large distance | [`M2.MaxwellCone`](../YMFlow/M2/Statements/Linear.lean#L952) | [`MaxwellCone.lean`](../YMFlow/M2/Proofs/MaxwellCone.lean) |

## Section 6

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 6.1: Symbols of the block average | [`M1.Symbols`](../YMFlow/M1/Statements/Kernels.lean#L186) | [`Symbols.lean`](../YMFlow/M1/Proofs/Symbols.lean) |
| Lemma 6.2: Quadratic forms | [`M2.QuadForm`](../YMFlow/M2/Statements/Linear.lean#L524) | [`QuadForm.lean`](../YMFlow/M2/Proofs/QuadForm.lean) |
| Lemma 6.3: One step | [`M1.Fluctuation`](../YMFlow/M1/Statements/Gauss.lean#L160) | [`Fluctuation.lean`](../YMFlow/M1/Proofs/Fluctuation.lean) |
| Lemma 6.4: The forms $K_m$ | [`M2.KmAll`](../YMFlow/M2/Statements/Linear.lean#L702) | [`KmAll.lean`](../YMFlow/M2/Proofs/KmAll.lean) |
| Lemma 6.5: Stability | [`M1.Stability`](../YMFlow/M1/Statements/Kernels.lean#L375) | [`Stability.lean`](../YMFlow/M1/Proofs/Stability.lean) |
| Lemma 6.6: Fluctuations over several scales | [`M1.Covariance`](../YMFlow/M1/Statements/Covariance.lean#L106) | [`Covariance.lean`](../YMFlow/M1/Proofs/Covariance.lean) |
| Lemma 6.7: Long steps | [`M2.LiftAll`](../YMFlow/M2/Statements/Linear.lean#L757) | [`LiftAll.lean`](../YMFlow/M2/Proofs/LiftAll.lean) |
| Lemma 6.8: Factorisation through the curl | [`M2.Curls`](../YMFlow/M2/Statements/Linear.lean#L592) | [`Curls.lean`](../YMFlow/M2/Proofs/Curls.lean) |
| Lemma 6.9: Local actions with given derivatives | [`M2.Completion`](../YMFlow/M2/Statements/Linear.lean#L625) | [`Completion.lean`](../YMFlow/M2/Proofs/Completion.lean) |
| Lemma 6.10: Scaling | [`M2.ScalingAll`](../YMFlow/M2/Statements/Linear.lean#L871) | [`ScalingAll.lean`](../YMFlow/M2/Proofs/ScalingAll.lean) |

## Section 7

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 7.1: Locality and symmetry | [`M1.Realise`](../YMFlow/M1/Statements/Large.lean#L110) | [`Realise.lean`](../YMFlow/M1/Proofs/Realise.lean) |
| Lemma 7.2: Bounds at every field | [`M1.Pointwise`](../YMFlow/M1/Statements/Large.lean#L294) | [`Pointwise.lean`](../YMFlow/M1/Proofs/Pointwise.lean) |
| Lemma 7.3: Comparison with cubes | [`M1.Cubes`](../YMFlow/M1/Statements/Large.lean#L306) | [`Cubes.lean`](../YMFlow/M1/Proofs/Cubes.lean) |
| Lemma 7.4: The mean of the difference | [`M1.Mean`](../YMFlow/M1/Statements/Energy.lean#L40) | [`Mean.lean`](../YMFlow/M1/Proofs/Mean.lean) |
| Lemma 7.5: A gauge on a cube | [`M1.CubeGauge`](../YMFlow/M1/Statements/Energy.lean#L156) | [`CubeGauge.lean`](../YMFlow/M1/Proofs/CubeGauge.lean) |
| Lemma 7.6: Prescribed fields | [`M2.SmallBall`](../YMFlow/M2/Statements/OneStep.lean#L274) | [`SmallBall.lean`](../YMFlow/M2/Proofs/SmallBall.lean) |

## Section 8

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 8.1: Several given derivatives | [`M2.Actions`](../YMFlow/M2/Statements/Flow.lean#L177) | [`Actions.lean`](../YMFlow/M2/Proofs/Actions.lean) |
| Lemma 8.2: Laplace's method | [`M2.Laplace`](../YMFlow/M2/Statements/Flow.lean#L380) | [`Laplace.lean`](../YMFlow/M2/Proofs/Laplace.lean) |
| Lemma 8.3: Graph sums | [`M2.GraphsBound`](../YMFlow/M2/Statements/Heat.lean#L574)<br>[`M2.GraphsChange`](../YMFlow/M2/Statements/Heat.lean#L613)<br>[`M2.GraphsTorus`](../YMFlow/M2/Statements/Heat.lean#L629) | [`GraphsBound.lean`](../YMFlow/M2/Proofs/GraphsBound.lean)<br>[`GraphsChange.lean`](../YMFlow/M2/Proofs/GraphsChange.lean)<br>[`GraphsTorus.lean`](../YMFlow/M2/Proofs/GraphsTorus.lean) |
| Lemma 8.4: Invariance of the output | [`M2.Output`](../YMFlow/M2/Statements/Flow.lean#L437) | [`Output.lean`](../YMFlow/M2/Proofs/Output.lean) |
| Lemma 8.5: The series along the flow | [`M2.FlowSeries`](../YMFlow/M2/Statements/Flow.lean#L677) | [`FlowSeries.lean`](../YMFlow/M2/Proofs/FlowSeries.lean) |

## Section 9

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 9.1: Gaussian averages | [`M2.GaussAverage`](../YMFlow/M2/Statements/OneStep.lean#L391) | [`GaussAverage.lean`](../YMFlow/M2/Proofs/GaussAverage.lean) |
| Lemma 9.2: Small fine fields | [`M1.SmallFine`](../YMFlow/M1/Statements/OneStep.lean#L294) | [`SmallFine.lean`](../YMFlow/M1/Proofs/SmallFine.lean) |
| Lemma 9.3: Conditional integration by parts | [`M2.BypartsP`](../YMFlow/M2/Statements/OneStep.lean#L646) | [`BypartsP.lean`](../YMFlow/M2/Proofs/BypartsP.lean) |
| Lemma 9.4: The divergence form for the conditional law | [`M2.HSEquation`](../YMFlow/M2/Statements/OneStep.lean#L693) | [`HSEquation.lean`](../YMFlow/M2/Proofs/HSEquation.lean) |
| Lemma 9.5: Conditional expectation of local polynomials | [`M2.Polynomials`](../YMFlow/M2/Statements/OneStep.lean#L821) | [`Polynomials.lean`](../YMFlow/M2/Proofs/Polynomials.lean) |
| Proposition 9.6: One step for general data | [`M2.Comparison`](../YMFlow/M2/Statements/OneStep.lean#L891) | [`Comparison.lean`](../YMFlow/M2/Proofs/Comparison.lean) |
| Lemma 9.7: Comparison on an event | [`M2.OnEvent`](../YMFlow/M2/Statements/OneStep.lean#L843) | [`OnEvent.lean`](../YMFlow/M2/Proofs/OnEvent.lean) |

## Section 10

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Definition 10.1: Weakly local actions | [`WeaklyLocal`](../YMFlow/Paper/Defs/Contraction.lean#L61) | – |
| Theorem 10.2: Contraction | [`M2.Contraction`](../YMFlow/M2/Statements/Contraction.lean#L491) | [`Contraction.lean`](../YMFlow/M2/Proofs/Contraction.lean) |
| Lemma 10.3: Localisation | [`M2.Localisation`](../YMFlow/M2/Statements/Contraction.lean#L592) | [`Localisation.lean`](../YMFlow/M2/Proofs/Localisation.lean) |
| Lemma 10.4: Smoothing | [`M2.Smoothing`](../YMFlow/M2/Statements/Contraction.lean#L645) | [`Smoothing.lean`](../YMFlow/M2/Proofs/Smoothing.lean) |
| Lemma 10.5: One step for the third derivative | [`M2.ThirdStep`](../YMFlow/M2/Statements/Contraction.lean#L695) | [`ThirdStep.lean`](../YMFlow/M2/Proofs/ThirdStep.lean) |
| Lemma 10.6: Gauge identities | [`M2.GaugeStep`](../YMFlow/M2/Statements/Contraction.lean#L719) | [`GaugeStep.lean`](../YMFlow/M2/Proofs/GaugeStep.lean) |
| Lemma 10.7: The third derivative | [`M2.ThirdOrder`](../YMFlow/M2/Statements/Contraction.lean#L743) | [`ThirdOrder.lean`](../YMFlow/M2/Proofs/ThirdOrder.lean) |

## Section 11

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 11.1: Maxwell coefficients in the field | [`M2.FieldMaxwell`](../YMFlow/M2/Statements/OneLoop.lean#L286) | [`FieldMaxwell.lean`](../YMFlow/M2/Proofs/FieldMaxwell.lean) |
| Lemma 11.2: The image of the field | [`M2.Image`](../YMFlow/M2/Statements/OneLoop.lean#L304) | [`Image.lean`](../YMFlow/M2/Proofs/Image.lean) |
| Lemma 11.3: Covariant operators | [`M2.Covariant`](../YMFlow/M2/Statements/OneLoop.lean#L510) | [`Covariant.lean`](../YMFlow/M2/Proofs/Covariant.lean) |
| Lemma 11.4: The critical field | [`M2.CriticalField`](../YMFlow/M2/Statements/OneLoop.lean#L851) | [`CriticalField.lean`](../YMFlow/M2/Proofs/CriticalField.lean) |
| Lemma 11.5: The one-loop term | [`M2.FixedField`](../YMFlow/M2/Statements/OneLoop.lean#L880) | [`FixedField.lean`](../YMFlow/M2/Proofs/FixedField.lean) |
| Proposition 11.6: The first coefficient | [`M2.OneLoop`](../YMFlow/M2/Statements/OneLoop.lean#L991) | [`OneLoop.lean`](../YMFlow/M2/Proofs/OneLoop.lean) |
| Lemma 11.7: The change of variables | [`M2.ChangeVariables`](../YMFlow/M2/Statements/OneLoop.lean#L897) | [`ChangeVariables.lean`](../YMFlow/M2/Proofs/ChangeVariables.lean) |
| Lemma 11.8: The fluctuation determinant | [`M2.Determinant`](../YMFlow/M2/Statements/OneLoop.lean#L963) | [`Determinant.lean`](../YMFlow/M2/Proofs/Determinant.lean) |
| Lemma 11.9: The slope | [`M2.Slope`](../YMFlow/M2/Statements/OneLoop.lean#L977) | [`Slope.lean`](../YMFlow/M2/Proofs/Slope.lean) |
| Proposition 11.10: The second coefficient | [`M3.TwoLoop`](../YMFlow/M3/Statements/Slope.lean#L339) | [`TwoLoop.lean`](../YMFlow/M3/Proofs/TwoLoop.lean) |

## Section 12

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 12.1: Polynomials in the tree gauge | [`M2.TreePolyN`](../YMFlow/M2/Statements/Main.lean#L586) | [`TreePolyN.lean`](../YMFlow/M2/Proofs/TreePolyN.lean) |
| Lemma 12.2: One step backwards | [`M2.BackstepM`](../YMFlow/M2/Statements/Main.lean#L639) | [`BackstepM.lean`](../YMFlow/M2/Proofs/BackstepM.lean) |
| Lemma 12.3: Gaussian averages over many steps | [`M1.ManySteps`](../YMFlow/M1/Statements/Local.lean#L175) | [`ManySteps.lean`](../YMFlow/M1/Proofs/ManySteps.lean) |
| Lemma 12.4: The coefficients over many steps | [`M2.BetaExp`](../YMFlow/M2/Statements/Flow.lean#L696) | [`BetaExp.lean`](../YMFlow/M2/Proofs/BetaExp.lean) |
| Lemma 12.5: The polynomials $P_{i,j}$ | [`M2.LocalCoeff`](../YMFlow/M2/Statements/Flow.lean#L823) | [`LocalCoeff.lean`](../YMFlow/M2/Proofs/LocalCoeff.lean) |

## Section 13

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 13.1: The local terms | [`M456.LocalMatrix`](../YMFlow/M456/Statements/Typical.lean#L36) | [`LocalMatrix.lean`](../YMFlow/M456/Proofs/LocalMatrix.lean) |
| Lemma 13.2: The matrix on the whole torus | not formalized | – |
| Lemma 13.3: Moments in a common gauge | [`M456.MovingMoments`](../YMFlow/M456/Statements/Local.lean#L262) | [`MovingMoments.lean`](../YMFlow/M456/Proofs/MovingMoments.lean) |
| Lemma 13.4: A quadratic approximation | [`M456.QuadApprox`](../YMFlow/M456/Statements/Restrict.lean#L128) | [`QuadApprox.lean`](../YMFlow/M456/Proofs/QuadApprox.lean) |
| Lemma 13.5: The quadratic function on the cube | [`M456.QuadTransfer`](../YMFlow/M456/Statements/Restrict.lean#L155) | [`QuadTransfer.lean`](../YMFlow/M456/Proofs/QuadTransfer.lean) |
| Lemma 13.6: A test function in a disjoint cube | [`M456.SeparatedTest`](../YMFlow/M456/Statements/Restrict.lean#L181) | [`SeparatedTest.lean`](../YMFlow/M456/Proofs/SeparatedTest.lean) |

## Appendix A

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition A.1: Representation of the density | [`Bridge.T8`](../../bridge/YMFlowBridge/Statements/Flow.lean#L37)<br>[`Bridge.T9`](../../bridge/YMFlowBridge/Statements/Flow.lean#L69)<br>[`Bridge.T10_4r`](../../bridge/YMFlowBridge/Statements/Admissible.lean#L227) | [`T8.lean`](../../bridge/YMFlowBridge/Proofs/T8.lean)<br>[`T9.lean`](../../bridge/YMFlowBridge/Proofs/T9.lean)<br>[`T10_4r.lean`](../../bridge/YMFlowBridge/Proofs/T10_4r.lean) |
| Proposition A.2 | [`Bridge.T10`](../../bridge/YMFlowBridge/Statements/Admissible.lean#L292) | [`T10.lean`](../../bridge/YMFlowBridge/Proofs/T10.lean) |

## Appendix B

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma B.1: The second coefficient in the field | [`M3.FieldEnergyS`](../YMFlow/M3/Statements/Joint/FieldEnergyS.lean#L37) | [`FieldEnergyS.lean`](../YMFlow/M3/Proofs/FieldEnergyS.lean) |
| Lemma B.2: Fundamental solutions | [`M3.Kernels`](../YMFlow/M3/Statements/Joint.lean#L48) | [`Kernels.lean`](../YMFlow/M3/Proofs/Kernels.lean) |
| Lemma B.3: Ward identities | [`M3.Ward`](../YMFlow/M3/Statements/Joint.lean#L98) | [`Ward.lean`](../YMFlow/M3/Proofs/Ward.lean) |
| Lemma B.4: Slow fields | [`M3.Slow`](../YMFlow/M3/Statements/Joint.lean#L196) | [`Slow.lean`](../YMFlow/M3/Proofs/Slow.lean) |
| Lemma B.5: Compositions | [`M3.Compositions`](../YMFlow/M3/Statements/Joint.lean#L268) | [`Compositions.lean`](../YMFlow/M3/Proofs/Compositions.lean) |
| Lemma B.6: Graphs with two vertices | [`M3.TwoVertices`](../YMFlow/M3/Statements/Joint.lean#L366) | [`TwoVertices.lean`](../YMFlow/M3/Proofs/TwoVertices.lean) |
| Lemma B.7: The two ends | [`M3.Ends`](../YMFlow/M3/Statements/Joint.lean#L434) | [`Ends.lean`](../YMFlow/M3/Proofs/Ends.lean) |
| Lemma B.8: The generator | [`M3.Generator`](../YMFlow/M3/Statements/Joint.lean#L452) | [`Generator.lean`](../YMFlow/M3/Proofs/Generator.lean) |
| Lemma B.9: Comparison of the gauges | [`M3.Compare`](../YMFlow/M3/Statements/Joint.lean#L483) | [`Compare.lean`](../YMFlow/M3/Proofs/Compare.lean) |
| Lemma B.10: The polynomial generator | [`M3.PolyGen`](../YMFlow/M3/Statements/Slope.lean#L33) | [`PolyGen.lean`](../YMFlow/M3/Proofs/PolyGen.lean) |
| Lemma B.11: Average over the planes | [`M3.Planes`](../YMFlow/M3/Statements/Slope.lean#L51) | [`Planes.lean`](../YMFlow/M3/Proofs/Planes.lean) |
| Lemma B.12: Reduction to an annulus | [`M3.Reduction`](../YMFlow/M3/Statements/Slope.lean#L73) | [`Reduction.lean`](../YMFlow/M3/Proofs/Reduction.lean) |
| Lemma B.13: The commutators | [`M3.Insert`](../YMFlow/M3/Statements/Slope.lean#L108) | [`Insert.lean`](../YMFlow/M3/Proofs/Insert.lean) |
| Lemma B.14: The cubic vertex | [`M3.Vertex`](../YMFlow/M3/Statements/Slope.lean#L149) | [`Vertex.lean`](../YMFlow/M3/Proofs/Vertex.lean) |
| Lemma B.15: The annulus | [`M3.Annulus`](../YMFlow/M3/Statements/Slope.lean#L191) | [`Annulus.lean`](../YMFlow/M3/Proofs/Annulus.lean) |
| Lemma B.16: Colour sums | [`M3.Colour`](../YMFlow/M3/Statements/Slope.lean#L209) | [`Colour.lean`](../YMFlow/M3/Proofs/Colour.lean) |
