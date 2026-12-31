# Correspondence with the paper

[The Lean library](../README.md) · [Differences from the paper](differences.md)

The table lists the 85 numbered results of the [paper](../../paper/phi44.pdf) in their order. The second column has the formal statement. It is a definition with the name `X.Stmt`; the table gives `X`, which is in the namespace `Phi44`. The third column has the theorem which proves it, in the namespace `Phi44.Proofs`. A result with several parts can have several statements. Definitions have no proof.

A row does not say that the two texts agree word by word. For the main theorems the [page on differences](differences.md) says where they do not.

## Main results

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem A: Critical point and two-point function | [`CriticalTwoPoint`](../Phi44/Statements/P1/CriticalTwoPoint.lean#L41) | [`criticalTwoPoint`](../Phi44/Proofs/Closed/ProofsCriticalTwoPoint.lean#L21) |
| Proposition 1.1: Susceptibility | [`SusceptibilityAsymptotics`](../Phi44/Statements/P1/SusceptibilityAsymptotics.lean#L56) | [`susceptibilityAsymptotics`](../Phi44/Proofs/Closed/ProofsSusceptibilityAsymptotics.lean#L35) |
| Theorem B: The coupling at scale $\ell_m$ | [`BlockCouplingFlow`](../Phi44/Statements/P1/BlockCouplingFlow.lean#L34) | [`blockCouplingFlow`](../Phi44/Proofs/Closed/ProofsBlockCouplingFlow.lean#L19) |
| Theorem C: Coupling with a Gaussian field | [`GaussianCouplingBound`](../Phi44/Statements/P1/GaussianCouplingBound.lean#L37) | [`gaussianCouplingBound`](../Phi44/Proofs/Closed/ProofsGaussianCouplingBound.lean#L30) |
| Corollary 1.2: Distance to the free field | [`WassersteinFreeField`](../Phi44/Statements/P1/WassersteinFreeField.lean#L41) | [`wassersteinFreeField`](../Phi44/Proofs/Closed/ProofsWassersteinFreeField.lean#L23) |
| Theorem D: Equilibrium dynamics | [`EquilibriumDynamics`](../Phi44/Statements/P1b/EquilibriumDynamics.lean#L52) | [`equilibriumDynamics`](../Phi44/Proofs/Closed/ProofsEquilibriumDynamics.lean#L49) |
| Proposition 1.3: Stiffness and mobility at length $R$ | [`FiniteLengthStiffnessMobility`](../Phi44/Statements/P1b/FiniteLength.lean#L35) | [`finiteLengthStiffnessMobility`](../Phi44/Proofs/Closed/ProofsFiniteLengthStiffnessMobility.lean#L20) |
| Theorem E: Approximate Gaussian integration by parts | [`ApproxGaussianIBP`](../Phi44/Statements/P1b/GaussianIBP.lean#L50) | [`approxGaussianIBP`](../Phi44/Proofs/Closed/ProofsApproxGaussianIBP.lean#L31) |

## Section 7

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 7.1: The Gaussian reference | [`GaussianReference.planeWave`](../Phi44/Statements/S7/BlockAveragePlaneWave.lean#L26)<br>[`GaussianReference`](../Phi44/Statements/S7/GaussianReference.lean#L42)<br>[`GaussianReference.alias`](../Phi44/Statements/S7/ReferenceAlias.lean#L27)<br>[`GaussianReference.inequalities`](../Phi44/Statements/S7/ReferenceInequalities.lean#L24) | [`gaussianReferencePlaneWave`](../Phi44/Proofs/Closed/ProofsGaussianReferencePlaneWave.lean#L17)<br>[`gaussianReference`](../Phi44/Proofs/Closed/ProofsGaussianReference.lean#L23)<br>[`gaussianReferenceAlias`](../Phi44/Proofs/Closed/ProofsGaussianReferenceAlias.lean#L19)<br>[`gaussianReferenceInequalities`](../Phi44/Proofs/Closed/ProofsGaussianReferenceInequalities.lean#L21) |
| Proposition 7.2: Consecutive levels | [`ConsecutiveLevels`](../Phi44/Statements/S7/ConsecutiveLevels.lean#L34) | [`consecutiveLevels`](../Phi44/Proofs/Closed/ProofsConsecutiveLevels.lean#L21) |
| Definition 7.3: Admissible energy | [`IsAdmissible`](../Phi44/Defs/S7/Admissible.lean#L107) | – |
| Proposition 7.4: Bounds at every field | [`BoundsAtEveryField`](../Phi44/Statements/S7/BoundsAtEveryField.lean#L40)<br>[`BoundsAtEveryField.deltaw`](../Phi44/Statements/S7/WeightedLaplacianBound.lean#L23) | [`boundsAtEveryField`](../Phi44/Proofs/Closed/ProofsBoundsAtEveryField.lean#L20)<br>[`boundsAtEveryFieldDeltaw`](../Phi44/Proofs/S7/Deltaw.lean#L111) |
| Proposition 7.5: The first energy | [`FirstEnergyAdmissible`](../Phi44/Statements/S7/FirstEnergyAdmissible.lean#L40) | [`firstEnergyAdmissible`](../Phi44/Proofs/S7/EntryClosed.lean#L184) |
| Lemma 7.6: Coercivity with a multiplier | [`CoercivityWithMultiplier`](../Phi44/Statements/S7/Coercivity.lean#L40) | [`coercivityWithMultiplier`](../Phi44/Proofs/Closed/ProofsCoercivityWithMultiplier.lean#L22) |
| Proposition 7.7: The weight is renewed | [`WeightRenewal`](../Phi44/Statements/S7/WeightRenewal.lean#L50) | [`weightRenewal`](../Phi44/Proofs/Closed/ProofsWeightRenewal.lean#L26) |
| Lemma 7.8: Contraction with the columns | [`ColumnContraction`](../Phi44/Statements/S7b/ColumnContraction.lean#L38) | [`columnContraction`](../Phi44/Proofs/Closed/ProofsColumnContraction.lean#L17) |
| Proposition 7.9: The conditional law | [`ConditionalLawBounds`](../Phi44/Statements/S7b/ConditionalLawBounds.lean#L46) | [`conditionalLawBounds`](../Phi44/Proofs/Closed/ProofsConditionalLawBounds.lean#L24) |
| Proposition 7.10: The derivative of a conditional expectation | [`TransferBounds`](../Phi44/Statements/S7b/TransferBounds.lean#L35) | [`transferBounds`](../Phi44/Proofs/Closed/ProofsTransferBounds.lean#L19) |
| Proposition 7.11: Cumulants of local functions | [`CumulantBounds.LargeBase`](../Phi44/Statements/S7b/CumulantBounds.lean#L76)<br>[`CumulantBounds.AbsoluteBase`](../Phi44/Statements/S7b/CumulantBounds.lean#L104) | [`cumulantBoundsLargeBase`](../Phi44/Proofs/Closed/ProofsCumulantBoundsLargeBase.lean#L18)<br>[`cumulantBoundsAbsoluteBase`](../Phi44/Proofs/Closed/ProofsCumulantBoundsAbsoluteBase.lean#L18) |
| Corollary 7.12: Weighted cumulants | [`WeightedCumulantBounds`](../Phi44/Statements/S7b/WeightedCumulants.lean#L35) | [`weightedCumulantBounds`](../Phi44/Proofs/Closed/ProofsWeightedCumulantBounds.lean#L18) |
| Proposition 7.13: Admissibility is preserved | [`AdmissibilityPreserved`](../Phi44/Statements/S7b/AdmissibilityPreserved.lean#L101) | [`admissibilityPreserved`](../Phi44/Proofs/Closed/ProofsAdmissibilityPreserved.lean#L20) |
| Proposition 7.14: Variation of the transported form | [`TransportedFormVariation`](../Phi44/Statements/S7b/TransportedFormVariation.lean#L87) | [`transportedFormVariation`](../Phi44/Proofs/Closed/ProofsTransportedFormVariation.lean#L28) |

## Section 8

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Definition 8.1: Coordinates | [`IsCoords`](../Phi44/Defs/S8a/Coords.lean#L91) | – |
| Lemma 8.2: The symbols of the reference | [`ReferenceSymbols`](../Phi44/Statements/S8a/Reference.lean#L65) | [`referenceSymbols`](../Phi44/Proofs/Closed/ProofsReferenceSymbols.lean#L19) |
| Lemma 8.3: The reference in the coordinates | [`ReferenceTotals.partRef`](../Phi44/Statements/S8a/Reference.lean#L101)<br>[`ReferenceTotals.partEnergy`](../Phi44/Statements/S8a/Reference.lean#L131)<br>[`ReferenceTotals.onZ4`](../Phi44/Statements/S8a/ReferenceZ4.lean#L39) | [`referenceTotalsPartRef`](../Phi44/Proofs/Closed/ProofsReferenceTotalsPartRef.lean#L22)<br>[`referenceTotalsPartEnergy`](../Phi44/Proofs/Closed/ProofsReferenceTotalsPartEnergy.lean#L18)<br>[`referenceTotalsOnZ4`](../Phi44/Proofs/Closed/ProofsReferenceTotalsOnZ4.lean#L19) |
| Lemma 8.4: The fitted equation | [`FittedEquation`](../Phi44/Statements/S8a/Coordinates.lean#L39) | [`fittedEquation`](../Phi44/Proofs/Closed/ProofsFittedEquation.lean#L18) |
| Lemma 8.5: The energy at every field | [`EnergyExpansion`](../Phi44/Statements/S8a/Coordinates.lean#L66) | [`energyExpansion`](../Phi44/Proofs/Closed/ProofsEnergyExpansion.lean#L16) |
| Lemma 8.6: One step of the reference with a perturbation | [`InterpolatedStep`](../Phi44/Statements/S8a/Interp.lean#L64) | [`interpolatedStep`](../Phi44/Proofs/Closed/ProofsInterpolatedStep.lean#L22) |
| Lemma 8.7: The Gaussian terms of a step | [`GaussianStepTerms`](../Phi44/Statements/S8a/Reference.lean#L247) | [`gaussianStepTerms`](../Phi44/Proofs/Closed/ProofsGaussianStepTerms.lean#L22) |
| Lemma 8.8: Cumulants of the perturbation | [`PerturbationCumulants`](../Phi44/Statements/S8a/Interp.lean#L134) | [`perturbationCumulants`](../Phi44/Proofs/Closed/ProofsPerturbationCumulants.lean#L20) |
| Lemma 8.9: Contractions | [`JContraction.partI`](../Phi44/Statements/S8a/Reference.lean#L160)<br>[`JContraction.partII`](../Phi44/Statements/S8a/Reference.lean#L212) | [`jContractionPartI`](../Phi44/Proofs/Closed/ProofsJContractionPartI.lean#L19)<br>[`jContractionPartII`](../Phi44/Proofs/Closed/ProofsJContractionPartII.lean#L23) |
| Theorem 8.10: One step | [`OneStep`](../Phi44/Statements/S8a/Step.lean#L202) | [`oneStep`](../Phi44/Proofs/Closed/ProofsOneStep.lean#L18) |
| Proposition 8.11: The quartic part of a step | [`QuarticStep`](../Phi44/Statements/S8a/Step.lean#L154) | [`quarticStep`](../Phi44/Proofs/Closed/ProofsQuarticStep.lean#L21) |
| Proposition 8.12: The two coefficients | [`FlowCoefficients`](../Phi44/Statements/S8b/Coefficients.lean#L61) | [`flowCoefficients`](../Phi44/Proofs/Closed/ProofsFlowCoefficients.lean#L35) |
| Proposition 8.13: The step differentiated in the bare mass | [`BareMassStep`](../Phi44/Statements/S8b/BareMassStep.lean#L52) | [`bareMassStep`](../Phi44/Proofs/Closed/ProofsBareMassStep.lean#L31) |
| Lemma 8.14: Shooting | [`Shooting`](../Phi44/Statements/S8b/Shooting.lean#L55) | [`shooting`](../Phi44/Proofs/Closed/ProofsShooting.lean#L27) |
| Theorem 8.15: The tuned mass | [`TunedMass`](../Phi44/Statements/S8b/TunedMass.lean#L52) | [`tunedMass`](../Phi44/Proofs/Closed/ProofsTunedMass.lean#L19) |
| Proposition 8.16: Moving the stop | [`MovingStop`](../Phi44/Statements/S8b/MovingStop.lean#L42) | [`movingStop`](../Phi44/Proofs/Closed/ProofsMovingStop.lean#L27) |
| Proposition 8.17: The flow at a fixed level | [`FixedLevelFlow`](../Phi44/Statements/S8b/MovingStop.lean#L79) | [`fixedLevelFlow`](../Phi44/Proofs/Closed/ProofsFixedLevelFlow.lean#L29) |
| Proposition 8.18: Below the tuned mass | [`BelowTunedMass`](../Phi44/Statements/S8b/MovingStop.lean#L110) | [`belowTunedMass`](../Phi44/Proofs/Closed/ProofsBelowTunedMass.lean#L17) |
| Lemma 8.19: Moments | [`LevelMoments`](../Phi44/Statements/S8b/OddObservables.lean#L40) | [`levelMoments`](../Phi44/Proofs/Closed/ProofsLevelMoments.lean#L24) |
| Lemma 8.20: Odd observables | [`OddObservable`](../Phi44/Statements/S8b/OddObservables.lean#L64) | [`oddObservable`](../Phi44/Proofs/Closed/ProofsOddObservable.lean#L23) |
| Lemma 8.21: One level of an odd observable | [`JContraction.anyRate`](../Phi44/Statements/S8a/Reference.lean#L191)<br>[`OddObservableStep`](../Phi44/Statements/S8b/OddObservables.lean#L100) | [`jContractionAnyRate`](../Phi44/Proofs/Closed/ProofsJContractionAnyRate.lean#L19)<br>[`oddObservableStep`](../Phi44/Proofs/Closed/ProofsOddObservableStep.lean#L25) |
| Proposition 8.22: Moments, forces and prediction | [`FlowExports`](../Phi44/Statements/S8b/Exports.lean#L62) | [`flowExports`](../Phi44/Proofs/Closed/ProofsFlowExports.lean#L34) |

## Section 9

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 9.1: Moments | [`GibbsMoments`](../Phi44/Statements/S9/GibbsMoments.lean#L42) | [`gibbsMoments`](../Phi44/Proofs/Closed/ProofsGibbsMoments.lean#L16) |
| Lemma 9.2: Extremal measures | [`ExtremalMeasures`](../Phi44/Statements/S9/ExtremalMeasures.lean#L34) | [`extremalMeasures`](../Phi44/Proofs/Closed/ProofsExtremalMeasures.lean#L20) |
| Proposition 9.3: Two masses at a stop | [`TwoMassesAtStop`](../Phi44/Statements/S9/TwoMassesAtStop.lean#L49) | [`twoMassesAtStop`](../Phi44/Proofs/Closed/ProofsTwoMassesAtStop.lean#L30) |
| Theorem 9.4: The critical point | [`TunedTori`](../Phi44/Statements/S9/TunedTori.lean#L40)<br>[`CriticalPoint`](../Phi44/Statements/S9/CriticalPoint.lean#L50) | [`tunedTori`](../Phi44/Proofs/Closed/ProofsTunedTori.lean#L25)<br>[`criticalPoint`](../Phi44/Proofs/Closed/ProofsCriticalPoint.lean#L32) |
| Proposition 9.5: The critical flow | [`CriticalFlow`](../Phi44/Statements/S9/CriticalFlow.lean#L52) | [`criticalFlow`](../Phi44/Proofs/Closed/ProofsCriticalFlow.lean#L28) |

## Section 10

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem 10.1: Covariance | [`CriticalCovariance`](../Phi44/Statements/S1011/Covariance.lean#L41) | [`criticalCovariance`](../Phi44/Proofs/Closed/ProofsCriticalCovariance.lean#L28) |
| Lemma 10.2: Poisson slices | [`PoissonSlices`](../Phi44/Statements/S1011/PoissonSlices.lean#L54) | [`poissonSlices`](../Phi44/Proofs/Closed/ProofsPoissonSlices.lean#L22) |
| Lemma 10.3: One link | [`OneLink`](../Phi44/Statements/S1011/OneLink.lean#L74) | [`oneLink`](../Phi44/Proofs/S1011/Link.lean#L111) |

## Section 11

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 11.1: Two chains | [`TwoChains`](../Phi44/Statements/S1011/TwoChains.lean#L80) | [`twoChains`](../Phi44/Proofs/Closed/ProofsTwoChains.lean#L28) |
| Lemma 11.2: The energies of the tuned torus | [`TunedEnergies.partProfile`](../Phi44/Statements/S1011/TunedEnergies.lean#L31)<br>[`TunedEnergies.partHdiff`](../Phi44/Statements/S1011/TunedEnergies.lean#L53) | [`tunedEnergiesPartProfile`](../Phi44/Proofs/Closed/ProofsTunedEnergiesPartProfile.lean#L16)<br>[`tunedEnergiesPartHdiff`](../Phi44/Proofs/Closed/ProofsTunedEnergiesPartHdiff.lean#L20) |
| Lemma 11.3: The Gaussian chain | [`GaussianChainComparison`](../Phi44/Statements/S1011/TunedEnergies.lean#L81) | [`gaussianChainComparison`](../Phi44/Proofs/Closed/ProofsGaussianChainComparison.lean#L25) |
| Proposition 11.4: Wick moments at level $j$ | [`WickMoments`](../Phi44/Statements/S1011/TunedEnergies.lean#L104) | [`wickMoments`](../Phi44/Proofs/Closed/ProofsWickMoments.lean#L19) |
| Lemma 11.5: Two tori at the same levels | [`TwoToriSameLevels`](../Phi44/Statements/S1011/TwoTori.lean#L49) | [`twoToriSameLevels`](../Phi44/Proofs/Closed/ProofsTwoToriSameLevels.lean#L21) |
| Lemma 11.6: The quartic part of the difference | [`QuarticDifference`](../Phi44/Statements/S1011/TwoTori.lean#L84) | [`quarticDifference`](../Phi44/Proofs/Closed/ProofsQuarticDifference.lean#L26) |
| Lemma 11.7: Cumulants at two consecutive levels | [`ConsecutiveCumulants`](../Phi44/Statements/S1011/TwoTori.lean#L112) | [`consecutiveCumulants`](../Phi44/Proofs/Closed/ProofsConsecutiveCumulants.lean#L36) |
| Theorem 11.8: Cumulant of a block | [`BlockCumulant`](../Phi44/Statements/S1011/BlockCumulant.lean#L41) | [`blockCumulant`](../Phi44/Proofs/Closed/ProofsBlockCumulant.lean#L30) |

## Section 12

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 12.1: One link | [`ConditionalLinkBounds`](../Phi44/Statements/S12/ConditionalLinkBounds.lean#L41) | [`conditionalLinkBounds`](../Phi44/Proofs/Closed/ProofsConditionalLinkBounds.lean#L25) |
| Lemma 12.2: Mean square of the transfer | [`TransferMeanSquare`](../Phi44/Statements/S12/TransferMeanSquare.lean#L50) | [`transferMeanSquare`](../Phi44/Proofs/Closed/ProofsTransferMeanSquare.lean#L36) |
| Proposition 12.3: Transfer of gradients | [`TransferOfGradients`](../Phi44/Statements/S12/TransferOfGradients.lean#L49) | [`transferOfGradients`](../Phi44/Proofs/Closed/ProofsTransferOfGradients.lean#L31) |
| Lemma 12.4: Comparison of two lengths | [`ResponseComparison`](../Phi44/Statements/S12/ResponseComparison.lean#L49) | [`responseComparison`](../Phi44/Proofs/Closed/ProofsResponseComparison.lean#L20) |
| Lemma 12.5: Locality of second derivatives | [`SecondDerivativeLocality`](../Phi44/Statements/S12/SecondDerivativeLocality.lean#L34) | [`secondDerivativeLocality`](../Phi44/Proofs/Closed/ProofsSecondDerivativeLocality.lean#L17) |
| Induction hypothesis 12.6: Response below the scale $\ell_m$ | [`ResponseHypothesis`](../Phi44/Defs/S12/Setup.lean#L105) | – |
| Proposition 12.7: Averaged gradients | [`AveragedGradients`](../Phi44/Statements/S12/AveragedGradients.lean#L39) | [`averagedGradients`](../Phi44/Proofs/Closed/ProofsAveragedGradients.lean#L34) |
| Lemma 12.8: The tested equation | [`TestedEquation`](../Phi44/Statements/S12/TestedEquation.lean#L50) | [`testedEquation`](../Phi44/Proofs/Closed/ProofsTestedEquation.lean#L28) |
| Theorem 12.9: One step of the response | [`ResponseStep`](../Phi44/Statements/S12/ResponseStep.lean#L42) | [`responseStep`](../Phi44/Proofs/Closed/ProofsResponseStep.lean#L29) |
| Theorem 12.10: Response up to a wavelength | [`ResponseUpToWavelength`](../Phi44/Statements/S12/ResponseUpToWavelength.lean#L38) | [`responseUpToWavelength`](../Phi44/Proofs/Closed/ProofsResponseUpToWavelength.lean#L23) |

## Section 13

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 13.1: The dynamics at $\lc$ | [`CriticalDynamicsSupBound`](../Phi44/Statements/S1314/DynLimit.lean#L24)<br>[`CriticalDynamicsTorusLimit`](../Phi44/Statements/S1314/DynLimit.lean#L54)<br>[`CriticalDynamicsAtCriticalMass`](../Phi44/Statements/S1314/DynLimit.lean#L77) | [`criticalDynamicsSupBound`](../Phi44/Proofs/Closed/ProofsCriticalDynamicsSupBound.lean#L19)<br>[`criticalDynamicsTorusLimit`](../Phi44/Proofs/Closed/ProofsCriticalDynamicsTorusLimit.lean#L19)<br>[`criticalDynamicsAtCriticalMass`](../Phi44/Proofs/Closed/ProofsCriticalDynamicsAtCriticalMass.lean#L20) |
| Lemma 13.2: The generator | [`CriticalGenerator`](../Phi44/Statements/S1314/Generator.lean#L87) | [`criticalGenerator`](../Phi44/Proofs/Closed/ProofsCriticalGenerator.lean#L23) |
| Lemma 13.3: The kernel and the symbol | [`KernelZ4`](../Phi44/Statements/S1314/Kernel.lean#L43)<br>[`KernelTorus`](../Phi44/Statements/S1314/Kernel.lean#L85)<br>[`KernelTunedLimit`](../Phi44/Statements/S1314/Kernel.lean#L188)<br>[`KernelAndSymbol`](../Phi44/Statements/S1314/Kernel.lean#L201) | [`kernelZ4`](../Phi44/Proofs/Closed/ProofsKernelZ4.lean#L30)<br>[`kernelTorus`](../Phi44/Proofs/Closed/ProofsKernelTorus.lean#L20)<br>[`kernelTunedLimit`](../Phi44/Proofs/Closed/ProofsKernelTunedLimit.lean#L28)<br>[`kernelAndSymbol`](../Phi44/Proofs/Closed/ProofsKernelAndSymbol.lean#L19) |
| Lemma 13.4: Prediction beyond the wavelength | [`PredictionBeyondWavelength`](../Phi44/Statements/S1314/Source.lean#L39) | [`predictionBeyondWavelength`](../Phi44/Proofs/Closed/ProofsPredictionBeyondWavelength.lean#L36) |
| Theorem 13.5: All waves | [`ShortWaves`](../Phi44/Statements/S1314/Source.lean#L95) | [`shortWaves`](../Phi44/Proofs/Closed/ProofsShortWaves.lean#L25) |
| Corollary 13.6: The response at every momentum | [`ResponseAllMomenta`](../Phi44/Statements/S1314/Source.lean#L110) | [`responseAllMomenta`](../Phi44/Proofs/Closed/ProofsResponseAllMomenta.lean#L21) |
| Lemma 13.7: Infinite volume | [`InfiniteVolume.partLimits`](../Phi44/Statements/S1314/InfVol.lean#L46)<br>[`InfiniteVolume.partBounds`](../Phi44/Statements/S1314/InfVol.lean#L90)<br>[`InfiniteVolume`](../Phi44/Statements/S1314/InfVol.lean#L113) | [`infiniteVolumePartLimits`](../Phi44/Proofs/Closed/ProofsInfiniteVolumePartLimits.lean#L31)<br>[`infiniteVolumePartBounds`](../Phi44/Proofs/Closed/ProofsInfiniteVolumePartBounds.lean#L25)<br>[`infiniteVolume`](../Phi44/Proofs/Closed/ProofsInfiniteVolume.lean#L19) |
| Lemma 13.8: Analyticity | [`Analyticity`](../Phi44/Statements/S1314/InfVol.lean#L133) | [`analyticity`](../Phi44/Proofs/Closed/ProofsAnalyticity.lean#L22) |
| Lemma 13.9: Small momenta | [`SmallMomenta`](../Phi44/Statements/S1314/Mobility.lean#L30) | [`smallMomenta`](../Phi44/Proofs/Closed/ProofsSmallMomenta.lean#L28) |
| Lemma 13.10: The cubic integral | [`CubicIntegral`](../Phi44/Statements/S1314/Mobility.lean#L53) | [`cubicIntegral`](../Phi44/Proofs/Closed/ProofsCubicIntegral.lean#L36) |
| Theorem 13.11: Mobility | [`MobilityEqLimit`](../Phi44/Statements/P1b/MobilityLimit.lean#L36)<br>[`Mobility.partBound`](../Phi44/Statements/S1314/Mobility.lean#L74)<br>[`Mobility.partExpansion`](../Phi44/Statements/S1314/Mobility.lean#L88)<br>[`Mobility`](../Phi44/Statements/S1314/Mobility.lean#L97) | [`mobilityEqLimit`](../Phi44/Proofs/Closed/ProofsMobilityEqLimit.lean#L30)<br>[`mobilityPartBound`](../Phi44/Proofs/Closed/ProofsMobilityPartBound.lean#L19)<br>[`mobilityPartExpansion`](../Phi44/Proofs/Closed/ProofsMobilityPartExpansion.lean#L27)<br>[`mobility`](../Phi44/Proofs/Closed/ProofsMobility.lean#L18) |

## Section 14

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem 14.1: Stiffness and mobility at a finite length | [`FiniteLengthRatio`](../Phi44/Statements/S1314/Ratio.lean#L38) | [`finiteLengthRatio`](../Phi44/Proofs/Closed/ProofsFiniteLengthRatio.lean#L42) |
| Lemma 14.2: The corrector | [`Corrector`](../Phi44/Statements/S1314/Columns.lean#L53) | [`corrector`](../Phi44/Proofs/Closed/ProofsCorrector.lean#L22) |
| Lemma 14.3: The corrector as a random field | [`CorrectorRandomField`](../Phi44/Statements/S1314/Columns.lean#L85) | [`correctorRandomField`](../Phi44/Proofs/Closed/ProofsCorrectorRandomField.lean#L35) |
| Lemma 14.4: Two gradients at fixed coupling | [`TwoGradients`](../Phi44/Statements/S1314/Ratio.lean#L73) | [`twoGradients`](../Phi44/Proofs/Closed/ProofsTwoGradients.lean#L42) |
