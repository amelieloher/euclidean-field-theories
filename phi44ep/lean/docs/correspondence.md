# Correspondence with the paper

[The Lean library](../README.md) · [Differences from the paper](differences.md)

The table lists the 150 numbered results of the [paper](../../paper/phi44eps.pdf) in their order. The second column has the formal statement. It is a definition with the name `X.Stmt`; the table gives `X`, which is in the namespace `Phi44Eps`. The third column has the theorem which proves it, in the namespace `Phi44Eps.Proofs`. A result with several parts can have several statements. Definitions have no proof.

A row does not say that the two texts agree word by word. For the main theorems the [page on differences](differences.md) says where they do not.

## Main results

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem A: Critical point and running coupling | [`CriticalPoint`](../Phi44Eps/Statements/P1a/CriticalPoint.lean#L27)<br>[`LateRunningCoupling`](../Phi44Eps/Statements/P1a/LateCoupling.lean#L16) | [`criticalPoint`](../Phi44Eps/Proofs/Main/TheoremA/Main.lean#L43)<br>[`lateRunningCoupling`](../Phi44Eps/Proofs/S8/CouplingSize/Late.lean#L217) |
| Theorem B: Two-point function and block spins | [`CriticalTwoPoint`](../Phi44Eps/Statements/P1a/TwoPoint.lean#L19) | [`criticalTwoPoint`](../Phi44Eps/Proofs/Main/TheoremB/Main.lean#L27) |
| Theorem C: The fixed point | [`FixedPoint`](../Phi44Eps/Statements/P1a/FixedPoint.lean#L23) | [`fixedPoint`](../Phi44Eps/Proofs/Main/TheoremC/Main.lean#L33) |
| Theorem D: Scaling limit | [`ScalingLimit`](../Phi44Eps/Statements/P1a/ScalingLimit.lean#L28) | [`scalingLimit`](../Phi44Eps/Proofs/Main/TheoremD/Main.lean#L59) |
| Theorem E: Critical exponents | [`CriticalExponents`](../Phi44Eps/Statements/P1a/Exponents.lean#L25) | [`criticalExponents`](../Phi44Eps/Proofs/Main/TheoremE/Main.lean#L157) |
| Theorem F: Critical dynamics | [`CriticalDynamics`](../Phi44Eps/Statements/P1b/CriticalDynamicsStmt.lean#L39) | [`criticalDynamics`](../Phi44Eps/Proofs/Main/TheoremF/Main.lean#L66) |
| Theorem G: The dynamic exponent | [`DynamicExponentExists`](../Phi44Eps/Statements/P1b/DynamicExponentStmt.lean#L31) | [`dynamicExponentExists`](../Phi44Eps/Proofs/Main/TheoremG/Main.lean#L33) |
| Theorem H: The value of the exponent | [`DynamicExponentValue`](../Phi44Eps/Statements/P1b/ExponentValueStmt.lean#L26) | [`dynamicExponentValue`](../Phi44Eps/Proofs/Main/TheoremH/Main.lean#L66) |

## Section 5

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 5.1: Correlation inequalities | [`CorrelationInequalities.partGriffiths`](../Phi44Eps/Statements/S5/FiniteStatements.lean#L58)<br>[`CorrelationInequalities.partCovariance`](../Phi44Eps/Statements/S5/FiniteStatements.lean#L65)<br>[`CorrelationInequalities.partMoments`](../Phi44Eps/Statements/S5/FiniteStatements.lean#L71)<br>[`FreeStateInequalities`](../Phi44Eps/Statements/S5/FreeStateStatements.lean#L80) | [`correlationInequalitiesGriffiths`](../Phi44Eps/Proofs/S5/Griffiths/Moments.lean#L226)<br>[`correlationInequalitiesCovariance`](../Phi44Eps/Proofs/S5/Lebowitz/Covariance.lean#L85)<br>[`correlationInequalitiesMoments`](../Phi44Eps/Proofs/S5/Lebowitz/Moments.lean#L204)<br>[`freeStateInequalities`](../Phi44Eps/Proofs/S5/FreeInequalities/Inequalities.lean#L166) |
| Lemma 5.2: Two interactions | [`InteractionComparison`](../Phi44Eps/Statements/S5/FiniteStatements.lean#L79)<br>[`FreeStateComparison`](../Phi44Eps/Statements/S5/FreeStateStatements.lean#L87) | [`interactionComparison`](../Phi44Eps/Proofs/S5/Comparison/Interaction.lean#L157)<br>[`freeStateComparison`](../Phi44Eps/Proofs/S5/FreeInequalities/Inequalities.lean#L180) |
| Lemma 5.3: Lee and Yang | [`LeeYang`](../Phi44Eps/Statements/S5/FiniteStatements.lean#L116) | [`leeYang`](../Phi44Eps/Proofs/S5/LeeYang/Proof.lean#L144) |
| Theorem 5.4: Signs of the cumulants | [`CumulantSigns`](../Phi44Eps/Statements/S5/FiniteStatements.lean#L133)<br>[`FreeStateCumulantSigns`](../Phi44Eps/Statements/S5/FreeStateStatements.lean#L98) | [`cumulantSigns`](../Phi44Eps/Proofs/S5/CumulantSigns/Proof.lean#L208)<br>[`freeStateCumulantSigns`](../Phi44Eps/Proofs/S5/FreeInequalities/Inequalities.lean#L171) |
| Lemma 5.5: Arbitrary fields | [`ArbitraryField.partMonotone`](../Phi44Eps/Statements/S5/FieldStatements.lean#L63)<br>[`ArbitraryField.partCovariance`](../Phi44Eps/Statements/S5/FieldStatements.lean#L68)<br>[`ArbitraryField.partLipschitz`](../Phi44Eps/Statements/S5/FieldStatements.lean#L73)<br>[`ArbitraryField.partExponential`](../Phi44Eps/Statements/S5/FieldStatements.lean#L78) | [`arbitraryFieldMonotone`](../Phi44Eps/Proofs/S5/Field/Monotone.lean#L71)<br>[`arbitraryFieldCovariance`](../Phi44Eps/Proofs/S5/FieldCovariance/Covariance.lean#L128)<br>[`arbitraryFieldLipschitz`](../Phi44Eps/Proofs/S5/FieldCovariance/Lipschitz.lean#L77)<br>[`arbitraryFieldExponential`](../Phi44Eps/Proofs/S5/FieldCovariance/Exponential.lean#L108) |
| Lemma 5.6: Third cumulants in an arbitrary field | [`ThirdCumulantInField`](../Phi44Eps/Statements/S5/FieldStatements.lean#L96) | [`thirdCumulantInField`](../Phi44Eps/Proofs/S5/ThirdCumulant/Bound.lean#L269) |
| Lemma 5.7: A test in a finite set | [`FiniteSetTest.partCriterion`](../Phi44Eps/Statements/S5/LimitStatements.lean#L34)<br>[`FiniteSetTest.partDecay`](../Phi44Eps/Statements/S5/LimitStatements.lean#L50) | [`finiteSetTestCriterion`](../Phi44Eps/Proofs/S5/FiniteSet/Criterion.lean#L28)<br>[`finiteSetTestDecay`](../Phi44Eps/Proofs/S5/FiniteSet/Decay.lean#L148) |
| Lemma 5.8: Limits | [`FreeLawLimits.partMonotone`](../Phi44Eps/Statements/S5/LimitStatements.lean#L64)<br>[`FreeLawLimits.partParameters`](../Phi44Eps/Statements/S5/LimitStatements.lean#L92) | [`freeLawLimitsMonotone`](../Phi44Eps/Proofs/S5/Limits/Monotone.lean#L74)<br>[`freeLawLimitsParameters`](../Phi44Eps/Proofs/S5/Limits/Parameters.lean#L102) |
| Lemma 5.9: Infrared bound | [`InfraredBound.partTorus`](../Phi44Eps/Statements/S5/CriticalStatements.lean#L108)<br>[`InfraredBound.partLattice`](../Phi44Eps/Statements/S5/CriticalStatements.lean#L120) | [`infraredBoundTorus`](../Phi44Eps/Proofs/S5/Infrared/Torus.lean#L79)<br>[`infraredBoundLattice`](../Phi44Eps/Proofs/S5/Infrared/Main.lean#L157) |
| Proposition 5.10: The critical point | [`SusceptibilityThreshold.partFinite`](../Phi44Eps/Statements/S5/CriticalStatements.lean#L135)<br>[`SusceptibilityThreshold.partDivergence`](../Phi44Eps/Statements/S5/CriticalStatements.lean#L144)<br>[`SusceptibilityThreshold.partCutoff`](../Phi44Eps/Statements/S5/CriticalStatements.lean#L153) | [`susceptibilityThresholdFinite`](../Phi44Eps/Proofs/S5/Threshold/Finite.lean#L73)<br>[`susceptibilityThresholdDivergence`](../Phi44Eps/Proofs/S5/Threshold/Divergence.lean#L55)<br>[`susceptibilityThresholdCutoff`](../Phi44Eps/Proofs/S5/Threshold/Cutoff.lean#L137) |

## Section 6

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 6.1: The coupling and the bubble | [`CouplingBubble`](../Phi44Eps/Statements/S6/BubbleStatements.lean#L40) | [`couplingBubble`](../Phi44Eps/Proofs/S6/Bubble/Proof.lean#L174) |
| Proposition 6.2: Growth of the bubble | [`BubbleGrowth`](../Phi44Eps/Statements/S6/BubbleStatements.lean#L53) | [`bubbleGrowth`](../Phi44Eps/Proofs/S6/Growth/Proof.lean#L180) |
| Lemma 6.3: Two bounds for signs | [`SignBounds.partLower`](../Phi44Eps/Statements/S6/SignStatements.lean#L80)<br>[`SignBounds.partUpper`](../Phi44Eps/Statements/S6/SignStatements.lean#L88) | [`signBoundsLower`](../Phi44Eps/Proofs/S6/Lower/Proof.lean#L117)<br>[`signBoundsUpper`](../Phi44Eps/Proofs/S6/Upper/Proof.lean#L26) |
| Lemma 6.4: Two currents | [`TwoCurrents`](../Phi44Eps/Statements/S6/SignStatements.lean#L32) | [`twoCurrents`](../Phi44Eps/Proofs/S6/TwoCurrents/Proof.lean#L23) |
| Lemma 6.5: Four colours | [`FourColours`](../Phi44Eps/Statements/S6/ColourStatements.lean#L32) | [`fourColours`](../Phi44Eps/Proofs/S6/Colours/Proof.lean#L603) |
| Lemma 6.6: Removal of a set | [`RemovalOfSet`](../Phi44Eps/Statements/S6/SignStatements.lean#L58) | [`removalOfSet`](../Phi44Eps/Proofs/S6/Removal/Proof.lean#L95) |
| Lemma 6.7: Folding | [`Folding`](../Phi44Eps/Statements/S6/SignStatements.lean#L100) | [`folding`](../Phi44Eps/Proofs/S6/Folding/Proof.lean#L181) |
| Lemma 6.8: Monotonicity | [`TwoPointMonotone`](../Phi44Eps/Statements/S6/BubbleStatements.lean#L66) | [`twoPointMonotone`](../Phi44Eps/Proofs/S6/Monotone/Axes.lean#L225) |
| Lemma 6.9: A test in a cube | [`CubeTest`](../Phi44Eps/Statements/S6/Cube.lean#L72) | [`cubeTest`](../Phi44Eps/Proofs/S6/Cube/Test.lean#L147) |

## Section 7

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 7.1: The flow | [`FlowEquation.partInsertion`](../Phi44Eps/Statements/S7/FlowStatements.lean#L58)<br>[`FlowEquation.partLength`](../Phi44Eps/Statements/S7/FlowStatements.lean#L71)<br>[`FlowEquation.partSeries`](../Phi44Eps/Statements/S7/FlowStatements.lean#L82)<br>[`FlowEquation.partSmooth`](../Phi44Eps/Statements/S7/FlowStatements.lean#L94) | [`flowEquationInsertion`](../Phi44Eps/Proofs/S7/Flow/Proof.lean#L164)<br>[`flowEquationLength`](../Phi44Eps/Proofs/S7/Length/Proof.lean#L50)<br>[`flowEquationSeries`](../Phi44Eps/Proofs/S7/Series/Proof.lean#L179)<br>[`flowEquationSmooth`](../Phi44Eps/Proofs/S7/Smooth/Proof.lean#L168) |
| Lemma 7.2: The susceptibility without cutoff | [`UncutSusceptibility`](../Phi44Eps/Statements/S7/FlowStatements.lean#L138) | [`uncutSusceptibility`](../Phi44Eps/Proofs/S7/Uncut/Proof.lean#L148) |
| Lemma 7.3: The flow in units of $R$ | [`ScaledFlow`](../Phi44Eps/Statements/S7/FlowStatements.lean#L175) | [`scaledFlow`](../Phi44Eps/Proofs/S7/Scaled/Flow.lean#L25) |
| Lemma 7.4: The equations of the remainders | [`RemainderEquations`](../Phi44Eps/Statements/S7/FlowStatements.lean#L192) | [`remainderEquations`](../Phi44Eps/Proofs/S7/Scaled/Remainders.lean#L147) |
| Lemma 7.5: A fixed length | [`FixedLengthBounds`](../Phi44Eps/Statements/S7/WeakStatements.lean#L47) | [`fixedLengthBounds`](../Phi44Eps/Proofs/S7/Start/Proof.lean#L92) |
| Definition 7.6: The weak region | [`IsWeak`](../Phi44Eps/Defs/S7/WeakRegion.lean#L43) | – |
| Proposition 7.7: The equation of the coupling | [`CouplingEquation.partIdentity`](../Phi44Eps/Statements/S7/WeakStatements.lean#L72)<br>[`CouplingEquation.partBounds`](../Phi44Eps/Statements/S7/WeakStatements.lean#L87) | [`couplingEquationIdentity`](../Phi44Eps/Proofs/S7/Coupling/Identity.lean#L194)<br>[`couplingEquationBounds`](../Phi44Eps/Proofs/S7/Coupling/Bounds.lean#L66) |
| Theorem 7.8: The weak region is left only through $y_R$ | [`WeakRegionTheorem`](../Phi44Eps/Statements/S7/WeakStatements.lean#L160) | [`weakRegionTheorem`](../Phi44Eps/Proofs/S7/Weak/Proof.lean#L54) |
| Lemma 7.9: Comparison | [`FlowComparison`](../Phi44Eps/Statements/S7/WeakStatements.lean#L111) | [`flowComparison`](../Phi44Eps/Proofs/S7/Compare/Proof.lean#L15) |
| Lemma 7.10: The norms of the remainders | [`RemainderNorms`](../Phi44Eps/Statements/S7/WeakStatements.lean#L123) | [`remainderNorms`](../Phi44Eps/Proofs/S7/Norms/Proof.lean#L154) |
| Lemma 7.11: Bounds by the present coupling | [`BoundsByCoupling`](../Phi44Eps/Statements/S7/WeakStatements.lean#L139) | [`boundsByCoupling`](../Phi44Eps/Proofs/S7/Bounds/Proof.lean#L90) |

## Section 8

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 8.1: Growth of an insertion | [`InsertionGrowth`](../Phi44Eps/Statements/S8/ResponseStatements.lean#L50) | [`insertionGrowth`](../Phi44Eps/Proofs/S8/Response/Main.lean#L162) |
| Lemma 8.2: Insertion and bare mass | [`InsertionAndMass.partQuartic`](../Phi44Eps/Statements/S8/ResponseStatements.lean#L83)<br>[`InsertionAndMass.partIsing`](../Phi44Eps/Statements/S8/ResponseStatements.lean#L93) | [`insertionAndMassQuartic`](../Phi44Eps/Proofs/S8/Mass/Finite.lean#L26)<br>[`insertionAndMassIsing`](../Phi44Eps/Proofs/S8/Mass/Ising.lean#L61) |
| Proposition 8.3: The critical mass | [`CriticalMassFlow.partCritical`](../Phi44Eps/Statements/S8/CriticalMass.lean#L26)<br>[`CriticalMassFlow.partExit`](../Phi44Eps/Statements/S8/CriticalMass.lean#L41) | [`criticalMassFlowCritical`](../Phi44Eps/Proofs/S8/CriticalMass/Main.lean#L79)<br>[`criticalMassFlowExit`](../Phi44Eps/Proofs/S8/CriticalMass/Main.lean#L89) |
| Proposition 8.4: Comparison with the Gaussian field | [`ProfileComparison.partSmooth`](../Phi44Eps/Statements/S8/GaussianComparison.lean#L51)<br>[`ProfileComparison.partPointwise`](../Phi44Eps/Statements/S8/GaussianComparison.lean#L63) | [`profileComparisonSmooth`](../Phi44Eps/Proofs/S8/Profile/Smooth.lean#L94)<br>[`profileComparisonPointwise`](../Phi44Eps/Proofs/S8/Profile/Pointwise.lean#L219) |
| Lemma 8.5: The coefficient of the flow | [`FlowCoefficient`](../Phi44Eps/Statements/S8/GaussianComparison.lean#L75) | [`flowCoefficient`](../Phi44Eps/Proofs/S8/Coefficient/Proof.lean#L92) |
| Lemma 8.6: Removing the cutoff from a block | [`BlockCutoffRemoval`](../Phi44Eps/Statements/S8/BlockSpin.lean#L26) | [`blockCutoffRemoval`](../Phi44Eps/Proofs/S8/BlockSpin/Main.lean#L25) |

## Section 9

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 9.1: Decay at zero source | [`DecayAtZeroSource`](../Phi44Eps/Statements/S9/SourceStatements.lean#L33) | [`decayAtZeroSource`](../Phi44Eps/Proofs/S9/ZeroSource/Proof.lean#L196) |
| Definition 9.2: Amplitude | [`sourceAmplitude`](../Phi44Eps/Statements/S9/Amplitude.lean#L40) | – |
| Proposition 9.3: Derivatives at an arbitrary source | [`DerivativesAtSource`](../Phi44Eps/Statements/S9/SourceStatements.lean#L52) | [`derivativesAtSource`](../Phi44Eps/Proofs/S9/Derivatives/Source.lean#L22) |
| Proposition 9.4: Smallness of the higher derivatives | [`HigherDerivativesSmall`](../Phi44Eps/Statements/S9/SourceStatements.lean#L64) | [`higherDerivativesSmall`](../Phi44Eps/Proofs/S9/Derivatives/Small.lean#L77) |
| Lemma 9.5: Taylor series at zero source | [`TaylorSeriesAtZero`](../Phi44Eps/Statements/S9/SourceStatements.lean#L78) | [`taylorSeriesAtZero`](../Phi44Eps/Proofs/S9/TaylorSeries/Main.lean#L119) |
| Proposition 9.6: The covariance at an arbitrary source | [`CovarianceAtSource`](../Phi44Eps/Statements/S9/SourceStatements.lean#L102) | [`covarianceAtSource`](../Phi44Eps/Proofs/S9/Covariance/Main.lean#L23) |
| Lemma 9.7: The chain of observations | [`ObservationChain.partConditionalLaw`](../Phi44Eps/Statements/S9/ChainStatements.lean#L31)<br>[`ObservationChain.partCoarse`](../Phi44Eps/Statements/S9/ChainStatements.lean#L49)<br>[`ObservationChain.partEquation`](../Phi44Eps/Statements/S9/ChainStatements.lean#L67)<br>[`ObservationChain.partUnique`](../Phi44Eps/Statements/S9/ChainStatements.lean#L77) | [`observationChainConditionalLaw`](../Phi44Eps/Proofs/S9/Chain/Main.lean#L82)<br>[`observationChainCoarse`](../Phi44Eps/Proofs/S9/Chain/Coarse.lean#L209)<br>[`observationChainEquation`](../Phi44Eps/Proofs/S9/ChainEquation/Main.lean#L62)<br>[`observationChainUnique`](../Phi44Eps/Proofs/S9/ChainEquation/Unique.lean#L151) |
| Lemma 9.8: Dependence on the coarse observation | [`ChainTangent.partBound`](../Phi44Eps/Statements/S9/ObservationBounds.lean#L51)<br>[`ChainTangent.partKernel`](../Phi44Eps/Statements/S9/ObservationBounds.lean#L65) | [`chainTangentBound`](../Phi44Eps/Proofs/S9/Tangent/Flow.lean#L188)<br>[`chainTangentKernel`](../Phi44Eps/Proofs/S9/Tangent/Kernel.lean#L113) |
| Lemma 9.9: The size of the observation | [`ObservationSize.partTorus`](../Phi44Eps/Statements/S9/ObservationBounds.lean#L113)<br>[`ObservationSize.partLattice`](../Phi44Eps/Statements/S9/ObservationBounds.lean#L134) | [`observationSizeTorus`](../Phi44Eps/Proofs/S9/Size/Torus.lean#L84)<br>[`observationSizeLattice`](../Phi44Eps/Proofs/S9/Size/Lattice.lean#L121) |
| Theorem 9.10: The linear equation | [`LinearEquation.partTwoLaws`](../Phi44Eps/Statements/S9/LinearEquation.lean#L89)<br>[`LinearEquation.partLoss`](../Phi44Eps/Statements/S9/LinearEquation.lean#L97) | [`linearEquationTwoLaws`](../Phi44Eps/Proofs/Closed/ProofsLinearEquationTwoLaws.lean#L17)<br>[`linearEquationLoss`](../Phi44Eps/Proofs/Closed/ProofsLinearEquationLoss.lean#L16) |
| Lemma 9.11: The backward path | [`BackwardPath`](../Phi44Eps/Statements/S9/BackwardPath.lean#L117) | [`backwardPath`](../Phi44Eps/Proofs/S9/BackwardPath/Main.lean#L25) |

## Section 10

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 10.1: Uniqueness | [`FixedPointUniqueness.partFunctional`](../Phi44Eps/Statements/S10/FixedPoint.lean#L93)<br>[`FixedPointUniqueness.partShapes`](../Phi44Eps/Statements/S10/FixedPoint.lean#L106)<br>[`FixedPointUniqueness`](../Phi44Eps/Statements/S10/FixedPoint.lean#L125) | [`fixedPointUniquenessFunctional`](../Phi44Eps/Proofs/Closed/ProofsFixedPointUniquenessFunctional.lean#L17)<br>[`fixedPointUniquenessShapes`](../Phi44Eps/Proofs/Closed/ProofsFixedPointUniquenessShapes.lean#L17)<br>[`fixedPointUniqueness`](../Phi44Eps/Proofs/Closed/ProofsFixedPointUniqueness.lean#L17) |
| Proposition 10.2: Rate | [`FixedPointRate`](../Phi44Eps/Statements/S10/FixedPoint.lean#L60) | [`fixedPointRate`](../Phi44Eps/Proofs/Closed/ProofsFixedPointRate.lean#L18) |
| Lemma 10.3: The fixed point | [`FixedPointLimits.partInvariance`](../Phi44Eps/Statements/S10/FixedPoint.lean#L169)<br>[`FixedPointLimits.partStationary`](../Phi44Eps/Statements/S10/FixedPoint.lean#L190)<br>[`FixedPointLimits.partLipschitz`](../Phi44Eps/Statements/S10/FixedPoint.lean#L215)<br>[`FixedPointLimits`](../Phi44Eps/Statements/S10/FixedPoint.lean#L225) | [`fixedPointLimitsInvariance`](../Phi44Eps/Proofs/Closed/ProofsFixedPointLimitsInvariance.lean#L20)<br>[`fixedPointLimitsStationary`](../Phi44Eps/Proofs/Closed/ProofsFixedPointLimitsStationary.lean#L18)<br>[`fixedPointLimitsLipschitz`](../Phi44Eps/Proofs/Closed/ProofsFixedPointLimitsLipschitz.lean#L19)<br>[`fixedPointLimits`](../Phi44Eps/Proofs/Closed/ProofsFixedPointLimits.lean#L19) |
| Lemma 10.4: One late law | [`LateLaw`](../Phi44Eps/Statements/S10/Comparison.lean#L39) | [`lateLaw`](../Phi44Eps/Proofs/S10/LateLaw/Late.lean#L237) |
| Proposition 10.5: Comparison | [`LawComparison`](../Phi44Eps/Statements/S10/Comparison.lean#L90) | [`lawComparison`](../Phi44Eps/Proofs/Closed/ProofsLawComparison.lean#L16) |
| Lemma 10.6: Calculus of kernels | [`KernelCalculus.partNorms`](../Phi44Eps/Statements/S10/Calculus.lean#L24)<br>[`KernelCalculus.partContact`](../Phi44Eps/Statements/S10/Calculus.lean#L31)<br>[`KernelCalculus.partJoin`](../Phi44Eps/Statements/S10/Calculus.lean#L38)<br>[`KernelCalculus.partTree`](../Phi44Eps/Statements/S10/Calculus.lean#L50)<br>[`KernelCalculus.partEvolution`](../Phi44Eps/Statements/S10/Calculus.lean#L96) | [`kernelCalculusNorms`](../Phi44Eps/Proofs/S10/Calculus/Norms.lean#L146)<br>[`kernelCalculusContact`](../Phi44Eps/Proofs/S10/Calculus/Contact.lean#L108)<br>[`kernelCalculusJoin`](../Phi44Eps/Proofs/S10/Calculus/Join.lean#L314)<br>[`kernelCalculusTree`](../Phi44Eps/Proofs/S10/Calculus/Tree.lean#L217)<br>[`kernelCalculusEvolution`](../Phi44Eps/Proofs/S10/Evolution/Evolution.lean#L119) |

## Section 11

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 11.1: Removing the cutoff | [`RemoveCutoff`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L37) | [`removeCutoff`](../Phi44Eps/Proofs/S1112/Moments/RemoveCutoff.lean#L98) |
| Proposition 11.2: Existence of the limit | [`ScalingLimitExists`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L50) | [`scalingLimitExists`](../Phi44Eps/Proofs/Closed/ProofsScalingLimitExists.lean#L17) |
| Lemma 11.3: The covariance of the limit | [`LimitCovariance`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L66) | [`limitCovariance`](../Phi44Eps/Proofs/Closed/ProofsLimitCovariance.lean#L20) |
| Lemma 11.4: The equation of the observation | [`ObservationInnovation`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L91) | [`observationInnovation`](../Phi44Eps/Proofs/S1112/Innovation/Main.lean#L85) |
| Proposition 11.5: Rate for averages | [`AverageRate.partLaplace`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L104)<br>[`AverageRate.partCovariance`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L114) | [`averageRateLaplace`](../Phi44Eps/Proofs/Closed/ProofsAverageRateLaplace.lean#L21)<br>[`averageRateCovariance`](../Phi44Eps/Proofs/Closed/ProofsAverageRateCovariance.lean#L21) |
| Lemma 11.6: Analyticity along lattice directions | [`TwoPointAnalytic`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L124) | [`twoPointAnalytic`](../Phi44Eps/Proofs/S1112/Analytic/Main.lean#L170) |
| Proposition 11.7: The fourth cumulant | [`ScalingFourthCumulant`](../Phi44Eps/Statements/S1112/ScalingStatements.lean#L137) | [`scalingFourthCumulant`](../Phi44Eps/Proofs/Closed/ProofsScalingFourthCumulant.lean#L21) |

## Section 12

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 12.1: Comparison with the free field | [`CutoffCovarianceFlow`](../Phi44Eps/Statements/S1112/AmplitudeStatements.lean#L30) | [`cutoffCovarianceFlow`](../Phi44Eps/Proofs/Closed/ProofsCutoffCovarianceFlow.lean#L24) |
| Lemma 12.2: Two close points | [`CloseTwoPoints`](../Phi44Eps/Statements/S1112/AmplitudeStatements.lean#L46) | [`closeTwoPoints`](../Phi44Eps/Proofs/Closed/ProofsCloseTwoPoints.lean#L21) |
| Lemma 12.3: Loss of memory | [`SpreadLossOfMemory`](../Phi44Eps/Statements/S1112/AmplitudeStatements.lean#L56) | [`spreadLossOfMemory`](../Phi44Eps/Proofs/Closed/ProofsSpreadLossOfMemory.lean#L22) |
| Proposition 12.4: Bounds of second order | [`SecondOrderBounds.partFourier`](../Phi44Eps/Statements/S1112/AmplitudeStatements.lean#L63)<br>[`SecondOrderBounds.partTail`](../Phi44Eps/Statements/S1112/AmplitudeStatements.lean#L71) | [`SecondOrder.secondOrderBoundsFourier`](../Phi44Eps/Proofs/Closed/ProofsSecondOrderSecondOrderBoundsFourier.lean#L17)<br>[`SecondOrder.secondOrderBoundsTail`](../Phi44Eps/Proofs/Closed/ProofsSecondOrderSecondOrderBoundsTail.lean#L17) |
| Lemma 12.5: The limit of small $\eps$ | [`AmplitudeSmallEps`](../Phi44Eps/Statements/S1112/AmplitudeStatements.lean#L115) | [`amplitudeSmallEps`](../Phi44Eps/Proofs/Closed/ProofsAmplitudeSmallEps.lean#L29) |

## Section 13

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 13.1: A uniform field | [`UniformFieldMagnetisation.partCutoff`](../Phi44Eps/Statements/S1314/UniformField.lean#L90)<br>[`UniformFieldMagnetisation.partCubic`](../Phi44Eps/Statements/S1314/Magnetisation.lean#L26) | [`uniformFieldMagnetisationCutoff`](../Phi44Eps/Proofs/S1314/Magnetisation/Cutoff.lean#L111)<br>[`uniformFieldMagnetisationCubic`](../Phi44Eps/Proofs/S1314/Magnetisation/Cubic.lean#L88) |
| Lemma 13.2: Comparison of the pressures | [`PressureComparison`](../Phi44Eps/Statements/S1314/Magnetisation.lean#L42) | [`pressureComparison`](../Phi44Eps/Proofs/S1314/PressureComparison/Main.lean#L103) |
| Proposition 13.3: Bounds of the magnetisation | [`CriticalMagnetisation.partVanishing`](../Phi44Eps/Statements/S1314/Isotherm.lean#L25)<br>[`CriticalMagnetisation.partIsotherm`](../Phi44Eps/Statements/S1314/Isotherm.lean#L34)<br>[`SpontaneousMagnetisation`](../Phi44Eps/Statements/S1314/Magnetisation.lean#L61) | [`criticalMagnetisationVanishing`](../Phi44Eps/Proofs/S1314/CriticalMagnetisation/Main.lean#L131)<br>[`criticalMagnetisationIsotherm`](../Phi44Eps/Proofs/S1314/CriticalMagnetisation/Main.lean#L173)<br>[`spontaneousMagnetisation`](../Phi44Eps/Proofs/S1314/CriticalMagnetisation/Main.lean#L230) |
| Lemma 13.4: The derivative in the mass | [`MassDerivative`](../Phi44Eps/Statements/S1314/Exits.lean#L32) | [`massDerivative`](../Phi44Eps/Proofs/S1314/MassDerivative/Main.lean#L126) |
| Lemma 13.5: The two exits | [`NearCriticalExit.partLength`](../Phi44Eps/Statements/S1314/Exits.lean#L45)<br>[`NearCriticalExit.partTiming`](../Phi44Eps/Statements/S1314/Exits.lean#L57)<br>[`NearCriticalExit.partObservables`](../Phi44Eps/Statements/S1314/Exits.lean#L71) | [`nearCriticalExitLength`](../Phi44Eps/Proofs/S1314/Exits/Main.lean#L65)<br>[`nearCriticalExitTiming`](../Phi44Eps/Proofs/S1314/Exits/Main.lean#L89)<br>[`nearCriticalExitObservables`](../Phi44Eps/Proofs/S1314/Exits/Main.lean#L195) |
| Proposition 13.6: Crossover | [`Crossover`](../Phi44Eps/Statements/S1314/Exits.lean#L88) | [`crossover`](../Phi44Eps/Proofs/S1314/Crossover/Main.lean#L111) |

## Section 14

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 14.1: The coefficient of the response | [`ResponseCoefficient`](../Phi44Eps/Statements/S1314/GrowthRate.lean#L39) | [`responseCoefficient`](../Phi44Eps/Proofs/S1314/ResponseCoefficient/Main.lean#L133) |
| Proposition 14.2: The response at arbitrary sources | [`ResponseAtSources`](../Phi44Eps/Statements/S1314/ResponseSources.lean#L118) | [`responseAtSources`](../Phi44Eps/Proofs/Closed/ProofsResponseAtSources.lean#L16) |
| Lemma 14.3: Loss of memory | [`LossOfMemory`](../Phi44Eps/Statements/S1314/ResponseSources.lean#L130) | [`lossOfMemory`](../Phi44Eps/Proofs/Closed/ProofsLossOfMemory.lean#L16) |
| Proposition 14.4: The growth rate | [`GrowthRate`](../Phi44Eps/Statements/S1314/GrowthRate.lean#L68) | [`growthRate`](../Phi44Eps/Proofs/Closed/ProofsGrowthRate.lean#L20) |
| Proposition 14.5: The specific heat | [`SpecificHeatBounds`](../Phi44Eps/Statements/S1314/GrowthRate.lean#L80) | [`specificHeatBounds`](../Phi44Eps/Proofs/Closed/ProofsSpecificHeatBounds.lean#L19) |

## Section 15

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 15.1: Local limits with a source | [`LocalLimitsWithSource`](../Phi44Eps/Statements/S15/GoodStatements.lean#L45) | [`localLimitsWithSource`](../Phi44Eps/Proofs/S15/LocalLimits/Source.lean#L113) |
| Definition 15.2: Good tori | [`IsGoodUpTo`](../Phi44Eps/Defs/S15/Good.lean#L52) | – |
| Theorem 15.3: Good tori exist | [`GoodToriExist`](../Phi44Eps/Statements/S15/GoodStatements.lean#L62) | [`goodToriExist`](../Phi44Eps/Proofs/S15/GoodTori/Main.lean#L95) |
| Lemma 15.4: Fluctuations of the observation | [`ObservationFluctuations`](../Phi44Eps/Statements/S15/GoodStatements.lean#L110) | [`observationFluctuations`](../Phi44Eps/Proofs/S15/Fluctuations/Main.lean#L69) |
| Lemma 15.5: Variance given the observation | [`VarianceGivenObservation`](../Phi44Eps/Statements/S15/GoodStatements.lean#L125) | [`varianceGivenObservation`](../Phi44Eps/Proofs/S15/Fluctuations/Variance.lean#L235) |
| Proposition 15.6: The critical dynamics | [`CriticalDynamicsConstruction.partSolution`](../Phi44Eps/Statements/S15/DynamicsStatements.lean#L101)<br>[`CriticalDynamicsConstruction.partLimit`](../Phi44Eps/Statements/S15/DynamicsStatements.lean#L110) | [`criticalDynamicsConstructionSolution`](../Phi44Eps/Proofs/S15/Dynamics/Main.lean#L59)<br>[`criticalDynamicsConstructionLimit`](../Phi44Eps/Proofs/S15/Dynamics/Main.lean#L71) |
| Lemma 15.7: The response kernel | [`ResponseKernel.partTorus`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L37)<br>[`ResponseKernel.partCritical`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L43)<br>[`ResponseKernel.partLimit`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L53) | [`responseKernelTorus`](../Phi44Eps/Proofs/S15/Correlation/Main.lean#L73)<br>[`responseKernelCritical`](../Phi44Eps/Proofs/S15/CorrelationLimit/Main.lean#L54)<br>[`responseKernelLimit`](../Phi44Eps/Proofs/S15/CorrelationLimit/Main.lean#L84) |
| Lemma 15.8: Variational formulas | [`VariationalFormulas.partMinimum`](../Phi44Eps/Statements/S15/VariationalStatements.lean#L30)<br>[`VariationalFormulas.partLower`](../Phi44Eps/Statements/S15/VariationalStatements.lean#L44) | [`variationalFormulasMinimum`](../Phi44Eps/Proofs/S15/Variational/Minimum.lean#L124)<br>[`variationalFormulasLower`](../Phi44Eps/Proofs/S15/Variational/Lower.lean#L99) |
| Lemma 15.9: Poincaré inequality at an arbitrary source | [`PoincareAtSource`](../Phi44Eps/Statements/S15/VariationalStatements.lean#L78) | [`poincareAtSource`](../Phi44Eps/Proofs/S15/Poincare/Main.lean#L99) |
| Lemma 15.10: Dependence on the rate | [`ResponseRateDependence.partCritical`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L118)<br>[`ResponseRateDependence.partTorus`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L132) | [`responseRateDependenceCritical`](../Phi44Eps/Proofs/S15/Rate/Main.lean#L197)<br>[`responseRateDependenceTorus`](../Phi44Eps/Proofs/S15/Rate/Torus.lean#L70) |
| Lemma 15.11: The wave packet | [`WavePacketResponse.partVariance`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L145)<br>[`WavePacketResponse.partHalfTime`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L155)<br>[`WavePacketResponse.partLimit`](../Phi44Eps/Statements/S15/ResponseStatements.lean#L168) | [`wavePacketResponseVariance`](../Phi44Eps/Proofs/S15/Packet/Variance.lean#L146)<br>[`wavePacketResponseHalfTime`](../Phi44Eps/Proofs/S15/Packet/HalfTime.lean#L147)<br>[`wavePacketResponseLimit`](../Phi44Eps/Proofs/S15/Packet/Limit.lean#L22) |

## Section 16

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Lemma 16.1: The mobility | [`ObsMobility.partKernel`](../Phi44Eps/Statements/S16/Mobility.lean#L24)<br>[`ObsMobility.partBounds`](../Phi44Eps/Statements/S16/Mobility.lean#L33)<br>[`ObsMobility.partForm`](../Phi44Eps/Statements/S16/Mobility.lean#L41)<br>[`ObsMobility.partPositive`](../Phi44Eps/Statements/S16/Mobility.lean#L47)<br>[`ObsMobility.partDefect`](../Phi44Eps/Statements/S16/Mobility.lean#L56)<br>[`ObsMobility.partCovariance`](../Phi44Eps/Statements/S16/Mobility.lean#L68) | [`obsMobilityKernel`](../Phi44Eps/Proofs/S16/Mobility/Kernel.lean#L202)<br>[`obsMobilityBounds`](../Phi44Eps/Proofs/S16/MobilityBounds/Bounds.lean#L110)<br>[`obsMobilityForm`](../Phi44Eps/Proofs/S16/Mobility/Form.lean#L52)<br>[`obsMobilityPositive`](../Phi44Eps/Proofs/S16/MobilityBounds/Positive.lean#L99)<br>[`obsMobilityDefect`](../Phi44Eps/Proofs/S16/MobilityBounds/Defect.lean#L52)<br>[`obsMobilityCovariance`](../Phi44Eps/Proofs/S16/MobilityBounds/Covariance.lean#L51) |
| Lemma 16.2: Natural size | [`ObsNaturalSize.partMoments`](../Phi44Eps/Statements/S16/Size.lean#L22)<br>[`ObsNaturalSize.partTail`](../Phi44Eps/Statements/S16/Size.lean#L29)<br>[`ObsNaturalSize.partLinear`](../Phi44Eps/Statements/S16/Size.lean#L36)<br>[`ObsNaturalSize.partCoupling`](../Phi44Eps/Statements/S16/Size.lean#L59) | [`obsNaturalSizeMoments`](../Phi44Eps/Proofs/S16/Size/Main.lean#L102)<br>[`obsNaturalSizeTail`](../Phi44Eps/Proofs/S16/Size/Main.lean#L97)<br>[`obsNaturalSizeLinear`](../Phi44Eps/Proofs/S16/Size/Linear.lean#L178)<br>[`obsNaturalSizeCoupling`](../Phi44Eps/Proofs/S16/Coupling/Main.lean#L123) |
| Lemma 16.3: Order and freezing | [`ObsOrder.partSigns`](../Phi44Eps/Statements/S16/Identity.lean#L28)<br>[`ObsOrder.partConditional`](../Phi44Eps/Statements/S16/Identity.lean#L41)<br>[`ObsOrder.partFreezing`](../Phi44Eps/Statements/S16/Identity.lean#L51) | [`obsOrderSigns`](../Phi44Eps/Proofs/S16/Response/Signs.lean#L171)<br>[`obsOrderConditional`](../Phi44Eps/Proofs/S16/Response/Conditional.lean#L136)<br>[`obsOrderFreezing`](../Phi44Eps/Proofs/S16/Response/Freezing.lean#L147) |
| Proposition 16.4: Two-scale identity | [`TwoScaleIdentity`](../Phi44Eps/Statements/S16/Identity.lean#L100) | [`twoScaleIdentity`](../Phi44Eps/Proofs/S16/Identity/Main.lean#L116) |
| Corollary 16.5: Freezing the observation | [`FreezeObservation`](../Phi44Eps/Statements/S16/Identity.lean#L119) | [`freezeObservation`](../Phi44Eps/Proofs/S16/Identity/Freeze.lean#L73) |
| Lemma 16.6: The noise term | [`NoiseTermBound`](../Phi44Eps/Statements/S16/Noise.lean#L69)<br>[`NoiseTermWeights`](../Phi44Eps/Statements/S16/Noise.lean#L83) | [`noiseTermBound`](../Phi44Eps/Proofs/S16/Noise/Main.lean#L128)<br>[`noiseTermWeights`](../Phi44Eps/Proofs/S16/Noise/Weights.lean#L118) |
| Lemma 16.7: Variance along the observations | [`VarianceAlongObservations`](../Phi44Eps/Statements/S16/Noise.lean#L107) | [`varianceAlongObservations`](../Phi44Eps/Proofs/S16/Variance/Main.lean#L92) |
| Proposition 16.8: Absolute start and static growth | [`CostStart`](../Phi44Eps/Statements/S16/Cost.lean#L20)<br>[`CostGrowth`](../Phi44Eps/Statements/S16/Cost.lean#L30) | [`costStart`](../Phi44Eps/Proofs/S16/Cost/Start.lean#L144)<br>[`costGrowth`](../Phi44Eps/Proofs/S16/Cost/Growth.lean#L164) |
| Lemma 16.9: The cost bounds the inverse mobility | [`InvMobilityLeCost`](../Phi44Eps/Statements/S16/Cost.lean#L40) | [`invMobilityLeCost`](../Phi44Eps/Proofs/S16/Cost/InvMobility.lean#L272) |
| Lemma 16.10: The flux | [`FluxFourthMoment`](../Phi44Eps/Statements/S16/Flux.lean#L20)<br>[`FluxTail`](../Phi44Eps/Statements/S16/Flux.lean#L29) | [`fluxFourthMoment`](../Phi44Eps/Proofs/S16/Flux/Main.lean#L97)<br>[`fluxTail`](../Phi44Eps/Proofs/S16/Flux/Main.lean#L118) |
| Lemma 16.11: First moments | [`GradientFirstMoment`](../Phi44Eps/Statements/S16/Flux.lean#L42) | [`gradientFirstMoment`](../Phi44Eps/Proofs/S16/FirstMoment/Main.lean#L76) |
| Lemma 16.12: Dependence on the observation | [`ResponseDependence.partKernel`](../Phi44Eps/Statements/S16/Dependence.lean#L21)<br>[`ResponseDependence.partForget`](../Phi44Eps/Statements/S16/Dependence.lean#L31) | [`responseDependenceKernel`](../Phi44Eps/Proofs/S16/Dependence/Kernel.lean#L91)<br>[`responseDependenceForget`](../Phi44Eps/Proofs/S16/Dependence/Forget.lean#L130) |
| Lemma 16.13: Averages of the kernel | [`ResponseRowAverage`](../Phi44Eps/Statements/S16/Dependence.lean#L48) | [`responseRowAverage`](../Phi44Eps/Proofs/S16/Dependence/RowAverage.lean#L175) |
| Proposition 16.14: The fast part below its length | [`FastPartShort`](../Phi44Eps/Statements/S16/Dependence.lean#L60) | [`fastPartShort`](../Phi44Eps/Proofs/S16/Fast/Main.lean#L76) |

## Section 17

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 17.1: Lower junction | [`LowerJunction`](../Phi44Eps/Statements/S17/LowerJunction.lean#L24) | [`lowerJunction`](../Phi44Eps/Proofs/S17/Lower/Main.lean#L38) |
| Lemma 17.2: Test vectors | [`TestVectors`](../Phi44Eps/Statements/S17/LowerJunction.lean#L40) | [`testVectors`](../Phi44Eps/Proofs/S17/TestVectors/Main.lean#L94) |
| Definition 17.3: Good rate | [`ObsModel.IsGoodRate`](../Phi44Eps/Defs/S17/Definitions.lean#L142) | – |
| Lemma 17.4: Error terms at the length of the rate | [`ErrorTerms`](../Phi44Eps/Statements/S17/GoodRates.lean#L35) | [`errorTerms`](../Phi44Eps/Proofs/Closed/ProofsErrorTerms.lean#L16) |
| Proposition 17.5: Saturation | [`ResponseSaturation`](../Phi44Eps/Statements/S17/GoodRates.lean#L48) | [`responseSaturation`](../Phi44Eps/Proofs/Closed/ProofsResponseSaturation.lean#L16) |
| Proposition 17.6: Sharp lower junction | [`SharpLowerJunction.partResponse`](../Phi44Eps/Statements/S17/SharpJunction.lean#L36)<br>[`SharpLowerJunction.partGradient`](../Phi44Eps/Statements/S17/SharpJunction.lean#L48)<br>[`SharpLowerJunction.partFast`](../Phi44Eps/Statements/S17/SharpJunction.lean#L63) | [`sharpLowerJunctionResponse`](../Phi44Eps/Proofs/Closed/ProofsSharpLowerJunctionResponse.lean#L19)<br>[`sharpLowerJunctionGradient`](../Phi44Eps/Proofs/Closed/ProofsSharpLowerJunctionGradient.lean#L19)<br>[`sharpLowerJunctionFast`](../Phi44Eps/Proofs/Closed/ProofsSharpLowerJunctionFast.lean#L19) |
| Lemma 17.7: The fast part at long lengths | [`FastPartAtLongLengths`](../Phi44Eps/Statements/S17/FastPart.lean#L49) | [`fastPartAtLongLengths`](../Phi44Eps/Proofs/Closed/ProofsFastPartAtLongLengths.lean#L18) |
| Proposition 17.8: Upper junction | [`UpperJunction`](../Phi44Eps/Statements/S17/Induction.lean#L23) | [`upperJunction`](../Phi44Eps/Proofs/Closed/ProofsUpperJunction.lean#L19) |
| Theorem 17.9: The cost is comparable to the annealed inverse mobility | [`CostInverseMobility`](../Phi44Eps/Statements/S17/Induction.lean#L34) | [`costInverseMobility`](../Phi44Eps/Proofs/Closed/ProofsCostInverseMobility.lean#L17) |
| Corollary 17.10: The lower junction at every rate | [`LowerJunctionEveryRate`](../Phi44Eps/Statements/S17/Induction.lean#L48) | [`lowerJunctionEveryRate`](../Phi44Eps/Proofs/Closed/ProofsLowerJunctionEveryRate.lean#L17) |

## Section 18

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 18.1: The cost of a block | [`BlockCost`](../Phi44Eps/Statements/S18A/BlockStatements.lean#L109) | [`blockCost`](../Phi44Eps/Proofs/Closed/ProofsBlockCost.lean#L17) |
| Proposition 18.2: The static correlation becomes stationary | [`StaticCorrStationary`](../Phi44Eps/Statements/S18A/BlockStatements.lean#L143) | [`staticCorrStationary`](../Phi44Eps/Proofs/Closed/ProofsStaticCorrStationary.lean#L16) |
| Proposition 18.3: Growth of the critical cost | [`CriticalCostExponent`](../Phi44Eps/Statements/S18A/CostStatements.lean#L40) | [`criticalCostExponent`](../Phi44Eps/Proofs/Closed/ProofsCriticalCostExponent.lean#L19) |
| Lemma 18.4: A rate for the law without cutoff | [`UncutRate`](../Phi44Eps/Statements/S18A/CostStatements.lean#L52) | [`uncutRate`](../Phi44Eps/Proofs/Closed/ProofsUncutRate.lean#L18) |
| Lemma 18.5: From the observation to the spins | [`ObservationToSpins.partLength`](../Phi44Eps/Statements/S18A/CostStatements.lean#L64)<br>[`ObservationToSpins.partCovariance`](../Phi44Eps/Statements/S18A/CostStatements.lean#L73) | [`observationToSpinsLength`](../Phi44Eps/Proofs/S18A/ToSpins/Length.lean#L170)<br>[`observationToSpinsCovariance`](../Phi44Eps/Proofs/S18A/ToSpins/Covariance.lean#L157) |
| Proposition 18.6: The dynamics of the spins | [`SpinDynamicsCost.partMobility`](../Phi44Eps/Statements/S18A/CostStatements.lean#L98)<br>[`SpinDynamicsCost.partPacket`](../Phi44Eps/Statements/S18A/CostStatements.lean#L109) | [`spinDynamicsCostMobility`](../Phi44Eps/Proofs/Closed/ProofsSpinDynamicsCostMobility.lean#L17)<br>[`spinDynamicsCostPacket`](../Phi44Eps/Proofs/Closed/ProofsSpinDynamicsCostPacket.lean#L17) |

## Section 19

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 19.1: Upper bound for the exponent | [`ExponentUpperBound.partGrowth`](../Phi44Eps/Statements/S19/ExponentStatements.lean#L25)<br>[`ExponentUpperBound.partExponent`](../Phi44Eps/Statements/S19/ExponentStatements.lean#L34) | [`exponentUpperBoundGrowth`](../Phi44Eps/Proofs/S19/Upper/Main.lean#L120)<br>[`exponentUpperBoundExponent`](../Phi44Eps/Proofs/Main/TheoremH/Main.lean#L30) |
| Lemma 19.2: The constant $\gamma_2$ | [`UpperConstant.partSingle`](../Phi44Eps/Statements/S19/ConstantStatements.lean#L33)<br>[`UpperConstant.partLog`](../Phi44Eps/Statements/S19/ConstantStatements.lean#L41)<br>[`UpperConstant.partValue`](../Phi44Eps/Statements/S19/ConstantStatements.lean#L52) | [`upperConstantSingle`](../Phi44Eps/Proofs/S19/Constant/Single.lean#L150)<br>[`upperConstantLog`](../Phi44Eps/Proofs/S19/Constant/Log.lean#L224)<br>[`upperConstantValue`](../Phi44Eps/Proofs/S19/Constant/Value.lean#L23) |
| Lemma 19.3: Transport of a covariance | [`CovarianceTransport`](../Phi44Eps/Statements/S19/TransportStatements.lean#L40) | [`covarianceTransport`](../Phi44Eps/Proofs/S19/Transport/Main.lean#L28) |
| Proposition 19.4: One block | [`BlockVariance`](../Phi44Eps/Statements/S19/BlockStatements.lean#L63) | [`blockVariance`](../Phi44Eps/Proofs/S19/Block/Variance.lean#L171) |
| Lemma 19.5: Kernels of a block | [`BlockKernels.partSymbols`](../Phi44Eps/Statements/S19/KernelStatements.lean#L63)<br>[`BlockKernels.partSums`](../Phi44Eps/Statements/S19/KernelStatements.lean#L75)<br>[`BlockKernels.partMoments`](../Phi44Eps/Statements/S19/KernelStatements.lean#L83) | [`blockKernelsSymbols`](../Phi44Eps/Proofs/S19/Kernels/Sigma.lean#L318)<br>[`blockKernelsSums`](../Phi44Eps/Proofs/S19/Kernels/Sums.lean#L370)<br>[`blockKernelsMoments`](../Phi44Eps/Proofs/S19/Kernels/Moments.lean#L404) |
| Lemma 19.6: Reduction to a Gaussian field | [`GaussianReduction`](../Phi44Eps/Statements/S19/BlockStatements.lean#L40) | [`gaussianReduction`](../Phi44Eps/Proofs/S19/Gauss/Main.lean#L146) |
| Lemma 19.7: The variance to second order | [`SecondOrderVariance`](../Phi44Eps/Statements/S19/BlockStatements.lean#L54) | [`secondOrderVariance`](../Phi44Eps/Proofs/S19/Chaos/Main.lean#L173) |
| Lemma 19.8: Second moment of the transported vector | [`TransportedMoment`](../Phi44Eps/Statements/S19/BlockStatements.lean#L140) | [`transportedMoment`](../Phi44Eps/Proofs/S19/Block/Moment.lean#L116) |

## Section 20

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Proposition 20.1: Lower bound for the exponent | [`ExponentLowerBound.partBound`](../Phi44Eps/Statements/S20/BlockStatement.lean#L95)<br>[`ExponentLowerBound.partExponent`](../Phi44Eps/Statements/S20/BlockStatement.lean#L104) | [`exponentLowerBoundBound`](../Phi44Eps/Proofs/Closed/ProofsExponentLowerBoundBound.lean#L16)<br>[`exponentLowerBoundExponent`](../Phi44Eps/Proofs/Main/TheoremH/Main.lean#L34) |
| Lemma 20.2: The gradient along the chain | [`LowerChain.partGradient`](../Phi44Eps/Statements/S20/ChainStatements.lean#L38)<br>[`LowerChain.partSmoothing`](../Phi44Eps/Statements/S20/ChainStatements.lean#L55) | [`lowerChainGradient`](../Phi44Eps/Proofs/S20/Chain/Gradient.lean#L174)<br>[`lowerChainSmoothing`](../Phi44Eps/Proofs/S20/Chain/Smoothing.lean#L62) |
| Definition 20.3: Admissible functions | [`LowerBlock.IsAdmissible`](../Phi44Eps/Defs/S20/Trial.lean#L142) | – |
| Proposition 20.4: One block | [`LowerBlockStep`](../Phi44Eps/Statements/S20/BlockStatement.lean#L48)<br>[`LowerBlockStep.partEnergy`](../Phi44Eps/Statements/S20/BlockStatement.lean#L56)<br>[`LowerBlockStep.partWeight`](../Phi44Eps/Statements/S20/BlockStatement.lean#L63)<br>[`LowerBlockStep.partSlow`](../Phi44Eps/Statements/S20/BlockStatement.lean#L70)<br>[`LowerBlockStep.partSpread`](../Phi44Eps/Statements/S20/BlockStatement.lean#L76)<br>[`LowerBlockStep.partAdded`](../Phi44Eps/Statements/S20/BlockStatement.lean#L82) | [`lowerBlockStep`](../Phi44Eps/Proofs/Closed/ProofsLowerBlockStep.lean#L21)<br>[`lowerBlockStepEnergy`](../Phi44Eps/Proofs/Closed/ProofsLowerBlockStepEnergy.lean#L21)<br>[`lowerBlockStepWeight`](../Phi44Eps/Proofs/Closed/ProofsLowerBlockStepWeight.lean#L21)<br>[`lowerBlockStepSlow`](../Phi44Eps/Proofs/Closed/ProofsLowerBlockStepSlow.lean#L21)<br>[`lowerBlockStepSpread`](../Phi44Eps/Proofs/Closed/ProofsLowerBlockStepSpread.lean#L21)<br>[`lowerBlockStepAdded`](../Phi44Eps/Proofs/Closed/ProofsLowerBlockStepAdded.lean#L21) |
| Lemma 20.5: Kernels | [`LowerKernels`](../Phi44Eps/Statements/S20/KernelStatements.lean#L65) | [`lowerKernels`](../Phi44Eps/Proofs/S20/Kernels/Lower.lean#L137) |
| Lemma 20.6: Weights | [`LowerWeights.partTruncated`](../Phi44Eps/Statements/S20/WeightStatements.lean#L81)<br>[`LowerWeights.partTransfer`](../Phi44Eps/Statements/S20/WeightStatements.lean#L92) | [`lowerWeightsTruncated`](../Phi44Eps/Proofs/S20/Weights/Truncated.lean#L148)<br>[`lowerWeightsTransfer`](../Phi44Eps/Proofs/S20/Weights/Covariance.lean#L136) |
| Lemma 20.7: Response of the square | [`LowerResponse`](../Phi44Eps/Statements/S20/ChainStatements.lean#L173) | [`lowerResponse`](../Phi44Eps/Proofs/Closed/ProofsLowerResponse.lean#L16) |
| Lemma 20.8: The gain | [`LowerGain`](../Phi44Eps/Statements/S20/GainStatements.lean#L171) | [`lowerGain`](../Phi44Eps/Proofs/Closed/ProofsLowerGain.lean#L19) |
| Lemma 20.9: Comparison with the free chain | [`LowerFreeComparison`](../Phi44Eps/Statements/S20/GainStatements.lean#L71) | [`lowerFreeComparison`](../Phi44Eps/Proofs/S20/Free/Main.lean#L209) |
| Lemma 20.10: The square | [`LowerSquare`](../Phi44Eps/Statements/S20/GainStatements.lean#L88) | [`lowerSquare`](../Phi44Eps/Proofs/Closed/ProofsLowerSquare.lean#L16) |
| Lemma 20.11: The response to a long wave | [`LowerMixed`](../Phi44Eps/Statements/S20/GainStatements.lean#L127) | [`lowerMixed`](../Phi44Eps/Proofs/Closed/ProofsLowerMixed.lean#L17) |
| Lemma 20.12: The constants | [`LowerConstants.partFirst`](../Phi44Eps/Statements/S20/GainStatements.lean#L159)<br>[`LowerConstants.partSecond`](../Phi44Eps/Statements/S20/GainStatements.lean#L163) | [`lowerConstantsFirst`](../Phi44Eps/Proofs/Closed/ProofsLowerConstantsFirst.lean#L16)<br>[`lowerConstantsSecond`](../Phi44Eps/Proofs/Closed/ProofsLowerConstantsSecond.lean#L16) |
| Lemma 20.13: Fluctuations of the cubic function | [`LowerFluctuation`](../Phi44Eps/Statements/S20/ChainStatements.lean#L200) | [`lowerFluctuation`](../Phi44Eps/Proofs/Closed/ProofsLowerFluctuation.lean#L16) |
| Lemma 20.14: Derivatives in the coarse field | [`LowerDerivatives.partCubic`](../Phi44Eps/Statements/S20/DerivativeStatements.lean#L34)<br>[`LowerDerivatives.partCoefficient`](../Phi44Eps/Statements/S20/DerivativeStatements.lean#L44) | [`lowerDerivativesCubic`](../Phi44Eps/Proofs/Closed/ProofsLowerDerivativesCubic.lean#L18)<br>[`lowerDerivativesCoefficient`](../Phi44Eps/Proofs/Closed/ProofsLowerDerivativesCoefficient.lean#L18) |

## Appendix A

| In the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem A.1: The exponents of the heat-bath dynamics | [`HeatBathExponents`](../Phi44Eps/Statements/P1b/HeatBathExponentStmt.lean#L29) | [`heatBathExponents`](../Phi44Eps/Proofs/Main/TheoremA1/Main.lean#L34) |
| Lemma A.2: The response of the heat-bath dynamics | [`HeatBathResponse.partConditioning`](../Phi44Eps/Statements/S18A/HeatBathStatements.lean#L32)<br>[`HeatBathResponse.partSchur`](../Phi44Eps/Statements/S18A/HeatBathStatements.lean#L41)<br>[`HeatBathResponse.partCriticalLimit`](../Phi44Eps/Statements/S18A/HeatBathStatements.lean#L54) | [`heatBathResponseConditioning`](../Phi44Eps/Proofs/S18A/HeatBath/Conditioning.lean#L45)<br>[`heatBathResponseSchur`](../Phi44Eps/Proofs/S18A/HeatBath/Schur.lean#L117)<br>[`heatBathResponseCriticalLimit`](../Phi44Eps/Proofs/S18A/HeatBath/CriticalLimit.lean#L156) |
| Lemma A.3: From the observation to the Ising spins | [`ObservationToIsing`](../Phi44Eps/Statements/S18A/HeatBathStatements.lean#L68) | [`observationToIsing`](../Phi44Eps/Proofs/S18A/ToIsing/Main.lean#L39) |
