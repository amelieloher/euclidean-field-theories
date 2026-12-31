# Differences from the papers

[The Lean library](../README.md) · [Correspondence with the papers](correspondence.md)

This page compares the main theorems of the two papers with their formal statements in the challenge files, for the [first paper](../Comparator/Stiffness/Challenge.lean) and for the [second](../Comparator/Relaxation/Challenge.lean). The same statements are in [`Main.lean`](../SigmaModel/Statements/Main.lean) and [`Main2.lean`](../SigmaModel/Statements/Main2.lean).

## In all theorems

- *Sufficiently large* is written out with quantifiers. The sides of all tori are at least three.
- $B(r)$ is any number which satisfies the predicate `IsRemaining`, that is, the equation of the paper with $B\geq\frac1{2\pi}$. There is at most one such number. It exists as long as $\log r$ is at most the difference between the values of $\frac{2\pi b-\log b}{n-2}$ at $b=\beta$ and at $b=\frac1{2\pi}$.
- The theorems about the plane hold for every limit of tori.

## The first paper

**Theorem A.** The limit measure, the pressure and the three masses are obtained from the theorem, together with the properties which characterize them.

**Theorem B.** The constants are chosen in this order: the side $L$; the sequences of the construction, with a constant $C_L$; the two parameters $P$ and $D$ of the observation; and then the threshold for $\beta$ and the constant $C$ of the error. So in parts (ii) and (iii) the constant may depend on $P$ and $D$, where the paper writes $O_L$. That different thresholds give the same stiffness is a separate theorem, `IsStrength.unique`. The simpler form `TheoremBLight` replaces the definition of an available sequence by an exponential estimate for the sums which define the stiffness.

**Theorem C.** The supremum over the observations is bounded by a measurable function. The strength of an observation is given by the weight $\beta/h^2$, so that $h=\infty$ is the weight zero. The cost is an infimum. That it is attained for finite $h$ is a separate statement.

**Theorem D.** The response and the mobility are infima. That the response is given by the inverse of the operator is the separate theorem [`ResponseDual`](../SigmaModel/Statements/Model/ResponseDual.lean).

**Theorem E.** The spectral gaps have values in $\lbrack0,\infty\rbrack$. The theorem holds for tori of side at least $ar_\beta$ and for every limit in the plane.

**Theorem F.** The correlations in time are defined by the semigroup of the dynamics, on the plane and on tori. That the sums and integrals converge is part of the statement.

**Theorem G.** The theorem also says that the stationary process exists on every torus, and it contains the rates of the convergence. *As* $r\to\infty$ *and* $B(r)\to\infty$ is: for each test function and each error there is one threshold, which does not depend on the temperature, on the torus or on the realization. The convergence is stated for the field multiplied by a cutoff function, for every cutoff. The convergence in the local topology of distributions is the separate theorem [`FieldLocalConvergence`](../SigmaModel/Statements/FieldLocal/Convergence.lean).

## The second paper

**Theorem A.** As for Theorem E above.

**Theorem B.** The first clause says that the operator can be inverted on gradients, in exactly one way. The distance enters as: for every integer which is at most the distance.

**Theorem C.** As for Theorem F above.

## Where the proof is a different one

For these results Lean proves the printed statement by another argument.

| Result | In the paper | In Lean |
|---|---|---|
| second paper, the lemma which joins two fields by spheres for three components | one path of fields | another path, with bounded energy on unit disks |
| second paper, upper bounds in Theorem B | a local approximation by a form | estimates for the heat flow with weights. The local approximation is proved as well |
| second paper, entropy in rings | averages over positions, with a term for the corners | rings at fixed radii, without corners |
| first paper, lower bound for the pressure of the bulk | tangent tiles | two sizes of squares, and monotonicity |
| first paper, inverse of the lifted operator | an integral over time | a finite series |
| first paper, the process on a torus | taken from the literature | constructed from polynomial heat flows |
