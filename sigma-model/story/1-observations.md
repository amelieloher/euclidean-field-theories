# Step 1. Observe the spins

[Overview](../README.md) · [Step 2 →](2-coefficients.md)

**In the argument** the spins at a larger length are the same model with less stiffness. Here is the precise version.

![Averages of spins](../figures/blocks.gif)

*Averages of the spins over larger and larger squares, as colors and as vectors in the unit ball.*

## One observation

Cut the torus into squares of side $L$. In each square take a smooth weighted average of the spins, and keep its direction $u$. If the average is short, then its direction says little, and one takes for $u$ one of the spins of the square, chosen at random. Then choose a new spin $v$ near $u$, at random, with a density proportional to

$$e^{b\langle u,v\rangle} .$$

The number $b$ is the stiffness at this length. Different squares are treated independently. The new spins live on a torus which is smaller by the factor $L$. Then repeat the step, with the next stiffness. This procedure comes from the work of OpenAI on three and four components.

Why does one add noise? If one knows the new spins $v$, then the old spins in each square are held near $v$ by the factor $e^{b\langle u,v\rangle}$. In the Gaussian approximation the old spins, given the new ones, have a mass. Their correlations decay exponentially over a few squares of side $L$. So each step is a local computation.

## The density keeps its form

After one step the energy of the new spins is not the energy of the model. It contains infinitely many terms. The paper shows that the density is always the exponential of minus an energy, times a sum over disjoint sets, which carry the places where neighboring spins have a large angle. The energy consists of

- a quadratic main term with the new stiffness,
- polynomials of degree at most six in local coordinates, with coefficients that decay exponentially with the distance,
- a small smooth remainder.

The terms of order four shrink. A slope of one unit in the new spins is a slope of $1/L$ in the old ones. The fourth power gives $L^{-4}$, and there are $L^2$ sites in a square. So one expects that a term of order four is multiplied by about $L^{-2}$ in each step, and the paper proves a bound of this kind. New terms are created all the time, but they have the size which belongs to the present stiffness.

A place with a large angle costs energy. After each step, such a place still costs at least a fixed multiple of the stiffness times the square of the angle from which on it is called large. So these places have a small weight, and they can be summed over all their positions.

## What it gives

The law of the observed spins is under control at every length up to a small fraction of $r_\beta$. It is described by one number, the stiffness, and small corrections. The stiffness is computed in [Step 2](2-coefficients.md).

This part of the proof does not use the Helffer–Sjöstrand operator. But the observed spins are used in all later steps, since they tell which part of a motion can be seen at a given length.

## Where to read more

- First paper: Sections 4 to 6.
- Lean: [`Statements/Obs`](../lean/SigmaModel/Statements/Obs), [`Statements/Exp`](../lean/SigmaModel/Statements/Exp), [`Statements/Step`](../lean/SigmaModel/Statements/Step).

---

[Overview](../README.md) · [Step 2 →](2-coefficients.md)
