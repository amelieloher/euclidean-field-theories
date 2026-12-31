# Step 5. The mass

[Overview](../README.md) · [← Step 4](4-mobility.md) · [Step 6 →](6-space-time.md)

**In the argument** squares of side $r_\beta$ turn independently. But why?

## What is hard

Close to the length $r_\beta$ the stiffness is of order one. This is not large, and no expansion works any more. A model with a stiffness of order one could still be ordered over long distances.

## A rotation is a commutator

For $n\geq3$ there are at least three planes of rotation, and each infinitesimal rotation is a commutator of two others: turn a little around one horizontal axis and then around the other, then undo both turns in the same order, and what remains is, to leading order, a turn around the vertical axis. For $n=2$ there is only one plane, and this argument fails, as it must.

In terms of the cost of [Step 3](3-rotations.md) this means the following. Take the wedge product of two rotations of the square. It is a two-form, and its divergence contains the commutator, that is, the third rotation. So the third rotation can be removed, at the price of some other terms. These terms contain the differences of a weight function, which one can choose. With a logarithmic weight they are smaller by a logarithm. The result is, for $\ell\geq r_\beta$ and on the tori which are used,

$$\text{expected cost of a square of side }\ell\le\frac{C}{\beta\big(1+\log(\ell/r_\beta)\big)} .$$

In general there is one more factor, which measures the costs of the smaller squares, and the paper controls it separately.

So beyond $r_\beta$ the cost keeps decreasing. This is slower than before, but it is enough to get any fixed small number. The operator is used here once more.

## From a small cost to decay

Fix the spins on the lines of a coarse grid. This idea comes from OpenAI. Given these spins, the insides of the cells are independent. Now give each corner of the grid a random rotation, and turn the spins on the lines by rotations which interpolate between the corners. Since the cost of rotations is small, a change of one corner rarely changes the density of the spins on the grid by much. So the rotations at the corners interact only weakly. A half turn of a group of corners changes the sign of a correlation, so the correlation vanishes unless a chain of rare interactions joins the two spins. One sums over these chains and gets exponential decay at the length $r_\beta$.

## All observables

It remains to compare a single spin with all other observables. The paper uses a theorem of the type of Lee and Yang: in a magnetic field of a fixed direction, the partition function has only imaginary zeros. A more general form of this theorem bounds the covariance of two polynomials in distant spins by correlations of single spins, up to a constant which depends on the polynomials. So no observable has a longer range than a spin.

In the other direction one needs a rotation invariant observable which decays slowly. A smooth function of the distance between the mean directions of two separated squares does this.

The last part of the theorem compares a torus, a few correlation lengths wide, with the plane. For this one must also know that there are not too many slowly decaying observables. The paper counts them. For this it compares the partition functions of a rectangle and of a shifted rectangle of the same area, by describing them with two grids which are at an angle to each other.

## Where to read more

- First paper: Sections 14 to 16, with an overview in Section 3.
- Lean: [`Statements/Screen`](../lean/SigmaModel/Statements/Screen), [`Statements/Mass`](../lean/SigmaModel/Statements/Mass), [`Statements/Count`](../lean/SigmaModel/Statements/Count).

---

[Overview](../README.md) · [← Step 4](4-mobility.md) · [Step 6 →](6-space-time.md)
