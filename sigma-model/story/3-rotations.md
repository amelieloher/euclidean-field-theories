# Step 3. The cost of a rotation

[Overview](../README.md) · [← Step 2](2-coefficients.md) · [Step 4 →](4-mobility.md)

**In the argument** one forgets the part of a rotation which cannot be seen from outside. Here is the precise version. It is the central step of the first paper, and it is the place where the Helffer–Sjöstrand operator is coarse-grained.

![Two parts of a rotation](../figures/rotation.svg)

*Left and middle: a rotation is the sum of two parts. The first one moves the observed spin (black arrow), together with the spins around it. The second one turns the spins around the observed spin. Right: the part which is kept, if one goes down from a large square to smaller ones. At the ratio one all curves are tangent to the dashed line. So one takes many steps with a ratio close to one.*

## The definition

Let $Q$ be a square of side $r$, and fix all spins outside. Let $U_A(x)=Aq_x$ be the field of velocities which turns all spins in $Q$. The *cost* is

$$\mathcal K_Q\lbrack A,A\rbrack=\frac1{\vert Q\vert}\min_T\Big(\Vert U_A-\delta T\Vert^2+\frac\beta{h^2}\Vert T\Vert^2\Big) .$$

Here $T$ runs over two-forms, and $\delta T$ is their divergence with respect to the spins. If $F$ is a function of the spins, then $\delta T$ is orthogonal to $DF$. So subtracting $\delta T$ changes nothing for gradients, and gradients are what matters for covariances. The last term makes the problem local at the length $h$. In the induction below, $h$ is a little smaller than $r$, by a power of $B(r)$.

This is a variational problem of the kind known from homogenization. Every $T$ gives an upper bound. There is a dual problem, and every one-form gives a lower bound. If $T$ is the minimizer, then what is left of the rotation is

$$U_A-\delta T=\Big(1+\frac{h^2}\beta\delta\mathrm d\Big)^{-1}U_A .$$

On the whole torus it is the resolvent of the Helffer–Sjöstrand operator, applied to a rotation.

## Cutting a square does not help

If a square is divided into smaller squares, then the minimizers of the smaller squares can be added. So the cost of a large square is at most the average cost of the smaller ones, in the mean over the spins between them. In homogenization this *subadditivity* is the start of the proof that the coefficient converges.

Here it is not enough. The cost must decrease by the factor $B(r)/\beta$, and this decrease comes from the rotations and not from the cutting.

## What a gradient does not see

Let $e$ be the observed spin of the square, in the sense of [Step 1](1-observations.md). Split the rotation $A$ into the part which moves $e$ and the part which fixes $e$. The claim is that the second part can be written as $\delta T$, up to very small errors.

This is easy for a single spin. If a rotation fixes a spin, then its velocity there is zero. But $e$ is an average with noise, and a rotation which fixes $e$ need not fix any spin of the lattice. The paper *lifts* the rotation of the observed spins to a motion of the finer spins, by solving an equation in the law of the finer spins, given the observed ones. If the rotation fixes the observed spins, then the lift has almost no divergence. From this the paper constructs a two-form whose divergence is the lift, up to small errors, after one has averaged over the observations.

Now go down from the length $r$ to the lattice. At each length keep only the part of the rotation which moves the observed spin there. In a group of steps from a stiffness $B_k$ up to $B_l$, the mean fraction of the squared speed which is kept is

$$1-\frac{n-2}n\Big(1-\alpha^{\frac n{n-2}}\Big)=\alpha+O\big((1-\alpha)^2\big) ,\qquad\alpha=\frac{B_k}{B_l} ,$$

up to a random error. If $\alpha$ is close to one, then one keeps the ratio of the two stiffnesses. The paper takes groups of about $B_k^{2/3}$ steps, for which the sum of all errors is small. The product over all groups is $B(r)/\beta$ to leading order.

## The induction

The errors must be small compared with $B(r)/\beta$, which can be as small as one likes. An error of a fixed size at a fine level would spoil everything.

This is solved by an induction over the squares. Suppose that on all smaller squares the cost, in a mean of high order over the spins outside, is at most $2B/\beta$ with the stiffness $B$ of their size. Then a test function at a larger length is almost blind to rotations of the smaller squares as well, and each error gains the small factor of its own level. With this gain the errors can be summed. The result is that the cost of the large square, in the same mean, is at most $(1+CB(r)^{-1/4})B(r)/\beta$. This is less than $2B(r)/\beta$, and the induction goes on with the same constant. At the end the exponent $\frac14$ is improved to $\frac13$.

## Where to read more

- First paper: Sections 10 to 12. Section 2 has an overview.
- Lean: [`Statements/Lift`](../lean/SigmaModel/Statements/Lift), [`Statements/Pin`](../lean/SigmaModel/Statements/Pin), [`Statements/Cost`](../lean/SigmaModel/Statements/Cost).

---

[Overview](../README.md) · [← Step 2](2-coefficients.md) · [Step 4 →](4-mobility.md)
