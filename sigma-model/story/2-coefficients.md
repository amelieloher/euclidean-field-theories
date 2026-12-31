# Step 2. The two coefficients

[Overview](../README.md) · [← Step 1](1-observations.md) · [Step 3 →](3-rotations.md)

**In the argument** the stiffness changes by $-\frac{n-2}{2\pi}$ in each factor $e$ of the length, because the sphere is curved. Here is how one proves this, together with the next term.

## The result

Let $b_j$ be the stiffness after $j$ observations. Then

$$b_{j+1}-b_j=-\gamma-\frac{\gamma}{2\pi b_j}+\text{small errors} ,\qquad\gamma=\frac{(n-2)\log L}{2\pi} .$$

The errors can be summed over all steps. This is Theorem B of the first paper, and it gives $b_j=B(L^j)+O(1)$.

## Why two terms

Put $\Phi(b)=2\pi b-\log b$. In one step the first term lowers $2\pi b$ by $2\pi\gamma=(n-2)\log L$. The logarithm changes by $\gamma/b$ in the other direction, and the second term cancels exactly this. So $\Phi(b_j)$ decreases by $(n-2)\log L$ in every step, up to errors which can be summed.

Without the second term the errors would be of order $1/b_j$. Their sum over all steps is of order $\log\beta$. This would change $r_\beta$ by a power of $\beta$. So the first term gives the exponential in

$$r_\beta=\beta^{-\frac1{n-2}}\exp\Big(\frac{2\pi\beta}{n-2}\Big) ,$$

and the second term gives the power in front of it.

## What is hard

The step has many details: the weights of the averages, the noise, the side $L$. The coefficients $\gamma$ and $\frac\gamma{2\pi}$ must come out exactly, for every $n$, whatever these details are. A direct computation of the integrals would be hopeless.

## What the paper does

The idea is again due to OpenAI. An observation is a probability measure, so its integral is one. Therefore the partition function of the model on a torus is the same before and after any number of observations. One computes it in both ways.

Take two tori, of sides $s$ and $2s$, and the combination

$$4\log Z(s)-\log Z(2s) .$$

The terms proportional to the area cancel. What remains is $\frac{3(n-1)}2\log b$, and an expansion in powers of $1/b$. One computes it once with the spins of the lattice, where it is a computation with the Green function of the lattice Laplacian, and once after $j$ steps, where the torus is small. Both computations give the same number, so the coefficients of $1/b$ and $1/b^2$ can be compared. The first comparison gives the sum of the first terms in the changes of the stiffness. The second one gives the sum of the second terms, after a correction by the square of the first coefficient. If one divides by $j$ and lets $j$ grow, then the details of the step disappear, and the two limits are $-\gamma$ and $-\frac\gamma{2\pi}$.

## Where to read more

- First paper: Section 7, and the paragraph "Two periods" in Section 2.
- Lean: [`Statements/Drift`](../lean/SigmaModel/Statements/Drift), [`Statements/Stiff`](../lean/SigmaModel/Statements/Stiff).

---

[Overview](../README.md) · [← Step 1](1-observations.md) · [Step 3 →](3-rotations.md)
