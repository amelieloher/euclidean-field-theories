# Step 7. One stationary height

[Overview](../README.md) · [← Step 6](6-strong.md) · [Step 8 →](8-critical.md)

At strong coupling the interface forgets where it started, if its first height grows more slowly than linearly at infinity. This is Theorem C of the second paper. It is a statement about the limits of the rescaled interface. For every mean slope there is a stationary height, so without the condition on the growth it would be wrong.

![Two solutions with the same noise](../figures/forget.gif)

*A simulation of two interfaces with the same noise and with different initial heights, at strong coupling on a torus. Left: the first starts flat. Middle: the second starts rough. Both are smoothed a little for the picture. Right: their difference without smoothing, up to a constant. It becomes nearly constant on large tiles, and the tiles merge until one is left.*

## The limit

Subtract from the height its mean growth, which is linear in time, and its value at one point at the time zero. Rescale the time by $T$, the height by $A(T)$ and the length by $\mathsf r(T)$, and let $T\to\infty$ along a subsequence, on tori which are much larger than $\mathsf r(T)$. The sum over paths becomes a maximum, and the limit satisfies

$$h_t(y)=\max_x\big\lbrace h_s(x)+\mathcal L_{s,t}(x,y)\big\rbrace .$$

Here $\mathcal L_{s,t}(x,y)$ is the best gain of a path from $x$ to $y$, minus its cost.

Start with two heights at a time in the distant past. For each point today there is an optimal path into the past, for each of the two. If the two paths meet, then one can exchange the pieces after the meeting point: both pieces are optimal from there to today.

## The exchange

Take two points $Q_1,Q_2$ today, and two starting points $P_1,P_2$. Suppose that the optimal paths from $P_1$ to $Q_1$ and from $P_2$ to $Q_2$ meet, and that this also holds with $Q_1$ and $Q_2$ exchanged. Swap the paths after the meeting point. This gives two inequalities, and together they say that

$$\mathcal L(P_1,Q_1)-\mathcal L(P_1,Q_2)=\mathcal L(P_2,Q_1)-\mathcal L(P_2,Q_2) .$$

So the difference of the heights at $Q_1$ and $Q_2$ does not depend on the starting point. The paper proves this for all starting points in a large cone at once. If the initial height grows more slowly than linearly, then the optimal starting points lie in this cone, because a path which comes from farther away costs too much. Hence the difference does not depend on the initial height.

## Why paths meet

On a line, two paths which change their order must cross. In the plane they have room to avoid each other. The paper shows that they meet nevertheless.

**A region which attracts.** With a small probability there is a region of space and time with an exceptionally large gain $z$. An optimal path which comes from far away and passes nearby will make a detour through it, or it has found another region which is almost as good.

**Two such regions are much rarer than one.** Two disjoint paths which both have a gain of almost $z$ need two independent pieces of luck. By an inequality of van den Berg, Kesten and Reimer, the probability is at most about the square of that for one. So if there is a region with gain $z$, then with high probability there are no two disjoint paths of this kind, and two optimal paths which come from far away must meet.

For this comparison the probability must not drop too fast between $0.98z$ and $z$. This is true for many $z$, because it is at least $e^{-Cz^2}$.

**Many scales.** At each scale of time there is a fixed probability that this happens. The noise in disjoint intervals of time is independent, and the paper bounds the influence of the other scales. So the probability that the paths do not meet decays exponentially in the number of scales.

## Where to read more

- Second paper: Section 3 for a sketch, Section 8 for the limits, Section 9 for the meetings, Section 10 for the uniqueness.
- Lean: [`Strong/TheoremC.lean`](../lean/KPZ/Statements/Strong/TheoremC.lean), and the folder [`Sec11`](../lean/KPZ/Statements/Sec11).

---

[Overview](../README.md) · [← Step 6](6-strong.md) · [Step 8 →](8-critical.md)
