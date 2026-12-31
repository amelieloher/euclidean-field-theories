module

public import YMFlow.Defs.Flow
public import YMFlow.Defs.Admissible

/-!
# What is taken from the construction: `Construction N ε`

The two axioms of Section 2 (sections/02-construction.tex:16-32 and 88-95), and the sentence of
sections/02-construction.tex:73 that Wilson's energy is admissible. Two differences from the paper:

* The bound `1/4` of (e.rough) is replaced by a tolerance `ε ∈ (0, 1/4]`; `ε = 1/4` is the paper's
  case, and a smaller `ε` is a stronger assumption. The direct proof of Theorem M1
  (the working note for M1) uses `ε = min(1/4, η/6)`; Theorem A uses `ε = 1/4`.
* In part (iii) of Axiom a.average the paper says "real analytic"; here the function near flat fields
  is infinitely differentiable on an open set of fields, with bounds on its derivatives of every
  order.

The Core proves the paper's results from one term of this structure; the Bridge is to construct a term
for every `N ≥ 2` and `0 < ε ≤ 1/4` from OpenAI's construction.

Order of the quantifiers. Every field is chosen once, before `n`, `L`, `β`, `m` and before every
constant of the Core's statements. The numbers `β_m`, the energies and their data `τ`, `W`, `E` are
not fields: they are chosen inside the field `step`, for each `n`, `L'` and `β`. All fields may depend
on `N` and `ε`; the paper's "depending only on `N`" becomes "depending only on `N` and `ε`".
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

/-- The facts taken from the construction of four-dimensional Yang–Mills theory, for the gauge group
`SU(N)` and the drift tolerance `ε`: the constants and the functions `Q` of the block average, with the
properties of Axiom a.average; the constants of Definition d.admissible; Wilson's energy is admissible;
and Axiom a.step (sections/02-construction.tex:16-32, 70-73, 79-95). -/
structure Construction (N : ℕ) (ε : ℝ) where
  /-- "For $N\ge2$" (sections/01-results.tex:4). -/
  two_le_N : 2 ≤ N
  /-- The tolerance `ε` in place of `1/4` in (e.rough), `0 < ε ≤ 1/4`. -/
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 4

  /- ### Axiom a.average (sections/02-construction.tex:16-32) -/

  /-- "There are an odd integer $b\ge3$, a number~$R_0$, and measurable functions $Q_e$ with values
  in~$\SU$, all depending only on~$N$, such that the following holds on every torus whose side is a
  multiple of~$b$" (sections/02-construction.tex:18). -/
  b : ℕ
  b_odd : Odd b
  three_le_b : 3 ≤ b
  /-- The radius `R₀` (sections/02-construction.tex:18); a natural number suffices for lattice distances. -/
  R₀ : ℕ
  /-- "an integer $r\ge4$ which depends only on~$N$" (sections/02-construction.tex:30). -/
  r : ℕ
  four_le_r : 4 ≤ r
  /-- The functions `Q_e(U, ω)`, all coarse links at once, on every pair of tori of sides
  `Lf = b Lc` (sections/02-construction.tex:18). -/
  Q : QFun N b
  /-- "measurable functions $Q_e$" (sections/02-construction.tex:18). -/
  Q_meas : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
    Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q h p.1 p.2
  /-- (i) "The value $Q_e(U,\omega)$ depends only on the links of $U$ and on the variables~$\omega_z$
  within distance $R_0b$ of the link~$e$" (sections/02-construction.tex:20). Distances in the fine torus; the
  coarse point or link `z` sits at `b z`. -/
  Q_local : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (e : Link (Torus Lc))
    (U U' : Field (Torus Lf) (SU N)) (ω ω' : Ω Lc),
    (∀ f, ldist f (coarsePos h e) ≤ R₀ * b → U f = U' f) →
    (∀ z : Site Lc, pdist (coarsePt h z.base) (coarsePt h e.1) ≤ R₀ * b → ω z = ω' z) →
    Q h U ω e = Q h U' ω' e
  /-- (ii) "Suppose that $U$ is changed by a gauge transformation~$g$ ... Then the law of the field
  $Q(U,\omega)$ is changed by the gauge transformation $y\mapsto g(by)$" (sections/02-construction.tex:22). -/
  Q_gauge : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (g : Gauge (Torus Lf) N)
    (U : Field (Torus Lf) (SU N)),
    (omegaLaw Lc).map (fun ω => Q h (gaugeAct g U) ω) =
      (omegaLaw Lc).map (fun ω => gaugeAct (fun y => g (coarsePt h y)) (Q h U ω))
  /-- (ii) "or by a translation, a reflection or a permutation of the coordinates which maps the
  points of the coarse torus to themselves. Then the law of the field $Q(U,\omega)$ is changed ... by
  the same symmetry" (sections/02-construction.tex:22). These symmetries are the lifts of the symmetries of
  the coarse torus. -/
  Q_sym : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (Θ : Sym (Torus Lc))
    (U : Field (Torus Lf) (SU N)),
    (omegaLaw Lc).map (fun ω => Q h ((Θ.lift h).pull U) ω) =
      (omegaLaw Lc).map (fun ω => Θ.pull (Q h U ω))
  /-- (iii) "There is $\delta_0>0$, depending only on~$N$" (sections/02-construction.tex:24). -/
  δ₀ : ℝ
  δ₀_pos : 0 < δ₀
  /-- (iii) "This function is the same for all tori: it is the translate of one function of the
  fields on~$\Z^4$" (sections/02-construction.tex:24): one function `q i` for each direction `i`, the value at
  the link `(0,i)`. -/
  q : Dir → Field ℤ (SU N) → SU N
  /-- `q i` depends only on the links within distance `R₀ b` of `(0,i)` (sections/02-construction.tex:20). -/
  q_local : ∀ i, DependsOn (q i) {f | ldist f ((0 : Pt ℤ), i) ≤ R₀ * b}
  /-- (iii) "on the set of fields with $|U(p)|\le\delta_0$ for every plaquette $p$ within distance
  $R_0b$ of~$e$, the value $Q_e(U,\omega)$ does not depend on~$\omega$. ... it is the translate of one
  function of the fields on~$\Z^4$, evaluated at the periodic extension of~$U$"
  (sections/02-construction.tex:24). The translate by `b y` of the periodic extension is read at `(0,i)`. -/
  Q_flat : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU N)) (ω : Ω Lc)
    (e : Link (Torus Lc)),
    (∀ p ∈ plaqNear (coarsePos h e) (R₀ * b), absSU (hol U p) ≤ δ₀) →
    Q h U ω e = q e.2 (translate (coarseZ b (liftPt e.1)) (periodic Lf U))
  /-- (iii) "It is a real analytic function of~$U$ there" (sections/02-construction.tex:24), weakened to
  infinitely differentiable: on the open set of fields with `|U(p)| < δ₁` for the plaquettes
  within distance `R₀ b` of `(0,i)`, for some `δ₁ > δ₀`, `q i` is `C^∞` in the exponential chart
  `a ↦ q i (exp(a) U)` at every point, in the matrix entries. -/
  q_smooth : ∃ δ₁ : ℝ, δ₀ < δ₁ ∧ ∀ (i : Dir) (U : Field ℤ (SU N)),
    (∀ p ∈ plaqNear ((0 : Pt ℤ), i) (R₀ * b), absSU (hol U p) < δ₁) →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (q i) (ballLinks (R₀ * b)) U) 0
  /-- (iii) "each of its derivatives is bounded by a constant which depends only on $N$ and the
  order" (sections/02-construction.tex:24). -/
  Cq : ℕ → ℝ
  q_bound : ∀ (i : Dir) (U : Field ℤ (SU N)),
    (∀ p ∈ plaqNear ((0 : Pt ℤ), i) (R₀ * b), absSU (hol U p) ≤ δ₀) →
    ∀ k : ℕ, ‖iteratedFDeriv ℝ k (chartSU (q i) (ballLinks (R₀ * b)) U) 0‖ ≤ Cq k
  /-- (iv) "At the flat field, $Q_e(1,\omega)=1$" (sections/02-construction.tex:26). -/
  Q_one : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (ω : Ω Lc), Q h 1 ω = 1
  /-- (iv) "$\psi(y)$ is a linear function of the variables of~$A$ within distance $R_0b$ of~$by$"
  (sections/02-construction.tex:26): one real kernel, `ψ_A(y) = ∑_f ψ(f) A_{f+by}` (`psiMap`). -/
  ψ : Link ℤ → ℝ
  /-- (iv) "For a field $A$ with values in the Lie algebra, the derivative of $Q_e(\exp(tA),\omega)$
  at $t=0$ is $(TA+\nabla\psi)_e$" (sections/02-construction.tex:26), on `ℤ⁴` at the link `(0,i)`, in the
  matrix entries. -/
  q_deriv : ∀ (i : Dir) (A : Field ℤ (Lie N)),
    HasDerivAt (fun t : ℝ => fun s u : Fin N =>
        ((q i (expField (t • A)) : Matrix (Fin N) (Fin N) ℂ) s u))
      (fun s u => (Tbar b r R₀ ψ A ((0 : Pt ℤ), i)).mat s u) 0
  /-- (iv) "If $A=\nabla\phi$, the derivative is the gradient of the function $y\mapsto\phi(by)$"
  (sections/02-construction.tex:30). -/
  Tbar_grad : ∀ φ : Pt ℤ → Lie N, Tbar b r R₀ ψ (grad φ) = grad fun y => φ (coarseZ b y)

  /- ### Axiom a.step (sections/02-construction.tex:79-95) -/

  /-- "let $\beta_*\ge3$ and $L_0\in4\mathbb N$ be numbers which depend only on~$N$"
  (sections/02-construction.tex:81). -/
  βstar : ℝ
  three_le_βstar : 3 ≤ βstar
  L₀ : ℕ
  L₀_pos : 0 < L₀
  four_dvd_L₀ : 4 ∣ L₀
  /-- "Here $c$, $C$ and $C_j$ are positive constants which depend only on~$N$. They are fixed such
  that Axiom~\ref{a.step} below holds" (sections/02-construction.tex:70). -/
  c : ℝ
  C : ℝ
  Cj : ℕ → ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  Cj_pos : ∀ j, 0 < Cj j
  /-- "Wilson's energy $\beta\sum_p\rho(U(p))$ is admissible with coefficient~$\beta$, with $E=0$ and
  $S=H$" (sections/02-construction.tex:73), with the constants above, on every torus and for every
  `β ≥ 3`: there are admissible data with every `E_X = 0` whose function `W` has the value
  `∑_p ρ(U(p))` on that torus, so that `S = β ∑_p ρ(U(p))` is the energy up to the normalising
  constant. Only this value on the torus is fixed: the family `a_X` of the data is not required to be
  the six plaquette terms at the origin, and it may change with the side and with `β`. -/
  wilson : ∀ (L : ℕ+) (β : ℝ), 3 ≤ β →
    ∃ d : AdmissibleData N c C Cj L β (wilsonEnergy L β),
      (∀ X, d.E X = 0) ∧ ∀ U : Field (Torus L) (SU N), d.W.onTorus U = wilsonAction U
  /-- "for all $n$, $L$ and $\beta$ as above the numbers $\beta_1,\beta_2,\ldots$ can be chosen one
  after the other with the following property. If $U_{m+1}$ is defined, then its energy is
  admissible with the coefficient~$\beta_{m+1}$, and
  $|\beta_{m+1}-\beta_m+\kappa\log b|\le\frac14\,\kappa\log b$" (sections/02-construction.tex:90-93), with
  `ε` for `1/4`. The side is `L = bⁿ L'` with `L₀ ∣ L'`. The property at step `m+1` involves only
  `β_0, …, β_{m+1}`, so a whole sequence chosen at once is the same as a choice one after the
  other. -/
  step : ∀ (n : ℕ), 1 ≤ n → ∀ (L' : ℕ+), L₀ ∣ (L' : ℕ) → ∀ β : ℝ,
    hseq N b βstar n 0 / 2 ≤ β → β ≤ 2 * hseq N b βstar n 0 →
    ∃ βs : ℕ → ℝ, βs 0 = β ∧ ∀ (m : ℕ) (hm : Defined N b βstar n βs (m + 1)),
      (∃ H, IsEnergy (flowLaw b (by omega) βstar Q Q_meas n L' βs (m + 1) hm) H ∧
        IsAdmissible c C Cj (βs (m + 1)) H) ∧
      |βs (m + 1) - βs m + kappa N * Real.log b| ≤ ε * kappa N * Real.log b

end YMFlow
