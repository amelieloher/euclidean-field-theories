module

public import Phi44.Defs.S7.Energy

/-!
# Weights, brackets and admissible energies (paper, Section 7.2, lines 798–864)

* `AdmConstants`: the constants `ϱ, ϱ', γ, δ, Λ, Λ', ς, θ` of Definition 7.3 (line 801). They are chosen once (line 801): the
  statements quantify over them in the order of lines 803–805, each "for all sufficiently small (large) values depending on
  the constants before it" (`∀ᶠ … in 𝓝[>] 0`, `∀ᶠ … in atTop`), so that one choice serves all statements. The ratio `γ/δ` is
  chosen before `δ` (line 803); the statements write `γ = κ δ` with the ratio `κ`.
* `IsWeight w`: a function with values in `[0, 1]` (line 815).
* `env r w xs = ⟦w⟧_r(x_1, …, x_k) = ∑_x w(x) e^{-r ∑_i |x - x_i|}` and `envGrowth r w xs z = ⟦w⟧_r(x_1, …, x_k; z)`
  (lines 815–821); `env r 1` is `⟦1⟧_r`.
* `weightedLaplacian ϱ w = Δ_w`, the symmetric matrix with `⟨f, (-Δ_w) f⟩ = ∑_{x,y} w(x) e^{-ϱ|x-y|} (f(x) - f(y))²`
  (line 827; `weightedLaplacian_form` checks this).
* `CurvatureBounds γ δ Λ ϱ D w`: the two bounds `e.curv` (line 847), `D ≥ γ w + δ Δ_w` and `|D| ≤ Λ ⟦w⟧_ϱ`.
* `AdmBase`, `AdmAtField`, `IsAdmissible`: clause (i), clauses (ii)–(iv), and Definition 7.3 (`d.adm`, line 838).
-/

@[expose] public section

open scoped Matrix ContDiff

namespace Phi44

/-- The constants of Definition 7.3 (paper line 801): the rates `ϱ > ϱ' > 0`, `γ`, `δ`, `Λ`, `Λ'`, `ς` and the small mass
`θ` of Section 3 (line 398). The constants `c₀`, `ζ` of the multipliers (line 801) are not used by the definition. -/
structure AdmConstants where
  /-- The rate `ϱ` of `Δ_w` and of the bound on the curvature excess. -/
  ϱ : ℝ
  /-- The rate `ϱ'` of the other bounds. -/
  ϱ' : ℝ
  /-- The constant `γ` of the lower bound in `e.curv`. -/
  γ : ℝ
  /-- The constant `δ` of the weighted Laplacian in `e.curv`. -/
  δ : ℝ
  /-- The constant `Λ` of the upper bound in `e.curv`. -/
  Λ : ℝ
  /-- The constant `Λ'` of the change of the fourth derivative. -/
  Λ' : ℝ
  /-- The constant `ς` of the quartic bounds. -/
  ς : ℝ
  /-- The largest mass `θ ∈ (0, 1/2]` in clause (i). -/
  θ : ℝ

variable {N : ℕ} [NeZero N]

/-- A weight: a function on the torus with values in `[0, 1]` (paper line 815). -/
def IsWeight (w : TorusField N) : Prop := ∀ x, 0 ≤ w x ∧ w x ≤ 1

/-- The bracket `⟦w⟧_r(x_1, …, x_k) = ∑_x w(x) e^{-r ∑_i |x - x_i|}` (paper line 817). -/
noncomputable def env (r : ℝ) (w : TorusField N) {k : ℕ} (xs : Fin k → TorusSite N) : ℝ :=
  ∑ x, w x * Real.exp (-r * ∑ i, torusDist x (xs i))

/-- The bracket with a factor growing with the field `z`,
`⟦w⟧_r(x_1, …, x_k; z) = ∑_x w(x) e^{-r ∑_i |x - x_i|} ∑_u e^{-r|x-u| + |z(u)|}` (paper line 821). -/
noncomputable def envGrowth (r : ℝ) (w : TorusField N) {k : ℕ} (xs : Fin k → TorusSite N) (z : TorusField N) : ℝ :=
  ∑ x, w x * Real.exp (-r * ∑ i, torusDist x (xs i)) * ∑ u, Real.exp (-r * torusDist x u + |z u|)

/-- The weighted Laplacian `Δ_w` (paper line 827): the symmetric matrix with
`⟨f, (-Δ_w) f⟩ = ∑_{x,y} w(x) e^{-ϱ|x-y|} (f(x) - f(y))²`, i.e.
`Δ_w(x, y) = (w(x) + w(y)) e^{-ϱ|x-y|} - [x = y] ∑_z (w(x) + w(z)) e^{-ϱ|x-z|}`. -/
noncomputable def weightedLaplacian (ϱ : ℝ) (w : TorusField N) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y =>
    (w x + w y) * Real.exp (-ϱ * torusDist x y) -
      if x = y then ∑ z, (w x + w z) * Real.exp (-ϱ * torusDist x z) else 0

/-- The bounds `e.curv` (paper line 847) of a matrix `D` with the weight `w`: `D ≥ γ w + δ Δ_w` as forms (where `w` is the
diagonal matrix, line 825) and `|D(x, y)| ≤ Λ ⟦w⟧_ϱ(x, y)` for all sites. -/
def CurvatureBounds (γ δ Λ ϱ : ℝ) (D : Matrix (TorusSite N) (TorusSite N) ℝ) (w : TorusField N) : Prop :=
  FormLE (γ • Matrix.diagonal w + δ • weightedLaplacian ϱ w) D ∧ ∀ x y, |D x y| ≤ Λ * env ϱ w ![x, y]

variable (K : AdmConstants) (b : ℕ) [NeZero b]

/-- Clause (i) of Definition 7.3 (paper line 842), the base bounds, with given `ν ∈ [1/2, 2]` and `t ∈ (0, θ]`:
`|H''(0) - C_m⁻¹(ν, t)| ≤ ε ⟦1⟧_{ϱ'}`, `|∂⁴H(0)| ≤ ς²ε² ⟦1⟧_{ϱ'}` and `|∂⁵H(z)| ≤ ε³ ⟦1⟧_{ϱ'}(·; z)` for every `z`,
entry by entry, at level `m` of side `N`. -/
def AdmBase (m : ℕ) (N : ℕ) [NeZero N] (ε : ℝ) (H : TorusField N → ℝ) (ν t : ℝ) : Prop :=
  ν ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ t ∈ Set.Ioc 0 K.θ ∧
  (∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ ε * env K.ϱ' 1 ![x, y]) ∧
  (∀ xs : Fin 4 → TorusSite N, |derivEntry 4 H 0 xs| ≤ K.ς ^ 2 * ε ^ 2 * env K.ϱ' 1 xs) ∧
  ∀ (z : TorusField N) (xs : Fin 5 → TorusSite N), |derivEntry 5 H z xs| ≤ ε ^ 3 * envGrowth K.ϱ' 1 xs z

variable {b}

/-- Clauses (ii)–(iv) of Definition 7.3 (paper lines 845–859) at the field `φ` with the weight `w`:
(ii) `D = H''(φ) - H''(0)` satisfies `e.curv`;
(iii) `|∂³H(φ)| ≤ ε ⟦√w⟧_{ϱ'}`, `|P| ≤ Λ' ε² ⟦w⟧_{ϱ'}` and `P[f,f,f,f] ≤ ς ε² ∑_{x,y} w(x) e^{-ϱ'|x-y|} f(y)⁴` for every `f`,
with `P = ∂⁴H(φ) - ∂⁴H(0)`;
(iv) `|∂⁵H^o_φ(z)| ≤ ε^{5/2} ⟦√w⟧_{ϱ'}(·; z)` and `|∂⁵H^e_φ(z)| ≤ ε^{5/2} ⟦w⟧_{ϱ'}(·; z)` for every `z`. -/
def AdmAtField (ε : ℝ) (H : TorusField N → ℝ) (φ w : TorusField N) : Prop :=
  CurvatureBounds K.γ K.δ K.Λ K.ϱ (hessian H φ - hessian H 0) w ∧
  (∀ xs : Fin 3 → TorusSite N, |derivEntry 3 H φ xs| ≤ ε * env K.ϱ' (fun x => √(w x)) xs) ∧
  (∀ xs : Fin 4 → TorusSite N, |derivEntry 4 H φ xs - derivEntry 4 H 0 xs| ≤ K.Λ' * ε ^ 2 * env K.ϱ' w xs) ∧
  (∀ f : TorusField N, iteratedFDeriv ℝ 4 H φ (fun _ => f) - iteratedFDeriv ℝ 4 H 0 (fun _ => f) ≤
      K.ς * ε ^ 2 * ∑ x, ∑ y, w x * Real.exp (-K.ϱ' * torusDist x y) * f y ^ 4) ∧
  ∀ (z : TorusField N) (xs : Fin 5 → TorusSite N),
    |derivEntry 5 (oddIncrement H φ) z xs| ≤ ε ^ 2 * √ε * envGrowth K.ϱ' (fun x => √(w x)) xs z ∧
    |derivEntry 5 (evenIncrement H φ) z xs| ≤ ε ^ 2 * √ε * envGrowth K.ϱ' w xs z

variable (b)

/-- Definition 7.3 (`d.adm`, paper line 838): an even smooth function `H` of the fields at level `m` (side `N`), with the
symmetries of the lattice and bounded derivatives from order two on, is admissible of size `ε ∈ (0, 1]` if clause (i) holds
for some `ν ∈ [1/2, 2]`, `t ∈ (0, θ]`, and if for every `φ` there is a weight `w = w(φ)` such that (ii)–(iv) hold. -/
def IsAdmissible (m : ℕ) (N : ℕ) [NeZero N] (ε : ℝ) (H : TorusField N → ℝ) : Prop :=
  ε ∈ Set.Ioc 0 1 ∧ IsRegularEnergy H ∧ (∃ ν t, AdmBase K b m N ε H ν t) ∧
    ∀ φ, ∃ w, IsWeight w ∧ AdmAtField K ε H φ w

omit [NeZero N] in
theorem torusDist_comm (x y : TorusSite N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cdist, min_comm]

/-- Sanity check of `weightedLaplacian` (paper line 827): `⟨f, Δ_w f⟩ = -∑_{x,y} w(x) e^{-ϱ|x-y|} (f(x) - f(y))²`. -/
theorem weightedLaplacian_form (ϱ : ℝ) (w f : TorusField N) :
    f ⬝ᵥ (weightedLaplacian ϱ w *ᵥ f) =
      -∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * (f x - f y) ^ 2 := by
  have hsym : ∀ x y : TorusSite N, Real.exp (-ϱ * torusDist x y) = Real.exp (-ϱ * torusDist y x) :=
    fun x y => by rw [torusDist_comm]
  have hswap : ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f y ^ 2 =
      ∑ x, ∑ y, w y * Real.exp (-ϱ * torusDist x y) * f x ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
  have hswap2 : ∑ x, ∑ y, w y * Real.exp (-ϱ * torusDist x y) * f x * f y =
      ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f x * f y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]; ring
  have lhs : f ⬝ᵥ (weightedLaplacian ϱ w *ᵥ f) =
      ∑ x, ∑ y, (w x + w y) * Real.exp (-ϱ * torusDist x y) * f x * f y -
        ∑ x, ∑ y, (w x + w y) * Real.exp (-ϱ * torusDist x y) * f x ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, weightedLaplacian, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have rhs : ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * (f x - f y) ^ 2 =
      ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f x ^ 2 -
        2 * ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f x * f y +
        ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f y ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e1 : ∑ x, ∑ y, (w x + w y) * Real.exp (-ϱ * torusDist x y) * f x * f y =
      ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f x * f y +
        ∑ x, ∑ y, w y * Real.exp (-ϱ * torusDist x y) * f x * f y := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, ∑ y, (w x + w y) * Real.exp (-ϱ * torusDist x y) * f x ^ 2 =
      ∑ x, ∑ y, w x * Real.exp (-ϱ * torusDist x y) * f x ^ 2 +
        ∑ x, ∑ y, w y * Real.exp (-ϱ * torusDist x y) * f x ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [lhs, rhs, e1, e2, hswap2, ← hswap]
  ring

end Phi44
