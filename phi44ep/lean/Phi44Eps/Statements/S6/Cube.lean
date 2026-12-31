module

public import Phi44Eps.Statements.S6.BubbleStatements
public import Phi44Eps.Statements.S6.Reflection
public import Phi44Eps.Defs.S6.Signs

/-!
# A test in a cube (paper, Lemma 6.9, lines 1557–1635)

* `cube n` is `𝒬_n = {x : |x|_∞ < n}` (line 1557).
* `CubeFace`, `facePlane`, `faceDist` are the six faces, the reflections `ϑ_i` and the distances `δ_i` (line 1577).
* `cubeMatrix` is the matrix (e.bubble.JS) and `cubeTwoPoint` the two-point function `G̃_𝒮` (line 1577).
* `CubeRandomSet.Stmt` is Step 1 of the proof (intermediate statement); `CubeTest.Stmt` is Lemma 6.9.
-/

@[expose] public noncomputable section

open Finset
open scoped ENNReal

namespace Phi44Eps

/-- The cube `𝒬_n = {x ∈ ℤ³ : |x|_∞ < n}` (line 1557). -/
def cube (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ioo (-(n : ℤ)) n

theorem mem_cube {n : ℕ} {x : Site} : x ∈ cube n ↔ ∀ i, |x i| < (n : ℤ) := by
  simp [cube, Fintype.mem_piFinset, abs_lt]

/-- The six indices `i ∈ {±1, ±2, ±3}` (line 1577): the pair `(j, s)` stands for the unit vector `s·e_j`. -/
abbrev CubeFace := Fin 3 × ℤˣ

/-- The plane `x·e_i = n` of the face `i` of the cube (line 1577); its reflection is `ϑ_i`. For `e_i = s·e_j` it is `x_j = s·n`. -/
def facePlane (n : ℕ) (i : CubeFace) : LatticePlane := .coord i.1 (2 * (i.2 * n))

/-- The distance `δ_i(x) = n - x·e_i` to the plane of the face `i` (line 1577). It is at least one in the cube. -/
def faceDist (n : ℕ) (i : CubeFace) (x : Site) : ℤ := n - i.2 * x i.1

/-- The matrix `J(x,y) - max_i J(x,ϑ_i y)` (e.bubble.JS, line 1579), for an interaction kernel `J`. -/
def cubeMatrix (n : ℕ) (J : Site → ℝ) : Matrix Site Site ℝ :=
  fun x y => J (x - y) - univ.sup' univ_nonempty fun i : CubeFace => J (x - (facePlane n i).reflect y)

/-- `G̃_𝒮(x,y)` (line 1577): the two-point function of the free law on `𝒮` with the matrix (e.bubble.JS), and zero if one of the points is not in `𝒮`. -/
def cubeTwoPoint (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (n : ℕ) (S : Finset Site) (x y : Site) : ℝ :=
  ferroTwoPointOn g (-lam) (cubeMatrix n (interactionKernel ε lam (cutKernel ε R))) S x y

/-- **Intermediate statement for Lemma 6.9** (Step 1 of its proof, lines 1584–1615). Paper: "There is a random set `𝒮 ⊂ 𝒬_n` with `ℙ(0 ∉ 𝒮) ≤ C_θ n^{-3/2}` such that for all `x` and `y` in
`𝒬_n` and all `i`: `E[G̃_𝒮(0,x)] ≤ G_R(x) - G_R(ϑ_i x)`, `E[1_{y∉𝒮} G̃_𝒮(0,x)] ≤ C_θ ∑_j (G_R(x) - G_R(ϑ_j x)) δ_j(y)^{-3/2}`."

Form. The hypotheses and the order of the constants are those of Lemma 6.9. One random set serves all `x`, `y` and `i`. The existence of the free state is asserted (rule J). -/
def CubeRandomSet.Stmt : Prop :=
  open Classical in
  ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ g : ℝ≥0∞, 0 < g → ∀ lam : ℝ, (g = ⊤ → lam < 0) → ∀ R : ℝ, 0 < R →
      cutSusceptibility ε g lam R < ⊤ → bubbleSum ε g lam R ≤ 1 / θ →
        LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
        ∀ n : ℕ, 1 ≤ n → ∃ 𝒮 : RandomSubset (cube n),
          𝒮.prob (fun S => (0 : Site) ∉ S) ≤ C * (n : ℝ) ^ (-(3 / 2) : ℝ) ∧
          (∀ x ∈ cube n, ∀ i : CubeFace,
            𝒮.expect (fun S => cubeTwoPoint ε g lam R n S 0 x) ≤
              twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n i).reflect x)) ∧
          ∀ x ∈ cube n, ∀ y ∈ cube n,
            𝒮.expect (fun S => if y ∈ S then 0 else cubeTwoPoint ε g lam R n S 0 x) ≤
              C * ∑ j : CubeFace, (twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n j).reflect x)) *
                (faceDist n j y : ℝ) ^ (-(3 / 2) : ℝ)

/-- **Lemma 6.9, A test in a cube** (`l.bubble.cube`, line 1559). Paper: "For every `θ > 0` there is a constant `C_θ`, which depends only on `θ`, such that the following holds. If `0 < R < ∞`,
`χ_R < ∞` and `∑ₓ G_R(x)² ≤ 1/θ`, then for every integer `n ≥ 1`
`1 - C_θ/n^{3/2} ≤ (1/χ_R) ∑_{x∈𝒬_n} G_R(x) + C_θ ∑_{x∈𝒬_n} (G_R(x) - G_R(2n-x₁,x₂,x₃))/(n-x₁)^{3/2}`."

Form. `C_θ` is chosen after `θ` and before `ε`, `g`, the mass, `R` and `n`. The series of the hypothesis converges because `χ_R < ∞` (`bubbleSum`), so the hypothesis is never met by a junk value.
In the last sum `n - x₁ ≥ 1`. -/
def CubeTest.Stmt : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ g : ℝ≥0∞, 0 < g → ∀ lam : ℝ, (g = ⊤ → lam < 0) → ∀ R : ℝ, 0 < R →
      cutSusceptibility ε g lam R < ⊤ → bubbleSum ε g lam R ≤ 1 / θ →
        LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
        ∀ n : ℕ, 1 ≤ n →
          1 - C / (n : ℝ) ^ (3 / 2 : ℝ) ≤
            (cutChi ε g lam R)⁻¹ * ∑ x ∈ cube n, twoPoint (cutLaw ε g lam R 0) x +
              C * ∑ x ∈ cube n, (twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ![2 * (n : ℤ) - x 0, x 1, x 2]) /
                ((n : ℝ) - x 0) ^ (3 / 2 : ℝ)

/-- The mirror image in the face `x₁ = n` is `(2n - x₁, x₂, x₃)` (line 1557). -/
theorem facePlane_reflect_zero (n : ℕ) (x : Site) : (facePlane n (0, 1)).reflect x = ![2 * (n : ℤ) - x 0, x 1, x 2] := by
  funext k
  fin_cases k <;> simp [facePlane, LatticePlane.reflect]

/-- The integer `height` of the plane of a face is `-2δ_i(x)` up to the sign of the face, so its square measures the distance. -/
theorem height_facePlane (n : ℕ) (i : CubeFace) (x : Site) : i.2 * (facePlane n i).height x = -2 * faceDist n i x := by
  have h : (i.2 : ℤ) * i.2 = 1 := Int.units_coe_mul_self i.2
  simp only [facePlane, LatticePlane.height, faceDist]
  linear_combination (-2 * (n : ℤ)) * h

end Phi44Eps
