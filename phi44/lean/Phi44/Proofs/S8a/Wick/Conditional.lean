module

public import Phi44.Proofs.S8a.Wick.Reference
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-! Conditional means and cumulants of the two vertices, paper lines 1911–1918. -/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.StepWick

variable {X I K : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype K]

private theorem vertex_mean_affine (G : Matrix I I ℝ) (hG : G.PosDef)
    (U : Matrix X I ℝ) (M : Matrix I K ℝ) (A : Matrix X X ℝ) (p : K → ℝ)
    (n : ℕ) (hn : n ≤ 4) (a c : ℝ) :
    let μ := (centered G).map (fun z => M *ᵥ p + z)
    (∫ z, a * vertex n U (A + U * G * Uᵀ) z + c ∂μ) = a * vertex n (U * M) A p + c := by
  intro μ
  have hM : Measurable (fun z : I → ℝ => M *ᵥ p + z) := by fun_prop
  have hI : Integrable (fun z => a * vertex n U (A + U * G * Uᵀ) z + c) μ :=
    memLp_one_iff_integrable.mp (vertex_law_moments G U _ n _ a c 1 (by simp))
  rw [integral_map hM.aemeasurable hI.aestronglyMeasurable]
  have hi : Integrable (fun z => a * vertex n U (A + U * G * Uᵀ) (M *ᵥ p + z)) (centered G) := by
    have hh := (vertex_law_moments G U (A + U * G * Uᵀ) n (M *ᵥ p) a 0 1 (by simp))
    simp only [add_zero] at hh
    exact (integrable_map_measure hh.aestronglyMeasurable hM.aemeasurable).mp (memLp_one_iff_integrable.mp hh)
  rw [integral_add hi (integrable_const c), integral_const_mul, integral_const, probReal_univ, one_smul,
    vertex_mean G hG U M A n hn p]

private theorem vertex_cumulant_affine (G : Matrix I I ℝ) (hG : G.PosDef)
    (U : Matrix X I ℝ) (M : Matrix I K ℝ) (A : Matrix X X ℝ) (p : K → ℝ)
    (n m : ℕ) (hn : n ≤ 4) (hm : m ≤ 4) (a b c d : ℝ) :
    let B := U * G * Uᵀ
    let μ := (centered G).map (fun z => M *ᵥ p + z)
    let F := fun z => a * vertex n U (A + B) z + c
    let H := fun z => b * vertex m U (A + B) z + d
    jointCumulant μ ![F, H] = (a * b) * vertexDrop n m (U * M) A B 0 p := by
  intro B μ F H
  have hM : Measurable (fun z : I → ℝ => M *ᵥ p + z) := by fun_prop
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [show μ = (centered G).map (fun z => M *ᵥ p + z) from rfl, Measure.map_apply hM MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hF : MemLp F 2 μ := vertex_law_moments G U _ n _ a c 2 (by simp)
  have hH : MemLp H 2 μ := vertex_law_moments G U _ m _ b d 2 (by simp)
  have integrable_shift (l : ℕ) (e : ℝ) :
      Integrable (fun z => e * vertex l U (A + B) (M *ᵥ p + z)) (centered G) := by
    have hh := vertex_law_moments G U (A + B) l (M *ᵥ p) e 0 1 (by simp)
    simp only [add_zero] at hh
    exact (integrable_map_measure hh.aestronglyMeasurable hM.aemeasurable).mp (memLp_one_iff_integrable.mp hh)
  rw [cumulant_two hF hH, covariance_map_fun hF.aestronglyMeasurable hH.aestronglyMeasurable hM.aemeasurable]
  simp only [F, H, covariance_add_const_left (integrable_shift n a), covariance_add_const_right (integrable_shift m b),
    covariance_const_mul_left, covariance_const_mul_right]
  rw [vertex_covariance G hG U M A n m hn hm p]
  change b * (a * vertexDrop n m (U * M) A B 0 p) = _
  ring

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ} {ν t : ℝ}

/-- The posterior laws have genuine moments, and their covariance polynomials
have precisely the coefficients produced by the conditional Gaussian increment. -/
public theorem conditional_vertices (h2 : ReferenceChain.Stmt) (h3 : ReferenceChain.compose.Stmt)
    (h4 : GibbsLaw.quadratic.Stmt) (ho : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * N) ν t).PosDef)
    (hM : ∀ x y : TorusSite (b * N),
      HasDerivAt (fun s => (refCov b m (b * N) ν s)⁻¹ x y)
      ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m (b * N) ν t)ᵀ * condMean b 0 m (b * N) ν t) x y) t)
    (hM' : ∀ x y : TorusSite N,
      HasDerivAt (fun s => (refCov b (m + 1) N ν s)⁻¹ x y)
      ((((b : ℝ) ^ (m + 1)) ^ 2)⁻¹ * ((condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t))ᵀ *
        condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)) x y) ((b : ℝ) ^ 2 * t))
    (r g : ℝ) :
    let μ := fun p : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) p
    let Q := massQuad b m (b * N) ν t
    let V := quarticPart b m (b * N) ν t g
    let U := fineProfile b m N ν t
    let G := refGamma b m N ν t
    let B := U * G * Uᵀ
    let J := condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)
    let A := levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)
    (∀ p, HasJointMoments (μ p) ![V, V] ∧ HasJointMoments (μ p) ![Q, V]) ∧
    (∃ c : ℝ, ∀ p, ∫ z, ν * r * Q z ∂μ p =
      (b : ℝ) ^ 2 * ν * r * massQuad b (m + 1) N ν ((b : ℝ) ^ 2 * t) p + c) ∧
    (∃ c : ℝ, ∀ p, ∫ z, V z ∂μ p = quarticPart b (m + 1) N ν ((b : ℝ) ^ 2 * t) g p + c) ∧
    (∀ p, jointCumulant (μ p) ![V, V] = (ν ^ 2 * g / 4) ^ 2 * vertexDrop 4 4 J A B 0 p) ∧
    (∀ p, jointCumulant (μ p) ![Q, V] =
      (quadraticScale b m * (ν ^ 2 * g / 4)) * vertexDrop 2 4 J A B 0 p) := by
  intro μ Q V U G B J A
  let M := refJ b m N ν t
  let cQ := quadraticScale b m * ∑ x, levelZeroCov b m (b * N) ν t x x
  let cV := -(ν ^ 2 * g / 4) * ∑ x, 3 * levelZeroCov b m (b * N) ν t x x ^ 2
  let cQ' := quadraticScale b (m + 1) * ∑ x, A x x
  let cV' := -(ν ^ 2 * g / 4) * ∑ x, 3 * A x x ^ 2
  have hG : G.PosDef := gamma_posDef hC
  have hμ (p : TorusField N) : μ p = (centered G).map (fun z => M *ᵥ p + z) :=
    posterior_map h4 hC p
  have hJ : J = U * M := compose_profile h3 ho hν ht
  have hA := covariance_split (N := N) (m := m) h2 h3 ho hν ht
  change _ = A + B at hA
  have hQ (z : TorusField (b * N)) : Q z = quadraticScale b m * vertex 2 U (A + B) z + cQ := by
    change massQuad b m (b * N) ν t z = _
    rw [massQuad_as_vertex hM]
    simp only [vertex_fine_cast, hA, cQ, U]
  have hV (z : TorusField (b * N)) : V z = (ν ^ 2 * g / 4) * vertex 4 U (A + B) z + cV := by
    change quarticPart b m (b * N) ν t g z = _
    rw [quartic_as_vertex]
    simp only [vertex_fine_cast, hA, cV]
    ring
  have hQ' (p : TorusField N) :
      massQuad b (m + 1) N ν ((b : ℝ) ^ 2 * t) p =
        quadraticScale b (m + 1) * vertex 2 J A p + cQ' :=
    congrFun (massQuad_as_vertex hM') p
  have hV' (p : TorusField N) :
      quarticPart b (m + 1) N ν ((b : ℝ) ^ 2 * t) g p =
        (ν ^ 2 * g / 4) * vertex 4 J A p + cV' := by
    rw [quartic_as_vertex]
    dsimp only [cV', A, J]
    ring
  have hQV (p : TorusField N) (e : ℝ≥0∞) (he : e ≠ ⊤) :
      MemLp Q e (μ p) ∧ MemLp V e (μ p) := by
    rw [hμ p, funext hQ, funext hV]
    exact ⟨vertex_law_moments G U _ _ _ _ _ _ he, vertex_law_moments G U _ _ _ _ _ _ he⟩
  have hscale : quadraticScale b m = (b : ℝ) ^ 2 * quadraticScale b (m + 1) := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    unfold quadraticScale
    rw [pow_succ (b : ℝ) m, mul_pow, mul_inv]
    field_simp
  refine ⟨fun p => ?_, ⟨ν * r * cQ - (b : ℝ) ^ 2 * ν * r * cQ', fun p => ?_⟩,
    ⟨cV - cV', fun p => ?_⟩, fun p => ?_, fun p => ?_⟩
  · have : IsFiniteMeasure (μ p) := by rw [hμ p]; exact Measure.isFiniteMeasure_map _ _
    constructor <;> apply all_moments_pair <;> intro i e he <;> fin_cases i
    · exact (hQV p e he).2
    · exact (hQV p e he).2
    · exact (hQV p e he).1
    · exact (hQV p e he).2
  · rw [integral_const_mul, hμ p, funext hQ, vertex_mean_affine G hG U M A p 2 (by decide), ← hJ, hQ', hscale]
    ring
  · rw [hμ p, funext hV, vertex_mean_affine G hG U M A p 4 (by decide), ← hJ, hV']
    ring
  · rw [hμ p, funext hV, vertex_cumulant_affine G hG U M A p 4 4 (by decide) (by decide), ← hJ]
    rw [← pow_two]
  · rw [hμ p, funext hQ, funext hV, vertex_cumulant_affine G hG U M A p 2 4 (by decide) (by decide), ← hJ]

end Phi44.Proofs.StepWick
