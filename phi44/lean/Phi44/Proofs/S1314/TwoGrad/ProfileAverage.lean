module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.AveragedProfile
import Phi44.Proofs.S1314.TwoGrad.AverageAssembly
import Phi44.Proofs.S1314.TwoGrad.SmoothedProjection
import Phi44.Proofs.S1314.TwoGrad.BlockContraction

/-!
# Projection of a corrector multiplied by the tapered test

All three errors of line 5309 are expressed as squared
norms. The separate conditional bounds enter only at the
centered field and at the round trip of the test amplitudes.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem multiplied_profiles {S X Y : Type*} [MeasurableSpace S] [Fintype Y]
    {μ : Measure S} (p : Y → X → ℝ) (q : Matrix Y X ℝ) (θ : S → Y → ℂ) (N : S → X → ℂ)
    (m : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hθ : ∀ y, MemLp (fun φ => θ φ y) 2 μ) (haθ : ∀ φ y, ‖θ φ y‖ ≤ a)
    (hN : ∀ x, MemLp (fun φ => N φ x - m) 2 μ) [IsFiniteMeasure μ] :
    let V (φ : S) (x : X) := ∑ y, (p y x : ℂ) * θ φ y
    let V₀ (φ : S) (x : X) := ∑ y, (q y x : ℂ) * θ φ y
    let D (φ : S) (x : X) := ∑ y, (p y x : ℂ) * (θ φ y * (N φ x - m))
    let P (φ : S) (x : X) := N φ x * V φ x
    (∀ x, MemLp (fun φ => V₀ φ x) 2 μ) ∧ (∀ x, MemLp (fun φ => (V - V₀) φ x) 2 μ) ∧
      (∀ x, MemLp (fun φ => D φ x) 2 μ) ∧ (∀ x, MemLp (fun φ => P φ x) 2 μ) ∧
      ∀ φ x, P φ x = m * V₀ φ x + m * (V - V₀) φ x + D φ x := by
  intro V V₀ D P
  have hV (x : X) : MemLp (fun φ => V φ x) 2 μ :=
    memLp_finsetSum _ fun y _ => (hθ y).const_mul _
  have hV₀ (x : X) : MemLp (fun φ => V₀ φ x) 2 μ :=
    memLp_finsetSum _ fun y _ => (hθ y).const_mul _
  have hProduct (x y) : MemLp (fun φ => θ φ y * (N φ x - m)) 2 μ := by
    refine ((hN x).const_mul (a : ℂ)).mono
      ((hθ y).aestronglyMeasurable.mul (hN x).aestronglyMeasurable) (ae_of_all _ fun φ => ?_)
    change ‖θ φ y * (N φ x - m)‖ ≤ ‖(a : ℂ) * (N φ x - m)‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right (haθ φ y) (norm_nonneg _)
  have hD (x : X) : MemLp (fun φ => D φ x) 2 μ :=
    memLp_finsetSum _ fun y _ => (hProduct x y).const_mul _
  have hE (φ x) : P φ x = m * V₀ φ x + m * (V - V₀) φ x + D φ x := by
    have hh : D φ x = V φ x * (N φ x - m) := by
      simp only [D, V, Finset.sum_mul, mul_assoc]
    rw [hh]
    simp only [P, Pi.sub_apply]
    ring
  exact ⟨hV₀, fun x => (hV x).sub (hV₀ x), hD, fun x => by
    simp_rw [hE]
    exact (((hV₀ x).const_mul m).add (((hV x).sub (hV₀ x)).const_mul m)).add (hD x), hE⟩

/-- The averaged corrector projection in (5229), before
inserting the scale factors of (5233)–(5239). -/
public theorem tapered_profile_average_sq_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ [IsProbabilityMeasure μ],
    ∀ (A : Matrix Y X ℝ) (B : Matrix Z Y ℝ), A * Aᵀ ≤ 1 → B * Bᵀ ≤ 1 →
      ∀ δ : ℝ, ‖A * Aᵀ - 1‖ ≤ δ →
      ∀ (θ : TorusField (C.extSide e) → Z → ℂ) (v : TorusField (C.extSide (e+d)) → Z → ℂ)
        (N : TorusField (C.extSide e) → X → ℂ) (m : ℂ) (p : Z → X → ℝ),
        (∀ z, MemLp (fun φ => θ φ z) 2 μ) → (∀ z, MemLp (fun φ => v φ z) 2 ν) →
        (∀ x, MemLp (fun φ => N φ x - m) 2 μ) →
        (∀ z z', z ≠ z' → ∀ x, p z x = 0 ∨ p z' x = 0) →
      ∀ a W D R ℓ : ℝ, 0 ≤ a → 0 ≤ W → 0 ≤ D → 0 ≤ R → 0 ≤ ℓ →
      (∀ z x, |p z x| ≤ ℓ) →
      (∀ φ z, ‖θ φ z‖ ≤ a) →
      (∀ z, ∀ᵐ ψ ∂ν, C.condVarUp e d he (fun φ => θ φ z) ψ ≤ ENNReal.ofReal W) →
      (∀ x, (sqNorm ν (C.condExpUp e d he (fun φ => N φ x - m))).toReal ≤ D) →
      (∀ x, (sqNorm μ (fun φ => N φ x - m)).toReal ≤ R) →
      let V (φ : TorusField (C.extSide e)) (x : X) := ∑ z, (p z x : ℂ) * θ φ z
      let V₀ (φ : TorusField (C.extSide e)) (x : X) := ∑ z, ((B * A) z x : ℂ) * θ φ z
      let T (φ : TorusField (C.extSide (e+d))) (y : Y) := ∑ z, (B z y : ℂ) * v φ z
      let P := C.condExpUpField e d he (fun φ y => ∑ x, (A y x : ℂ) * (N φ x * V φ x))
      (sqNormField ν (fun φ y => P φ y - m * T φ y)).toReal ≤
        8 * ‖m‖ ^ 2 * (δ ^ 2 * (sqNormField μ θ).toReal +
            (sqNormField ν (C.condExpUpField e d he θ - v)).toReal) +
        4 * ‖m‖ ^ 2 * (sqNormField μ (V - V₀)).toReal +
        2 * ((Fintype.card X : ℝ) * ℓ ^ 2 * (2 * a ^ 2 * D + 2 * W * R)) := by
  intro C μ ν _ A B hA hB δ hδ θ v N m p hθ hv hN hp a W D R ℓ ha hW hD' hR hℓ hp' hθ' hVar hAvg hSq V V₀ T P
  let H (φ : TorusField (C.extSide e)) (x : X) := ∑ z, (p z x : ℂ) * (θ φ z * (N φ x - m))
  let U (φ : TorusField (C.extSide e)) (x : X) := N φ x * V φ x
  obtain ⟨hV₀,hE,hH,hU,hSplit⟩ := multiplied_profiles p (B * A) θ N m a ha hθ hθ' hN
  have hFirst := smoothed_projection_sq_le hD hCons b Q M mass g hg e d he A B hA hB δ hδ θ v hθ hv
  have hFirst' : (sqNormField ν
      (C.condExpUpField e d he (fun φ y => ∑ x, (A y x : ℂ) * V₀ φ x) - T)).toReal ≤
      2 * (δ ^ 2 * (sqNormField μ θ).toReal + (sqNormField ν (C.condExpUpField e d he θ - v)).toReal) :=
    hFirst.trans_eq (by ring)
  have hTot := averaged_corrector_projection_sq_le hD hCons b Q M mass g hg e d he A
    (real_matrix_norm_le_one A hA) V₀ T hV₀
    (fun y => memLp_finsetSum _ fun z _ => (hv z).const_mul (B z y : ℂ))
    hFirst' m U (V - V₀) H hU hE hH hSplit
  have hLast := averaged_profile_product_le hD hCons b Q M mass g hg e d he θ
    (fun φ x => N φ x - m) p hθ hN hp a W D R ℓ ha hW hD' hR hℓ hp' hθ' hVar hAvg hSq
  exact hTot.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLast (by norm_num : (0 : ℝ) ≤ 2)))

end Phi44.Proofs.TwoGrad
