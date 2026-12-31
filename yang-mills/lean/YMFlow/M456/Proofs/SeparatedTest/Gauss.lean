module

public import YMFlow.M456.Proofs.SeparatedTest.Moments
public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Torus.PA1
public import YMFlow.Lib.Misc.Misc10

/-!
# l.separatedtest, helper: the Gaussian variables `⟨f_{q,u_a}, A⟩` (13:406)

For a centred Gaussian field `A` with the covariance `Γ` on each component, `X_{q,a} = ⟨f_{q,u_a}, A⟩` is the
signed sum of the coordinates `⟨u_a, A(q_s)⟩` over the four links of `q`; its covariance is
`δ_ab curlCov Γ q q'`, and Wick's formula for the coordinates gives Wick's formula for the `X_{q,a}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- `X_{q,a} = ⟨f_{q,u_a}, A⟩`. -/
def gX (A : Ω₀ → Field ℤ (Lie N)) (i : Plaq ℤ × LieIdx N) (ω : Ω₀) : ℝ :=
  M456.lieInner (testField i.1 (lieBasis N i.2)) (A ω)

/-- The coordinates `⟨u_a, A(q_s)⟩`, indexed by `((q,a),s)`. -/
def gY (A : Ω₀ → Field ℤ (Lie N)) (p : (Plaq ℤ × LieIdx N) × Fin 4) (ω : Ω₀) : ℝ :=
  coordOf (A ω) (p.1.1.links p.2, p.1.2)

/-- The signs of the links. -/
def sg (p : (Plaq ℤ × LieIdx N) × Fin 4) : ℝ := plaqSign p.2

/-- The covariance `δ_ab curlCov Γ q q'` of the `X_{q,a}`. -/
def gcov (Γ : Kern) (i j : Plaq ℤ × LieIdx N) : ℝ := if i.2 = j.2 then curlCov Γ i.1 j.1 else 0

/-- The covariance of the coordinates `gY`. -/
def gcovY (Γ : Kern) (p p' : (Plaq ℤ × LieIdx N) × Fin 4) : ℝ :=
  scalarCov Γ (p.1.1.links p.2, p.1.2) (p'.1.1.links p'.2, p'.1.2)

omit [MeasurableSpace Ω₀] in
theorem gX_eq (A : Ω₀ → Field ℤ (Lie N)) (i : Plaq ℤ × LieIdx N) (ω : Ω₀) :
    gX A i ω = lin (gY A) ({i} ×ˢ Finset.univ) sg ω := by
  unfold gX M456.lieInner testField lin
  simp_rw [real_inner_smul_left]
  rw [Lib.Torus.tsum_curlTest_mul (i.1) (fun e => inner ℝ (lieBasis N i.2) (A ω e)), Finset.sum_product,
    Finset.sum_singleton]
  rfl

theorem bil_gcovY (Γ : Kern) (i j : Plaq ℤ × LieIdx N) :
    bil (gcovY Γ) ({i} ×ˢ Finset.univ) sg ({j} ×ˢ Finset.univ) sg = gcov Γ i j := by
  unfold bil gcovY gcov
  rw [Finset.sum_product, Finset.sum_singleton]
  simp_rw [Finset.sum_product, Finset.sum_singleton]
  by_cases h : i.2 = j.2
  · simp [scalarCov, curlCov, h, sg]
  · simp [scalarCov, h]

variable {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

theorem gY_second [IsProbabilityMeasure P] (hA : IsCentredGaussianField P A (scalarCov Γ))
    (p p' : (Plaq ℤ × LieIdx N) × Fin 4) :
    Integrable (fun ω => gY A p ω * gY A p' ω) P ∧ ∫ ω, gY A p ω * gY A p' ω ∂P = gcovY Γ p p' :=
  ⟨(Lib.Misc.yc_memLp hA _ _).integrable_mul (Lib.Misc.yc_memLp hA _ _), Lib.Misc.yc_second hA _ _ _ _⟩

/-- Second moments of the `X_{q,a}`. -/
theorem gX_second [IsProbabilityMeasure P] (hA : IsCentredGaussianField P A (scalarCov Γ))
    (i j : Plaq ℤ × LieIdx N) :
    Integrable (fun ω => gX A i ω * gX A j ω) P ∧ ∫ ω, gX A i ω * gX A j ω ∂P = gcov Γ i j := by
  simp_rw [gX_eq]
  exact ⟨lin2_integrable (fun p p' => (gY_second hA p p').1) _ _ _ _,
    (lin2_gauss (gY_second hA) _ _ _ _).trans (bil_gcovY Γ i j)⟩

/-- Wick's formula for the `X_{q,a}`, from Wick's formula for the coordinates of `A`. -/
theorem gX_wick (hW : ∀ x y z w : Link ℤ × LieIdx N,
      Integrable (fun υ => coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w) P ∧
      ∫ υ, coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w ∂P =
        scalarCov Γ x y * scalarCov Γ z w + scalarCov Γ x z * scalarCov Γ y w +
          scalarCov Γ x w * scalarCov Γ y z)
    (i j k l : Plaq ℤ × LieIdx N) :
    Integrable (fun ω => gX A i ω * gX A j ω * gX A k ω * gX A l ω) P ∧
    ∫ ω, gX A i ω * gX A j ω * gX A k ω * gX A l ω ∂P =
      gcov Γ i j * gcov Γ k l + gcov Γ i k * gcov Γ j l + gcov Γ i l * gcov Γ j k := by
  have hY : ∀ p q r t : (Plaq ℤ × LieIdx N) × Fin 4,
      Integrable (fun ω => gY A p ω * gY A q ω * gY A r ω * gY A t ω) P ∧
      ∫ ω, gY A p ω * gY A q ω * gY A r ω * gY A t ω ∂P =
        gcovY Γ p q * gcovY Γ r t + gcovY Γ p r * gcovY Γ q t + gcovY Γ p t * gcovY Γ q r :=
    fun p q r t => hW _ _ _ _
  simp_rw [gX_eq]
  refine ⟨lin4_integrable (fun p q r t => (hY p q r t).1) _ _ _ _ _ _ _ _, ?_⟩
  rw [lin4_gauss hY]
  simp only [bil_gcovY]

end YMFlow.M456.Proofs.SeparatedTest
