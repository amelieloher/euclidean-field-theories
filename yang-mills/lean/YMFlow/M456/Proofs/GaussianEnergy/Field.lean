module

public import YMFlow.M456.Proofs.GaussianEnergy.Quad
public import YMFlow.M456.Proofs.GaussianEnergy.Energy
public import YMFlow.M456.Statements.Common
import YMFlow.Lib.Gaussian.PK1

/-!
# x.gaussianenergy, helper: the second moments of `𝔮A` for finitely supported `𝔮`

For `𝔣, 𝔮` supported in `S × S`: `(𝔮A)_x = Σ_{y ∈ S} 𝔮(x,y)X_y`, so `E⟨𝔣A, 𝔮A⟩ = Σ 𝔣(x,y)𝔮(x,w)Γ(y,w)` and
`E⟨𝔮A, K𝔮A⟩ = Σ 𝔮(x,a)K(x,y)𝔮(y,b)Γ(a,b)` (finite sums); `‖𝔮‖²_HS = Σ 𝔮(x,y)²`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

theorem lmatApply_supp {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (B : Field ℤ (Lie N))
    (x : Link ℤ × LieIdx N) : lmatApply q B x = ∑ y ∈ S, q x y * coordOf B y :=
  tsum_eq_sum fun y hy => by rw [hq.right x hy, zero_mul]

theorem lmatApply_zero {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (B : Field ℤ (Lie N))
    {x : Link ℤ × LieIdx N} (hx : x ∉ S) : lmatApply q B x = 0 := by
  rw [lmatApply_supp hq]
  exact Finset.sum_eq_zero fun y _ => by rw [hq.left hx, zero_mul]

/-- Finite linear combinations of the products `X_aX_b`. -/
theorem integral_sum_coord (hA : IsCentredGaussianField P A Γ) {ι : Type} (T : Finset ι) (c : ι → ℝ)
    (a b : ι → Link ℤ × LieIdx N) :
    Integrable (fun υ => ∑ i ∈ T, c i * (coordOf (A υ) (a i) * coordOf (A υ) (b i))) P ∧
    ∫ υ, ∑ i ∈ T, c i * (coordOf (A υ) (a i) * coordOf (A υ) (b i)) ∂P = ∑ i ∈ T, c i * Γ (a i) (b i) := by
  have hi : ∀ i ∈ T, Integrable (fun υ => c i * (coordOf (A υ) (a i) * coordOf (A υ) (b i))) P :=
    fun i _ => (Lib.Gaussian.coord_mul_field hA (a i) (b i)).1.const_mul (c i)
  refine ⟨integrable_finsetSum T hi, ?_⟩
  rw [integral_finsetSum T hi]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (Lib.Gaussian.coord_mul_field hA (a i) (b i)).2]

theorem vecInner_supp {S : Finset (Link ℤ × LieIdx N)} {f q : LMat N} (hf : SuppIn S f) (hq : SuppIn S q)
    (B : Field ℤ (Lie N)) :
    vecInner (lmatApply f B) (lmatApply q B) =
      ∑ i ∈ S ×ˢ (S ×ˢ S), f i.1 i.2.1 * q i.1 i.2.2 * (coordOf B i.2.1 * coordOf B i.2.2) := by
  unfold vecInner
  rw [tsum_eq_sum (s := S) fun x hx => by rw [lmatApply_zero hf B hx, zero_mul], Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product, lmatApply_supp hf, lmatApply_supp hq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring

/-- `E⟨𝔣A, 𝔮A⟩ = Σ_{x,y,w ∈ S} 𝔣(x,y)𝔮(x,w)Γ(y,w)`. -/
theorem integral_vecInner (hA : IsCentredGaussianField P A Γ) {S : Finset (Link ℤ × LieIdx N)} {f q : LMat N}
    (hf : SuppIn S f) (hq : SuppIn S q) :
    ∫ υ, vecInner (lmatApply f (A υ)) (lmatApply q (A υ)) ∂P =
      ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ S, f x y * q x w * Γ y w := by
  simp only [vecInner_supp hf hq]
  rw [(integral_sum_coord hA _ _ _ _).2]
  simp only [Finset.sum_product]

theorem quadK_supp {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (K : Kern)
    (B : Field ℤ (Lie N)) :
    ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        lmatApply q B xy.1 * scalarCov K xy.1 xy.2 * lmatApply q B xy.2 =
      ∑ i ∈ (S ×ˢ S) ×ˢ (S ×ˢ S), q i.1.1 i.2.1 * scalarCov K i.1.1 i.1.2 * q i.1.2 i.2.2 *
        (coordOf B i.2.1 * coordOf B i.2.2) := by
  have h : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        lmatApply q B xy.1 * scalarCov K xy.1 xy.2 * lmatApply q B xy.2 =
      ∑ xy ∈ S ×ˢ S, lmatApply q B xy.1 * scalarCov K xy.1 xy.2 * lmatApply q B xy.2 := by
    refine tsum_eq_sum fun p hp => ?_
    by_cases h1 : p.1 ∈ S
    · have h2 : p.2 ∉ S := fun h2 => hp (Finset.mem_product.2 ⟨h1, h2⟩)
      rw [lmatApply_zero hq B h2, mul_zero]
    · rw [lmatApply_zero hq B h1, zero_mul, zero_mul]
  rw [h]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [lmatApply_supp hq, lmatApply_supp hq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- `E⟨𝔮A, K𝔮A⟩ = Σ_{x,y,a,b ∈ S} 𝔮(x,a)K(x,y)𝔮(y,b)Γ(a,b)`. -/
theorem integral_quadK (hA : IsCentredGaussianField P A Γ) {S : Finset (Link ℤ × LieIdx N)} {q : LMat N}
    (hq : SuppIn S q) (K : Kern) :
    ∫ υ, ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        lmatApply q (A υ) xy.1 * scalarCov K xy.1 xy.2 * lmatApply q (A υ) xy.2 ∂P =
      ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ S, ∑ b ∈ S, q x a * scalarCov K x y * q y b * Γ a b := by
  simp only [quadK_supp hq K]
  rw [(integral_sum_coord hA _ _ _ _).2]
  simp only [Finset.sum_product]

/-- `‖𝔮‖²_HS = Σ_{x,y ∈ S} 𝔮(x,y)²` for `𝔮` supported in `S × S`. -/
theorem hsNorm_supp {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) :
    q.hsNorm.toReal ^ 2 = ∑ x ∈ S, ∑ y ∈ S, q x y ^ 2 := by
  have h1 : ∀ xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
      ‖q xy.1 xy.2‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (q xy.1 xy.2 ^ 2) := fun xy => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two,
      sq_abs]
  have hnn : 0 ≤ ∑ xy ∈ S ×ˢ S, q xy.1 xy.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ‖q xy.1 xy.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∑ xy ∈ S ×ˢ S, q xy.1 xy.2 ^ 2) := by
    simp_rw [h1]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine tsum_eq_sum fun p hp => ?_
    have : q p.1 p.2 = 0 := by
      by_contra h
      exact hp (Finset.mem_product.2 (hq _ _ h))
    rw [this]
    simp
  unfold LMat.hsNorm
  rw [h2, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
    ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  rw [Finset.sum_product]

end YMFlow.M456.Proofs.GaussianEnergy
