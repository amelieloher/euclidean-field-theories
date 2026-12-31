module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Exports.ReferenceTranslation
import Phi44.Proofs.S8b.Exports.ForceSymmetry

/-!
# Symmetries of the Wick cube and expansion remainder

The two forces at paper line 2612 carry the translation character of
the wave.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ContDiff

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {m : ℕ} {ν t : ℝ}

private theorem exports_reference_row_translate (hA : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (a : TorusSite N)
    (x : TorusSite (b ^ (m - 0) * N)) (φ : TorusField N) :
    let a' : TorusSite (b ^ (m - 0) * N) := scaleSite (b ^ (m - 0)) a
    (condMean b 0 m N ν t *ᵥ (fun u => φ (u + a))) x =
      (condMean b 0 m N ν t *ᵥ φ) (x + a') := by
  intro a'
  let J := condMean b 0 m N ν t
  change (∑ y, J x y * φ (y + a)) = ∑ y, J (x + a') y * φ y
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => ?_
  have hJ : J (x + a') (y + a) = J x y := by
    simpa only [Nat.sub_zero, a', J] using exports_condMean_translate hA hb ho hN m hν ht a y x
  simp only [Equiv.coe_addRight, hJ]

private theorem exports_reference_diagonal_translate (hA : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (a : TorusSite N)
    (x : TorusSite (b ^ (m - 0) * N)) :
    let a' : TorusSite (b ^ (m - 0) * N) := scaleSite (b ^ (m - 0)) a
    levelZeroCov b m N ν t x x = levelZeroCov b m N ν t (x + a') (x + a') := by
  intro a'
  let J := condMean b 0 m N ν t
  let C := refCov b m N ν t
  have hJ (y : TorusSite N) : J (x + a') (y + a) = J x y := by
    simpa only [Nat.sub_zero, a', J] using exports_condMean_translate hA hb ho hN m hν ht a y x
  simp only [levelZeroCov, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun z => ?_
  change J x z * C z y * J x y = J (x + a') (z + a) * C (z + a) (y + a) * J (x + a') (y + a)
  have hc : C (z + a) (y + a) = C z y := (exports_refCov_translate hA hb ho hN m hν ht a z y).1
  rw [hJ z, hJ y, hc]

/-- The subtracted quadratic and Wick quartic preserve the symmetries
of the energy to which the expansion is applied. -/
public theorem exports_expandRemainder_regular (hA : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (g : ℝ) {H : TorusField N → ℝ} (hH : IsRegularEnergy H) :
    let R := expandRemainder b m N ν t g H
    ContDiff ℝ ∞ R ∧ (∀ φ, R (-φ) = R φ) ∧
      ∀ a φ, R (fun x => φ (x + a)) = R φ := by
  intro R
  have hQ : ContDiff ℝ ∞ (refQuad b m N ν t) := by
    unfold refQuad Matrix.mulVec dotProduct
    fun_prop
  have hV : ContDiff ℝ ∞ (quarticPart b m N ν t g) := by
    unfold quarticPart Matrix.mulVec dotProduct
    fun_prop
  refine ⟨((hH.1.sub contDiff_const).sub hQ).sub hV, ?_, ?_⟩
  · intro φ
    simp only [R, expandRemainder, hH.2.1, refQuad, Matrix.mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg, quarticPart, Pi.neg_apply, Even.neg_pow (by decide : Even 4),
      Even.neg_pow (by decide : Even 2)]
  · intro a φ
    have hq : refQuad b m N ν t (fun x => φ (x + a)) = refQuad b m N ν t φ := by
      unfold refQuad dotProduct Matrix.mulVec
      congr 1
      let C := (refCov b m N ν t)⁻¹
      change (∑ x, φ (x + a) * ∑ y, C x y * φ (y + a)) =
        ∑ x, φ x * ∑ y, C x y * φ y
      refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
      change φ (x + a) * (∑ y, C x y * φ (y + a)) =
        φ (x + a) * ∑ y, C (x + a) y * φ y
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => ?_
      change C x y * φ (y + a) = C (x + a) (y + a) * φ (y + a)
      have hc : C (x + a) (y + a) = C x y := (exports_refCov_translate hA hb ho hN m hν ht a x y).2
      rw [hc]
    have hv : quarticPart b m N ν t g (fun x => φ (x + a)) = quarticPart b m N ν t g φ := by
      unfold quarticPart
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight (scaleSite (b ^ (m - 0)) a)) _ _ fun x => ?_
      simp only [Equiv.coe_addRight, exports_reference_row_translate hA hb ho hN hν ht a x φ,
        exports_reference_diagonal_translate hA hb ho hN hν ht a x]
    simp only [R, expandRemainder, hH.2.2.1.1, hq, hv]

private theorem exports_wickCube_smooth (j : TorusSite N) :
    ContDiff ℝ ∞ (wickCube b m N ν t j) := by
  unfold wickCube
  refine ContDiff.sum fun x _ => ContDiff.sum fun y _ => contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ?_)
  have hJ : ContDiff ℝ ∞ (fun φ => (condMean b 0 m N ν t *ᵥ φ) x) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact (hJ.pow 3).sub (contDiff_const.mul hJ)

private theorem exports_wickCube_odd (j : TorusSite N) (φ : TorusField N) :
    wickCube b m N ν t j (-φ) = -wickCube b m N ν t j φ := by
  unfold wickCube
  simp only [Matrix.mulVec_neg, Pi.neg_apply, Odd.neg_pow (by decide : Odd 3), mul_neg, neg_sub_neg]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

private theorem exports_wickCube_translate (hA : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (j a : TorusSite N) (φ : TorusField N) :
    wickCube b m N ν t j (fun x => φ (x + a)) =
      Complex.exp (-(wavePhase j a * Complex.I)) * wickCube b m N ν t j φ := by
  let J := condMean b 0 m N ν t
  let P (x : TorusSite (b ^ (m - 0) * N)) (ψ : TorusField N) :=
    (J *ᵥ ψ) x ^ 3 - 3 * levelZeroCov b m N ν t x x * (J *ᵥ ψ) x
  let a' : TorusSite (b ^ (m - 0) * N) := scaleSite (b ^ (m - 0)) a
  let u := Complex.exp (-(wavePhase j a * Complex.I))
  let G (x : TorusSite (b ^ (m - 0) * N)) : ℂ := wave j (fun y => J x y)
  have he (ψ : TorusField N) :
      wickCube b m N ν t j ψ = ∑ x, G x * (P x ψ : ℂ) := by
    unfold wickCube G wave P
    simp only [Finset.sum_mul, J]
  have hP (x : TorusSite (b ^ (m - 0) * N)) :
      P x (fun y => φ (y + a)) = P (x + a') φ := by
    simp only [P, J, a', exports_reference_row_translate hA hb ho hN hν ht a x φ,
      exports_reference_diagonal_translate hA hb ho hN hν ht a x]
  have hJ (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N) :
      J (x + a') (y + a) = J x y := by
    simpa only [Nat.sub_zero, a', J] using exports_condMean_translate hA hb ho hN m hν ht a y x
  have hG (x : TorusSite (b ^ (m - 0) * N)) : G x = u * G (x + a') := by
    have hh := exports_wave_translate j a (fun y => J (x + a') y)
    change wave j (fun y => J (x + a') (y + a)) = u * G (x + a') at hh
    simpa only [hJ, G] using hh
  rw [he, he, Finset.mul_sum]
  change (∑ x, G x * (P x (fun y => φ (y + a)) : ℂ)) = ∑ x, u * (G x * (P x φ : ℂ))
  refine Fintype.sum_equiv (Equiv.addRight a') _ _ fun x => ?_
  change G x * (P x (fun y => φ (y + a)) : ℂ) = u * (G (x + a') * (P (x + a') φ : ℂ))
  rw [hP x, hG x, mul_assoc]

/-- The Wick cube is smooth, odd, and has the wave's translation character. -/
public theorem exports_wickCube_regular (hA : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (j : TorusSite N) :
    let F := wickCube b m N ν t j
    ContDiff ℝ ∞ F ∧ (∀ φ, F (-φ) = -F φ) ∧
      ∀ a φ, F (fun x => φ (x + a)) = Complex.exp (-(wavePhase j a * Complex.I)) * F φ :=
  ⟨exports_wickCube_smooth j, exports_wickCube_odd j, exports_wickCube_translate hA hb ho hN hν ht j⟩

end Phi44.Proofs
