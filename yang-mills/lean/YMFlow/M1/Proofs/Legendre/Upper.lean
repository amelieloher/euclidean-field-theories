module

public import YMFlow.M1.Proofs.Legendre.L2Var
public import YMFlow.M1.Proofs.Legendre.Meas
public import YMFlow.M1.Proofs.Legendre.Algebra
import YMFlow.Lib.Misc.Misc09

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace YMFlow.M1.Legendre

open YMFlow

variable {FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2} {η : ℝ} {K : Kern}

theorem pw_identity (S : Setup η K) {k : Dir → ℝ} (hk : hvec k ≠ 0) (x u : Dir → ℂ)
    (hx : star (hvec k) ⬝ᵥ x = 0) :
    2 * (star x ⬝ᵥ u).re - (star u ⬝ᵥ (K.symbolK k *ᵥ u)).re =
      (star x ⬝ᵥ (K.transInv k *ᵥ x)).re -
        (star (u - K.transInv k *ᵥ x) ⬝ᵥ (K.symbolK k *ᵥ (u - K.transInv k *ᵥ x))).re :=
  var_identity (mul_pos S.pos (Lib.Misc.hsq_pos_of_ne hk)) hk (S.herm k) (S.sym_h k) (S.hc k) x u hx

theorem pw_le (S : Setup η K) {k : Dir → ℝ} (hk : hvec k ≠ 0) (x u : Dir → ℂ)
    (hx : star (hvec k) ⬝ᵥ x = 0) :
    2 * (star x ⬝ᵥ u).re - (star u ⬝ᵥ (K.symbolK k *ᵥ u)).re ≤
      (star x ⬝ᵥ (K.transInv k *ᵥ x)).re := by
  rw [pw_identity S hk x u hx]
  have := Y_re_nonneg (mul_pos S.pos (Lib.Misc.hsq_pos_of_ne hk)).le (S.herm k) (S.sym_h k) (S.hc k)
    (u - K.transInv k *ᵥ x)
  linarith

theorem pw_eq (S : Setup η K) {k : Dir → ℝ} (hk : hvec k ≠ 0) (x : Dir → ℂ)
    (hx : star (hvec k) ⬝ᵥ x = 0) :
    2 * (star x ⬝ᵥ (K.transInv k *ᵥ x)).re -
        (star (K.transInv k *ᵥ x) ⬝ᵥ (K.symbolK k *ᵥ (K.transInv k *ᵥ x))).re =
      (star x ⬝ᵥ (K.transInv k *ᵥ x)).re := by
  rw [pw_identity S hk x _ hx]
  simp

/-- The upper bound of the variational formula. -/
theorem upper_bound (hAct : ActClause FT) (hL : L1Clause FT) (S : Setup η K)
    (L : Facts.LaplacianStmt) {f : Field ℤ ℝ} (hf : IsTestField f)
    (hV : Integrable (fun k => (star (fourierField f k) ⬝ᵥ (K.transInv k *ᵥ fourierField f k)).re)
      fourierMeasure) {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    2 * l2inner f A - K.pair A A ≤
      ∫ k, (star (fourierField f k) ⬝ᵥ (K.transInv k *ᵥ fourierField f k)).re ∂fourierMeasure := by
  obtain ⟨hI, hE⟩ := J_repr hAct hL S.wnorm S.transInv hf hA
  rw [hE]
  refine integral_mono_ae hI hV ?_
  filter_upwards [ae_good L] with k hk
  exact pw_le S hk.2 _ _ (star_hvec_fourier hf k)

end YMFlow.M1.Legendre
