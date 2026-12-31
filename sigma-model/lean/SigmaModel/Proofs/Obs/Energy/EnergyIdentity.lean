module

public import SigmaModel.Statements.Obs.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! `EnergyIdentity` (L1206–L1224). -/

public section

namespace SigmaModel

variable {𝔅 𝔅' 𝔜 ℌ : Type} [Fintype 𝔅] [Fintype 𝔅']
  [Fintype 𝔜] [Fintype ℌ] {n : ℕ} (D : EnergyData 𝔅 𝔅' 𝔜 ℌ n)

/-- the adjoint of a matrix acting on vector fields -/
private theorem adjoint {α β : Type} [Fintype α] [Fintype β] (A : α → β → ℝ)
    (v : α → Amb n) (w : β → Amb n) :
    ∑ b, inner ℝ (w b) (∑ a, A a b • v a) = ∑ a, inner ℝ (∑ b, A a b • w b) (v a) := by
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  exact Finset.sum_comm

private theorem sq (v : Amb n) : ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm

omit [Fintype 𝔅] [Fintype 𝔜] [Fintype ℌ] in
/-- the output side: `ζ·X' - |ζ|²/2` is the output energy plus `C_f` -/
private theorem output_term (hc : 0 ≤ D.c₀) (hu : 0 ≤ D.u') (f : 𝔅')
    (hm : D.mask' f = 0 ∨ D.mask' f = 1) :
    ∑ i, inner ℝ (D.ζ (i, f)) (D.X' (i, f)) - (∑ i, inner ℝ (D.ζ (i, f)) (D.ζ (i, f))) / 2 =
      ((if D.clip then surrogate D.c₀ D.d D.u' ‖D.grad' f‖
        else D.c₀ * ‖D.grad' f‖ ^ 2 / 2) +
        D.mask' f * (‖D.X' (1, f)‖ ^ 2 / 2)) + D.C f := by
  have hs : √D.c₀ * √D.c₀ = D.c₀ := Real.mul_self_sqrt hc
  have h1 : inner ℝ (D.ζ (1, f)) (D.X' (1, f)) - inner ℝ (D.ζ (1, f)) (D.ζ (1, f)) / 2 =
      D.mask' f * (‖D.X' (1, f)‖ ^ 2 / 2) := by
    have : D.ζ (1, f) = D.mask' f • D.X' (1, f) := by simp [EnergyData.ζ]
    rw [this, sq]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rcases hm with h | h <;> rw [h] <;> ring
  have h0 : inner ℝ (D.ζ (0, f)) (D.X' (0, f)) - inner ℝ (D.ζ (0, f)) (D.ζ (0, f)) / 2 =
      (if D.clip then surrogate D.c₀ D.d D.u' ‖D.grad' f‖
        else D.c₀ * ‖D.grad' f‖ ^ 2 / 2) + D.C f := by
    have e1 : D.X' (0, f) = √D.c₀ • D.grad' f := by simp [EnergyData.X']
    by_cases hL : D.Long f
    · have e2 : D.ζ (0, f) = √D.c₀ • ((D.u' / ‖D.grad' f‖) • D.grad' f) := by
        simp [EnergyData.ζ, hL]
      have hr : 0 < ‖D.grad' f‖ := hu.trans_lt hL.2
      have e3 : D.C f = (D.c₀ - D.d) * D.u' * ‖D.grad' f‖ - D.c₀ * D.u' ^ 2 / 2 := by
        simp [EnergyData.C, hL]
      rw [e1, e2, e3, hL.1]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        ite_true, surrogate, not_le.mpr hL.2, ite_false]
      field_simp
      linear_combination (2 * ‖D.grad' f‖ * D.u' - D.u' ^ 2) * hs
    · have e2 : D.ζ (0, f) = √D.c₀ • D.grad' f := by simp [EnergyData.ζ, hL]
      have e3 : D.C f = 0 := by simp [EnergyData.C, hL]
      have e4 : (if D.clip then surrogate D.c₀ D.d D.u' ‖D.grad' f‖
        else D.c₀ * ‖D.grad' f‖ ^ 2 / 2) =
          D.c₀ * ‖D.grad' f‖ ^ 2 / 2 := by
        split_ifs with h
        · have : ‖D.grad' f‖ ≤ D.u' := not_lt.mp fun h' => hL ⟨h, h'⟩
          simp [surrogate, this]
        · rfl
      rw [e1, e2, e3, e4]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      linear_combination (‖D.grad' f‖ ^ 2 / 2) * hs
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith

/-- The adjoint and clipping identity for the masked energies. -/
theorem EnergyIdentity.proof : EnergyIdentity.Stmt := by
  intro 𝔅 𝔅' 𝔜 ℌ _ _ _ _ n D hc hu hm
  -- the two adjoint identities
  have hM := adjoint D.isoM (Sum.elim D.X D.obs) D.ζ
  have hMM := adjoint D.isoM D.zw D.ζ
  have hNN := adjoint D.isoN D.Nζ D.ζ
  have hout := Finset.sum_congr rfl fun f (_ : f ∈ (Finset.univ : Finset 𝔅')) =>
    output_term D hc hu f (hm f)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type_right,
    inner_add_right] at hM hMM hNN
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at hout
  simp only [EnergyData.input, EnergyData.output, EnergyData.F, EnergyData.B, EnergyData.N,
    EnergyData.U, EnergyData.Z, sq, inner_sub_right, inner_add_right, inner_sub_left,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right] at hM hMM hNN hout ⊢
  have c1 : ∑ Y, inner ℝ (D.zw (Sum.inr Y)) (D.obs Y) =
      ∑ Y, inner ℝ (D.obs Y) (D.zw (Sum.inr Y)) :=
    Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  have z1 : ∀ ρ, ∑ x : 𝔅', ∑ y : Fin 2, D.isoM ρ (y, x) • D.ζ (y, x) = D.zw ρ := fun ρ => by
    rw [EnergyData.zw, Fintype.sum_prod_type_right]
  have z2 : ∀ h, ∑ x : 𝔅', ∑ y : Fin 2, D.isoN h (y, x) • D.ζ (y, x) = D.Nζ h := fun h => by
    rw [EnergyData.Nζ, Fintype.sum_prod_type_right]
  simp only [z1, z2] at hM hMM hNN
  linarith

end SigmaModel
