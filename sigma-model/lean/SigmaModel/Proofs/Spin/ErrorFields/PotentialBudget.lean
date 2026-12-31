module

public import SigmaModel.Proofs.Spin.Divergence.PotentialSetup
public import SigmaModel.Proofs.Spin.ErrorFields.FieldLp
public import SigmaModel.Proofs.Spin.Output.OutputScales

/-!
# Uniform derivative budgets of the auxiliary potential (L3322–L3328, L3582).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open Bg SpinOutput SpinDivergence
open scoped RealInnerProductSpace

theorem potential_budget {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (Ag : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular Ag)
    (hb : 0 < D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b*(2*D.σ^20) ≤ 1/2)
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hact : ∀ q, U (ambientConfig q) = D.action q)
    (V : Config ((spinAux L r).Grp 1) n) (R B : ℝ) (hR : 0 ≤ R)
    (hRle : R ≤ D.σ^20)
    (hclose : ∀ y, ‖(V y : Amb n)-SpinAuxiliary.pole V‖ ≤ spinNoise D.b*R/2)
    (hjet : ∀ (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ), ‖w‖ ≤ R →
      ∀ z j, j ≤ 4 → ‖iteratedFDeriv ℝ j (D.reducedPotential g e) (z,w)‖ ≤ B) :
    let W := D.potential g V
    ContDiff ℝ 2 W ∧ (∀ z i, |coordDeriv i W z| ≤ B) ∧
      ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ B := by
  intro W
  let e := SpinAuxiliary.pole V
  have hnoise : 0 < spinNoise D.b := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hnear (y) : ‖(V y : Amb n)-e‖ ≤ 1/2 := by
    refine (hclose y).trans ?_
    have h := mul_le_mul_of_nonneg_left hRle hnoise.le
    linarith
  have hpos (y) : 0 < inner ℝ (e : Amb n) (V y : Amb n) := by
    have h := norm_sub_sq_real (V y : Amb n) (e : Amb n)
    have h' := pow_le_pow_left₀ (norm_nonneg _) (hnear y) 2
    simp only [norm_eq_of_mem_sphere,one_pow] at h
    rw [real_inner_comm (V y : Amb n) (e : Amb n)]
    nlinarith
  have hclip (y) : (spinNoise D.b)⁻¹ * ‖project e (V y)‖ ≤ D.σ^20 := by
    change (spinNoise D.b)⁻¹ * ‖spinProj (e : Amb n) (V y : Amb n)‖ ≤ _
    rw [show spinProj (e : Amb n) (V y : Amb n) = spinProj e ((V y : Amb n)-(e : Amb n)) by
      rw [LocChordWindow.proj_sub, LocChordWindow.proj_self, sub_zero]]
    apply (inv_mul_le_iff₀ hnoise).2
    refine (LocChordWindow.proj_norm e _).trans ((hclose y).trans ?_)
    have h := mul_le_mul_of_nonneg_left hRle hnoise.le
    linarith [mul_nonneg hnoise.le hR]
  let w := fun i : (spinAux L r).Grp 1 × Fin n => D.coords V i.1 i.2
  have hw : ‖w‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro i
    refine (PiLp.norm_apply_le (D.coords V i.1) i.2).trans ?_
    unfold SpinAuxiliary.coords
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnoise.le)]
    change (spinNoise D.b)⁻¹ * ‖spinProj e (V i.1 : Amb n)‖ ≤ R
    rw [show spinProj (e : Amb n) (V i.1 : Amb n) = spinProj e ((V i.1 : Amb n)-(e : Amb n)) by
      rw [LocChordWindow.proj_sub, LocChordWindow.proj_self, sub_zero]]
    apply (inv_mul_le_iff₀ hnoise).2
    refine (LocChordWindow.proj_norm e _).trans ((hclose i.1).trans ?_)
    linarith [mul_nonneg hnoise.le hR]
  have hsm := fixed_potential_smooth D e g Ag hn hg hb hσ
    (hsmall.trans_lt (by norm_num)) U hU hact
      (id : ((spinAux L r).Grp 0 × Fin n → ℝ) → _) (fun _ => V)
      contDiff_id contDiff_const (fun _ => rfl)
  have hred := reduced_potential_smooth D e g Ag hn hg hb hσ
    (hsmall.trans_lt (by norm_num)) U hU hact
  have H := fixed_output_potential_bounds D g V hnoise hσ hpos hclip B
    (fun z => ⟨(hred.contDiffAt.of_le (by norm_num)),
      fun j hj => hjet e w hw z j (by omega)⟩)
  exact ⟨hsm.of_le (by simp),fun z i => (H z).2.1 i,fun z i j => (H z).2.2 i j⟩

end SigmaModel.SpinErrorFieldsBounds

