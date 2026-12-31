module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Proofs.FormalZ.Norm4
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formalz, helper: (e.formalbound), `FormalZ.PartBound`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- The core of (e.formalbound): the constant depends on the rates and the bounds, not on `Γ`, `J`, `Y`, `f`. -/
theorem bound_core (K : Construction N ε) {c C ν : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hνc : ν ≤ c / 2) {CY : ℝ≥0∞} (hCY : CY ≠ ⊤) (j D : ℕ) :
    ∃ Cst : ℝ≥0∞, Cst ≠ ⊤ ∧ ∀ (Kq : Kern) (Y : ℕ → MFam (FineZ K.b) (Link ℤ) N) (f : ZPoly N),
      (∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e'))) →
      (∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1)))) →
      (∀ i, i + 1 ≤ j → (∀ d, i + 3 < d → Y (i + 1) d = 0) ∧
        ∀ d, kernANorm (posZ K.b) ν (Y (i + 1) d) ≤ CY) →
      f.DegLE D →
      ZPoly.wnorm ν (formalAvgZ (gammaZ K Kq) (jZ K Kq) Y j (f.toFine K.b)) ≤ Cst * ZPoly.wnorm ν f := by
  have hb : K.b ≠ 0 := K.b_pos.ne'
  have hM : (1 : ℝ≥0∞) + Lib.Majorant.mGc c C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Lib.Majorant.mGc_ne_top c C⟩
  have hYB : ((j + 3 : ℕ) : ℝ≥0∞) * CY ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hCY
  obtain ⟨C0, hC0, hmain⟩ := FN_eavg_le (N := N) (posZ K.b) hν (g := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (Lib.Majorant.mGc_ne_top c C) le_self_add hM le_self_add hM hYB j D
  refine ⟨C0 * ((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ D,
    ENNReal.mul_ne_top hC0 (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
      ENNReal.one_ne_top⟩)), ?_⟩
  intro Kq Y f hΓ hJ hY hf
  have hΨ : ∀ i, i + 1 ≤ j → Lib.Majorant.EF.DegLE (fun d s => ‖Y (i + 1) d s‖ₑ) (i + 3) ∧
      Lib.Majorant.YBound (posZ K.b) ν (fun d s => ‖Y (i + 1) d s‖ₑ) (((j + 3 : ℕ) : ℝ≥0∞) * CY) := by
    intro i hi
    refine ⟨fun d hd => funext fun s => by simp [(hY i hi).1 d hd], fun e y α => ?_⟩
    refine (Lib.Majorant.ybound K.b hν (Y (i + 1)) i (hY i hi).1 (hY i hi).2 e y α).trans (mul_le_mul' ?_ le_rfl)
    exact_mod_cast (by omega : i + 3 ≤ j + 3)
  calc ZPoly.wnorm ν (formalAvgZ (gammaZ K Kq) (jZ K Kq) Y j (f.toFine K.b))
      ≤ Lib.Majorant.FN (posZ K.b ∘ Sum.inr) ν
          (fun d s => ‖formalAvgZ (gammaZ K Kq) (jZ K Kq) Y j (f.toFine K.b) d s‖ₑ) := Lib.Majorant.wnorm_le_FN hb hν _
    _ ≤ Lib.Majorant.FN (posZ K.b ∘ Sum.inr) ν (eavg (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C)
          (fun i d s => ‖Y i d s‖ₑ) j (fun d s => ‖ZPoly.toFine K.b f d s‖ₑ)) :=
        Lib.Majorant.FN_mono _ _ (avg_le _ _ (Lib.Majorant.gam_dom K Kq hΓ) _ _ (Lib.Majorant.slot_dom K Kq hJ) _ (Lib.Majorant.slotS_dom K Kq hJ) Y _
          (fun _ _ _ => le_rfl) j _ _ (fun _ _ => le_rfl))
    _ ≤ C0 * Lib.Majorant.FN (posZ K.b) ν (fun d s => ‖ZPoly.toFine K.b f d s‖ₑ) :=
        hmain _ _ _ _ _ (Lib.Majorant.Gm_le hc.le hC) (Lib.Majorant.rowG hc hC hνc) (Lib.Majorant.rowS hb hc hC hνc) (Lib.Majorant.rowSJ hb hc hC hνc) hΨ
          (Lib.Majorant.toFine_degLE K.b hf)
    _ ≤ C0 * (((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ D * ZPoly.wnorm ν f) :=
        mul_le_mul' le_rfl (Lib.Majorant.FN_toFine_le K.b f D hf)
    _ = _ := (mul_assoc _ _ _).symm

end YMFlow.M2.Proofs.FormalZ
