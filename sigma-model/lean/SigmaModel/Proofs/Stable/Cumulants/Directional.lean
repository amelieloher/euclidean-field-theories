module

public import SigmaModel.Proofs.Stable.Cumulants.MixedPartial
public import SigmaModel.Proofs.Stable.Cumulants.Isotropy
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Pair
import Mathlib.Tactic.Ring

/-!
# RotorDirectionalCumulants

The two-direction cumulant bound with the same constant as the mixed logarithmic
derivative bound, L6542–L6547.
-/

public section

open MeasureTheory

namespace SigmaModel

open RotorCumulantSources

theorem RotorDirectionalCumulants.proof : RotorDirectionalCumulants.Stmt := by
  intro hfields hder hs hpos m C hm hC hlog d hd V _ _ g hg A B hab hA hB v hv k l hk hkm hl hlm
  obtain ⟨happrox, hdiff, hdisc⟩ := hfields m hm d hd V g hg A B hab hA hB v hv
  have h := (hlog _ happrox hdiff hdisc).2 k l hk hkm hl hlm
  rw [mixed_partial_eq_cumulant hder g A B v k l (by omega),
    mixed_partial_eq_cumulant hder g A B v 1 1 (by decide)] at h
  let F : Fin 2 → Config V (d + 1) → ℂ :=
    Fin.addCases (motive := fun _ => Config V (d + 1) → ℂ)
      (fun _ : Fin 1 => rotorDirectionalSource A v)
      (fun _ : Fin 1 => rotorDirectionalSource B v)
  have htwo := Bg.JointCumulantTwo.proof (g.law (d + 1)) F
  simp only [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl,
    F, Fin.addCases_left, Fin.addCases_right, integral_directionalSource_eq_zero hs,
    zero_mul, sub_zero] at htwo
  rw [htwo] at h
  have hbound := neg_re_source_product_le hs g A B v hv
    (hpos (d + 1) (Nat.succ_pos _) V g hg)
  refine h.trans ((mul_le_mul_of_nonneg_left hbound hC.le).trans_eq ?_)
  ring

end SigmaModel
