module

public import YMFlow.M1.Proofs.CondLaw.Marg
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10

/-!
# CondLaw, helper: the disintegration of the triple (Statement 6.7(a), lower integrals)

`∫⁻ g d fullJoint = ∫⁻_V ∫⁻ g(·,V) d condLaw_V d law_{m+1}` and the Borel measurability of
`V ↦ ∫⁻ g(·,V) d condLaw_V`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem disint_lintegral (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ p, g p ∂(F.fullJoint m hm1) =
      ∫⁻ V, (∫⁻ q, g (q, V) ∂(F.condLaw m hm1 V)) ∂(F.law (m + 1) hm1) := by
  have hf : Measurable fun p : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 p.2 p.1 :=
    (Lib.Misc.measurable_cd F m hm1).const_mul _
  rw [fullJoint_eq hl hr, law_succ_eq hl hr,
    lintegral_withDensity_eq_lintegral_mul _ hf hg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pd F m hm1)
      (Lib.Misc.measurable_lintegral_condLaw F m hm1 g hg),
    lintegral_prod_symm _ (hf.mul hg).aemeasurable]
  refine lintegral_congr fun V => ?_
  simp only [Pi.mul_apply]
  have hgV : Measurable fun x : F.Fine m × Ω (F.side (m + 1)) => g (x, V) :=
    hg.comp (measurable_id.prodMk measurable_const)
  rw [Lib.Misc.lintegral_condLaw F m hm1 V (fun x => g (x, V)) hgV]
  obtain ⟨h0, h1⟩ := Lib.Misc.lintegral_cd_ne F m hm1 V
  have : ∀ x : F.Fine m × Ω (F.side (m + 1)),
      _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 V x * g (x, V) =
        _root_.YMFlow.CondLaw.normFactor F m * (F.condDensity m hm1 V x * g (x, V)) :=
    fun x => mul_assoc _ _ _
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (normFactor_ne F m).2, pd, mul_assoc,
    ← mul_assoc (∫⁻ p, F.condDensity m hm1 V p ∂Lib.Misc.nu F m),
    ENNReal.mul_inv_cancel h0 h1, one_mul]

end YMFlow.M1.CondLaw
