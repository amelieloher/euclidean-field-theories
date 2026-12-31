module

public import KPZ.Defs.StationaryLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Linear combinations of spatial fields and their probability moments. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LinearExpansion

theorem real_moment_of_enorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ≥0∞} (hU : AEMeasurable U P) {p : ℝ≥0∞} :
    eLpNorm (fun ω => (U ω).toReal) p P ≤ eLpNorm U p P := by
  apply eLpNorm_mono_enorm hU.ennreal_toReal.aestronglyMeasurable
  intro ω
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
  exact ENNReal.ofReal_toReal_le

theorem scaled_sum_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ≥0∞} {X Y : Ω → ℝ} {a b A B : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hU : AEMeasurable U P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    (hx : eLpNorm X p P ≤ ENNReal.ofReal A) (hy : eLpNorm Y p P ≤ ENNReal.ofReal B)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : ∀ᵐ ω ∂P, U ω ≤ ENNReal.ofReal (a * X ω + b * Y ω)) :
    eLpNorm U p P ≤ ENNReal.ofReal (a*A + b*B) := by
  have hm : eLpNorm U p P ≤ eLpNorm (a • X + b • Y) p P := by
    refine eLpNorm_mono_enorm_ae hU.aestronglyMeasurable ?_
    filter_upwards [hdom] with ω hw
    rw [enorm_eq_self, ← ofReal_norm, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul,
      Real.norm_of_nonneg (add_nonneg (mul_nonneg ha (hX _)) (mul_nonneg hb (hY _)))]
    exact hw
  refine hm.trans ((eLpNorm_add_le hp).trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, ← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ENNReal.ofReal_add (mul_nonneg ha hA)
    (mul_nonneg hb hB), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  exact add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)

theorem spatial_norm_add {j : ℕ} {f g : Plane → ℝ} (hf : ContDiff ℝ (j : ℕ∞) f)
    (hg : ContDiff ℝ (j : ℕ∞) g) :
    spatialCnNorm j (f + g) ≤ spatialCnNorm j f + spatialCnNorm j g := by
  unfold spatialCnNorm
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  have hi : ((i : ℕ) : WithTop ℕ∞) ≤ (j : ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [iteratedFDeriv_add_apply (hf.of_le hi).contDiffAt (hg.of_le hi).contDiffAt]
  exact (enorm_add_le _ _).trans (add_le_add
    ((le_iSup (fun y => ‖iteratedFDeriv ℝ (i : ℕ) f y‖ₑ) x).trans
      (le_iSup (fun k : Fin (j+1) => ⨆ y, ‖iteratedFDeriv ℝ (k : ℕ) f y‖ₑ) i))
    ((le_iSup (fun y => ‖iteratedFDeriv ℝ (i : ℕ) g y‖ₑ) x).trans (le_iSup (fun k : Fin (j+1) => ⨆ y, ‖iteratedFDeriv ℝ (k : ℕ) g y‖ₑ) i)))

theorem spatial_norm_smul {j : ℕ} {f : Plane → ℝ} (hf : ContDiff ℝ (j : ℕ∞) f) (a : ℝ) :
    spatialCnNorm j (a • f) ≤ ENNReal.ofReal |a| * spatialCnNorm j f := by
  unfold spatialCnNorm
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  have hi : ((i : ℕ) : WithTop ℕ∞) ≤ (j : ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  change ‖iteratedFDeriv ℝ (i : ℕ) (fun y => a • f y) x‖ₑ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le hi).contDiffAt, ← ofReal_norm, norm_smul,
    Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm]
  exact mul_le_mul_right ((le_iSup (fun y => ‖iteratedFDeriv ℝ (i : ℕ) f y‖ₑ) x).trans
    (le_iSup (fun k : Fin (j+1) => ⨆ y, ‖iteratedFDeriv ℝ (k : ℕ) f y‖ₑ) i)) _

theorem spatial_add_scaled_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → Plane → ℝ} {j : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {a A B : ℝ}
    (hf : ∀ᵐ ω ∂P, ContDiff ℝ (j : ℕ∞) (f ω))
    (hg : ∀ᵐ ω ∂P, ContDiff ℝ (j : ℕ∞) (g ω))
    (hmf : AEMeasurable (fun ω => spatialCnNorm j (f ω)) P)
    (hmg : AEMeasurable (fun ω => spatialCnNorm j (g ω)) P)
    (hm : AEMeasurable (fun ω => spatialCnNorm j (f ω + a • g ω)) P)
    (hfinF : ∀ᵐ ω ∂P, spatialCnNorm j (f ω) < ⊤)
    (hfinG : ∀ᵐ ω ∂P, spatialCnNorm j (g ω) < ⊤)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : eLpNorm (fun ω => spatialCnNorm j (f ω)) q P ≤ ENNReal.ofReal A)
    (hG : eLpNorm (fun ω => spatialCnNorm j (g ω)) q P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => spatialCnNorm j (f ω + a • g ω)) q P ≤
      ENNReal.ofReal (A + |a| * B) := by
  refine (scaled_sum_moment hq hm zero_le_one (abs_nonneg a)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    ((real_moment_of_enorm hmf).trans hF) ((real_moment_of_enorm hmg).trans hG)
    hA hB ?_).trans_eq (by rw [one_mul])
  filter_upwards [hf, hg, hfinF, hfinG] with ω hfw hgw hfω hgω
  rw [one_mul, ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg a) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (abs_nonneg a), ENNReal.ofReal_toReal hfω.ne, ENNReal.ofReal_toReal hgω.ne]
  exact (spatial_norm_add hfw (contDiff_const.smul hgw)).trans
    (add_le_add le_rfl (spatial_norm_smul hgw a))

end KPZ.LinearExpansion
