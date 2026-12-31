module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.S8b.Exports.ReferenceSymbol
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S12.Testing.Energy

/-! The force and wave variance bounds used at paper line 4345. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Testing

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

omit [NeZero N] in
private theorem realNorm_le {f : TorusField N → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : sqNorm μ f ≤ ENNReal.ofReal (a ^ 2)) :
    Real.sqrt (sqNorm μ f).toReal ≤ a := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq ha)

omit [NeZero N] in
private theorem memLp_of_sqNorm {F : TorusField N → ℂ}
    (hF : AEStronglyMeasurable F μ) (hfin : sqNorm μ F < ⊤) : MemLp F 2 μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

omit [NeZero N] in
/-- Add back the Wick correction in (S4) and use the smallness of the coupling. -/
public theorem projected_force_norm {Y L W : TorusField N → ℂ} {C ν g : ℝ}
    (hC : 0 ≤ C) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hY : MemLp Y 2 μ) (hL : MemLp L 2 μ) (hW : AEStronglyMeasurable W μ)
    (hLW : sqNorm μ (perpPart μ Y (L + ((ν ^ 2 * g : ℝ) : ℂ) • W)) ≤
      ENNReal.ofReal ((C * g ^ 2) ^ 2))
    (hWick : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2)) :
    Real.sqrt (sqNorm μ (perpPart μ Y L)).toReal ≤ (5 * C) * g := by
  let a := ((ν ^ 2 * g : ℝ) : ℂ)
  let c := l2Inner μ Y W / ((sqNorm μ Y).toReal : ℂ)
  have hP : MemLp (perpPart μ Y W) 2 μ :=
    memLp_of_sqNorm (hW.sub (hY.const_smul c).aestronglyMeasurable)
      (hWick.trans_lt ENNReal.ofReal_lt_top)
  have he : W = perpPart μ Y W + c • Y := by
    funext x
    simp only [perpPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, sub_add_cancel]
  have hWL : MemLp W 2 μ := he.symm ▸ hP.add (hY.const_smul c)
  let A := perpPart μ Y (L + a • W)
  let B := perpPart μ Y L
  let P := perpPart μ Y W
  have hA := exports_memLp_perpPart hY (hL.add (hWL.const_smul a))
  have hB := exports_memLp_perpPart hY hL
  have hBA : B = A - a • P := by
    change perpPart μ Y L = perpPart μ Y (L + a • W) - a • perpPart μ Y W
    rw [exports_perpPart_add_smul hY hL hWL, add_sub_cancel_right]
  have hLp : hB.toLp B = hA.toLp A - a • hP.toLp P := by
    calc
      _ = (hA.sub (hP.const_smul a)).toLp (A - a • P) :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hBA))
      _ = _ := rfl
  have h := norm_sub_le (hA.toLp A) (a • hP.toLp P)
  rw [← hLp, norm_smul, norm_toLp_eq_sqrt_sqNorm hB, norm_toLp_eq_sqrt_sqNorm hA,
    norm_toLp_eq_sqrt_sqNorm hP, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg ν) hg.1)] at h
  have hv : ν ^ 2 ≤ 4 := by
    have hh := mul_nonneg (show 0 ≤ ν + 2 by linarith [hν.1]) (sub_nonneg.mpr hν.2)
    nlinarith only [hh]
  have hgg : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg.1 (sub_nonneg.mpr hg.2)]
  exact h.trans (calc
    _ ≤ C * g ^ 2 + (ν ^ 2 * g) * C := add_le_add (realNorm_le (mul_nonneg hC (sq_nonneg _)) hLW)
      (mul_le_mul_of_nonneg_left (realNorm_le hC hWick) (mul_nonneg (sq_nonneg _) hg.1))
    _ ≤ C * g + (4 * g) * C := add_le_add (mul_le_mul_of_nonneg_left hgg hC)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hg.1) hC)
    _ = _ := by ring)

/-- The reference inverse variance is bounded independently of the level and the momentum. -/
public theorem wave_inverse_norm {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (hn : Even N)
    (j : ℕ) {ν t C g : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) (q : TorusSite N)
    (he : ‖(((sqNorm μ (wave q)).toReal)⁻¹ : ℝ) -
        (convSymbol (refCov b j N ν t) q)⁻¹‖ ≤ C * g ^ 2) :
    (Real.sqrt (sqNorm μ (wave q)).toReal)⁻¹ ≤ Real.sqrt (52224 + C) := by
  obtain ⟨hcast, _, hp, hlo, _⟩ := exports_reference_symbol gaussianReferenceAlias hb ho hn j hν ht q
  let w := (convSymbol (refCov b j N ν t) q).re
  let δ := omegaSymbol (torusMomentum q) + t
  have hd : 0 < δ := add_pos_of_nonneg_of_pos
    ((by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm q ^ 2).trans (exports_omega_bounds q).1) ht.1
  have hd' : δ ≤ 17 := by
    dsimp only [δ]
    linarith only [(exports_omega_bounds q).2.2, ht.2]
  have hinv : w⁻¹ ≤ 52224 := by
    have hh := inv_le_inv₀ hp (div_pos (by norm_num : (0 : ℝ) < 1 / 3072) hd) |>.mpr hlo
    rw [inv_div] at hh
    exact hh.trans (by linarith only [hd'])
  have hδ : (sqNorm μ (wave q)).toReal⁻¹ ≤ 52224 + C := by
    have hRe := (Complex.re_le_norm _).trans he
    rw [hcast, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re] at hRe
    have hg' : g ^ 2 ≤ 1 := pow_le_one₀ hg.1 hg.2
    have hCg := mul_le_mul_of_nonneg_left hg' hC
    linarith only [hRe, hinv, hCg]
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt hδ

end Phi44.Proofs.S12Testing
