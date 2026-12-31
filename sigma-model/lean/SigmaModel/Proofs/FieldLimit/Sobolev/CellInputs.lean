module

public import SigmaModel.Proofs.FieldLimit.Sobolev.SpinTests

/-! Conversion of the corrected input estimates into spin cell path estimates
and scalar cutoff rescaling (L8280–L8287). -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap NNReal

namespace SigmaModel.FieldSobolev

theorem small_cell_increment {n R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β r B T C : ℝ} {h f : E2 → ℝ} {l : ℕ} {V : ℝ}
    {p : ℝ≥0∞} (hC : 0 ≤ C) {q : ℝ≥0 → Ω → Config (Site R R) n}
    (hf : Integrable f) (hsize : fieldBVSize f V ≤ ENNReal.ofReal ((2 : ℝ) ^ l))
    (Y : Ω → C(Icc 0 T, Amb n))
    (hY : ∀ o t, Y o t = fieldAnchoredValue β r B h f (fun u => q u o) t)
    (hi : ∀ t δ : ℝ, 0 ≤ t → 0 < δ → δ ≤ 1 →
      eLpNorm (fun o => fieldSpinValue β r B f (q (((t + δ) * pointTime β r).toNNReal) o) -
        fieldSpinValue β r B f (q ((t * pointTime β r).toNNReal) o)) p P ≤
        ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * fieldBVSize f V)
    (s t : Icc 0 T) (hd : dist s t ≤ 1) :
    eLpNorm (fun o => Y o t - Y o s) p P ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ l * (dist s t) ^ (1 / 4 : ℝ)) := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · have h := this t s (by rwa [dist_comm]) (le_of_not_ge hst)
    rw [dist_comm] at h
    rw [← eLpNorm_neg (f := fun o => Y o t - Y o s)]
    exact (show eLpNorm (fun o => -(Y o t - Y o s)) _ _ ≤ _ from by
      simpa only [neg_sub] using h)
  rcases hst.eq_or_lt with hst | hst
  · have he : s = t := Subtype.ext hst
    subst t
    simp
  let δ := (t : ℝ) - s
  have hδ : 0 < δ := sub_pos.mpr hst
  have hdist : dist s t = δ := by
    change dist (s : ℝ) (t : ℝ) = δ
    rw [dist_comm, Real.dist_eq, abs_of_nonneg hδ.le]
  have hδ₁ : δ ≤ 1 := hdist ▸ hd
  have he : (s : ℝ) + δ = t := by dsimp [δ]; ring
  have hb := hi s δ s.2.1 hδ hδ₁
  rw [he] at hb
  have heq (o : Ω) : Y o t - Y o s =
      fieldSpinValue β r B f (q ((t * pointTime β r).toNNReal) o) -
        fieldSpinValue β r B f (q ((s * pointTime β r).toNNReal) o) := by
    rw [hY o t, hY o s, anchored_sub hf]
  simp_rw [heq, hdist]
  refine hb.trans ((mul_le_mul' le_rfl hsize).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem cutoff_smul {n : ℕ} {α T : ℝ} {χ : E2 → ℝ} {u : ℝ → E2 → Amb n}
    {X : PathSpace n α T} (hX : IsCutoffPath χ u X) (c : ℝ) :
    IsCutoffPath (c • χ) u ((c : ℂ) • X) := by
  intro t g
  change ((c : ℂ) • X t).toDistr g = _
  rw [BesselPotentialSpace.toDistr_smul, smul_apply, hX t g, ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (c : ℂ) • ((g x * (χ x : ℂ)) • toC (u t x)) =
      (g x * ((c * χ x : ℝ) : ℂ)) • toC (u t x)
  rw [smul_smul, Complex.ofReal_mul]
  congr 1
  ring

theorem scaled_path_moment {n : ℕ} {α T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → PathSpace n α T) {c C : ℝ} (hc : 0 < c)
    (hEq : (fun o => ((c⁻¹ : ℝ) : ℂ) • X o) =ᵐ[P] Y)
    (hY : (∫⁻ o, ‖Y o‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal C) :
    (∫⁻ o, ‖X o‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (c ^ 2 * C) := by
  have heq : ∀ᵐ o ∂P, X o = (c : ℂ) • Y o := by
    filter_upwards [hEq] with o ho
    rw [← ho, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
      Complex.ofReal_one, one_smul]
  have he : ∀ᵐ o ∂P, ‖X o‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖Y o‖ₑ ^ 2 := by
    filter_upwards [heq] with o ho
    rw [ho, enorm_smul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hc.le, ← ENNReal.ofReal_pow hc.le]
  rw [lintegral_congr_ae he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul' le_rfl hY).trans_eq (ENNReal.ofReal_mul (sq_nonneg c)).symm

end SigmaModel.FieldSobolev
