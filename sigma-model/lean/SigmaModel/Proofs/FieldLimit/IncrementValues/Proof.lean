module

public import SigmaModel.Proofs.FieldLimit.IncrementValues.Static
public import SigmaModel.Proofs.FieldLimit.IncrementValues.Time

/-! # FieldIncrementValues (L8099–L8103, L8139–L8143)

The zero-mass test is first compared to the cell average at a grid power
within a fixed factor of the observation length. Translation places the
test inside that cell, so its terminal average is zero. The finer-level
sum has the logarithmic bound, and a finite time partition controls the anchor.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open FieldIncrementValuesAux in
theorem FieldIncrementValues.proof_of (split : FieldSplit.Stmt)
    (inc : FieldIncrements.Stmt) : FieldIncrementValues.Stmt := by
  intro n hn a ha
  obtain ⟨βs, hβs, hs⟩ := static_bound split n hn a ha
  obtain ⟨βi, hβi, hi⟩ := inc n hn a ha
  refine ⟨max βs βi, hβs.trans_le (le_max_left _ _), ?_⟩
  intro h hh T A hT hA p hp
  obtain ⟨W, hWh, hhm⟩ := anchor_bv hh
  have hW := hWh.2.2.2.1
  have hp' : 2 ≤ 2 * (p : ℝ) := by
    have h := (show (1 : ℝ) ≤ p by exact_mod_cast hp)
    linarith
  obtain ⟨Cs, Ms, hCs, hMs, hs⟩ := hs (max A 1) (1 + W) (le_max_right _ _)
    (by linarith) (2 * (p : ℝ)) hp'
  obtain ⟨Ci, Mi, hCi, hMi, hi⟩ := hi 1 zero_lt_one p hp
  let D := (fieldBVSize h W).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hsize : fieldBVSize h W = ENNReal.ofReal D := by
    unfold D
    apply (ENNReal.ofReal_toReal ?_).symm
    unfold fieldBVSize
    rw [hhm]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, hWh.2.2.1.eLpNorm_ne_top⟩, ENNReal.ofReal_ne_top⟩
  let N := ⌈T⌉₊
  let C := Cs + (N : ℝ) * (Ci * D)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, max Ms Mi, hC, hMs.trans (le_max_left _ _), ?_⟩
  intro β R _ r B hr Ω _ P _ q hq f V s t hf hs0 hs1 hf1 hBV ht
  have hrS : IsFieldRange n a βs Ms β R r B :=
    ⟨(le_max_left _ _).trans hr.1, hr.2.1, hr.2.2.1,
      (le_max_left _ _).trans hr.2.2.2.1, (le_max_left _ _).trans hr.2.2.2.2.1,
      hr.2.2.2.2.2⟩
  have hrI : IsFieldRange n a βi Mi β R r B :=
    ⟨(le_max_right _ _).trans hr.1, hr.2.1, hr.2.2.1,
      (le_max_right _ _).trans hr.2.2.2.1, (le_max_right _ _).trans hr.2.2.2.2.1,
      hr.2.2.2.2.2⟩
  let x := s⁻¹
  have hx : 1 ≤ x := (one_le_inv₀ hs0).mpr hs1
  have hV : V ≤ x := by
    have h : ENNReal.ofReal V ≤ fieldBVSize f V := by
      unfold fieldBVSize
      exact le_add_self
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ x)).mp (h.trans hBV)
  let c := ∫ y, f y
  let g := fun y => f y - c * h y
  obtain ⟨hc, hg, hg1, hg0⟩ := zero_mass_profile hh hWh hf hf1
  have hvar : V + W ≤ (1 + W) * x := by nlinarith [mul_nonneg hW (sub_nonneg.mpr hx)]
  let p' : ℝ≥0∞ := 2 * p
  have hpr : ENNReal.ofReal (2 * (p : ℝ)) = p' := by
    simp [p', ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hp1 : 1 ≤ p' := by
    rw [← hpr]
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  have hstat := hs β R r B hrS g (V + W) x hg hx hg1 hvar hg0
  rw [hpr] at hstat
  let τ := (t * pointTime β r).toNNReal
  have hmap := stationary_map hn hr.2.1 (hβs.trans_le hrS.1) hq τ
  have hstat' : eLpNorm (fun o => fieldSpinValue β r B g (q τ o)) p' P ≤
      ENNReal.ofReal (Cs * (1 + Real.log x) ^ (3 / 2 : ℝ)) := by
    change eLpNorm (fieldSpinValue β r B g ∘ q τ) p' P ≤ _
    have hgc : Integrable g := hg.2.1
    rw [← eLpNorm_map_measure (continuous_value hgc β r B).aestronglyMeasurable
      (hq.measurable τ).aemeasurable, hmap]
    exact hstat
  let F (v : ℝ) := fun o => fieldSpinValue β r B h (q ((v * pointTime β r).toNNReal) o)
  have hshort (v δ : ℝ) (hv : 0 ≤ v) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      eLpNorm (F (v + δ) - F v) p' P ≤ ENNReal.ofReal (Ci * D) := by
    have h := hi β R r B hrI Ω P q hq h W v δ hWh hv hδ hδ1
    refine h.trans ?_
    rw [hsize, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hδpow := Real.rpow_le_one hδ.le hδ1 (by norm_num : 0 ≤ (1 / 4 : ℝ))
    nlinarith [mul_nonneg (mul_nonneg hCi.le hD) (sub_nonneg.mpr hδpow)]
  have hlong := long_increment P hp1 F (Ci * D) T (by positivity) hT hshort t ht
  have hcn : ‖c‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_one.mpr hc
  have hanchor : eLpNorm (c • (F t - F 0)) p' P ≤
      ENNReal.ofReal ((N : ℝ) * (Ci * D)) := by
    rw [eLpNorm_const_smul]
    exact (mul_le_mul' hcn hlong).trans_eq (one_mul _)
  have he : (fun o => fieldAnchoredValue β r B h f (fun u => q u o) t) =
      (fun o => fieldSpinValue β r B g (q τ o)) + c • (F t - F 0) := by
    funext o
    have hpair := anchored_value_eq β r B hWh.2.1 hf.2.1 (fun u => q u o) t
    dsimp only at hpair
    change _ = fieldSpinValue β r B g (q τ o) +
      c • (fieldSpinValue β r B h (q τ o) -
        fieldSpinValue β r B h (q ((0 * pointTime β r).toNNReal) o))
    simpa only [zero_mul, Real.toNNReal_zero] using hpair
  rw [he]
  refine (eLpNorm_add_le hp1).trans ((add_le_add hstat' hanchor).trans ?_)
  have hlog : 1 ≤ (1 + Real.log x) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Real.log_nonneg hx]) (by norm_num)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) * (Ci * D) by positivity) (sub_nonneg.mpr hlog)]

end SigmaModel
