module

public import SigmaModel.Proofs.FieldLimit.Weights.JetBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! FieldLocalization, L7890–L7896: integral preservation and uniform weighted jets. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace FieldLocalization

private theorem compact_of_radius {f : E2 → ℝ} {r : ℝ}
    (hf : ∀ x, r < ‖x‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun h => hx (hf x h)

private theorem compact_jet_bound {f : E2 → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hs : HasCompactSupport f) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k ≤ j, ∀ x,
      (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  classical
  have hb (k : Fin (j + 1)) : ∃ B : ℝ, ∀ x : E2,
      (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ (k : ℕ) f x‖ ≤ B := by
    have hc := (hf.continuous_iteratedFDeriv (m := (k : ℕ)) (by simp)).norm
    have hcont : Continuous (fun x : E2 => (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ (k : ℕ) f x‖) := (by fun_prop : Continuous _).mul hc
    obtain ⟨B, hB⟩ := hcont.bddAbove_range_of_hasCompactSupport
      ((hs.iteratedFDeriv k).norm.mul_left)
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  choose B hB using hb
  refine ⟨1 + ∑ k, max 0 (B k), by positivity, ?_⟩
  intro k hk x
  let i : Fin (j + 1) := ⟨k, by omega⟩
  calc
    _ ≤ B i := hB i x
    _ ≤ max 0 (B i) := le_max_right _ _
    _ ≤ ∑ k, max 0 (B k) := Finset.single_le_sum (fun _ _ => le_max_left _ _) (by simp)
    _ ≤ _ := by linarith

private theorem cutoff_bound {ζ : E2 → ℝ} (hζ : IsFieldCutoff ζ) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℝ, 1 ≤ m → ∀ k ≤ j, ∀ x : E2,
      ‖iteratedFDeriv ℝ k (fun y : E2 => ζ (m⁻¹ • y)) x‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := compact_jet_bound hζ.smooth (compact_of_radius hζ.zero) j
  refine ⟨B, hB, fun m hm k hk x => ?_⟩
  rw [iteratedFDeriv_comp_const_smul m⁻¹
    (hζ.smooth.of_le (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))),
    norm_smul, Real.norm_eq_abs, abs_pow]
  have hpow : |m⁻¹| ^ k ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hm)
  have hb' := hb k hk (m⁻¹ • x)
  have hw : 1 ≤ (1 + ‖m⁻¹ • x‖) ^ 8 :=
    one_le_pow₀ (by linarith [norm_nonneg (m⁻¹ • x)])
  calc
    _ ≤ 1 * ‖iteratedFDeriv ℝ k ζ (m⁻¹ • x)‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hb'

private theorem product_bound {j : ℕ} {g f : E2 → ℝ}
    (hg : ContDiff ℝ j g) (hf : ContDiff ℝ j f)
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : ∀ k ≤ j, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ B)
    (ha : ∀ k ≤ j, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (k : ℕ) (hk : k ≤ j) (x : E2) :
    (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k (fun y => g y * f y) x‖ ≤
      2 ^ j * B * A := by
  calc
    _ ≤ (1 + ‖x‖) ^ 8 * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k-i) f x‖ :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hg hf x (by exact_mod_cast hk))
        (by positivity)
    _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i g x‖ *
        ((1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ (k-i) f x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * A := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := by simpa using hi
      gcongr
      · exact hb i (hi'.trans hk) x
      · exact ha (k-i) ((Nat.sub_le ..).trans hk) x
    _ = 2 ^ k * B * A := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

private theorem localized_integrals {ζ h f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (hf : Continuous f) (hi : Integrable f) (m : ℝ) :
    Integrable (fieldLocalize ζ h m f) ∧
      (∫ x, fieldLocalize ζ h m f x) = ∫ x, f x ∧
      eLpNorm (fieldLocalize ζ h m f) 1 volume ≤ eLpNorm f 1 volume ∧
      |∫ y, (1 - ζ (m⁻¹ • y)) * f y| ≤ ∫ x, ‖f x‖ := by
  let cut : E2 → ℝ := fun x => ζ (m⁻¹ • x)
  let tail : E2 → ℝ := fun x => (1 - cut x) * f x
  let c : ℝ := ∫ x, tail x
  have hc : Continuous cut := hζ.smooth.continuous.comp (by fun_prop)
  have hcut (x : E2) : 0 ≤ cut x ∧ cut x ≤ 1 := hζ.unitInterval _
  have hhi : Integrable h :=
    hh.smooth.continuous.integrable_of_hasCompactSupport (compact_of_radius hh.support)
  have hci : Integrable (fun x => cut x * f x) := by
    refine hi.norm.mono' (hc.mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    change ‖cut x * f x‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_eq_abs (cut x), abs_of_nonneg (hcut x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcut x).2
  have hti : Integrable tail := by
    refine hi.norm.mono' ((continuous_const.sub hc).mul hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖(1 - cut x) * f x‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_eq_abs (1 - cut x), abs_of_nonneg (by linarith [(hcut x).2])]
    nlinarith [(hcut x).1, norm_nonneg (f x)]
  have hcn : |c| ≤ ∫ x, ‖tail x‖ := by simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume) tail)
  have hti' : (∫ x, ‖tail x‖) ≤ ∫ x, ‖f x‖ := by
    apply integral_mono hti.norm hi.norm
    intro x
    change ‖(1 - cut x) * f x‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_eq_abs (1 - cut x), abs_of_nonneg (by linarith [(hcut x).2])]
    nlinarith [(hcut x).1, norm_nonneg (f x)]
  have hg : Integrable (fieldLocalize ζ h m f) := hci.add (hhi.const_mul c)
  have hsum : (∫ x, cut x * f x) + c = ∫ x, f x := by
    rw [show c = ∫ x, tail x from rfl, ← integral_add hci hti]
    congr 1
    ext x
    dsimp [tail]
    ring
  refine ⟨hg, ?_, ?_, hcn.trans hti'⟩
  · change (∫ x, cut x * f x + c * h x) = _
    rw [integral_add hci (hhi.const_mul c), integral_const_mul, hh.integral, mul_one, hsum]
  · have hsplit : (∫ x, ‖cut x * f x‖) + (∫ x, ‖tail x‖) = ∫ x, ‖f x‖ := by
      rw [← integral_add hci.norm hti.norm]
      congr 1
      ext x
      change ‖cut x * f x‖ + ‖(1 - cut x) * f x‖ = _
      rw [norm_mul, norm_mul, Real.norm_eq_abs (cut x), Real.norm_eq_abs (1 - cut x),
        abs_of_nonneg (hcut x).1, abs_of_nonneg (by linarith [(hcut x).2])]
      ring
    have hbound : (∫ x, ‖fieldLocalize ζ h m f x‖) ≤ ∫ x, ‖f x‖ := by
      calc
        _ ≤ ∫ x, ‖cut x * f x‖ + ‖c * h x‖ :=
          integral_mono hg.norm (hci.norm.add (hhi.const_mul c).norm)
            (fun x => norm_add_le _ _)
        _ = (∫ x, ‖cut x * f x‖) + |c| := by
          rw [integral_add hci.norm (hhi.const_mul c).norm]
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hh.nonneg _)]
          rw [integral_const_mul, hh.integral, mul_one]
        _ ≤ _ := by linarith only [hsplit, hcn]
    rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hg,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    exact ENNReal.ofReal_le_ofReal hbound

end FieldLocalization

open FieldLocalization in
theorem FieldLocalization.proof : FieldLocalization.Stmt := by
  intro ζ h hζ hh j
  obtain ⟨B, hB, hb⟩ := cutoff_bound hζ j
  obtain ⟨D, hD, hd⟩ := compact_jet_bound hh.smooth (compact_of_radius hh.support) j
  let I : ℝ := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let C : ℝ := (j + 1 : ℕ) * (2 ^ j * B + I * D)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun m hm f hf hj => ?_⟩
  let A := (fieldJet j f).toReal
  let cut : E2 → ℝ := fun x => ζ (m⁻¹ • x)
  let c : ℝ := ∫ y, (1 - cut y) * f y
  have ha (k : ℕ) (hk : k ≤ j) (x : E2) := fieldJet_pointwise hk hj x
  obtain ⟨hi, hif⟩ := fieldDecay_integral_bound hf.continuous
    (fun x => by simpa only [norm_iteratedFDeriv_zero] using ha 0 (Nat.zero_le j) x)
  obtain ⟨hg, hmass, hL1, htail⟩ := localized_integrals hζ hh hf.continuous hi m
  have hc : |c| ≤ A * I := htail.trans hif
  have hcut : ContDiff ℝ j cut := (hζ.smooth.of_le (by simp)).comp
    (by fun_prop : ContDiff ℝ j (fun x : E2 => m⁻¹ • x))
  have hs : ContDiff ℝ j h := hh.smooth.of_le (by simp)
  have hp : ContDiff ℝ j (fun x => cut x * f x) := hcut.mul hf
  have hch : ContDiff ℝ j (fun x => c * h x) := contDiff_const.mul hs
  refine ⟨hi, hg, hp.add hch, ?_, hmass, hL1, ?_, ?_⟩
  · intro x hx
    have hnorm : 2 < ‖m⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
      exact (lt_div_iff₀ (by positivity)).2 hx
    simp [fieldLocalize, hζ.zero _ hnorm, hh.support x (by linarith)]
  · have hbound (k : ℕ) (hk : k ≤ j) (x : E2) :
        (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k (fieldLocalize ζ h m f) x‖ ≤
          (2 ^ j * B + I * D) * A := by
      have hp' : ContDiff ℝ k (fun x => cut x * f x) := hp.of_le (by exact_mod_cast hk)
      have hh' : ContDiff ℝ k h := hs.of_le (by exact_mod_cast hk)
      change (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k
        ((fun x => cut x * f x) + c • h) x‖ ≤ _
      have hsm : ContDiff ℝ k (c • h) := hh'.const_smul c
      rw [iteratedFDeriv_add_apply hp'.contDiffAt hsm.contDiffAt,
        iteratedFDeriv_const_smul_apply hh'.contDiffAt]
      calc
        _ ≤ (1 + ‖x‖) ^ 8 * (‖iteratedFDeriv ℝ k (fun x => cut x * f x) x‖ +
            ‖c • iteratedFDeriv ℝ k h x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ ≤ 2 ^ j * B * A + |c| * D := by
          rw [mul_add, norm_smul, Real.norm_eq_abs, mul_left_comm _ |c|]
          exact add_le_add
            (product_bound hcut hf hB.le ENNReal.toReal_nonneg (hb m hm) ha k hk x)
            (mul_le_mul_of_nonneg_left (hd k hk x) (abs_nonneg c))
        _ ≤ _ := by
          calc
            _ ≤ 2 ^ j * B * A + (A * I) * D := by gcongr
            _ = _ := by ring
    refine (fieldJet_le_of_pointwise (by positivity) hbound).trans ?_
    calc
      _ = ENNReal.ofReal (C * A) := by congr 1; dsimp [C]; ring
      _ = ENNReal.ofReal C * fieldJet j f := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hj.ne]
      _ ≤ _ := le_rfl
  · intro hsupport
    have hfix (x : E2) : cut x * f x = f x := by
      by_cases hx : ‖x‖ ≤ m
      · have hnorm : ‖m⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
          exact (div_le_iff₀ (by positivity)).2 (by simpa using hx)
        simp [cut, hζ.one _ hnorm]
      · simp [hsupport x (lt_of_not_ge hx)]
    have hzero : c = 0 := by
      have he : (fun y => (1 - cut y) * f y) = fun _ => 0 := by
        ext y
        rw [sub_mul, one_mul, hfix, sub_self]
      simp [c, he]
    ext x
    change cut x * f x + c * h x = f x
    simp [hfix, hzero]

end SigmaModel
