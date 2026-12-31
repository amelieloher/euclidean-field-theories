module

public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Weights
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Weighted

/-! Assemble the value and length defect estimates of FieldValueAnchor, L7954–L7957. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- The averaging step requires only uniform local direction and chord moments. -/
theorem averaging {n L R k : ℕ} [NeZero L] [NeZero R] (hn : 3 ≤ n)
    {β c m : ℝ} {S : ℕ → ℝ} (hm : 2 ≤ m)
    (ρ : ℝ → ℝ) {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    {p : ℝ≥0} (hp : 1 ≤ p)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hy : ∀ z q, ‖fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k z q‖ ≤ 1)
    (hym : ∀ z, StronglyMeasurable
      (fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k z))
    (hdef : ∀ z, SpinLpLe (torusLaw β R R n) p
      (fun q => 1 - ‖fieldDirection (L := L) ρ c S k z q‖ ^ 2) A)
    (hchord : ∀ z, Bg.latticeRadius z ≤ 4*m^2 →
      SpinLpLe (torusLaw β R R n) (2*p)
        (fieldDirection (L := L) ρ c S k z - fieldDirection (L := L) ρ c S k 0) D) :
    let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    let ν := torusLaw β R R n
    (∀ q, ‖e q‖ ≤ 1) ∧
    eLpNorm (fun q => 1 - ‖e q‖ ^ 2) (p : ℝ≥0∞) ν ≤ ENNReal.ofReal (A + D^2) ∧
    ∀ f : E2 → ℝ, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) (p : ℝ≥0∞) ν ≤
        ENNReal.ofReal (Real.sqrt (S k) * D) * eLpNorm f 1 volume := by
  classical
  let y := fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k
  let ν := torusLaw β R R n
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  have hhi : Integrable h := hh.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun hx' => hx (hh.support x hx'))
  obtain ⟨s, hs, hr, hmass, _⟩ := weights hζ hh hhi hm
  let v := fieldWeight m⁻¹ (fieldLocalize ζ h m h)
  have hv (z : Lattice) : 0 ≤ v z :=
    integral_nonneg fun x => localization_nonneg hζ hh m x
  have hm1 : ∑ z ∈ s, v z = 1 := hmass.trans hh.integral
  have he (q : Config (Site R R) n) :
      fieldMeanAnchor (L := L) ρ c S k m ζ h q = ∑ z ∈ s, v z • y z q := by
    unfold fieldMeanAnchor
    exact tsum_eq_sum (fun z hz => by
      change v z • y z q = 0
      rw [show v z = 0 from hs z hz, zero_smul])
  refine ⟨fun q => (he q) ▸ weighted_unit s v (fun z => y z q)
    (fun z _ => hv z) hm1 (fun z _ => hy z q), ?_, ?_⟩
  · simp_rw [he]
    exact (weighted_defect hp s v y (y 0) (fun z _ => hv z) hm1
      (fun z _ => hy z) (fun z _ => hym z) hA hD
      (fun z _ => hdef z) (fun z hz => hchord z (hr z hz))).2
  · intro f hf hf0
    obtain ⟨u, hu, hrad, hsum, habs⟩ := weights hζ hh hf hm
    let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
    have hsum0 : ∑ z ∈ u, w z = 0 := hsum.trans hf0
    have hch (z : Lattice) (hz : z ∈ u) : SpinLpLe ν p (y z - y 0) D := by
      have hc := hchord z (hrad z hz)
      refine ⟨hc.1, (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans hc.2⟩
      push_cast
      exact le_mul_of_one_le_left' (by norm_num)
    have hweighted := weighted_bound hp u w (fun z q => y z q - y 0 q) hD hch
    have hscaled := hweighted.smul (Real.sqrt (S k))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hscaled
    have hY : fieldSmooth (L := L) ρ c S k m ζ h f =
        (Real.sqrt (S k)) • (fun q => ∑ z ∈ u, w z • (y z q - y 0 q)) := by
      funext q
      change Real.sqrt (S k) • (∑' z, w z • y z q) =
        Real.sqrt (S k) • ∑ z ∈ u, w z • (y z q - y 0 q)
      congr 1
      rw [tsum_eq_sum (s := u) (fun z hz => by rw [show w z = 0 from hu z hz, zero_smul])]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
    rw [hY]
    have hnorm : eLpNorm f 1 volume = ENNReal.ofReal (∫ x, |f x|) := by
      rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hf]
      simp only [Real.norm_eq_abs]
    rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]
    exact (hscaled.mono (by rw [mul_assoc]; gcongr)).2

end SigmaModel.FieldValueAnchor
