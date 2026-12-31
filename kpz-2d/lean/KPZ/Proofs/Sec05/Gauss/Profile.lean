module

import KPZ.Proofs.Sec05.Kernel.Coupling
public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.DiskProblem.Matching
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The disk profile at relative scale `d / r`, as used in Step 1 of Lemma 5.5.
-/

open Filter Laplacian MeasureTheory Set
open scoped ContDiff

namespace KPZ

/-- Proposition 5.4 gives a smooth radial solution with the required mass at the
rescaled cutoff, uniformly for the weak-coupling range. -/
public theorem gauss_rescaled_profile (η : Mollifier) :
    ∃ v₁ K : ℝ, 0 < v₁ ∧ 0 ≤ K ∧
    ∀ u₀ d v r : ℝ, u₀ ≤ v₁ → WeakCoupling η u₀ d v → d ≤ r → r ≤ 1 / 2 →
      let h := d / r
      let u := referenceCoupling η h v
      v ≤ u ∧ u ≤ u₀ ∧ ∃ χ : Plane → ℝ,
        IsDiskProfile η h v χ ∧ (∫ z, pairPotential η h v z * χ z) = u ∧
        (∀ z : Plane, ‖z‖ ≤ h → gammaFactor η h v h ≤ χ z ∧
          χ z ≤ (1 + K * v) * gammaFactor η h v h) ∧
        (∀ z : Plane, ‖z‖ ≤ 1 → ‖z‖ * ‖gradient χ z‖ ≤ K * u * χ z) := by
  obtain ⟨v₁, K, hv₁, hK, _, _, _, hcut, hprof⟩ := diskProblem η
  refine ⟨v₁, K, hv₁, hK, ?_⟩
  intro u₀ d v r hu₀ hw hdr hr
  dsimp only
  have hv := hw.v_pos
  have hvsmall := (Kernel.strength_le hw).trans (hw.coupling_le.trans hu₀)
  have hr₀ := hw.d_pos.trans_le hdr
  have hd' : 0 < d / r := div_pos hw.d_pos hr₀
  have hd'₁ : d / r ≤ 1 := (div_le_one₀ hr₀).2 hdr
  have hdd' : d ≤ d / r := by
    apply (le_div_iff₀ hr₀).2
    exact mul_le_of_le_one_right hw.d_pos.le (hr.trans (by norm_num))
  have hlog := Real.log_le_log (one_div_pos.mpr hd') (one_div_le_one_div_of_le hw.d_pos hdd')
  have hp := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  have hpole := hp.trans_lt hw.below_pole
  obtain ⟨horig, _⟩ := hprof v hv hvsmall d hw.d_pos hw.d_le_one hw.below_pole
  obtain ⟨hinv, χ, hχ, hrad, _, _, _, hPDE, hmass, hann, hinner, hgrad⟩ :=
    hprof v hv hvsmall (d / r) hd' hd'₁ hpole
  have hu : 0 < referenceCoupling η (d / r) v := by
    apply one_div_pos.mp
    rw [hinv]
    exact sub_pos.mpr hpole
  have haq : v ≤ cutoffCoupling η v := (hcut v ⟨hv.le, hvsmall⟩).1
  have hlog₀ : 0 ≤ Real.log (1 / (d / r)) :=
    Real.log_nonneg ((le_div_iff₀ hd').2 (by simpa only [one_mul] using hd'₁))
  have hle : referenceCoupling η (d / r) v ≤ referenceCoupling η d v := by
    apply (one_div_le_one_div hw.coupling_pos hu).mp
    rw [horig, hinv]
    exact sub_le_sub_left hp _
  refine ⟨?_, hle.trans hw.coupling_le, χ, ⟨hχ, hrad, hPDE, hann⟩, hmass, hinner, hgrad⟩
  refine haq.trans ((one_div_le_one_div hu (hv.trans_le haq)).mp ?_)
  rw [hinv]
  exact sub_le_self _ (mul_nonneg (by positivity) hlog₀)

/-- The two parts of the disk estimate give a single bound on the unit disk.
The cutoff in the logarithm also covers the center. -/
public theorem gauss_disk_profile_log_bound {η : Mollifier} {d v K : ℝ} {χ : Plane → ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 < v) (hK : 0 ≤ K)
    (hvu : v ≤ referenceCoupling η d v) (hu₁ : referenceCoupling η d v ≤ 1)
    (hχ : IsDiskProfile η d v χ)
    (hinner : ∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
      χ z ≤ (1 + K * v) * gammaFactor η d v d)
    (z : Plane) (hz : ‖z‖ ≤ 1) :
    1 ≤ χ z ∧ χ z - 1 ≤ (1 + K) * referenceCoupling η d v *
      (1 + Real.log (1 / max ‖z‖ d)) := by
  let u := referenceCoupling η d v
  let a := Real.log (1 / max ‖z‖ d)
  have hu : 0 < u := hv.trans_le hvu
  have ha : 0 ≤ a := by
    refine Real.log_nonneg ((le_div_iff₀ (hd.trans_le (le_max_right _ _))).2 ?_)
    exact (one_mul _).trans_le (max_le hz hd₁)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπ₁ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hγ : 1 ≤ gammaFactor η d v ‖z‖ := by
    change 1 ≤ 1 + u / (2 * Real.pi) * a
    exact le_add_of_nonneg_right (by positivity)
  have hγ' : gammaFactor η d v ‖z‖ ≤ 1 + u * a := by
    change _ + u / (2 * Real.pi) * a ≤ _
    have hb : u / (2 * Real.pi) ≤ u := div_le_self hu.le hπ₁
    gcongr
  have hχ₁ : gammaFactor η d v ‖z‖ ≤ χ z ∧
      χ z ≤ (1 + K * v) * gammaFactor η d v ‖z‖ := by
    by_cases hz' : ‖z‖ ≤ d
    · have he : gammaFactor η d v ‖z‖ = gammaFactor η d v d := by
        simp only [gammaFactor, max_eq_right hz', max_self]
      rw [he]
      exact hinner z hz'
    · rw [hχ.eq_gamma z (le_of_not_ge hz') hz]
      exact ⟨le_rfl, le_mul_of_one_le_left (zero_le_one.trans hγ)
        (le_add_of_nonneg_right (mul_nonneg hK hv.le))⟩
  refine ⟨hγ.trans hχ₁.1, ?_⟩
  change χ z - 1 ≤ (1 + K) * u * (1 + a)
  have h₁ : 1 + K * v ≤ 1 + K * u :=
    add_le_add_right (mul_le_mul_of_nonneg_left hvu hK) _
  have h := hχ₁.2.trans (mul_le_mul h₁ hγ' (hγ.trans' zero_le_one) (by positivity))
  have h₂ : u * a ≤ a := mul_le_of_le_one_left ha hu₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK hu.le)
  nlinarith only [h, h₃, hu.le]

end KPZ
