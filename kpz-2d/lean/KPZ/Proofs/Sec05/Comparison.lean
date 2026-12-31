module

import KPZ.Proofs.Common.TorusNeighborhoods
public import KPZ.Statements.Sec05.Comparison
public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Sec05.Comparison.Absolute
import KPZ.Proofs.Sec05.Comparison.Average
import KPZ.Proofs.Sec05.Comparison.LocalBound
import KPZ.Proofs.Sec05.Comparison.Scales
import KPZ.Proofs.Sec05.Comparison.TailMean
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# The coarse-graining step

Proposition 5.13, from the contact square, stopped estimate, maximiser
energy, and mean-velocity identity. Smooth averaging in the bump center
replaces nodal interpolation in the supremum argument.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ

open Comparison

private theorem spatialTail_one {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (W : Plane → ℝ) (A : Measure Plane) :
    spatialTail 1 n R W A = 0 := by
  have he : (torusBox 1 (n + 2) R)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    exact fun X hX => hX (fun i => (KPZ.torusNorm_one_le_one (X i)).trans hR)
  rw [spatialTail, he, Measure.restrict_empty, lintegral_zero_measure]

private theorem mean_energy_bound {η : Mollifier} {d v r : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    (hu : 0 ≤ referenceCoupling η d v) {C : ℝ}
    (h : eLpNorm (fun h : Height => pairing η d v l (maximiser r h 0) (maximiser r h 0))
      (ENNReal.ofReal 1) μ ≤ ENNReal.ofReal (C * referenceCoupling η d v)) :
    eLpNorm (fun h : Height => pairing η d v l (maximiser r h 0) (maximiser r h 0)) 1 μ ≤
      ENNReal.ofReal (max C 0 * referenceCoupling η d v) :=
  ENNReal.ofReal_one ▸ h.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))

/-- Proposition 5.13. -/
public theorem multiplierComparison_of (h1 : KPZ.ContactSquare.Stmt) (h2 : KPZ.StoppedEnergy.Stmt)
    (h3 : KPZ.MaximiserEnergy.Stmt) (h4 : KPZ.MeanVelocity.partIdentity.Stmt) :
    KPZ.MultiplierComparison.Stmt := by
  intro η n p hp
  let k := n + 2
  let q := max p 2
  have hq : 1 < q := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _)
  let α := (2 * q - 1)⁻¹
  have hα : 0 < α := inv_pos.mpr (by linarith)
  have hα₁ : α ≤ 1 := (inv_le_one₀ (by linarith : 0 < 2 * q - 1)).mpr (by linarith)
  obtain ⟨uE,B,huE,hE⟩ := h3 η 1 le_rfl
  obtain ⟨uA,KA,huA,hKA,hA⟩ := exists_absolute_lp h3 η 2 (by norm_num)
  obtain ⟨uH,KH,huH,hKH,hHigh⟩ := exists_absolute_lp h3 η (2 * q) (by linarith)
  obtain ⟨a,κ,D₀,uJ,KL,ha,hκ,hD₀,huJ,hKL,hLocal⟩ := exists_local_bound h1 h2 h3 η n
  let σ := (a / 2) * α
  have hσ : 0 < σ := mul_pos (half_pos ha) hα
  let u₀ := min 1 (min uE (min uA (min uH uJ)))
  have hu₀ : 0 < u₀ := lt_min zero_lt_one (lt_min huE (lt_min huA (lt_min huH huJ)))
  let D₁ := min D₀ ((1 / 8 : ℝ) ^ (2 * a)⁻¹)
  have hD₁ : 0 < D₁ := lt_min hD₀ (Real.rpow_pos_of_pos (by norm_num) _)
  let L := Real.log 2 + max B 0
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by norm_num)) (le_max_right _ _)
  let KT := (16 + Real.sqrt (L * (16 * (k : ℝ)))) * KA
  have hKT : 0 ≤ KT := by positivity
  let b := 1 / ((2 * k : ℕ) * ((2 * k : ℕ) + 1) : ℝ)
  have hb : 0 < b := by dsimp [b, k]; positivity
  let KB := max B 0 / b
  have hKB : 0 ≤ KB := div_nonneg (le_max_right _ _) hb.le
  let C₁ := KL * centerConstant k + k * (1 + 2 * k) * KA + 2 * KT + KA * Real.sqrt KB
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity [centerConstant_nonneg k, hKL.le]
  let C₂ := C₁ ^ α * KH ^ (1 - α)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let C₃ := KH / D₁ ^ σ
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨σ,u₀,max C₂ C₃,hσ,hu₀,?_⟩
  intro d v hw l hl hlt μ hμ D s hdD hD₈ hs hs'
  let _ : IsProbabilityMeasure μ := hμ.1
  let u := referenceCoupling η d v
  have hu : 0 < u := hw.coupling_pos
  have huu : u ≤ 1 := hw.coupling_le.trans (min_le_left _ _)
  have hweaken {b : ℝ} (hb : u₀ ≤ b) : WeakCoupling η b d v :=
    { hw with coupling_le := hw.coupling_le.trans hb }
  have hU₀ : u₀ ≤ min uE (min uA (min uH uJ)) := min_le_right _ _
  have hUA := hU₀.trans (min_le_right _ _)
  have hUH := hUA.trans (min_le_right _ _)
  have hwE := hweaken (hU₀.trans (min_le_left _ _))
  have hwA := hweaken (hUA.trans (min_le_left _ _))
  have hwH := hweaken (hUH.trans (min_le_left _ _))
  have hwJ := hweaken (hUH.trans (min_le_right _ _))
  have hD : 0 < D := by linarith [hw.d_pos]
  have hDle : D ≤ 1 := by linarith
  have hl₀ := zero_lt_one.trans_le hl
  have hs₀ := zero_lt_one.trans_le hs
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hsadm : IsAdmissibleTime l s := ⟨hs, hs'.imp_left fun H => H.trans (by norm_num)⟩
  let W := Comparison.weight η d v D l
  let F (h : Height) := comparisonDefect η d v l D n (maximiser s h 0)
  have hW : Measurable W := (continuous_weight η hw.d_pos hD hl₀ hlt).measurable
  obtain ⟨M,hM⟩ := bounded_weight (v := v) η hw.d_pos hw.v_pos.le hD hl₀ hlt hdl
  have hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h := hμ.2.1.mono fun _ hh => hh.1
  have hF := aestronglyMeasurable_defect (n := n) hper hl₀ hlt hs₀ hW hM
  have hFH := (defect_lp_le_mass hper hl₀ hlt hs₀ n hW hM).trans
    (hHigh hwH hl hlt hμ hdD hD₈ hsadm)
  have hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hq₂ : ENNReal.ofReal q ≤ ENNReal.ofReal (2 * q) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine (eLpNorm_le_eLpNorm_of_exponent_le (f := F) hpq).trans ?_
  by_cases hsmall : D ≤ D₁
  · let T := D ^ a
    let r := T ^ 2
    let R := T⁻¹
    have hT : 0 < T := Real.rpow_pos_of_pos hD _
    have hT₁ : T ≤ 1 := Real.rpow_le_one hD.le hDle ha.le
    have hR : 1 ≤ R := (one_le_inv₀ hT).mpr hT₁
    have hr : r = D ^ (2 * a) := by
      dsimp [r, T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
      congr 1
      ring
    have hR' : R = D ^ (-a) := (Real.rpow_neg hD.le a).symm
    have hr₈ : r ≤ 1 / 8 := by
      rw [hr]
      refine (Real.rpow_le_rpow hD.le (hsmall.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hℓ : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
    have hrl : 4 * r < l.toReal := by linarith
    have hsup : R + 2 * r ≤ 2 * R := by linarith
    have hA₂ := hA hwA hl hlt hμ hdD hD₈ hsadm
    rw [show ENNReal.ofReal 2 = 2 by norm_num] at hA₂
    have hTail : (∫⁻ h : Height, spatialTail l n R W (maximiser s h 0) ∂μ) ≤
        ENNReal.ofReal (KT * u * T) := by
      rcases eq_or_ne l 1 with rfl | hl'
      · simp only [W, spatialTail_one hR, lintegral_zero]
        exact bot_le
      have hs₂ := hs'.resolve_right hl'
      have hs₂' : IsAdmissibleTime l (2 * s) := ⟨by linarith, Or.inl (by linarith)⟩
      have hB₂ := hA hwA hl hlt hμ hdD hD₈ hs₂'
      rw [show ENNReal.ofReal 2 = 2 by norm_num] at hB₂
      obtain ⟨hi,hLoss⟩ := expected_logLoss_le h4 hw hl hlt hμ hs hs₂ (fun t ht =>
        mean_energy_bound hu.le ((hE d v hwE l hl hlt μ hμ t
          ⟨by linarith [ht.1], Or.inl (by linarith [ht.2])⟩).2))
      have hLoss' : (∫ h, logLoss s h ∂μ) ≤ L := hLoss.trans (by
        dsimp only [L]
        rw [max_eq_left (le_max_right B 0)]
        exact add_le_add_right (mul_le_of_le_one_right (le_max_right B 0) huu) _)
      refine (spatialTail_average hl₀ hlt hper hs₀ hs₂ hR hL hi hLoss' hW hA₂ hB₂).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [KT, R, div_eq_mul_inv, inv_inv]
      ring
    obtain ⟨Ω, _, P, ξ, hP, hξ⟩ := Foundations.whiteNoiseExists l hl₀
    let _ : IsProbabilityMeasure P := hP
    obtain ⟨ζ,hζ,_⟩ := Foundations.regularVersion l Ω P ξ hξ
    have hJ := hLocal hwJ hl hlt hdD (hsmall.trans (min_le_left _ _)) hDle hs hs'
      hr hR' hrl hsup hμ hζ
    have hκ' : (12 * (k : ℝ)) * a ≤ κ / 2 := by dsimp [k]; push_cast; linarith
    have hpow : D ^ (κ / 2) ≤ T ^ (12 * k) := by
      refine (Real.rpow_le_rpow_of_exponent_ge hD hDle hκ').trans_eq ?_
      calc
        _ = D ^ (a * ((12 * k : ℕ) : ℝ)) := by push_cast; congr 1; ring
        _ = _ := by
          rw [Real.rpow_mul hD.le, Real.rpow_natCast]
    have hJ' := hJ.mono fun Y hY => hY.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hKL.le hu.le)))
    have hbad := flow_bad_probability hμ hζ hw hl hlt hs hT hb
      (mul_nonneg (le_max_right _ _) hu.le)
      (fun t ht => mean_energy_bound hu.le ((hE d v hwE l hl hlt μ hμ (s + T - t)
        ⟨by linarith [ht.2], hs'.imp_left (fun H => by linarith [ht.1])⟩).2))
    have hbad' : (μ.prod P) {p : Height × Ω | integratedEnergy η d v ζ s T p.1 p.2 < b}ᶜ ≤
        ENNReal.ofReal (KB * T) := by
      have he : {p : Height × Ω | integratedEnergy η d v ζ s T p.1 p.2 < b}ᶜ =
          {p : Height × Ω | b ≤ integratedEnergy η d v ζ s T p.1 p.2} := by ext; simp
      rw [he]
      refine hbad.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ max B 0 * T / b := by
          gcongr
          exact mul_le_of_le_one_right (le_max_right B 0) huu
        _ = _ := by dsimp [KB]; ring
    have hmean := defect_mean_le hμ hζ hw.d_pos hw.v_pos.le hdl hlt hD hs₀ hT
      (sq_pos_of_pos hT) (by linarith) (zero_le_one.trans hR) n hA₂ hTail hbad' hJ'
    have h1p := comparison_scale_bound (k := k) (by dsimp [k]; omega) hu.le hT hT₁
      hKL.le hKA hKT hKB hmean
    refine (interpolate_comparison hF hq).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow h1p hα.le)
      (ENNReal.rpow_le_rpow hFH (sub_nonneg.mpr hα₁))).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hα₁),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    apply ENNReal.ofReal_le_ofReal
    have he : (C₁ * u * Real.sqrt T) ^ α * (KH * u) ^ (1 - α) = C₂ * u * D ^ σ := by
      have hroot : (Real.sqrt T) ^ α = D ^ σ := by
        dsimp only [T, σ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le, ← Real.rpow_mul hD.le]
        congr 1
        ring
      rw [Real.mul_rpow (mul_nonneg hC₁ hu.le) (Real.sqrt_nonneg _),
        Real.mul_rpow hC₁ hu.le, Real.mul_rpow hKH hu.le, hroot]
      rw [show (C₁ ^ α * u ^ α) * D ^ σ * (KH ^ (1 - α) * u ^ (1 - α)) =
        (C₁ ^ α * KH ^ (1 - α)) * (u ^ α * u ^ (1 - α)) * D ^ σ by ring,
        ← Real.rpow_add hu, add_sub_cancel, Real.rpow_one]
    rw [he]
    gcongr
    exact le_max_left _ _
  · have hDσ := Real.rpow_le_rpow hD₁.le (le_of_not_ge hsmall) hσ.le
    have hNon : 0 ≤ KH * u := mul_nonneg hKH hu.le
    refine ((eLpNorm_le_eLpNorm_of_exponent_le (f := F) hq₂).trans hFH).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      KH * u = C₃ * u * D₁ ^ σ := by dsimp [C₃]; field_simp [Real.rpow_pos_of_pos hD₁ σ |>.ne']
      _ ≤ C₃ * u * D ^ σ := mul_le_mul_of_nonneg_left hDσ (mul_nonneg hC₃ hu.le)
      _ ≤ _ := by gcongr; exact le_max_right _ _

end KPZ
