module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.Deficit.JensenJoin
import KPZ.Proofs.Sec09a.Deficit.VertexBound
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The deficit

Real-time superadditivity and midpoint estimates for the two-ended height,
following Lemma 9.3.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ

private theorem superadditive_rate (a : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hlo : ∀ t, 2 ≤ t → -L * t ≤ a t) (hhi : ∀ t, 2 ≤ t → a t ≤ 0)
    (hsuper : ∀ s t, 2 ≤ s → 2 ≤ t → a s + a t ≤ a (s + t)) :
    let γ := sSup ((fun t => a t / t) '' Ici 2)
    Tendsto (fun t => a t / t) atTop (𝓝 γ) ∧ -L ≤ γ ∧ γ ≤ 0 ∧
      ∀ t, 2 ≤ t → a t ≤ γ * t := by
  intro γ
  let S := (fun t => a t / t) '' Ici 2
  have hn : S.Nonempty := ⟨a 2 / 2, 2, le_rfl, rfl⟩
  have hb : ∀ z ∈ S, z ≤ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (hhi t ht) (by linarith [show 2 ≤ t from ht])
  have hB : BddAbove S := ⟨0, hb⟩
  have hupper (t : ℝ) (ht : 2 ≤ t) : a t / t ≤ γ := le_csSup hB ⟨t, ht, rfl⟩
  refine ⟨?_, ?_, csSup_le hn hb,
    fun t ht => (div_le_iff₀ (by linarith only [ht])).1 (hupper t ht)⟩
  · apply tendsto_order.2
    refine ⟨?_, fun b hb =>
      (eventually_ge_atTop (2 : ℝ)).mono fun t ht => (hupper t ht).trans_lt hb⟩
    intro b hb
    obtain ⟨_, ⟨u, hu, rfl⟩, hbu⟩ := exists_lt_of_lt_csSup hn hb
    change 2 ≤ u at hu
    have hu' : 0 < u := by linarith
    have hrep (n : ℕ) (r : ℝ) (hr : 2 ≤ r) : (n : ℝ) * a u + a r ≤ a ((n : ℝ) * u + r) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
        have hnu : 0 ≤ (n : ℝ) * u := by positivity
        have hsum := hsuper u ((n : ℝ) * u + r) hu (by linarith)
        rw [show (n : ℝ) * u + u + r = u + ((n : ℝ) * u + r) by ring]
        linarith only [hsum, ih]
    -- The remainder stays in [2, u + 2], where the rough lower bound is uniform.
    let T := max 2 ((L * (u + 2) + 1) / (a u / u - b))
    refine (eventually_ge_atTop T).mono fun t ht => ?_
    have ht₂ : 2 ≤ t := (le_max_left _ _).trans ht
    have ht' : 0 < t := by linarith
    let n := ⌊(t - 2) / u⌋₊
    let r := t - (n : ℝ) * u
    have hnlo : (n : ℝ) ≤ (t - 2) / u := Nat.floor_le (by positivity)
    have hnhi : (t - 2) / u < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr : 2 ≤ r := by
      have hh := (le_div_iff₀ hu').1 hnlo
      dsimp only [r]
      linarith only [hh]
    have hr' : r ≤ u + 2 := by
      have hh := (div_lt_iff₀ hu').1 hnhi
      dsimp only [r]
      linarith only [hh]
    have hnr : (n : ℝ) * u + r = t := by dsimp only [r]; ring
    have hbound := hrep n r hr
    rw [hnr] at hbound
    have hnm : (a u / u) * t ≤ (n : ℝ) * a u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hu']
      calc
        a u * t ≤ a u * ((n : ℝ) * u) :=
          mul_le_mul_of_nonpos_left (by linarith [hnr]) (hhi u hu)
        _ = _ := by ring
    have hrem : -L * (u + 2) ≤ a r :=
      (mul_le_mul_of_nonpos_left hr' (neg_nonpos.mpr hL)).trans (hlo r hr)
    have hlarge : L * (u + 2) + 1 ≤ t * (a u / u - b) :=
      (div_le_iff₀ (sub_pos.mpr hbu)).1 ((le_max_right _ _).trans ht)
    exact (lt_div_iff₀ ht').2 (by linarith only [hbound, hnm, hrem, hlarge])
  · exact ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (hlo 2 le_rfl)).trans (hupper 2 le_rfl)

private theorem dyadic_rate (D : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hl : Tendsto (fun t : ℝ => D t / t) atTop (𝓝 0))
    (hstep : ∀ s, 2 ≤ s → 2 * D s - D (2 * s) ≤ B * s ^ (3 / 5 : ℝ)) :
    ∀ s, 2 ≤ s → D s ≤ (B / (2 - (2 : ℝ) ^ (3 / 5 : ℝ))) * s ^ (3 / 5 : ℝ) := by
  have hpow : (2 : ℝ) ^ (3 / 5 : ℝ) < 2 := by
    calc
      _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  let K := B / (2 - (2 : ℝ) ^ (3 / 5 : ℝ))
  have hK : 0 ≤ K := div_nonneg hB (sub_pos.mpr hpow).le
  have hKeq : K * (2 - (2 : ℝ) ^ (3 / 5 : ℝ)) = B :=
    div_mul_cancel₀ _ (sub_pos.mpr hpow).ne'
  -- Subtract the power-law barrier and divide by time before iterating the dyadic bound.
  let a (t : ℝ) := (D t - K * t ^ (3 / 5 : ℝ)) / t
  have hsmall : Tendsto a atTop (𝓝 0) := by
    have hd := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 / 5 : ℝ))).const_mul K
    rw [mul_zero] at hd
    have hh := hl.sub hd
    rw [sub_zero] at hh
    refine hh.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    dsimp only [a]
    have hp : t ^ (3 / 5 : ℝ) / t = t ^ (-(2 / 5) : ℝ) := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]
      norm_num
    rw [sub_div, mul_div_assoc, hp]
  have hmono (t : ℝ) (ht : 2 ≤ t) : a t ≤ a (2 * t) := by
    have hp : 0 < t := by linarith
    dsimp only [a]
    apply (le_div_iff₀ (by positivity : 0 < 2 * t)).2
    rw [show 2 * t = t * 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hp.ne',
      mul_comm t (2 : ℝ), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le]
    have he := congrArg (· * t ^ (3 / 5 : ℝ)) hKeq
    linarith only [hstep t ht, he]
  intro s hs
  have hs' : 0 < s := by linarith
  have hseq : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * s) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hs'
  have hone (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hiter (n : ℕ) : a s ≤ a ((2 : ℝ) ^ n * s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact ih.trans (hmono _ (hs.trans (le_mul_of_one_le_left hs'.le (hone n))))
  have hz : a s ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds (hsmall.comp hseq) hiter
  exact sub_nonpos.mp ((div_le_iff₀ hs').1 hz |>.trans_eq (zero_mul _))

private def twoPieces (s t : ℝ) : Fin 3 → ℝ := ![0, s, s + t]

private theorem twoPieces_spacing {s t : ℝ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ∀ j : Fin 2, twoPieces s t j.castSucc + 2 ≤ twoPieces s t j.succ := by
  intro j
  fin_cases j
  · simpa [twoPieces] using hs
  · change s + 2 ≤ s + t
    linarith

private theorem cut_density_one {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r) (x y : Plane) :
    (∫⁻ z, ENNReal.ofReal (bridgeCutDensity r x y z)) = 1 := by
  have hh := CutsProof.bridge_cut_integral_density r hr x y
    (fun _ _ => 1) (fun _ => measurable_one) 1 measurable_one
  simpa only [Pi.one_apply, Finset.prod_const_one, one_mul, lintegral_one, measure_univ, mul_one]
    using hh.symm

private theorem free_piece {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    (η : Mollifier) {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (s t : ℝ) (hst : s + 2 ≤ t)
    {xy : Z → Plane × Plane} (hm : Measurable xy) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hi : Integrable (fun ω => φ (twoEndedHeight η d v ξ 0 (t - s) 0 0 ω)) P) :
    let f (p : Ω × Z) := φ (twoEndedHeight η d v ξ s t (xy p.2).1 (xy p.2).2 p.1)
    Integrable f (P.prod ν) ∧ (∫ p, f p ∂P.prod ν) =
      ∫ ω, φ (twoEndedHeight η d v ξ 0 (t - s) 0 0 ω) ∂P := by
  intro f
  have hxy : Measurable (fun p : Ω × Z => (xy p.2, p.1)) :=
    (hm.comp measurable_snd).prodMk measurable_fst
  have hh := (KPZ.measurable_twoEndedHeight_endpoints η hξ hd hv s t hst).comp hxy
  have hf : Measurable f := hφ.comp hh
  have hl (z : Z) := (deficit_height_identDistrib (η := η) hξ hd hv s t hst
    (xy z).1 (xy z).2).comp hφ
  -- Each fixed-position fiber has the same law, including its absolute first moment.
  have hi' : Integrable f (P.prod ν) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).2 ⟨ae_of_all _ fun z =>
      (hl z).symm.integrable_snd hi, ?_⟩
    have hh (z : Z) : (∫ ω, ‖f (ω, z)‖ ∂P) =
        ∫ ω, ‖φ (twoEndedHeight η d v ξ 0 (t - s) 0 0 ω)‖ ∂P :=
      ((hl z).comp measurable_norm).integral_eq
    simp only [hh, integrable_const]
  refine ⟨hi', ?_⟩
  rw [integral_prod_symm _ hi']
  have hh (z : Z) : (∫ ω, f (ω, z) ∂P) =
      ∫ ω, φ (twoEndedHeight η d v ξ 0 (t - s) 0 0 ω) ∂P := (hl z).integral_eq
  simp only [hh, integral_const, probReal_univ, one_smul]

private theorem free_join_estimates (hj : JensenJoin.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ (s t : ℝ), 2 ≤ s → 2 ≤ t → ∀ γ : ℝ,
    let F (u : ℝ) := twoEndedHeight η d v ξ 0 u 0 0
    meanHeight η d v P ξ s + meanHeight η d v P ξ t - C ≤ meanHeight η d v P ξ (s + t) ∧
    (∫ ω, max (γ * (s + t) - F (s + t) ω) 0 ∂P) ≤
      (∫ ω, |F s ω - γ * s| ∂P) + (∫ ω, |F t ω - γ * t| ∂P) + C := by
  obtain ⟨C, hC, hJ⟩ := hj η Cw hCw
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s t hs ht γ F
  have hd := hw.toWindow.d_pos
  have hv := hw.toWindow.v_pos.le
  let r := twoPieces s t
  have hr := twoPieces_spacing hs ht
  have hr' := CutsProof.strictMono_times r hr
  let q := bridgeCutDensity r 0 0
  have hq := CutsProof.measurable_bridgeCutDensity r 0 0
  have hqp (z : Fin 1 → Plane) : 0 < q z := CutsProof.bridgeCutDensity_pos r hr' 0 0 z
  have hq₁ : (∫⁻ z, ENNReal.ofReal (q z)) = 1 := cut_density_one r hr' 0 0
  have hqm : Measurable (fun z => ENNReal.ofReal (q z)) := ENNReal.measurable_ofReal.comp hq
  have hqt : ∀ᵐ z ∂volume, ENNReal.ofReal (q z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let ν := (volume : Measure (Fin 1 → Plane)).withDensity fun z => ENNReal.ofReal (q z)
  let : IsProbabilityMeasure ν := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hq₁]⟩
  have hrew (f : (Fin 1 → Plane) → ℝ) : (∫ z, f z ∂ν) = ∫ z, q z * f z := by
    simpa only [ν, show ∀ z, (ENNReal.ofReal (q z)).toReal = q z from
      fun z => ENNReal.toReal_ofReal (hqp z).le, smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul hqm hqt f
  have hint {f : (Fin 1 → Plane) → ℝ} : Integrable f ν ↔ Integrable (fun z => q z * f z) := by
    simpa only [ν, show ∀ z, (ENNReal.ofReal (q z)).toReal = q z from
      fun z => ENNReal.toReal_ofReal (hqp z).le, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (g := f) hqm hqt)
  have hqone : (∫ z, q z) = 1 := by
    simpa using (hrew (fun _ => 1)).symm
  obtain ⟨Ξ, _hmΞ, _hpΞ, hiΞ, hΞ, _htΞ, hjensen⟩ := hJ Ω P ξ hξ d v hw 1 le_rfl r hr 0 0
  norm_num at hΞ
  have hi (u : ℝ) (hu : 2 ≤ u) : Integrable (F u) P :=
    (Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      0 u (by linarith) 0 0 1 ENNReal.one_ne_top).integrable le_rfl
  let H₁ (p : Ω × (Fin 1 → Plane)) := twoEndedHeight η d v ξ 0 s 0 (p.2 0) p.1
  let H₂ (p : Ω × (Fin 1 → Plane)) := twoEndedHeight η d v ξ s (s + t) (p.2 0) 0 p.1
  have hxy₁ : Measurable (fun z : Fin 1 → Plane => ((0 : Plane), z 0)) :=
    measurable_const.prodMk (measurable_pi_apply 0)
  have hxy₂ : Measurable (fun z : Fin 1 → Plane => (z 0, (0 : Plane))) :=
    (measurable_pi_apply 0).prodMk measurable_const
  have hst : s + 2 ≤ s + t := add_le_add le_rfl ht
  obtain ⟨hi₁, hm₁⟩ := free_piece (ν := ν) η hξ.toIsWhiteNoise hd hv 0 s
    (by linarith) hxy₁ id measurable_id (by simpa only [sub_zero, F, id_eq] using hi s hs)
  obtain ⟨hi₂, hm₂⟩ := free_piece (ν := ν) η hξ.toIsWhiteNoise hd hv s (s + t)
    hst hxy₂ id measurable_id (by simpa only [add_sub_cancel_left, F, id_eq] using hi t ht)
  change Integrable H₁ (P.prod ν) at hi₁
  change Integrable H₂ (P.prod ν) at hi₂
  have hiSum := hi₁.add hi₂
  let J (ω : Ω) := ∫ z, H₁ (ω, z) + H₂ (ω, z) ∂ν
  have hJ : Integrable J P := hiSum.integral_prod_left
  have hJae : ∀ᵐ ω ∂P, J ω + Real.log (Ξ ω) ≤ F (s + t) ω := by
    filter_upwards [hjensen, hiSum.prod_right_ae] with ω hω hωi
    have hh := hω q hq (fun z => (hqp z).le) hqone
    have he (z : Fin 1 → Plane) :
        (∑ j : Fin 2, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ) ω) +
          Real.log (bridgeCutDensity r 0 0 z / q z) = H₁ (ω, z) + H₂ (ω, z) := by
      rw [show bridgeCutDensity r 0 0 z = q z from rfl, div_self (hqp z).ne', Real.log_one,
        add_zero, Fin.sum_univ_two]
      rfl
    simp_rw [he] at hh
    rw [← hrew] at hh
    exact hh (hint.1 hωi)
  have hlog := (abs_integral_le_integral_abs (f := fun ω => Real.log (Ξ ω)) (μ := P)).trans hΞ
  have hF := hi (s + t) (by linarith only [hs, ht])
  have hmean := integral_mono_ae (hJ.add hiΞ) hF hJae
  change (∫ ω, J ω + Real.log (Ξ ω) ∂P) ≤ (∫ ω, F (s + t) ω ∂P) at hmean
  have hmJ : (∫ ω, J ω ∂P) = (∫ p, H₁ p ∂P.prod ν) + (∫ p, H₂ p ∂P.prod ν) :=
    (integral_prod (H₁ + H₂) hiSum).symm.trans (integral_add hi₁ hi₂)
  rw [integral_add hJ hiΞ, hmJ] at hmean
  have hm₁' : (∫ p, H₁ p ∂P.prod ν) = meanHeight η d v P ξ s := by
    simpa only [sub_zero, H₁, meanHeight, id_eq] using hm₁
  have hm₂' : (∫ p, H₂ p ∂P.prod ν) = meanHeight η d v P ξ t := by
    simpa only [add_sub_cancel_left, H₂, meanHeight, id_eq] using hm₂
  rw [hm₁', hm₂'] at hmean
  refine ⟨by change _ ≤ ∫ ω, F (s + t) ω ∂P; linarith only [hmean, (abs_le.mp hlog).1], ?_⟩
  let U₁ (p : Ω × (Fin 1 → Plane)) := |H₁ p - γ * s|
  let U₂ (p : Ω × (Fin 1 → Plane)) := |H₂ p - γ * t|
  have hUs : Integrable (fun ω => |F s ω - γ * s|) P := ((hi s hs).sub (integrable_const _)).abs
  have hUt : Integrable (fun ω => |F t ω - γ * t|) P := ((hi t ht).sub (integrable_const _)).abs
  obtain ⟨hU₁, hUm₁⟩ := free_piece (ν := ν) η hξ.toIsWhiteNoise hd hv 0 s
    (by linarith) hxy₁ (fun a => |a - γ * s|) (by fun_prop) (by simpa only [sub_zero] using hUs)
  obtain ⟨hU₂, hUm₂⟩ := free_piece (ν := ν) η hξ.toIsWhiteNoise hd hv s (s + t)
    hst hxy₂ (fun a => |a - γ * t|) (by fun_prop) (by simpa only [add_sub_cancel_left] using hUt)
  change Integrable U₁ (P.prod ν) at hU₁
  change Integrable U₂ (P.prod ν) at hU₂
  let B₁ (ω : Ω) := ∫ z, U₁ (ω, z) ∂ν
  let B₂ (ω : Ω) := ∫ z, U₂ (ω, z) ∂ν
  have hB₁ : Integrable B₁ P := hU₁.integral_prod_left
  have hB₂ : Integrable B₂ P := hU₂.integral_prod_left
  have hneg : Integrable (fun ω => max (γ * (s + t) - F (s + t) ω) 0) P :=
    Integrable.mono' ((((integrable_const (γ * (s + t))).sub hF).abs))
      (by fun_prop) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hneg' : ∀ᵐ ω ∂P, max (γ * (s + t) - F (s + t) ω) 0 ≤
      B₁ ω + B₂ ω + |Real.log (Ξ ω)| := by
    filter_upwards [hJae, hi₁.prod_right_ae, hi₂.prod_right_ae] with ω hω hi₁ω hi₂ω
    have h₁ := integral_mono ((integrable_const (γ * s)).sub hi₁ω)
      ((hi₁ω.sub (integrable_const (γ * s))).abs) fun z => by
        simpa only [Pi.sub_apply, neg_sub] using neg_le_abs (H₁ (ω, z) - γ * s)
    have h₂ := integral_mono ((integrable_const (γ * t)).sub hi₂ω)
      ((hi₂ω.sub (integrable_const (γ * t))).abs) fun z => by
        simpa only [Pi.sub_apply, neg_sub] using neg_le_abs (H₂ (ω, z) - γ * t)
    change (∫ z, γ * s - H₁ (ω, z) ∂ν) ≤ ∫ z, |H₁ (ω, z) - γ * s| ∂ν at h₁
    change (∫ z, γ * t - H₂ (ω, z) ∂ν) ≤ ∫ z, |H₂ (ω, z) - γ * t| ∂ν at h₂
    rw [integral_sub (integrable_const _) hi₁ω, integral_const, probReal_univ, one_smul] at h₁
    rw [integral_sub (integrable_const _) hi₂ω, integral_const, probReal_univ, one_smul] at h₂
    dsimp only [J] at hω
    rw [integral_add hi₁ω hi₂ω] at hω
    apply max_le
    · change _ ≤ (∫ z, |H₁ (ω, z) - γ * s| ∂ν) + (∫ z, |H₂ (ω, z) - γ * t| ∂ν) + _
      linarith only [hω, h₁, h₂, neg_le_abs (Real.log (Ξ ω)), mul_add γ s t]
    · exact add_nonneg (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
        (integral_nonneg fun _ => abs_nonneg _)) (abs_nonneg _)
  have hh := integral_mono_ae hneg ((hB₁.add hB₂).add hiΞ.abs) hneg'
  change _ ≤ (∫ ω, (B₁ ω + B₂ ω) + |Real.log (Ξ ω)| ∂P) at hh
  have hB₁' : (∫ ω, B₁ ω ∂P) = ∫ p, U₁ p ∂P.prod ν := (integral_prod U₁ hU₁).symm
  have hB₂' : (∫ ω, B₂ ω ∂P) = ∫ p, U₂ p ∂P.prod ν := (integral_prod U₂ hU₂).symm
  have hB : Integrable (fun ω => B₁ ω + B₂ ω) P := hB₁.add hB₂
  rw [integral_add hB hiΞ.abs, integral_add hB₁ hB₂, hB₁', hB₂'] at hh
  have he₁ : (∫ p, U₁ p ∂P.prod ν) = ∫ ω, |F s ω - γ * s| ∂P := by
    simpa only [sub_zero, U₁, H₁, F] using hUm₁
  have he₂ : (∫ p, U₂ p ∂P.prod ν) = ∫ ω, |F t ω - γ * t| ∂P := by
    simpa only [add_sub_cancel_left, U₂, H₂, F] using hUm₂
  rw [he₁, he₂] at hh
  exact hh.trans (add_le_add_right hΞ _)

private theorem height_L2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (s : ℝ) (hs : 2 ≤ s) :
    MemLp (twoEndedHeight η d v ξ 0 s 0 0) 2 P :=
  Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ 0 s (by linarith)
    0 0 2 ENNReal.ofNat_ne_top

private theorem mean_abs_centered_le_growth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (s : ℝ)
    (hF : MemLp (twoEndedHeight η d v ξ 0 s 0 0) 2 P) :
    (∫ ω, |twoEndedHeight η d v ξ 0 s 0 0 ω - meanHeight η d v P ξ s| ∂P) ≤
      twoEndedGrowthSize η d v P ξ s := by
  rw [KPZ.twoEndedGrowthSize_eq_lpNorm η d v ξ s hF.aestronglyMeasurable.aemeasurable]
  have hm : AEStronglyMeasurable
      (fun ω => twoEndedHeight η d v ξ 0 s 0 0 ω - meanHeight η d v P ξ s) P :=
    hF.aestronglyMeasurable.sub aestronglyMeasurable_const
  simp_rw [← Real.norm_eq_abs, ← lpNorm_one_eq_integral_norm hm]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have hb : (eLpNorm (fun ω => twoEndedHeight η d v ξ 0 s 0 0 ω -
      meanHeight η d v P ξ s) 2 P) ≠ ⊤ :=
    (hF.sub (memLp_const (meanHeight η d v P ξ s))).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hb (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))).trans
    (by linarith)

private theorem time_shift_heights {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (s : ℝ) (hs : 2 ≤ s) :
    ∃ ξ' : NoiseSpace ⊤ → Ω → ℝ, IsRegularWhiteNoise ⊤ ξ' P ∧
      ∀ᵐ ω ∂P, ∀ x y, twoEndedHeight η d v ξ' 0 s x y ω =
        twoEndedHeight η d v ξ s (s + s) x y ω := by
  let g : C(ℝ, Plane) := ⟨fun r => 0 + r • (0 : Plane), by fun_prop⟩
  let S := spaceTimeShift ⊤ (-s) g
  let ξ' := mapNoise (l' := ⊤) S 1 ξ
  have hS := (spaceTimeMaps ⊤ ENNReal.zero_lt_top).1 (-s) g g.continuous.measurable
  have hξ' := (mapNoise_isWhiteNoise ⊤ ⊤ S 1 hS.1 one_ne_zero
    (by simpa using hS.2) Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have hI : (fun ρ : ℝ => ρ - (-s)) ⁻¹' Icc (s + 1) (s + s - 1) = Icc (0 + 1) (s - 1) := by
    ext ρ
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith only [a, b]
  have ht : s + s + -s = s := by ring
  have hm (x y : Plane) :
      twoEndedMass η d v ξ' 0 s x y = twoEndedMass η d v ξ s (s + s) x y := by
    have hh := (massTransform η d v ⊤ hd hv ENNReal.zero_lt_top Ω P ξ
      hξ.measurable_uncurry (Icc (s + 1) (s + s - 1)) measurableSet_Icc
      (Metric.isBounded_Icc _ _) s (s + s) (by linarith)
      (Kernel.const Ω (Measure.dirac (x, y))) inferInstance 1 measurable_const).1 (-s) 0 0 |>.1
    have hν : (Kernel.const Ω (Measure.dirac (x, y))).map
        (fun p : Plane × Plane => (p.1 + g s, p.2 + g (s + s))) =
        Kernel.const Ω (Measure.dirac (x, y)) := by
      have he : (fun p : Plane × Plane => (p.1 + g s, p.2 + g (s + s))) = id := by
        funext p
        simp [g]
      rw [he, Kernel.map_id]
    change pathMass η d v ξ' ((fun ρ : ℝ => ρ - (-s)) ⁻¹' _) (s + -s) (s + s + -s)
      _ 1 = pathMass η d v ξ _ s (s + s) _ _ at hh
    rw [hI, add_neg_cancel, ht, hν] at hh
    funext ω
    rw [twoEndedMass, mass_eq_pathMass, twoEndedMass, mass_eq_pathMass]
    exact congrFun hh ω
  refine ⟨ξ', hξ', ?_⟩
  filter_upwards [
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ' hξ'.toIsWhiteNoise 0 s (by linarith)).1,
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise s (s + s)
      (by linarith only [hs])).1]
    with ω hω hω' x y
  have he := (hω x y).symm.trans ((congrFun (hm x y) ω).trans (hω' x y))
  exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
    (Real.exp_pos _).le).1 he)

private theorem sampled_midpoint_cut {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 < v) (s : ℝ) (hs : 2 ≤ s) :
    let Q := heightSampledLaw η d v P ξ (s + s)
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
    (∫⁻ p, ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 (s + s) 0 0 p.1 -
      (twoEndedHeight η d v ξ 0 s 0 (p.2 s) p.1 +
        twoEndedHeight η d v ξ s (s + s) (p.2 s) 0 p.1))) ∂Q) = 1 := by
  intro Q
  let r := twoPieces s s
  have hr := twoPieces_spacing hs hs
  have hr' := CutsProof.strictMono_times r hr
  let I := Icc (1 : ℝ) (s + s - 1)
  let ν := Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))
  have ht : 0 + 2 ≤ s + s := by linarith
  have htime : 0 < s + s := by linarith
  have hI : MeasurableSet I := measurableSet_Icc
  have hMass := (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
    0 (s + s) ht).1
  have hnorm : ∀ᵐ ω ∂P, pathMass η d v ξ I 0 (s + s) ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I 0 (s + s) ν 1 ω ≠ ⊤ := by
    filter_upwards [hMass] with ω hω
    have hh := hω 0 0
    rw [twoEndedMass, zero_add, mass_eq_pathMass] at hh
    change pathMass η d v ξ I 0 (s + s) ν 1 ω = _ at hh
    rw [hh]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have hQ : Q = pathSampledLaw η d v P ξ I 0 (s + s) ν 1 :=
    sampledLaw_eq_pathSampledLaw _ _ _ _ _ _
  obtain ⟨hprob, hfst, K, hK, hfiber, hKQ⟩ :=
    (pathMassMeasurability η d v ⊤ hd hv.le le_top Ω P ξ hξ 0 (s + s) htime I hI
      ν inferInstance 1 measurable_one).2 hnorm
  refine ⟨hQ ▸ hprob, hQ ▸ hfst, ?_⟩
  let q (z : Fin 1 → Plane) := ENNReal.ofReal (bridgeCutDensity r 0 0 z)
  have hq : Measurable q :=
    ENNReal.measurable_ofReal.comp (CutsProof.measurable_bridgeCutDensity r 0 0)
  have hq₁ : (∫⁻ z, q z) = 1 := cut_density_one r hr' 0 0
  have hqm : Measurable[(cutSigma ξ r).prod inferInstance]
      (Function.uncurry (fun (_ : Ω) => q)) := by
    let : MeasurableSpace Ω := cutSigma ξ r
    exact hq.comp measurable_snd
  have hcut := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ 1 le_rfl r hr 0 0).2.1
    (fun _ => q) hqm (ae_of_all _ fun _ => hq₁) univ MeasurableSet.univ
  rw [univ_prod_univ, Measure.restrict_univ, measure_univ] at hcut
  have hz (z : Fin 1 → Plane) : q z / q z = 1 :=
    ENNReal.div_self (ENNReal.ofReal_pos.2 (CutsProof.bridgeCutDensity_pos r hr' 0 0 z)).ne'
      ENNReal.ofReal_ne_top
  have he (p : Ω × Path) :
      (∑ j : Fin 2, twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1) =
        twoEndedHeight η d v ξ 0 s (p.2 0) (p.2 s) p.1 +
          twoEndedHeight η d v ξ s (s + s) (p.2 s) (p.2 (s + s)) p.1 := by
    rw [Fin.sum_univ_two]
    rfl
  have hr₀ : r 0 = 0 := rfl
  have hr₂ : r (Fin.last 2) = s + s := rfl
  simp_rw [he, hr₀, hr₂, zero_add] at hcut
  -- The free density cancels in the sampled cut identity.
  have hcut' :
      (∫⁻ p, (q (fun i => p.2 (r i.castSucc.succ)) / q (fun i => p.2 (r i.castSucc.succ))) *
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 (s + s) 0 0 p.1 -
          (twoEndedHeight η d v ξ 0 s (p.2 0) (p.2 s) p.1 +
            twoEndedHeight η d v ξ s (s + s) (p.2 s) (p.2 (s + s)) p.1))) ∂Q) = 1 := hcut
  simp only [hz, one_mul] at hcut'
  have hrQ : Q = P ⊗ₘ K := hQ.trans hKQ
  let : IsMarkovKernel K := hK
  have hkbase (ω : Ω) : (bridgeKernel 0 (s + s) ∘ₖ ν) ω = bridge 0 (s + s) 0 0 := by
    rw [Kernel.comp_apply, Kernel.const_apply,
      Measure.dirac_bind (bridgeKernel 0 (s + s)).measurable,
      Foundations.Measurability.bridgeKernel_apply]
  have hends : ∀ᵐ p ∂Q, p.2 0 = 0 ∧ p.2 (s + s) = 0 := by
    rw [hrQ]
    apply Measure.ae_compProd_of_ae_ae
    · exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd)
          measurable_const).inter
        (measurableSet_eq_fun ((ContinuousMap.measurable_eval (s + s)).comp measurable_snd)
          measurable_const)
    · filter_upwards [hfiber] with ω hω
      rw [hω, hkbase]
      apply Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)
      filter_upwards [CutsProof.ae_cutPositions r hr' 0 0] with X hX
      exact ⟨(hX 0).symm, (hX (Fin.last 2)).symm⟩
  have ha :
      (fun p : Ω × Path => ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 (s + s) 0 0 p.1 -
        (twoEndedHeight η d v ξ 0 s (p.2 0) (p.2 s) p.1 +
          twoEndedHeight η d v ξ s (s + s) (p.2 s) (p.2 (s + s)) p.1)))) =ᵐ[Q]
      (fun p : Ω × Path => ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 (s + s) 0 0 p.1 -
        (twoEndedHeight η d v ξ 0 s 0 (p.2 s) p.1 +
          twoEndedHeight η d v ξ s (s + s) (p.2 s) 0 p.1)))) :=
    hends.mono fun p hp => by dsimp only; rw [hp.1, hp.2]
  exact (lintegral_congr_ae ha).symm.trans hcut'

private theorem gaussian_tail_mean {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ z, 0 ≤ z → μ {x | z < f x} ≤ ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) :
    let B := ∫ z in Ioi (0 : ℝ), C * Real.exp (-c * z ^ 2)
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  intro B
  have hg : IntegrableOn (fun z : ℝ => C * Real.exp (-c * z ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hc).const_mul C).integrableOn
  have hB : 0 ≤ B := integral_nonneg fun _ => mul_nonneg hC (Real.exp_pos _).le
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hn) hf.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hg
        (ae_of_all _ fun _ => mul_nonneg hC (Real.exp_pos _).le)]
    exact setLIntegral_mono' measurableSet_Ioi (fun z hz => h z hz.le)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hn)).1
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hi.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

private theorem sampled_midpoint_estimate (hvertex : VertexBound.Stmt)
    (hpaths : SampledPathTails.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) (J : ℝ) (hJ : 0 < J) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    (∀ s : ℝ, 2 ≤ s → twoEndedGrowthSize η d v P ξ s ≤ J * Real.sqrt s) →
    ∀ s : ℝ, 2 ≤ s →
      meanHeight η d v P ξ (s + s) ≤
        2 * meanHeight η d v P ξ s + B * s ^ (3 / 5 : ℝ) := by
  obtain ⟨Cv, hCv, hvtx⟩ := hvertex η Cw hCw
  obtain ⟨Cp, c, hCp, hc, hpt⟩ := hpaths
  let G := ∫ z in Ioi (0 : ℝ), Cp * Real.exp (-c * z ^ 2)
  have hG : 0 ≤ G := integral_nonneg fun _ => mul_nonneg hCp.le (Real.exp_pos _).le
  let M := 1 + 2 * Real.sqrt J
  let B := 2 * Cv * J * (Cv + G + 10 * M ^ (1 / 10 : ℝ))
  have hB : 0 < B := by positivity
  refine ⟨B, hB, ?_⟩
  intro Ω _ P _ ξ hξ d v hw hgrowth s hs
  have hd := hw.toWindow.d_pos
  have hv := hw.toWindow.v_pos
  obtain ⟨ξ', hξ', hshift⟩ := time_shift_heights η hξ hd hv.le s hs
  let A (t : ℝ) := twoEndedGrowthSize η d v P ξ t
  let m := meanHeight η d v P ξ s
  have hA (t : ℝ) : 1 ≤ A t := by simp [A, twoEndedGrowthSize, Real.sqrt_nonneg]
  have hid := deficit_height_identDistrib (η := η) hξ.toIsWhiteNoise hd hv.le s (s + s)
    (by linarith) 0 0
  have heq : twoEndedHeight η d v ξ' 0 s 0 0 =ᵐ[P]
      twoEndedHeight η d v ξ s (s + s) 0 0 := hshift.mono fun ω hω => hω 0 0
  have hm' : meanHeight η d v P ξ' s = m :=
    (integral_congr_ae heq).trans
      (by simpa only [add_sub_cancel_left, m, meanHeight] using hid.integral_eq)
  have hA' : twoEndedGrowthSize η d v P ξ' s = A s := by
    unfold A twoEndedGrowthSize
    rw [variance_congr heq]
    simpa only [add_sub_cancel_left] using congrArg (fun u : ℝ => 1 + Real.sqrt u) hid.variance_eq
  obtain ⟨V₁, hm₁, hi₁, he₁, hb₁⟩ := hvtx Ω P ξ hξ d v hw s hs
  obtain ⟨V₂, hm₂, hi₂, he₂, hb₂⟩ := hvtx Ω P ξ' hξ' d v hw s hs
  let Q := heightSampledLaw η d v P ξ (s + s)
  obtain ⟨hQ, hfst, hcut⟩ := sampled_midpoint_cut η hξ hd hv s hs
  let : IsProbabilityMeasure Q := hQ
  have hpres : MeasurePreserving (Prod.fst : Ω × Path → Ω) Q P := ⟨measurable_fst, hfst⟩
  have liftAE {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q, p z.1 :=
    hpres.quasiMeasurePreserving.ae hp
  have pull {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun p : Ω × Path => f p.1) Q :=
    (show Integrable f (Q.map Prod.fst) by rwa [hfst]).comp_aemeasurable measurable_fst.aemeasurable
  have integral_fst {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
      (∫ p : Ω × Path, f p.1 ∂Q) = ∫ ω, f ω ∂P := by
    have hh := integral_map (μ := Q) measurable_fst.aemeasurable
      (show AEStronglyMeasurable f (Q.map Prod.fst) by rwa [hfst])
    rw [hfst] at hh
    exact hh.symm
  let Y (p : Ω × Path) := ‖p.2 s‖
  have hY : Measurable Y := ((ContinuousMap.measurable_eval s).comp measurable_snd).norm
  let R := Real.sqrt ((s + s) * A (s + s))
  have hs2 : 2 ≤ s + s := by linarith only [hs]
  have hss : 0 < s + s := by linarith only [hs]
  have hR : 0 < R := Real.sqrt_pos.2 (mul_pos hss (zero_lt_one.trans_le (hA _)))
  let Z (p : Ω × Path) := Y p / R
  have hZ : Measurable Z := hY.div_const R
  have htail (z : ℝ) (hz : 0 ≤ z) :
      Q {p | z < Z p} ≤ ENNReal.ofReal (Cp * Real.exp (-c * z ^ 2)) := by
    have hh := (hpt η d v ⊤ hd hv le_top Ω P ξ hξ 0 (s + s)
      (by simpa only [zero_add] using hs2) 0 0).2 z hz
    simp only [zero_add, sub_zero, sub_self, smul_zero] at hh
    refine le_trans (measure_mono ?_) hh
    intro p hp
    exact ⟨s, ⟨by linarith only [hs], by linarith only [hs]⟩, (lt_div_iff₀ hR).1 hp⟩
  obtain ⟨hZi, hZm⟩ := gaussian_tail_mean hZ (fun p => div_nonneg (norm_nonneg _) hR.le)
    hCp.le hc htail
  let L (p : Ω × Path) := Real.log (2 + Y p)
  have hL : Measurable L := Real.measurable_log.comp (hY.const_add 2)
  have hY₀ (p : Ω × Path) : 0 ≤ Y p := norm_nonneg _
  have hLnonneg (p : Ω × Path) : 0 ≤ L p :=
    Real.log_nonneg (by linarith only [hY₀ p])
  have hLbound (p : Ω × Path) : L p ≤ Real.log (2 + R) + Z p := by
    have hp : 0 < 2 + Y p := by linarith only [hY₀ p]
    have hR₂ : 0 < 2 + R := by linarith only [hR]
    have h := Real.log_le_sub_one_of_pos (div_pos hp hR₂)
    rw [Real.log_div hp.ne' hR₂.ne'] at h
    have hz : (2 + Y p) / (2 + R) - 1 ≤ Z p := by
      dsimp only [Z]
      rw [div_sub_one hR₂.ne']
      exact (div_le_div_of_nonneg_right (by linarith only [hR]) hR₂.le).trans
        (div_le_div_of_nonneg_left (hY₀ p) hR (le_add_of_nonneg_left (by norm_num)))
    linarith only [h, hz]
  have hLi : Integrable L Q :=
    ((integrable_const (Real.log (2 + R))).add hZi).mono' hL.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hLnonneg p)]; exact hLbound p)
  have hLm := integral_mono hLi ((integrable_const (Real.log (2 + R))).add hZi) hLbound
  change _ ≤ (∫ p, Real.log (2 + R) + Z p ∂Q) at hLm
  rw [integral_add (integrable_const _) hZi, integral_const, probReal_univ, one_smul] at hLm
  have hlog : (∫ p, L p ∂Q) ≤ 10 * M ^ (1 / 10 : ℝ) * s ^ (1 / 10 : ℝ) + G := by
    have hN : 1 ≤ s + s := by linarith only [hs2]
    have hN0 : 0 ≤ s + s := hss.le
    have hs0 : 0 ≤ s := by linarith only [hs]
    have hNroot : Real.sqrt (s + s) ≤ s + s := Real.sqrt_le_self_iff.2 (Or.inr hN)
    have hAupper : A (s + s) ≤ J * (s + s) :=
      (hgrowth _ hs2).trans (mul_le_mul_of_nonneg_left hNroot hJ.le)
    have hRu : R ≤ Real.sqrt J * (s + s) := by
      calc
        R ≤ Real.sqrt ((s + s) * (J * (s + s))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAupper hN0)
        _ = _ := by
          rw [show (s + s) * (J * (s + s)) = J * (s + s) ^ 2 by ring,
            Real.sqrt_mul hJ.le, Real.sqrt_sq hN0]
    have hRbound : 2 + R ≤ M * s := by
      dsimp only [M]
      linarith only [hRu, hs]
    have hlog' := (Real.log_le_log (by positivity : 0 < 2 + R) hRbound).trans
      (Real.log_le_rpow_div (by positivity : 0 ≤ M * s) (by norm_num : (0 : ℝ) < 1 / 10))
    rw [Real.mul_rpow (by positivity : 0 ≤ M) hs0] at hlog'
    linarith only [hlog', hLm, hZm]
  let W₁ (p : Ω × Path) := max (V₁ p.1) 0
  let W₂ (p : Ω × Path) := max (V₂ p.1) 0
  have wbound (a : ℝ) : max a 0 ≤ Real.exp a :=
    max_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a)) (Real.exp_pos _).le
  have wi (V : Ω → ℝ) (hm : Measurable V) (hi : Integrable (fun ω => Real.exp (V ω)) P) :
      Integrable (fun p : Ω × Path => max (V p.1) 0) Q :=
    (pull hi).mono'
      ((hm.comp measurable_fst).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (le_max_right _ _)]; exact wbound _)
  have hW₁ : Integrable W₁ Q := wi V₁ hm₁ hi₁
  have hW₂ : Integrable W₂ Q := wi V₂ hm₂ hi₂
  have wm (V : Ω → ℝ) (hm : Measurable V) (hi : Integrable (fun ω => Real.exp (V ω)) P)
      (he : (∫ ω, Real.exp (V ω) ∂P) ≤ Cv) :
      (∫ p : Ω × Path, max (V p.1) 0 ∂Q) ≤ Cv := by
    refine (integral_mono (wi V hm hi) (pull hi) (fun p => wbound (V p.1))).trans ?_
    exact (integral_fst hm.exp.aestronglyMeasurable).trans_le he
  let U (p : Ω × Path) := 2 * m + Cv * A s * ((W₁ p + W₂ p) + 2 * L p)
  have hUi : Integrable U Q :=
    (integrable_const _).add (((hW₁.add hW₂).add (hLi.const_mul 2)).const_mul (Cv * A s))
  let F (p : Ω × Path) := twoEndedHeight η d v ξ 0 (s + s) 0 0 p.1
  let H₁ (p : Ω × Path) := twoEndedHeight η d v ξ 0 s 0 (p.2 s) p.1
  let H₂ (p : Ω × Path) := twoEndedHeight η d v ξ s (s + s) (p.2 s) 0 p.1
  let E (p : Ω × Path) := Real.exp (F p - (H₁ p + H₂ p))
  have hFx : Integrable (twoEndedHeight η d v ξ 0 (s + s) 0 0) P :=
    (height_L2 η hξ.toIsWhiteNoise hd hv.le (s + s) hs2).integrable (by norm_num)
  have hFi : Integrable F Q := pull hFx
  have hFmeas : Measurable F :=
    ((Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
      0 (s + s) (by simpa only [zero_add] using hs2)).2.1 0 0).comp measurable_fst
  have hEval := (ContinuousMap.measurable_eval s).comp
    (measurable_snd : Measurable (Prod.snd : Ω × Path → Path))
  have hleft : Measurable (fun p : Ω × Path => (((0 : Plane), p.2 s), p.1)) :=
    (measurable_const.prodMk hEval).prodMk measurable_fst
  have hright : Measurable (fun p : Ω × Path => ((p.2 s, (0 : Plane)), p.1)) :=
    (hEval.prodMk measurable_const).prodMk measurable_fst
  have hH₁ : Measurable H₁ := by
    have hh := (KPZ.measurable_twoEndedHeight_endpoints η hξ.toIsWhiteNoise hd hv.le 0 s
      (by linarith only [hs])).comp hleft
    exact hh
  have hH₂ : Measurable H₂ := by
    have hh := (KPZ.measurable_twoEndedHeight_endpoints η hξ.toIsWhiteNoise hd hv.le s (s + s)
      (by linarith only [hs])).comp hright
    exact hh
  have hE : Measurable E := (hFmeas.sub (hH₁.add hH₂)).exp
  have hEi : Integrable E Q := (lintegral_ofReal_ne_top_iff_integrable hE.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 (hcut.trans_ne ENNReal.one_ne_top)
  have hEm : (∫ p, E p ∂Q) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hEi.1,
      hcut, ENNReal.toReal_one]
  have hupper : ∀ᵐ p ∂Q, H₁ p + H₂ p ≤ U p := by
    rw [hm', hA'] at hb₂
    filter_upwards [liftAE hb₁, liftAE hb₂, liftAE hshift] with p h₁ h₂ h₃
    have hL₁ := h₁ 0 (p.2 s)
    have hL₂ := h₂ (p.2 s) 0
    rw [h₃ (p.2 s) 0] at hL₂
    simp only [norm_zero, add_zero] at hL₁ hL₂
    have h₁' : V₁ p.1 ≤ W₁ p := le_max_left _ _
    have h₂' : V₂ p.1 ≤ W₂ p := le_max_left _ _
    have hca : 0 ≤ Cv * A s := mul_nonneg hCv.le (zero_le_one.trans (hA _))
    change _ ≤ 2 * m + Cv * A s * ((W₁ p + W₂ p) + 2 * L p)
    have hsum : H₁ p + H₂ p ≤ 2 * m + Cv * A s * ((V₁ p.1 + V₂ p.1) + 2 * L p) := by
      change H₁ p ≤ m + Cv * A s * (V₁ p.1 + L p) at hL₁
      change H₂ p ≤ m + Cv * A s * (V₂ p.1 + L p) at hL₂
      linarith only [hL₁, hL₂]
    exact hsum.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁' h₂') le_rfl) hca))
  -- Use the supporting line of the exponential before taking the expectation.
  have hle : ∀ᵐ p ∂Q, F p ≤ U p + E p - 1 := hupper.mono fun p hp => by
    have hh : F p - (H₁ p + H₂ p) + 1 ≤ E p := Real.add_one_le_exp _
    linarith only [hh, hp]
  have hbound := integral_mono_ae hFi ((hUi.add hEi).sub (integrable_const (1 : ℝ))) hle
  change (∫ p, F p ∂Q) ≤ (∫ p, (U p + E p) - 1 ∂Q) at hbound
  have hUE : Integrable (fun p => U p + E p) Q := hUi.add hEi
  rw [integral_sub hUE (integrable_const _), integral_add hUi hEi, integral_const, probReal_univ,
    one_smul, hEm, add_sub_cancel_right] at hbound
  have hFm : (∫ p, F p ∂Q) = meanHeight η d v P ξ (s + s) :=
    integral_fst hFx.aestronglyMeasurable
  rw [hFm] at hbound
  have hUcalc : (∫ p, U p ∂Q) = 2 * m + Cv * A s *
      (((∫ p, W₁ p ∂Q) + (∫ p, W₂ p ∂Q)) + 2 * (∫ p, L p ∂Q)) := by
    have hI : Integrable (fun p => (W₁ p + W₂ p) + 2 * L p) Q :=
      (hW₁.add hW₂).add (hLi.const_mul 2)
    dsimp only [U]
    rw [integral_add (integrable_const _) (hI.const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_add (show Integrable (fun p => W₁ p + W₂ p) Q from hW₁.add hW₂)
        (hLi.const_mul 2), integral_add hW₁ hW₂, integral_const_mul]
  rw [hUcalc] at hbound
  have hW₁m : (∫ p, W₁ p ∂Q) ≤ Cv := wm V₁ hm₁ hi₁ he₁
  have hW₂m : (∫ p, W₂ p ∂Q) ≤ Cv := wm V₂ hm₂ hi₂ he₂
  have hs₁ : (1 : ℝ) ≤ s ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith only [hs]) (by norm_num)
  have hsum : ((∫ p, W₁ p ∂Q) + (∫ p, W₂ p ∂Q)) + 2 * (∫ p, L p ∂Q) ≤
      2 * (Cv + G + 10 * M ^ (1 / 10 : ℝ)) * s ^ (1 / 10 : ℝ) := by
    linarith only [hW₁m, hW₂m, hlog, mul_nonneg (add_nonneg hCv.le hG) (sub_nonneg.mpr hs₁)]
  refine hbound.trans ?_
  have hAc : 0 ≤ Cv * A s := mul_nonneg hCv.le (zero_le_one.trans (hA s))
  have hK : 0 ≤ 2 * (Cv + G + 10 * M ^ (1 / 10 : ℝ)) * s ^ (1 / 10 : ℝ) := by positivity
  have hscaled := (mul_le_mul_of_nonneg_left hsum hAc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrowth s hs) hCv.le) hK)
  rw [Real.sqrt_eq_rpow] at hscaled
  have hpow : s ^ (1 / 2 : ℝ) * s ^ (1 / 10 : ℝ) = s ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add (by linarith only [hs] : 0 < s)]
    norm_num
  have heq' : Cv * (J * s ^ (1 / 2 : ℝ)) *
      (2 * (Cv + G + 10 * M ^ (1 / 10 : ℝ)) * s ^ (1 / 10 : ℝ)) = B * s ^ (3 / 5 : ℝ) := by
    rw [← hpow]
    dsimp only [B]
    ring
  exact add_le_add_right (hscaled.trans_eq heq') _

private theorem shifted_abs_bounds {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hi : Integrable F P) {b : ℝ} :
    (∫ ω, |F ω - b| ∂P) ≤ (∫ ω, |F ω - (∫ x, F x ∂P)| ∂P) + |(∫ x, F x ∂P) - b| ∧
    (∫ ω, |F ω - b| ∂P) =
      (∫ ω, F ω ∂P) - b + 2 * (∫ ω, max (b - F ω) 0 ∂P) ∧
    (∫ ω, |F ω - (∫ x, F x ∂P)| ∂P) ≤ 2 * (∫ ω, |F ω - b| ∂P) := by
  let m := ∫ x, F x ∂P
  have hI (a : ℝ) : Integrable (fun ω => |F ω - a|) P := (hi.sub (integrable_const a)).abs
  have ht (a b : ℝ) : (∫ ω, |F ω - a| ∂P) ≤ (∫ ω, |F ω - b| ∂P) + |b - a| := by
    have hh := integral_mono (hI a) ((hI b).add (integrable_const |b - a|)) (fun ω => by
      change |F ω - a| ≤ |F ω - b| + |b - a|
      rw [← sub_add_sub_cancel (F ω) b a]
      exact abs_add_le _ _)
    change _ ≤ (∫ ω, |F ω - b| + |b - a| ∂P) at hh
    rwa [integral_add (hI b) (integrable_const _), integral_const, probReal_univ, one_smul] at hh
  refine ⟨ht b m, ?_, ?_⟩
  · have hg : Integrable (fun ω => F ω - b) P := hi.sub (integrable_const _)
    have hneg : Integrable (fun ω => max (b - F ω) 0) P :=
      (hI b).mono' (by fun_prop) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by simpa only [neg_sub] using neg_le_abs (F ω - b)) (abs_nonneg _))
    have he (ω : Ω) : |F ω - b| = (F ω - b) + 2 * max (b - F ω) 0 := by
      rcases le_total b (F ω) with hl | hu
      · rw [abs_of_nonneg (sub_nonneg.mpr hl), max_eq_right (sub_nonpos.mpr hl)]
        ring
      · rw [abs_of_nonpos (sub_nonpos.mpr hu), max_eq_left (sub_nonneg.mpr hu)]
        ring
    simp_rw [he]
    rw [integral_add hg (hneg.const_mul 2), integral_const_mul,
      integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  · have hm : |m - b| ≤ ∫ ω, |F ω - b| ∂P := by
      have hh := abs_integral_le_integral_abs (f := fun ω => F ω - b) (μ := P)
      rwa [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at hh
    have hh := ht m b
    rw [abs_sub_comm b m] at hh
    linarith only [hh, hm]

/-- Lemma 9.3, the velocity and the growth bounds for the deficit. -/
public theorem deficit_bounds_of (h1 : CutsJoins.partBounds.Stmt) (h2 : RoughBounds.Stmt)
    (h3 : ConcavityTails.partHeight.Stmt) (h4 : SampledPathTails.Stmt) : Deficit.Stmt := by
  intro η Cw hCw
  obtain ⟨Cr, Cp, hCr, hCp, hrough⟩ := h2 η Cw hCw
  obtain ⟨Cj, hCj, hjoin⟩ := free_join_estimates (jensenJoin_of h1) η Cw hCw
  let J := 1 + Cp 2
  have hJ : 0 < J := by dsimp only [J]; linarith [hCp 2]
  obtain ⟨B, hB, hmid⟩ := sampled_midpoint_estimate (vertexBound_of h3) h4 η Cw hCw J hJ
  obtain ⟨Ct, _c, hCt, _hc, htail⟩ := h3
  have hp : (2 : ℝ) ^ (3 / 5 : ℝ) < 2 := by
    calc
      _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  let K := B / (2 - (2 : ℝ) ^ (3 / 5 : ℝ))
  have hK : 0 ≤ K := div_nonneg hB.le (sub_pos.mpr hp).le
  let H := 4 + 7 * Cj
  let C := 2 + Cr + Cj + K + Ct * (1 + 2 * H)
  have hCtH₀ : 0 ≤ Ct * (1 + 2 * H) := by positivity
  have hC : 0 < C := by positivity
  have hCJ : Cj ≤ C := by
    dsimp only [C]
    linarith only [hCr, hK, hCtH₀]
  have hCK : K ≤ C := by
    dsimp only [C]
    linarith only [hCr, hCj, hCtH₀]
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw
  have hd := hw.toWindow.d_pos
  have hv := hw.toWindow.v_pos
  let F (t : ℝ) := twoEndedHeight η d v ξ 0 t 0 0
  let m := meanHeight η d v P ξ
  let A := twoEndedGrowthSize η d v P ξ
  let Ahat := hatGrowthSize η d v P ξ
  let γ := velocity η d v P ξ
  let D := deficit η d v P ξ
  have hD (t : ℝ) : D t = γ * t - m t := rfl
  have hA (t : ℝ) : 1 ≤ A t := by simp [A, twoEndedGrowthSize, Real.sqrt_nonneg]
  have hAl (t : ℝ) : A t ≤ Ahat t := le_max_left _ _
  have hDl (t : ℝ) : 1 + D t ≤ Ahat t := le_max_right _ _
  have hAt (t : ℝ) : 1 ≤ Ahat t := (hA t).trans (hAl t)
  have hL2 (t : ℝ) (ht : 2 ≤ t) : MemLp (F t) 2 P := height_L2 η hξ.toIsWhiteNoise hd hv.le t ht
  have hi (t : ℝ) (ht : 2 ≤ t) : Integrable (F t) P := (hL2 t ht).integrable (by norm_num)
  have hR (t : ℝ) (ht : 2 ≤ t) :=
    hrough d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 0 t
      (by simpa only [zero_add] using ht) 0 0
  have hRlo (t : ℝ) (ht : 2 ≤ t) : -Cr * t ≤ m t := by
    simpa only [sub_zero, m, meanHeight] using (hR t ht).1
  have hRhi (t : ℝ) (ht : 2 ≤ t) : m t ≤ 0 := (hR t ht).2.1
  have hroughA (t : ℝ) (ht : 2 ≤ t) : A t ≤ J * Real.sqrt t := by
    change twoEndedGrowthSize η d v P ξ t ≤ _
    rw [KPZ.twoEndedGrowthSize_eq_lpNorm η d v ξ t (hL2 t ht).aestronglyMeasurable.aemeasurable,
      ← toReal_eLpNorm]
    have hn : 0 ≤ Cp 2 * Real.sqrt t := mul_nonneg (hCp 2).le (Real.sqrt_nonneg _)
    have h := (hR t ht).2.2 2 (by norm_num)
    norm_num at h
    have hl := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hn)
    have hsq : 1 ≤ Real.sqrt t := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [ht] : 1 ≤ t)
    dsimp only [J, meanHeight]
    linarith only [hl, hsq]
  have hsadd (s t : ℝ) (hs : 2 ≤ s) (ht : 2 ≤ t) : m s + m t - Cj ≤ m (s + t) :=
    (hjoin Ω P ξ hξ d v hw s t hs ht 0).1
  let a (t : ℝ) := m t - Cj
  let γ₀ := sSup ((fun t => a t / t) '' Ici 2)
  have ha (t : ℝ) (ht : 2 ≤ t) : -(Cr + Cj) * t ≤ a t := by
    dsimp only [a]
    linarith only [hRlo t ht, mul_nonneg hCj.le (show 0 ≤ t - 1 by linarith only [ht])]
  obtain ⟨halim, hγlo, hγhi, haγ⟩ := superadditive_rate a (Cr + Cj) (by positivity)
    ha (fun t ht => by dsimp only [a]; linarith only [hRhi t ht, hCj])
    (fun s t hs ht => by dsimp only [a]; linarith only [hsadd s t hs ht])
  have hlim : Tendsto (fun t : ℝ => m t / t) atTop (𝓝 γ₀) := by
    have hh := halim.add (tendsto_id.const_div_atTop Cj)
    rw [add_zero] at hh
    refine hh.congr fun t => ?_
    dsimp only [a, id_eq]
    ring
  have hγ : γ = γ₀ := hlim.limUnder_eq
  have hlimit : Tendsto (fun t : ℝ => m t / t) atTop (𝓝 γ) := hγ ▸ hlim
  have hDlo (t : ℝ) (ht : 2 ≤ t) : -Cj ≤ D t := by
    rw [hD, hγ]
    have hh : a t ≤ γ₀ * t := haγ t ht
    dsimp only [a] at hh
    linarith only [hh]
  have hDadd (s t : ℝ) (hs : 2 ≤ s) (ht : 2 ≤ t) : D (s + t) ≤ D s + D t + Cj := by
    simp only [hD]
    linarith only [hsadd s t hs ht, mul_add γ s t]
  have hDlim : Tendsto (fun t : ℝ => D t / t) atTop (𝓝 0) := by
    have hcγ : Tendsto (fun _ : ℝ => γ) atTop (𝓝 γ) := tendsto_const_nhds
    have hh := hcγ.sub hlimit
    rw [sub_self] at hh
    refine hh.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    change γ - m t / t = D t / t
    rw [hD, sub_div, mul_div_cancel_right₀ _ ht.ne']
  have hDhi : ∀ t, 2 ≤ t → D t ≤ K * t ^ (3 / 5 : ℝ) :=
    dyadic_rate D B hB.le hDlim fun s hs => by
      have hm := hmid Ω P ξ hξ d v hw hroughA s hs
      rw [show 2 * s = s + s by ring, hD, hD, mul_add γ s s]
      linarith only [hm]
  refine ⟨fun s t hs ht => by linarith only [hsadd s t hs ht, hCJ], hlimit, ?_, ?_,
    fun t ht => ⟨(neg_le_neg hCJ).trans (hDlo t ht),
      (hDhi t ht).trans (mul_le_mul_of_nonneg_right hCK
        (Real.rpow_nonneg (by linarith only [ht]) _))⟩,
    fun s t hs ht => (hDadd s t hs ht).trans (by linarith only [hCJ]), ?_⟩
  · change -C ≤ γ
    rw [hγ]
    exact le_trans (by dsimp only [C]; linarith only [hK, hCtH₀]) hγlo
  · change γ ≤ 0
    rw [hγ]
    exact hγhi
  intro s t hs ht
  let U := s + t
  have hU : 2 ≤ U := by dsimp only [U]; linarith only [hs, ht]
  let T := Ahat s + Ahat t
  have hT : 1 ≤ T := by dsimp only [T]; linarith only [hAt s, hAt t]
  have habs (u : ℝ) (hu : 2 ≤ u) : (∫ ω, |F u ω - γ * u| ∂P) ≤ 2 * Ahat u + Cj := by
    have ha' := (shifted_abs_bounds (hi u hu) (b := γ * u)).1
    have hm : (∫ ω, F u ω ∂P) - γ * u = -D u := by change m u - γ * u = _; rw [hD]; ring
    rw [hm, abs_neg] at ha'
    have hDa : |D u| ≤ Ahat u + Cj :=
      abs_le.2 ⟨by linarith only [hDlo u hu, hAt u], by linarith only [hDl u, hCj]⟩
    have hca := mean_abs_centered_le_growth η d v ξ u (hL2 u hu)
    change (∫ ω, |F u ω - m u| ∂P) ≤ A u at hca
    change (∫ ω, |F u ω - γ * u| ∂P) ≤ (∫ ω, |F u ω - m u| ∂P) + |D u| at ha'
    linarith only [ha', hDa, hca, hAl u]
  have hneg := (hjoin Ω P ξ hξ d v hw s t hs ht γ).2
  have hneg' : (∫ ω, max (γ * U - F U ω) 0 ∂P) ≤ 2 * T + 3 * Cj := by
    dsimp only [T, U]
    linarith only [hneg, habs s hs, habs t ht]
  have hG := (shifted_abs_bounds (hi U hU) (b := γ * U)).2.1
  have hGm : (∫ ω, F U ω ∂P) - γ * U ≤ Cj := by
    change m U - γ * U ≤ Cj
    linarith only [hDlo U hU, hD U]
  have hGabs : (∫ ω, |F U ω - γ * U| ∂P) ≤ H * T := by
    dsimp only [H]
    linarith only [hG, hGm, hneg', mul_nonneg hCj.le (sub_nonneg.mpr hT)]
  have hcent := (shifted_abs_bounds (hi U hU) (b := γ * U)).2.2
  have hAtail := (htail η d v ⊤ hd hv le_top Ω P ξ hξ 0 U
    (by simpa only [zero_add] using hU) 0 0).2.2.1
  change twoEndedGrowthSize η d v P ξ (U - 0) ≤ Ct *
    (1 + ∫ ω, |F U ω - (∫ ω', F U ω' ∂P)| ∂P) at hAtail
  rw [sub_zero] at hAtail
  have hAm : A U ≤ Ct * (1 + 2 * H) * T := by
    refine hAtail.trans ?_
    have hh : (∫ ω, |F U ω - (∫ ω', F U ω' ∂P)| ∂P) ≤ 2 * (H * T) := by
      linarith only [hcent, hGabs]
    calc
      _ ≤ Ct * (T + 2 * (H * T)) := mul_le_mul_of_nonneg_left (add_le_add hT hh) hCt.le
      _ = _ := by ring
  change max (A U) (1 + D U) ≤ C * T
  apply max_le
  · have hCtH : Ct * (1 + 2 * H) ≤ C := by
      dsimp only [C]
      linarith only [hCr, hCj, hK]
    exact hAm.trans (mul_le_mul_of_nonneg_right hCtH (zero_le_one.trans hT))
  · have hDu : 1 + D U ≤ T + Cj := by
      dsimp only [T, U]
      linarith only [hDadd s t hs ht, hDl s, hDl t]
    have hCu : 1 + Cj ≤ C := by
      dsimp only [C]
      linarith only [hCr, hK, hCtH₀]
    exact hDu.trans ((by linarith only [mul_nonneg hCj.le (sub_nonneg.mpr hT)] :
      T + Cj ≤ (1 + Cj) * T).trans (mul_le_mul_of_nonneg_right hCu (zero_le_one.trans hT)))

end KPZ
