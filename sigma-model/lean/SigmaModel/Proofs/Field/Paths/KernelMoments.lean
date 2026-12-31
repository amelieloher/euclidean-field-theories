module

public import SigmaModel.Proofs.Field.Laws.Past
public import SigmaModel.Proofs.Bg.Lattice.Heat.PlaneHeat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The deterministic variance estimate for `FieldLimitMoments` (L8150–L8153, L8266).
The norm conversions and compact support argument use `Proofs/Field/Laws/Past.lean`
from this repository.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

private theorem spatial_l2_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

private theorem spatial_l1_eq {f : E2 → ℝ} (hf : Integrable f) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x, |f x|) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.1, ← ofReal_integral_norm_eq_lintegral_enorm hf]
  simp only [Real.norm_eq_abs]

theorem integrable_supported {f : E2 → ℝ} {ρ : ℝ} (hf : MemLp f 2 volume)
    (hs : ∀ x, ρ < ‖x‖ → f x = 0) : Integrable f := by
  have hsub : Function.support f ⊆ Metric.closedBall 0 ρ := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (hs x (not_le.mp h))
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E2) ρ)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  have h2 : IntegrableOn f (Metric.closedBall 0 ρ) := (hf.restrict _).integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp h2

private theorem anchorWeight_memLp {h : E2 → ℝ} (hh : IsAnchorWeight h) (p : ℝ≥0∞) :
    MemLp h p volume := by
  have hc : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_contra hn
      exact hx (hh.support x (not_le.mp hn))
  exact hh.smooth.continuous.memLp_of_hasCompactSupport hc

private theorem recent_heat_sq {f : E2 → ℝ}
    {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (h1 : (∫ x, |f x|) ≤ 1) (h2 : (∫ x, f x ^ 2) ≤ s⁻¹ ^ 2)
    (hcontract : ∀ v : ℝ, 0 ≤ v → Bg.planeL2 (planeHeat v f) ≤ Bg.planeL2 f)
    (hsmooth : ∀ v : ℝ, 0 < v →
      Bg.planeL2 (planeHeat v f) ≤ A * (∫ x, |f x|) / Real.sqrt v)
    (v : ℝ) (hv : 0 ≤ v) :
    (∫ x, planeHeat v f x ^ 2) ≤ (1 + A ^ 2) / (v + s ^ 2) := by
  have hsq {g : E2 → ℝ} : Bg.planeL2 g ^ 2 = ∫ x, g x ^ 2 := by
    simp only [Bg.planeL2, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hc := pow_le_pow_left₀ (show 0 ≤ Bg.planeL2 (planeHeat v f) from Real.sqrt_nonneg _)
    (hcontract v hv) 2
  rw [hsq (g := planeHeat v f), hsq (g := f)] at hc
  have hm := mul_le_mul_of_nonneg_right (hc.trans h2) (sq_nonneg s)
  rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow] at hm
  have hma : v * (∫ x, planeHeat v f x ^ 2) ≤ A ^ 2 := by
    obtain rfl | hv' := hv.eq_or_lt
    · simpa only [zero_mul] using sq_nonneg A
    · have hb : Bg.planeL2 (planeHeat v f) ≤ A / Real.sqrt v := by
        refine (hsmooth v hv').trans ?_
        exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left h1 hA.le)
          (Real.sqrt_nonneg _)
      have h := pow_le_pow_left₀ (show 0 ≤ Bg.planeL2 (planeHeat v f) * √v from
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ((le_div_iff₀
        (Real.sqrt_pos.2 hv')).mp hb) 2
      rw [mul_pow, hsq (g := planeHeat v f), Real.sq_sqrt hv] at h
      simpa only [mul_comm] using h
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hm, hma, mul_add (∫ x, planeHeat v f x ^ 2) v (s ^ 2),
    mul_comm (∫ x, planeHeat v f x ^ 2) v]


private theorem log_integral {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (∫ u in Ioc (-1 : ℝ) t, (t - u + s ^ 2)⁻¹) =
      Real.log (t + 1 + s ^ 2) + 2 * Real.log s⁻¹ := by
  have hst : (-1 : ℝ) ≤ t := by linarith
  have hz (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) t) : 0 < t - u + s ^ 2 := by
    rw [uIcc_of_le hst] at hu
    have := hu.2
    positivity
  rw [← intervalIntegral.integral_of_le hst]
  have hderiv (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) t) :
      HasDerivAt (fun u : ℝ => -Real.log (t - u + s ^ 2)) (t - u + s ^ 2)⁻¹ u := by
    have hinner := (((hasDerivAt_const u t).sub (hasDerivAt_id u)).add_const (s ^ 2))
    convert ((hinner.log (hz u hu).ne').neg) using 1
    · rfl
    · simp [div_eq_mul_inv]
  have hc : ContinuousOn (fun u : ℝ => (t - u + s ^ 2)⁻¹) (uIcc (-1 : ℝ) t) :=
    (by fun_prop : Continuous (fun u : ℝ => t - u + s ^ 2)).continuousOn.inv₀
      (fun u hu => (hz u hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  simp only [sub_self, zero_add, sub_neg_eq_add, Real.log_inv,
    Real.log_pow]
  ring

private theorem tail_slice_sq {g : E2 → ℝ} (hg : MemLp g 2 volume)
    {v B : ℝ} (hv : 1 ≤ v) (hB : 0 < B)
    (hb : ENNReal.ofReal v * eLpNorm g 2 volume ≤ ENNReal.ofReal B) :
    (∫ x, g x ^ 2) ≤ (2 * B ^ 2) * (1 + v ^ 2)⁻¹ := by
  have hv₀ := zero_lt_one.trans_le hv
  have hnonneg : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [spatial_l2_eq hg, ← ENNReal.ofReal_mul hv₀.le,
    ENNReal.ofReal_le_ofReal_iff hB.le] at hb
  have hs := pow_le_pow_left₀ (mul_nonneg hv₀.le (Real.sqrt_nonneg _)) hb 2
  rw [mul_pow, Real.sq_sqrt hnonneg] at hs
  have hv2 : 1 ≤ v ^ 2 := by nlinarith only [hv, sq_nonneg (v - 1)]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hs, mul_nonneg hnonneg (sub_nonneg.mpr hv2)]


private theorem slice_sq_le {f h : E2 → ℝ} {u t : ℝ} (hu : u ≤ t)
    (hf : MemLp (planeHeat (t - u) f) 2 volume)
    (hh : MemLp (fun x => if u ≤ 0 then planeHeat (-u) h x else 0) 2 volume)
    (hmass : |∫ x, f x| ≤ 1) :
    (∫ x, limitKernel h t f (u, x) ^ 2) ≤
      2 * (∫ x, planeHeat (t - u) f x ^ 2) +
        2 * ∫ x, (if u ≤ 0 then planeHeat (-u) h x else 0) ^ 2 := by
  let F : E2 → ℝ := planeHeat (t - u) f
  let H : E2 → ℝ := fun x => if u ≤ 0 then planeHeat (-u) h x else 0
  let c : ℝ := ∫ x, f x
  have hc : c ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hmass 2
  have hiF := hf.integrable_sq.const_mul 2
  have hiH := hh.integrable_sq.const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hiF hiH]
  have hK : (fun x => limitKernel h t f (u, x)) = F - c • H := by
    funext x
    simp only [limitKernel, hu, ite_true]
    rfl
  simp_rw [congrFun hK]
  refine integral_mono (hf.sub (hh.const_smul c)).integrable_sq (hiF.add hiH) fun x => ?_
  change (F x - c * H x) ^ 2 ≤ 2 * F x ^ 2 + 2 * H x ^ 2
  nlinarith only [sq_nonneg (F x + c * H x), mul_le_mul_of_nonneg_right hc (sq_nonneg (H x))]

private theorem recent_envelope {s t T : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : t ∈ Icc 0 T) {A B : ℝ} (hB : 0 ≤ B) :
    let F := fun u : ℝ => 2 * (1 + A ^ 2) * (t - u + s ^ 2)⁻¹ + 2 * B
    IntegrableOn F (Ioc (-1 : ℝ) t) ∧
      (∫ u in Ioc (-1 : ℝ) t, F u) ≤
        2 * (1 + A ^ 2) * (Real.log (T + 2) + 2 * Real.log s⁻¹) + 2 * B * (T + 1) := by
  intro F
  have hst : (-1 : ℝ) ≤ t := by linarith [ht.1]
  have hc : ContinuousOn (fun u : ℝ => (t - u + s ^ 2)⁻¹) (Icc (-1 : ℝ) t) :=
    (by fun_prop : Continuous (fun u : ℝ => t - u + s ^ 2)).continuousOn.inv₀
      fun u hu => by have := hu.2; positivity
  have hi : IntegrableOn (fun u : ℝ => (t - u + s ^ 2)⁻¹) (Ioc (-1 : ℝ) t) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hb : IntegrableOn (fun _ : ℝ => 2 * B) (Ioc (-1 : ℝ) t) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  refine ⟨(hi.const_mul _).add hb, ?_⟩
  dsimp only [F]
  rw [integral_add (hi.const_mul _) hb, integral_const_mul, log_integral hs ht.1]
  simp only [setIntegral_const, Real.volume_Ioc, sub_neg_eq_add, measureReal_def,
    ENNReal.toReal_ofReal (show 0 ≤ t + 1 by linarith [ht.1]), smul_eq_mul]
  rw [mul_comm (t + 1)]
  have hlog : Real.log (t + 1 + s ^ 2) ≤ Real.log (T + 2) := by
    apply Real.log_le_log (by positivity [ht.1])
    nlinarith only [ht.2, pow_le_pow_left₀ hs.le hs₁ 2]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hlog _) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) (by positivity))


/-- The time-slice integral bound combines the distant past with the recent heat evolution. -/
theorem kernel_value_bound (h : E2 → ℝ) (hh : IsAnchorWeight h) {T ρ : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : E2 → ℝ), MemLp f 2 volume →
      (∀ x, ρ < ‖x‖ → f x = 0) → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ s : ℝ, 0 < s → s ≤ 1 → eLpNorm f 1 volume ≤ 1 →
      eLpNorm f 2 volume ≤ ENNReal.ofReal s⁻¹ →
      eLpNorm (limitKernel h t f) 2 volume ≤
        ENNReal.ofReal (D * Real.sqrt (1 + Real.log s⁻¹)) := by
  obtain ⟨B, hB, hpast⟩ := FieldPast.proof h hh T ρ hT hρ
  obtain ⟨A, hA, hheat⟩ := Bg.PlaneHeat.proof
  let K : ℝ := ∫ x, h x ^ 2
  let J : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hK : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  let C := 2 * B ^ 2 * J + 2 * (1 + A ^ 2) * (Real.log (T + 2) + 2) + 2 * K * (T + 1)
  have hlogT : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro f hf hsupp t ht s hs hs₁ h1 h2
  have hfi := integrable_supported hf hsupp
  have hh2 := anchorWeight_memLp hh 2
  have hhi := memLp_one_iff_integrable.mp (anchorWeight_memLp hh 1)
  have hmass₁ : (∫ x, |f x|) ≤ 1 := by
    rw [spatial_l1_eq hfi, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
    exact h1
  have hmass : |∫ x, f x| ≤ 1 := (abs_integral_le_integral_abs).trans hmass₁
  have hsqf : (∫ x, f x ^ 2) ≤ s⁻¹ ^ 2 := by
    rw [spatial_l2_eq hf, ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hs.le),
      Real.sqrt_le_iff] at h2
    exact h2.2
  obtain ⟨ha, htPast, -⟩ := hpast f hf hsupp t ht
  let F := fun (u : ℝ) => ∫ x, limitKernel h t f (u, x) ^ 2
  have hprod : Integrable (fun z : ℝ × E2 => limitKernel h t f z ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure E2)) := by
    rw [← Measure.volume_eq_prod]
    exact ha.integrable_sq
  have hF : Integrable F := hprod.integral_prod_left
  have hsplit : (∫ u, F u) = (∫ u in Iic (-1 : ℝ), F u) + ∫ u in Ioc (-1 : ℝ) t, F u := by
    have hz (u : ℝ) (hu : u ∉ Iic t) : F u = 0 := by
      have htu : t < u := lt_of_not_ge hu
      have hu₀ := ht.1.trans_lt htu
      simp [F, limitKernel, not_le.mpr htu, not_le.mpr hu₀]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← Iic_union_Ioc_eq_Iic (show (-1 : ℝ) ≤ t by linarith [ht.1]),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hF.integrableOn hF.integrableOn]
  have htail : (∫ u in Iic (-1 : ℝ), F u) ≤ 2 * B ^ 2 * J := by
    have hi := integrable_inv_one_add_sq.const_mul (2 * B ^ 2)
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hF.integrableOn hi.integrableOn measurableSet_Iic ?_).trans
      (setIntegral_le_integral hi (ae_of_all _ fun _ => by positivity))
    intro u hu
    have hv : 1 ≤ -u := by linarith [show u ≤ -1 from hu]
    obtain ⟨-, hg, -, hb⟩ := htPast (-u) hv
    have hsmall : ENNReal.ofReal (-u) *
        eLpNorm (fun x => limitKernel h t f (-(-u), x)) 2 volume ≤ _ :=
      (le_add_of_nonneg_left (by positivity)).trans hb
    have hsmall := hsmall.trans (show ENNReal.ofReal B * eLpNorm f 1 volume ≤
      ENNReal.ofReal B by simpa using mul_le_mul' (le_refl (ENNReal.ofReal B)) h1)
    simpa only [F, neg_neg, neg_sq] using tail_slice_sq hg hv hB hsmall
  have hnear : (∫ u in Ioc (-1 : ℝ) t, F u) ≤
      2 * (1 + A ^ 2) * (Real.log (T + 2) + 2 * Real.log s⁻¹) + 2 * K * (T + 1) := by
    obtain ⟨hi, he⟩ := recent_envelope hs hs₁ ht (A := A) hK
    refine (setIntegral_mono_on hF.integrableOn hi measurableSet_Ioc ?_).trans he
    intro u hu
    have hv : 0 ≤ t - u := sub_nonneg.mpr hu.2
    obtain ⟨hf', hcontract⟩ := (hheat f hfi).2.2.2.2 hf (t - u) hv
    have hrecent := recent_heat_sq hA hs hmass₁ hsqf
      (fun v hv => ((hheat f hfi).2.2.2.2 hf v hv).2)
      (fun v hv => ((hheat f hfi).2.2.2.1 v hv).2) (t - u) hv
    have hanchor : MemLp (fun x => if u ≤ 0 then planeHeat (-u) h x else 0) 2 volume ∧
        (∫ x, (if u ≤ 0 then planeHeat (-u) h x else 0) ^ 2) ≤ K := by
      by_cases hu₀ : u ≤ 0
      · simp only [hu₀, ite_true]
        obtain ⟨hh', hc⟩ := (hheat h hhi).2.2.2.2 hh2 (-u) (neg_nonneg.mpr hu₀)
        have h := pow_le_pow_left₀ (show 0 ≤ Bg.planeL2 (planeHeat (-u) h) from
          Real.sqrt_nonneg _) hc 2
        refine ⟨hh', ?_⟩
        simpa [Bg.planeL2, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), K]
          using h
      · simpa [hu₀] using And.intro (MemLp.zero : MemLp (0 : E2 → ℝ) 2 volume) hK
    have h := slice_sq_le hu.2 hf' hanchor.1 hmass
    change F u ≤ 2 * (1 + A ^ 2) * (t - u + s ^ 2)⁻¹ + 2 * K
    rw [div_eq_mul_inv] at hrecent
    linarith only [h, hrecent, hanchor.2]
  have hlog : 0 ≤ Real.log s⁻¹ := Real.log_nonneg (one_le_inv₀ hs |>.2 hs₁)
  have htotal : (∫ z, limitKernel h t f z ^ 2) ≤ C * (1 + Real.log s⁻¹) := by
    rw [Measure.volume_eq_prod, integral_prod _ hprod]
    change (∫ u, F u) ≤ _
    rw [hsplit]
    dsimp only [C]
    nlinarith only [htail, hnear, mul_nonneg hlog (show 0 ≤ 2 * B ^ 2 * J +
      2 * (1 + A ^ 2) * Real.log (T + 2) + 2 * K * (T + 1) by positivity)]
  rw [spatial_l2_eq ha, ← Real.sqrt_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt htotal)

end SigmaModel.FieldPaths
