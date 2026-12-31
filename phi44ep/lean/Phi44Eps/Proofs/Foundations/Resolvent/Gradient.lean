module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.Foundations.Resolvent.Pairing
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Group.Integral

/-!
# The gradient of the resolvent is an average of the gradients of the semigroup

Proof of `Phi44Eps.ResolventGradientBound.Stmt` (paper, line 6604). The gradient at time `t` is not known to be integrable in `t` near `0` in `L²`, so `f` is first replaced by `e^{δ𝓛} f`, which has a gradient for
almost every `δ > 0`. Then the energies of `e^{t𝓛} e^{δ𝓛} f` are bounded, the pairing with a test field commutes with the average over `t`, and `δ → 0` since `B ∂ κ(κ − 𝓛)⁻¹` is bounded on `L²`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Matrix ENNReal InnerProductSpace

namespace Phi44Eps.Proofs

namespace ResolventForm

open Phi44Eps.Proofs.Semigroup (resolventCLM)

/-- The weight in time, shifted. -/
private theorem shift_weight {κ δ : ℝ} (hδ : 0 < δ) {N : ℝ → ℝ} (hκ : 0 < κ) (hN₀ : ∀ t, 0 ≤ N t) (hN : IntegrableOn (fun t => κ * Real.exp (-κ * t) * N t) (Ioi 0)) :
    IntegrableOn (fun t => κ * Real.exp (-κ * t) * N (t + δ)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N (t + δ) ≤ Real.exp (κ * δ) * ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t := by
  let H : ℝ → ℝ := (Ioi 0).indicator fun t => κ * Real.exp (-κ * t) * N t
  have hH : Integrable H := (integrable_indicator_iff measurableSet_Ioi).2 hN
  have hH₀ (t : ℝ) : 0 ≤ H t := indicator_nonneg (fun t _ => mul_nonneg (by positivity) (hN₀ t)) t
  have e : ∀ t ∈ Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N (t + δ) = Real.exp (κ * δ) * H (t + δ) := fun t ht => by
    have ht' : t + δ ∈ Ioi (0 : ℝ) := add_pos ht hδ
    simp only [H, indicator_of_mem ht']
    have : Real.exp (-κ * t) = Real.exp (κ * δ) * Real.exp (-κ * (t + δ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [this]
    ring
  have hi : Integrable fun t => Real.exp (κ * δ) * H (t + δ) := (hH.comp_add_right δ).const_mul _
  refine ⟨hi.integrableOn.congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (setIntegral_le_integral (hH.comp_add_right δ) (Eventually.of_forall fun t => hH₀ _)).trans_eq ?_
  rw [integral_add_right_eq_self (μ := volume) H δ, integral_indicator measurableSet_Ioi]

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ}

/-- The energy of the regularised semigroup is bounded by the initial energy. -/
private theorem norm_flux_semigroup_le (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) {g : Lp ℝ 2 (gibbsMeasure U)} {G : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)}
    (hg : WithLp.toLp 2 (g, G) ∈ formGraph B (gibbsMeasure U) 1) {t l : ℝ} (ht : 0 < t) (hl : 0 < l) : ‖flux B (gibbsMeasure U) l (diffusionSemigroup B (gibbsMeasure U) t g)‖ ≤ ‖G‖ := by
  have hlim : Tendsto (fun k : ℕ => (diffusionResolvent B (gibbsMeasure U) (k / t))^[k] g) atTop (𝓝 (diffusionSemigroup B (gibbsMeasure U) t g)) :=
    ((diffusionSemigroupProperties X B U hB hU _ rfl hP).2 g).2.1 t ht
  have hit {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : ∃ W, WithLp.toLp 2 ((diffusionResolvent B (gibbsMeasure U) κ)^[n] g, W) ∈ formGraph B (gibbsMeasure U) 1 ∧ ‖W‖ ≤ ‖G‖ := by
    induction n with
    | zero => exact ⟨G, hg, le_rfl⟩
    | succ n ih =>
      obtain ⟨W, h₁, h₂⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨_, flux_mem B hκ _, (norm_flux_le B hκ h₁).trans h₂⟩
  refine le_of_tendsto (((flux B (gibbsMeasure U) l).continuous.tendsto _).comp hlim).norm ((eventually_gt_atTop 0).mono fun k hk => ?_)
  obtain ⟨W, h₁, h₂⟩ := hit (div_pos (Nat.cast_pos.2 hk) ht) k
  exact (norm_flux_le B hl h₁).trans h₂

/-- The bound for an initial function with a gradient. -/
private theorem inner_flux_le (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) {g : Lp ℝ 2 (gibbsMeasure U)} {G : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)}
    (hg : WithLp.toLp 2 (g, G) ∈ formGraph B (gibbsMeasure U) 1) {κ : ℝ} (hκ : 0 < κ) {N : ℝ → ℝ} (hN₀ : ∀ t, 0 ≤ N t) (hN : IntegrableOn (fun t => κ * Real.exp (-κ * t) * N t) (Ioi 0)) {m : ℝ≥0∞}
    (hV : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ W, WithLp.toLp 2 (diffusionSemigroup B (gibbsMeasure U) t g, W) ∈ formGraph B (gibbsMeasure U) 1 ∧ eLpNorm W m (gibbsMeasure U) ≤ ENNReal.ofReal (N t))
    (Φ : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) (K : ℝ) (hK : ∀ (W : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) (n : ℝ), 0 ≤ n → eLpNorm W m (gibbsMeasure U) ≤ ENNReal.ofReal n → |⟪W, Φ⟫_ℝ| ≤ n * K) :
    ⟪flux B (gibbsMeasure U) κ g, Φ⟫_ℝ ≤ (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K := by
  let P : ℝ → Lp ℝ 2 (gibbsMeasure U) := fun t => diffusionSemigroup B (gibbsMeasure U) t g
  have hprop := (diffusionSemigroupProperties X B U hB hU _ rfl hP).2 g
  have hc : ContinuousOn P (Ici 0) := hprop.2.2.2.2.2.1
  have hle : ∀ t, 0 ≤ t → ‖P t‖ ≤ ‖g‖ := hprop.2.2.2.2.1
  have hint : resolventCLM B (gibbsMeasure U) κ g = ∫ t in Ioi (0 : ℝ), (κ * Real.exp (-κ * t)) • P t := hprop.2.2.2.2.2.2 κ hκ
  have hz := eq_zero_of_mem hB hU hP
  obtain ⟨W, hW⟩ := Filter.skolem.1 hV
  have hw : IntegrableOn (fun t : ℝ => κ * Real.exp (-κ * t)) (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hκ).const_mul κ
  have hPm : AEStronglyMeasurable P (volume.restrict (Ioi 0)) := (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hwm : AEStronglyMeasurable (fun t : ℝ => κ * Real.exp (-κ * t)) (volume.restrict (Ioi 0)) := hw.aestronglyMeasurable
  have hPi : IntegrableOn (fun t => (κ * Real.exp (-κ * t)) • P t) (Ioi 0) := by
    refine Integrable.mono' (hw.mul_const ‖g‖) (hwm.smul hPm) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hle t (le_of_lt ht)) (by positivity)
  let a : ℕ → ℝ → ℝ := fun n t => κ * Real.exp (-κ * t) * ⟪Φ, flux B (gibbsMeasure U) (n + 1) (P t)⟫_ℝ
  have hn (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  have ham (n : ℕ) : AEStronglyMeasurable (a n) (volume.restrict (Ioi 0)) :=
    hwm.mul (((innerSL ℝ Φ).comp (flux B (gibbsMeasure U) (n + 1))).continuous.comp_aestronglyMeasurable hPm)
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun n => a n t) atTop (𝓝 (κ * Real.exp (-κ * t) * ⟪Φ, W t⟫_ℝ)) := by
    filter_upwards [hW] with t ht
    exact ((tendsto_const_nhds (x := Φ)).inner ((tendsto_flux B hz ht.1).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul _
  -- the average commutes with the pairing
  have h₁ (n : ℕ) : ∫ t in Ioi (0 : ℝ), a n t = ⟪Φ, flux B (gibbsMeasure U) (n + 1) (resolventCLM B (gibbsMeasure U) κ g)⟫_ℝ := by
    have h := ((innerSL ℝ Φ).comp (flux B (gibbsMeasure U) (n + 1))).integral_comp_comm hPi
    rw [← hint] at h
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) h
    exact (((innerSL ℝ Φ).comp (flux B (gibbsMeasure U) (n + 1))).map_smul _ _).symm
  have h₂ : Tendsto (fun n => ∫ t in Ioi (0 : ℝ), a n t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * ⟪Φ, W t⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => κ * Real.exp (-κ * t) * (‖Φ‖ * ‖G‖)) ham (hw.mul_const _) (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_) hae
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ κ * Real.exp (-κ * t))]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (norm_flux_semigroup_le hB hU hP hg ht (hn n)) (norm_nonneg _)
  have h₃ : Tendsto (fun n => ∫ t in Ioi (0 : ℝ), a n t) atTop (𝓝 ⟪Φ, flux B (gibbsMeasure U) κ g⟫_ℝ) := by
    simp only [h₁]
    exact (tendsto_const_nhds (x := Φ)).inner ((tendsto_flux B hz (flux_mem B hκ g)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [real_inner_comm, tendsto_nhds_unique h₃ h₂, ← integral_mul_const]
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖κ * Real.exp (-κ * t) * ⟪Φ, W t⟫_ℝ‖ ≤ κ * Real.exp (-κ * t) * N t * K := by
    filter_upwards [hW] with t ht
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ κ * Real.exp (-κ * t)), mul_assoc _ (N t), real_inner_comm]
    exact mul_le_mul_of_nonneg_left (hK _ _ (hN₀ t) ht.2) (by positivity)
  refine integral_mono_ae ?_ (hN.mul_const K) (hb.mono fun t ht => (le_abs_self _).trans ht)
  exact Integrable.mono' (hN.mul_const K) (aestronglyMeasurable_of_tendsto_ae atTop ham hae) hb

end ResolventForm

open ResolventForm in
theorem resolventGradientBound : Phi44Eps.ResolventGradientBound.Stmt := by
  intro X _ _ B U hB hU hP f κ m N hκ hm hm' hN₀ hN hV V hVf
  let P : ℝ → Lp ℝ 2 (gibbsMeasure U) := fun t => diffusionSemigroup B (gibbsMeasure U) t f
  have hprop := (diffusionSemigroupProperties X B U hB hU _ rfl hP).2 f
  have hadd : ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = diffusionSemigroup B (gibbsMeasure U) s (P t) := hprop.2.2.1
  have hc : ContinuousOn P (Ici 0) := hprop.2.2.2.2.2.1
  have hP₀ : P 0 = f := by simp [P, diffusionSemigroup]
  have hnorm (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) : eLpNorm (fun φ => √(normSq (B *ᵥ (V φ).ofLp))) m (gibbsMeasure U) = eLpNorm (matMul (gibbsMeasure U) B V) m (gibbsMeasure U) := by
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_matMul B V] with φ h
    rw [h, EuclideanSpace.norm_eq]
    simp only [normSq, Real.norm_eq_abs, sq_abs]
  -- in terms of the closed graph
  have hV' : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ W, WithLp.toLp 2 (P t, W) ∈ formGraph B (gibbsMeasure U) 1 ∧ eLpNorm W m (gibbsMeasure U) ≤ ENNReal.ofReal (N t) := by
    filter_upwards [hV] with t ht
    obtain ⟨W, h₁, h₂⟩ := ht
    exact ⟨_, mem_of_inFormDomain B h₁, by rwa [hnorm] at h₂⟩
  have hflux : matMul (gibbsMeasure U) B V = flux B (gibbsMeasure U) κ f := by
    have h := Submodule.sub_mem _ (mem_of_inFormDomain B hVf) (flux_mem B hκ f)
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, Semigroup.resolventCLM_apply, sub_self] at h
    exact sub_eq_zero.1 (eq_zero_of_mem hB hU hP _ h)
  rw [hnorm, hflux]
  have hI₀ : 0 ≤ ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t := setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (by positivity) (hN₀ t)
  refine eLpNorm_le_of_pairing hm hm'.ne hI₀ fun Φ K hK₀ hK => ?_
  have hall := (ae_restrict_iff' measurableSet_Ioi).1 hV'
  -- the bound after a short time `δ`
  have hδ : ∀ᵐ δ ∂volume.restrict (Ioi (0 : ℝ)), ⟪flux B (gibbsMeasure U) κ (P δ), Φ⟫_ℝ ≤ Real.exp (κ * δ) * (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K := by
    filter_upwards [hV', ae_restrict_mem measurableSet_Ioi] with δ hg hδ
    obtain ⟨G, hG, -⟩ := hg
    obtain ⟨i₁, i₂⟩ := shift_weight hδ hκ hN₀ hN
    refine (inner_flux_le hB hU hP hG hκ (fun t => hN₀ (t + δ)) i₁ (m := m) ?_ Φ K hK).trans (mul_le_mul_of_nonneg_right i₂ hK₀)
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [(measurePreserving_add_right volume δ).quasiMeasurePreserving.ae hall] with t ht ht₀
    rw [← hadd t δ (le_of_lt ht₀) (le_of_lt hδ)]
    exact ht (add_pos ht₀ hδ)
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ⟪flux B (gibbsMeasure U) κ (P δ), Φ⟫_ℝ ≤ Real.exp (κ * δ) * (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K := by
    rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
    intro ε hε
    have h₁ : ∀ᵐ δ ∂volume.restrict (Ioo (0 : ℝ) ε), ⟪flux B (gibbsMeasure U) κ (P δ), Φ⟫_ℝ ≤ Real.exp (κ * δ) * (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hδ
    have h₂ : NeBot (ae (volume.restrict (Ioo (0 : ℝ) ε))) := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero, not_le]
      exact hε
    obtain ⟨δ, h₃, h₄⟩ := ((ae_restrict_mem measurableSet_Ioo).and h₁).exists
    exact ⟨δ, h₃, h₄⟩
  have hPlim : Tendsto P (𝓝[>] 0) (𝓝 f) := by
    have h := (hc 0 self_mem_Ici).mono Ioi_subset_Ici_self
    rwa [ContinuousWithinAt, hP₀] at h
  have t₁ : Tendsto (fun δ => ⟪flux B (gibbsMeasure U) κ (P δ), Φ⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪flux B (gibbsMeasure U) κ f, Φ⟫_ℝ) :=
    (((flux B (gibbsMeasure U) κ).continuous.tendsto f).comp hPlim).inner tendsto_const_nhds
  have t₂ : Tendsto (fun δ : ℝ => Real.exp (κ * δ) * (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K) (𝓝[>] 0) (𝓝 ((∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K)) := by
    have h : Continuous fun δ : ℝ => Real.exp (κ * δ) * (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t) * K := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto_of_frequently t₁ t₂ hfreq

end Phi44Eps.Proofs
