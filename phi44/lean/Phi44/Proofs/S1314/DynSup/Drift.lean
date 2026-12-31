module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.S1314.DynSup.Grid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! The drift in (e.langevin) has a uniform time-integrated second-moment bound. -/

namespace Phi44.Proofs.DynSup

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
private theorem continuous_drift {m g : ℝ} {φ : ℝ → Ω → Field} {ω : Ω}
    (h : ∀ x, ContinuousOn (fun s => φ s ω x) (Set.Ici 0)) (x : Site) :
    ContinuousOn (fun s => langevinDrift m g (φ s ω) x) (Set.Ici 0) := by
  unfold langevinDrift latticeLaplacian
  exact ((continuousOn_finsetSum _ fun k _ => ((h (x + unitVec k)).add
    (h (x - unitVec k))).sub (continuousOn_const.mul (h x))).sub
      (continuousOn_const.mul (h x))).sub (continuousOn_const.mul ((h x).pow 3))

private theorem measurable_drift (m g : ℝ) (x : Site) :
    Measurable (fun ψ : Field => langevinDrift m g ψ x) := by
  apply Continuous.measurable
  unfold langevinDrift latticeLaplacian
  fun_prop

private theorem lintegral_sq_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf : AEMeasurable f μ) :
    (∫⁻ z, ENNReal.ofReal ((f z + h z) ^ 2) ∂μ) ≤
      2 * ((∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ) + (∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂μ)) := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (f z ^ 2)) μ :=
    (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2))).comp_aemeasurable hf
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (show (f z + h z) ^ 2 ≤
    2 * (f z ^ 2 + h z ^ 2) by nlinarith only [sq_nonneg (f z - h z)])).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hm]
  norm_num

private theorem lintegral_sq_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℝ) (f : α → ℝ) :
    (∫⁻ z, ENNReal.ofReal ((a * f z) ^ 2) ∂μ) =
      ENNReal.ofReal (a ^ 2) * ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ := by
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem drift_sq_moment {μ : Measure Field} (m g : ℝ) {B₂ B₆ : ℝ≥0∞}
    (h₂ : ∀ x : Site, (∫⁻ ψ, ENNReal.ofReal (ψ x ^ 2) ∂μ) ≤ B₂)
    (h₆ : ∀ x : Site, (∫⁻ ψ, ENNReal.ofReal ((ψ x ^ 3) ^ 2) ∂μ) ≤ B₆) (x : Site) :
    (∫⁻ ψ, ENNReal.ofReal (langevinDrift m g ψ x ^ 2) ∂μ) ≤
      2 * (2 * (16 * (2 * (2 * (B₂ + B₂) + ENNReal.ofReal ((-2 : ℝ) ^ 2) * B₂)) +
        ENNReal.ofReal ((-m) ^ 2) * B₂) + ENNReal.ofReal ((-g) ^ 2) * B₆) := by
  let f (k : Fin 4) (ψ : Field) := (ψ (x + unitVec k) + ψ (x - unitVec k)) + (-2) * ψ x
  have hf (k : Fin 4) : Continuous (f k) := by unfold f; fun_prop
  have hk (k : Fin 4) : (∫⁻ ψ, ENNReal.ofReal (f k ψ ^ 2) ∂μ) ≤
      2 * (2 * (B₂ + B₂) + ENNReal.ofReal ((-2 : ℝ) ^ 2) * B₂) := by
    have hh : Measurable (fun ψ : Field => ψ (x + unitVec k) + ψ (x - unitVec k)) :=
      (measurable_pi_apply _).add (measurable_pi_apply _)
    refine (lintegral_sq_add hh.aemeasurable).trans ?_
    rw [lintegral_sq_mul]
    gcongr
    · exact (lintegral_sq_add (measurable_pi_apply _).aemeasurable).trans (by gcongr <;> apply h₂)
    · exact h₂ x
  have hl : (∫⁻ ψ, ENNReal.ofReal ((∑ k, f k ψ) ^ 2) ∂μ) ≤
      16 * (2 * (2 * (B₂ + B₂) + ENNReal.ofReal ((-2 : ℝ) ^ 2) * B₂)) := by
    have hh (ψ : Field) : (∑ k, f k ψ) ^ 2 ≤ 4 * ∑ k, f k ψ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => f k ψ)
    refine (lintegral_mono fun ψ => ENNReal.ofReal_le_ofReal (hh ψ)).trans ?_
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    have hm (k : Fin 4) : AEMeasurable (fun ψ => ENNReal.ofReal (f k ψ ^ 2)) μ :=
      ((hf k).pow 2).measurable.ennreal_ofReal.aemeasurable
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum' _ (fun k _ => hm k)]
    refine (mul_le_mul_right (Finset.sum_le_sum fun k _ => hk k) _).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    norm_num
  have he (ψ : Field) : langevinDrift m g ψ x =
      ((∑ k, f k ψ) + (-m) * ψ x) + (-g) * ψ x ^ 3 := by
    unfold langevinDrift latticeLaplacian
    simp only [f, neg_mul, ← sub_eq_add_neg]
  simp_rw [he]
  have hma : Measurable (fun ψ : Field => ∑ k, f k ψ) :=
    (continuous_finsetSum _ fun k _ => hf k).measurable
  have hmb : Measurable (fun ψ : Field => (∑ k, f k ψ) + (-m) * ψ x) :=
    hma.add (measurable_const.mul (measurable_pi_apply x))
  refine (lintegral_sq_add hmb.aemeasurable).trans ?_
  rw [lintegral_sq_mul]
  gcongr
  · exact (lintegral_sq_add hma.aemeasurable).trans (by rw [lintegral_sq_mul]; gcongr; exact h₂ x)
  · exact h₆ x

/-- Every nonnegative time has the same one-time law as the initial time. -/
public theorem stationary_marginal {φ : ℝ → Ω → Field} {μ : Measure Field}
    (h : IsStationaryProcess φ P) (h0 : HasLaw (φ 0) μ P) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (φ t) μ P := by
  let eval₀ (z : Fin 1 → Field) := z 0
  have he : Measurable eval₀ := measurable_pi_apply 0
  have hh := congrArg (fun ν : Measure (Fin 1 → Field) => ν.map eval₀)
    (h.2 t ht 1 (fun _ => 0) (fun _ => le_rfl))
  have ha (s : ℝ) (hs : 0 ≤ s) :
      (P.map (fun ω (_ : Fin 1) => φ s ω)).map eval₀ = P.map (φ s) :=
    AEMeasurable.map_map_of_aemeasurable he.aemeasurable (AEMeasurable.of_eval fun _ => h.1 s hs)
  simp only [zero_add, ha t ht, ha 0 le_rfl] at hh
  exact ⟨h.1 t ht, hh.trans h0.map_eq⟩

private theorem joint_aemeasurable {u : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => u s ω) (Set.Ici 0))
    (hm : ∀ s, 0 ≤ s → AEMeasurable (u s) P) :
    AEMeasurable (fun z : Ω × ℝ => u z.2 z.1) (P.prod (volume.restrict (Set.Icc 0 T))) := by
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 T)
  have hnon (n k : ℕ) : 0 ≤ gridTime T n k := by unfold gridTime; positivity
  let v (n k : ℕ) := u (gridTime T n k)
  have hv (n k : ℕ) : AEMeasurable (v n k) P := hm _ (hnon n k)
  let v' (n : ℕ) (z : Ω × ℕ) := (hv n z.2).mk (v n z.2) z.1
  let index (n : ℕ) (z : Ω × ℝ) : Ω × ℕ := (z.1, gridIndex T z.2 n)
  let U (n : ℕ) := v' n ∘ index n
  have hU (n : ℕ) : Measurable (U n) := by
    have hix : Measurable (fun s => gridIndex T s n) := by
      unfold gridIndex
      exact Nat.measurable_floor.comp (by fun_prop)
    have hmv : Measurable (v' n) :=
      measurable_from_prod_countable_left fun k => (hv n k).measurable_mk
    have hindex : Measurable (index n) := measurable_fst.prodMk (hix.comp measurable_snd)
    exact hmv.comp hindex
  apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hU n).aemeasurable)
  have ha : ∀ᵐ ω ∂P, ∀ n k, v n k ω = v' n (ω, k) :=
    ae_all_iff.2 (fun n => ae_all_iff.2 (fun k => (hv n k).ae_eq_mk))
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).tendsto_ae
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).tendsto_ae
  filter_upwards [hfst.eventually hc, hfst.eventually ha,
    hsnd.eventually (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)))]
    with z hcz haz hsz
  have htend := (hcz z.2 hsz.1).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (grid_approaches hT hsz)
      (Eventually.of_forall fun n => hnon n (gridIndex T z.2 n)))
  have heq : (fun n => U n z) = fun n => u (gridTime T n (gridIndex T z.2 n)) z.1 :=
    funext fun n => (haz n (gridIndex T z.2 n)).symm
  rw [heq]
  exact htend

private theorem integral_sq_le {f : ℝ → ℝ} {T s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (hf : ContinuousOn f (Set.Ici 0)) :
    ENNReal.ofReal ((∫ r in (0 : ℝ)..s, f r) ^ 2) ≤
      ENNReal.ofReal T * ∫⁻ r in Set.Icc 0 T, ENNReal.ofReal (f r ^ 2) := by
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 T)
  have hν : ν Set.univ = ENNReal.ofReal T := by simp [ν, Real.volume_Icc]
  have hme : AEMeasurable (fun r => ‖f r‖ₑ) ν :=
    ((hf.mono fun _ hr => hr.1 : ContinuousOn f (Set.Icc 0 T)).aemeasurable measurableSet_Icc).enorm
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (p := 2) (q := 2) (Real.holderConjugate_iff.mpr (by norm_num)) hme
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, hν,
    ENNReal.rpow_ofNat] at hCS
  have hnorm : ‖∫ r in (0 : ℝ)..s, f r‖ₑ ≤ ∫⁻ r, ‖f r‖ₑ ∂ν := by
    have hi : IntervalIntegrable f volume 0 s :=
      (hf.mono fun _ hr => hr.1 : ContinuousOn f (Set.Icc 0 s)).intervalIntegrable_of_Icc hs.1
    have hab := ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hs.1)
    simp only [ofReal_norm, intervalIntegral.integral_of_le hs.1,
      ofReal_integral_norm_eq_lintegral_enorm hi.1] at hab ⊢
    exact hab.trans (lintegral_mono_set (fun _ hr => ⟨hr.1.le, hr.2.trans hs.2⟩))
  have hsq := pow_le_pow_left' (hnorm.trans hCS) 2
  rw [mul_pow] at hsq
  have hhalf (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hhalf, hhalf] at hsq
  have hsqnorm (y : ℝ) : ‖y‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (y ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simpa only [one_pow, one_mul, hsqnorm, mul_comm (ENNReal.ofReal T)] using hsq

/-- A common integrable majorant for the squared time integrals of the drift. -/
public theorem drift_majorant [IsProbabilityMeasure P] {m g : ℝ} {φ : ℝ → Ω → Field}
    {μ : Measure Field} (hLaw : ∀ s, 0 ≤ s → HasLaw (φ s) μ P)
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => φ s ω x) (Set.Ici 0))
    {B₂ B₆ : ℝ≥0∞} (h₂t : B₂ < ⊤) (h₆t : B₆ < ⊤)
    (h₂ : ∀ x : Site, (∫⁻ ψ, ENNReal.ofReal (ψ x ^ 2) ∂μ) ≤ B₂)
    (h₆ : ∀ x : Site, (∫⁻ ψ, ENNReal.ofReal ((ψ x ^ 3) ^ 2) ∂μ) ≤ B₆)
    {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x : Site, ∃ E : Ω → ℝ≥0∞, AEMeasurable E P ∧
      (∫⁻ ω, E ω ∂P) ≤ B ∧ ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T,
        ENNReal.ofReal ((∫ r in (0 : ℝ)..s, langevinDrift m g (φ r ω) x) ^ 2) ≤ E ω := by
  let K := 2 * (2 * (16 * (2 * (2 * (B₂ + B₂) + ENNReal.ofReal ((-2 : ℝ) ^ 2) * B₂)) +
        ENNReal.ofReal ((-m) ^ 2) * B₂) + ENNReal.ofReal ((-g) ^ 2) * B₆)
  have hK : K < ⊤ := by
    dsimp only [K]
    repeat' first | apply ENNReal.mul_lt_top | apply ENNReal.add_lt_top.2; constructor
    all_goals first | exact h₂t | exact h₆t | exact ENNReal.ofReal_lt_top | norm_num
  refine ⟨ENNReal.ofReal T * (K * ENNReal.ofReal T),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top), ?_⟩
  intro x
  let u (s : ℝ) (ω : Ω) := langevinDrift m g (φ s ω) x
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 T)
  let F (z : Ω × ℝ) := ENNReal.ofReal (u z.2 z.1 ^ 2)
  have hcu : ∀ᵐ ω ∂P, ContinuousOn (fun s => u s ω) (Set.Ici 0) :=
    hc.mono fun _ h => continuous_drift h x
  have hF : AEMeasurable F (P.prod ν) :=
    (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2))).comp_aemeasurable
      (joint_aemeasurable hT hcu fun s hs => (measurable_drift m g x).comp_aemeasurable (hLaw s hs).aemeasurable)
  refine ⟨fun ω => ENNReal.ofReal T * ∫⁻ r, F (ω, r) ∂ν,
    aemeasurable_const.mul hF.lintegral_prod_right', ?_, hcu.mono fun ω h s hs => integral_sq_le hs h⟩
  rw [lintegral_const_mul'' _ hF.lintegral_prod_right', ← lintegral_prod F hF, lintegral_prod_symm F hF]
  gcongr
  refine (lintegral_mono_ae (g := fun _ => K) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))] with s hs
    have hme : Measurable (fun ψ => ENNReal.ofReal (langevinDrift m g ψ x ^ 2)) :=
      ((measurable_drift m g x).pow_const 2).ennreal_ofReal
    change (∫⁻ ω, ENNReal.ofReal (langevinDrift m g (φ s ω) x ^ 2) ∂P) ≤ K
    rw [(hLaw s hs.1).lintegral_comp hme.aemeasurable]
    exact drift_sq_moment m g h₂ h₆ x
  · rw [lintegral_const, show ν Set.univ = ENNReal.ofReal T by simp [ν, Real.volume_Icc]]

end Phi44.Proofs.DynSup
