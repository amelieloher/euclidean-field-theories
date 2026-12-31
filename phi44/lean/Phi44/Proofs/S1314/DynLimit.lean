module

public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.Foundations.P1b.Walk
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Local convergence of the Langevin dynamics on tori (Lemma 13.1) -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs

private theorem toTorusSite_injOn (L : ℕ) :
    Set.InjOn (toTorusSite L) {x | InTorusBox L x} := by
  intro x hx y hy hxy
  funext k
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (x k) (y k) L).mp
    (congrFun hxy k)
  have hxk := hx k
  have hyk := hy k
  by_contra hne
  have hle := Int.natAbs_le_of_dvd_ne_zero h (sub_ne_zero.mpr (Ne.symm hne))
  simp only [Int.natAbs_natCast] at hle
  omega

private theorem restrictNoise_indicator {Ω : Type} (L : ℕ)
    (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (t : ℝ) {x : Site} (hx : InTorusBox L x) :
    restrictNoise L ξ (torusTimeSiteIndicator t (toTorusSite L x)) =
      ξ (timeSiteIndicator t x) := by
  unfold restrictNoise
  congr 1
  funext z
  rcases z with ⟨s, y⟩
  by_cases hy : InTorusBox L y
  · have hs : toTorusSite L y = toTorusSite L x ↔ y = x :=
      ⟨toTorusSite_injOn L hy hx, fun h => congrArg (toTorusSite L) h⟩
    simp [hy, torusTimeSiteIndicator, timeSiteIndicator, Set.indicator, hs]
  · have hn : y ≠ x := fun h => hy (h ▸ hx)
    simp [hy, timeSiteIndicator, Set.indicator, hn]

private theorem torusDrift_periodic (L : ℕ) [NeZero L] (m g : ℝ)
    (u : TorusField L) (x : Site) :
    torusLangevinDrift L m g u (toTorusSite L x) =
      langevinDrift m g (fun y => u (toTorusSite L y)) x := by
  have hunit (k : Fin 4) : toTorusSite L (unitVec k) = unitSite k := by
    funext j
    simp only [toTorusSite, unitVec, unitSite, Pi.single_apply]
    split <;> simp
  have hadd (y z : Site) :
      toTorusSite L (y + z) = toTorusSite L y + toTorusSite L z := by
    funext j
    exact Int.cast_add (y j) (z j)
  have hsub (y z : Site) :
      toTorusSite L (y - z) = toTorusSite L y - toTorusSite L z := by
    funext j
    exact Int.cast_sub (y j) (z j)
  simp only [torusLangevinDrift, laplacian_mulVec_apply, langevinDrift, latticeLaplacian,
    hadd, hsub, hunit]

private def localBox (x : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun k => Finset.Icc (x k - (r : ℤ)) (x k + r)

private theorem mem_localBox {x y : Site} {r : ℕ} :
    y ∈ localBox x r ↔ ∀ k, x k - (r : ℤ) ≤ y k ∧ y k ≤ x k + r := by
  simp only [localBox, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem card_localBox (x : Site) (r : ℕ) :
    (localBox x r).card = (2 * r + 1) ^ 4 := by
  rw [localBox, Fintype.card_piFinset]
  have h (k : Fin 4) :
      (Finset.Icc (x k - (r : ℤ)) (x k + r)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem boundary_dist {x y : Site} {r : ℕ} {i : Fin 4}
    (h : y + unitVec i ∉ localBox x r ∨ y - unitVec i ∉ localBox x r) :
    r ≤ siteDistOne x y := by
  by_contra! hlt
  have hcoord (k : Fin 4) : (x k - y k).natAbs < r :=
    (Finset.single_le_sum (f := fun k => (x k - y k).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ k)).trans_lt hlt
  have hu (k : Fin 4) : 0 ≤ unitVec i k ∧ unitVec i k ≤ 1 := by
    simp only [unitVec, Pi.single_apply]
    split <;> omega
  rcases h with hp | hm
  · apply hp
    apply mem_localBox.mpr
    intro k
    have := hcoord k
    have := hu k
    change _ ≤ y k + unitVec i k ∧ y k + unitVec i k ≤ _
    omega
  · apply hm
    apply mem_localBox.mpr
    intro k
    have := hcoord k
    have := hu k
    change _ ≤ y k - unitVec i k ∧ y k - unitVec i k ≤ _
    omega

private theorem eventually_localBox_in_torus {Ls : ℕ → ℕ} (hL : Tendsto Ls atTop atTop)
    (x : Site) (r : ℕ) :
    ∀ᶠ M in atTop, ∀ y ∈ localBox x r, InTorusBox (Ls M) y := by
  let B := (Finset.univ : Finset (Fin 4)).sup fun k => (x k).natAbs
  filter_upwards [hL.eventually (eventually_ge_atTop (2 * (B + r + 1)))] with M hM y hy k
  have hk : (x k).natAbs ≤ B := Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ k)
  have := mem_localBox.mp hy k
  omega

private theorem expTail_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ expTail t n := by
  unfold expTail
  exact tsum_nonneg fun k => by split <;> positivity

/-- Exponential reweighting of the Poisson series gives a geometric bound in the distance. -/
private theorem expTail_le {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {n r : ℕ} (hr : r ≤ n) :
    expTail t n ≤ Real.exp (16 * T) * (1 / 2 : ℝ) ^ r := by
  unfold expTail
  rw [show Real.exp (16 * T) = ∑' k : ℕ, (16 * T) ^ k / (k.factorial : ℝ) from by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  rw [← tsum_mul_right]
  have hT : 0 ≤ T := ht.trans htT
  refine Summable.tsum_le_tsum ?_ ?_ ((Real.summable_pow_div_factorial (16 * T)).mul_right _)
  · intro k
    split_ifs with hk
    · calc
        (8 * t) ^ k / (k.factorial : ℝ) ≤ (8 * T) ^ k / (k.factorial : ℝ) := by gcongr
        _ = (16 * T) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [div_mul_eq_mul_div, ← mul_pow]
          congr 2
          ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hr.trans hk)) (by positivity)
    · positivity
  · refine (Real.summable_pow_div_factorial (8 * t)).of_nonneg_of_le ?_ ?_
    · intro k
      split <;> positivity
    · intro k
      split <;> first | rfl | positivity


private theorem continuous_extend_from_nonneg {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) : Continuous fun t => f (max t 0) := by
  exact hf.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)

private theorem continuous_langevinDrift (m g : ℝ) (u : ℝ → Field)
    (hu : ∀ x, Continuous fun t => u t x) (x : Site) :
    Continuous fun t => langevinDrift m g (u t) x := by
  simp only [langevinDrift, latticeLaplacian]
  fun_prop

private theorem ae_periodic_comparison {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (walk : WalkBounds.Stmt) {L : ℕ} [NeZero L] {m m' g : ℝ} (hg : 0 ≤ g)
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {μ : Measure Field} {μL : Measure (TorusField L)}
    {u : ℝ → Ω → TorusField L} {v : ℝ → Ω → Field}
    (hu : IsTorusLangevinSolution L m g μL (restrictNoise L ξ) u P)
    (hv : IsLangevinSolution m' g μ ξ v P)
    (S : Finset Site) (hS : ∀ x ∈ S, InTorusBox L x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S,
      |u t ω (toTorusSite L x) - v t ω x| ≤ Real.exp (|m| * t) * ∑ y ∈ S,
        expTail t (siteDistOne x y) *
          (|u 0 ω (toTorusSite L y) - v 0 ω y| +
            ∫ s in (0 : ℝ)..t,
              comparisonSource S m m' (fun s y => u s ω (toTorusSite L y)) (fun s => v s ω) s y) := by
  -- Subtract the equations at a countable dense set of times before using continuity.
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (α := Set.Ici (0 : ℝ))
  have : Countable D := hDc.to_subtype
  have heq : ∀ᵐ ω ∂P, ∀ (x : S) (d : D),
      (u d.val.val ω (toTorusSite L x) =
        u 0 ω (toTorusSite L x) +
          (∫ s in (0 : ℝ)..d.val.val, torusLangevinDrift L m g (u s ω) (toTorusSite L x)) +
          √2 * ξ (timeSiteIndicator d.val.val x) ω) ∧
      (v d.val.val ω x = v 0 ω x +
          (∫ s in (0 : ℝ)..d.val.val, langevinDrift m' g (v s ω) x) +
          √2 * ξ (timeSiteIndicator d.val.val x) ω) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun d => ?_
    have h := hu.integral_eq d.val.val d.val.property (toTorusSite L x)
    rw [restrictNoise_indicator L ξ _ (hS x x.property)] at h
    exact h.and (hv.integral_eq d.val.val d.val.property x)
  filter_upwards [hu.continuous, hv.continuous, heq] with ω huc hvc heqω
  let U : ℝ → Field := fun s y => u (max s 0) ω (toTorusSite L y)
  let V : ℝ → Field := fun s => v (max s 0) ω
  have hU (y : Site) : Continuous fun s => U s y := continuous_extend_from_nonneg (huc _)
  have hV (y : Site) : Continuous fun s => V s y := continuous_extend_from_nonneg (hvc _)
  have hUint {t : ℝ} (ht : 0 ≤ t) (y : Site) :
      (∫ s in (0 : ℝ)..t, langevinDrift m g (U s) y) =
        ∫ s in (0 : ℝ)..t, torusLangevinDrift L m g (u s ω) (toTorusSite L y) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    dsimp only
    rw [torusDrift_periodic]
    simp only [U, max_eq_left hs.1]
  have hVint {t : ℝ} (ht : 0 ≤ t) (y : Site) :
      (∫ s in (0 : ℝ)..t, langevinDrift m' g (V s) y) =
        ∫ s in (0 : ℝ)..t, langevinDrift m' g (v s ω) y := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only [V, max_eq_left hs.1]
  have hsame (y : Site) (hy : y ∈ S) (t : ℝ) (ht : 0 ≤ t) :
      U t y - U 0 y - (∫ s in (0 : ℝ)..t, langevinDrift m g (U s) y) =
        V t y - V 0 y - (∫ s in (0 : ℝ)..t, langevinDrift m' g (V s) y) := by
    let F (t : ℝ) := U t y - U 0 y - ∫ s in (0 : ℝ)..t, langevinDrift m g (U s) y
    let G (t : ℝ) := V t y - V 0 y - ∫ s in (0 : ℝ)..t, langevinDrift m' g (V s) y
    have hcF : Continuous F :=
      ((hU y).sub continuous_const).sub (intervalIntegral.continuous_primitive
        (fun a b => (continuous_langevinDrift m g U hU y).intervalIntegrable a b) 0)
    have hcG : Continuous G :=
      ((hV y).sub continuous_const).sub (intervalIntegral.continuous_primitive
        (fun a b => (continuous_langevinDrift m' g V hV y).intervalIntegrable a b) 0)
    have hclosed : IsClosed {s : Set.Ici (0 : ℝ) | F s = G s} :=
      isClosed_eq (hcF.comp continuous_subtype_val) (hcG.comp continuous_subtype_val)
    have hsub : D ⊆ {s : Set.Ici (0 : ℝ) | F s = G s} := by
      intro s hs
      obtain ⟨hleft, hright⟩ := heqω ⟨y, hy⟩ ⟨s, hs⟩
      change F s = G s
      simp only [F, G, hUint s.property, hVint s.property, U, V, max_eq_left s.property,
        max_self]
      linarith only [hleft, hright]
    exact closure_minimal hsub hclosed (hD ⟨t, ht⟩)
  intro t ht x hx
  have h := walk.1 m m' g hg S U V hU hV hsame t ht x hx
  have hint (y : Site) :
      (∫ s in (0 : ℝ)..t, comparisonSource S m m' U V s y) =
        ∫ s in (0 : ℝ)..t,
          comparisonSource S m m' (fun s z => u s ω (toTorusSite L z)) (fun s => v s ω) s y := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only [comparisonSource, U, V, max_eq_left hs.1]
  simpa only [expTail, hint, U, V, max_eq_left ht, max_self] using h


section Moments

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem l2_sq {f : Ω → ℝ} (hf : AEMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable)

private theorem enorm_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem continuous_path_version (f : ℝ → Ω → ℝ)
    (hf : ∀ t, 0 ≤ t → AEMeasurable (f t) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => f s ω) (Set.Ici 0)) :
    ∃ F : Ω → C(ℝ, ℝ), Measurable F ∧ ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → F ω t = f t ω := by
  classical
  let W (ω : Ω) : C(ℝ, ℝ) :=
    if h : ContinuousOn (fun s => f s ω) (Set.Ici 0) then
      ⟨fun s => f (max s 0) ω, continuous_extend_from_nonneg h⟩
    else 0
  have hW : ∀ᵐ ω ∂P, ∀ t, W ω t = f (max t 0) ω :=
    hc.mono fun ω hω t => by simp only [W, dite_eq_left hω, ContinuousMap.coe_mk]
  have hnull : NullMeasurable W P := by
    change @Measurable (NullMeasurableSpace Ω P) C(ℝ, ℝ) _ _ W
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    exact ((hf _ (le_max_right t 0)).nullMeasurable.congr
      (hW.mono fun ω hω => (hω t).symm)).measurable'
  obtain ⟨F, hF, hWF⟩ := hnull.aemeasurable
  refine ⟨F, hF, ?_⟩
  filter_upwards [hWF, hW] with ω hWF hW t ht
  rw [← hWF, hW, max_eq_left ht]

/-- Cauchy–Schwarz in time and Tonelli give the time-integrated moment bound. -/
private theorem timeAbs_l2 [IsFiniteMeasure P] (f : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s, 0 ≤ s → AEMeasurable (f s) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => f s ω) (Set.Ici 0))
    {B : ℝ≥0∞} (hB : ∀ s ∈ Set.Icc 0 t, eLpNorm (f s) 2 P ≤ B) :
    let I := fun ω => ∫ s in (0 : ℝ)..t, |f s ω|
    AEMeasurable I P ∧ eLpNorm I 2 P ≤ ENNReal.ofReal t * B := by
  obtain ⟨F, hF, hversion⟩ := continuous_path_version f hf hc
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let J (ω : Ω) := ∫ s, |F ω s| ∂ν
  have hJ_eq : (fun ω => ∫ s in (0 : ℝ)..t, |f s ω|) =ᵐ[P] J := by
    filter_upwards [hversion] with ω hω
    calc
      (∫ s in (0 : ℝ)..t, |f s ω|) = ∫ s in (0 : ℝ)..t, |F ω s| := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact congrArg abs (hω s hs.1).symm
      _ = J ω := intervalIntegral.integral_of_le ht
  have hprod : Measurable fun p : Ω × ℝ => F p.1 p.2 :=
    (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable.comp
      ((hF.comp measurable_fst).prodMk measurable_snd)
  have hprodAbs : Measurable fun p : Ω × ℝ => |F p.1 p.2| := continuous_abs.measurable.comp hprod
  have hJ : AEMeasurable J P := hprodAbs.stronglyMeasurable.integral_prod_right'.aemeasurable
  refine ⟨hJ.congr hJ_eq.symm, ?_⟩
  rw [eLpNorm_congr_ae hJ_eq]
  have hν : ν Set.univ = ENNReal.ofReal t := by simp [ν, Real.volume_Ioc]
  have hcs (ω : Ω) : ‖J ω‖ₑ ^ 2 ≤ ENNReal.ofReal t * ∫⁻ s, ‖F ω s‖ₑ ^ 2 ∂ν := by
    have hcont : Continuous fun s => F ω s := (F ω).continuous
    have hi : Integrable (fun s => |F ω s|) ν :=
      (hcont.abs.intervalIntegrable 0 t).1
    have hJ_nonneg : 0 ≤ J ω := integral_nonneg fun s => abs_nonneg _
    have h1 : ‖J ω‖ₑ = eLpNorm (fun s => F ω s) 1 ν := by
      rw [Real.enorm_eq_ofReal hJ_nonneg, eLpNorm_one_eq_lintegral_enorm hcont.measurable.aestronglyMeasurable]
      simpa only [J, ← Real.enorm_eq_ofReal_abs] using
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => abs_nonneg (F ω s)))
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (μ := ν) (by norm_num) hcont.measurable.aestronglyMeasurable
    rw [← h1, hν] at hh
    have hs := pow_le_pow_left' hh 2
    have hpow : (ENNReal.ofReal t ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) ^ (2 : ℕ) =
        ENNReal.ofReal t := by
      rw [← ENNReal.rpow_ofNat (n := 2), ← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow, l2_sq hcont.measurable.aemeasurable, hpow] at hs
    simpa only [mul_comm] using hs
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num),
    ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, l2_sq hJ, mul_pow]
  calc
    (∫⁻ ω, ‖J ω‖ₑ ^ 2 ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal t * ∫⁻ s, ‖F ω s‖ₑ ^ 2 ∂ν ∂P := lintegral_mono hcs
    _ = ENNReal.ofReal t * ∫⁻ s, ∫⁻ ω, ‖F ω s‖ₑ ^ 2 ∂P ∂ν := by
      rw [lintegral_const_mul', lintegral_lintegral_swap (f := fun ω s => ‖F ω s‖ₑ ^ 2)]
      · exact hprod.enorm.pow_const 2 |>.aemeasurable
      · exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal t * B ^ 2) := by
      gcongr
      rw [← hν, mul_comm (ν Set.univ), ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have heq : (fun ω => F ω s) =ᵐ[P] f s := hversion.mono fun ω hω => hω s hs.1.le
      have heq₂ : (fun ω => ‖F ω s‖ₑ ^ (2 : ℕ)) =ᵐ[P] fun ω => ‖f s ω‖ₑ ^ (2 : ℕ) :=
        heq.mono fun _ hω => congrArg (fun a : ℝ => ‖a‖ₑ ^ (2 : ℕ)) hω
      rw [lintegral_congr_ae heq₂, ← l2_sq (hf s hs.1.le)]
      exact pow_le_pow_left' (hB s ⟨hs.1.le, hs.2⟩) 2
    _ = ENNReal.ofReal t ^ 2 * B ^ 2 := by ring


private theorem l2_abs {f : Ω → ℝ} (hf : AEMeasurable f P) :
    eLpNorm (fun ω => |f ω|) 2 P = eLpNorm f 2 P := by
  simp only [← Real.norm_eq_abs]
  exact eLpNorm_norm _ hf.aestronglyMeasurable

private theorem l2_mul (c : ℝ) (f : Ω → ℝ) :
    eLpNorm (fun ω => c * f ω) 2 P = ENNReal.ofReal |c| * eLpNorm f 2 P := by
  change eLpNorm (c • f) 2 P = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]

private theorem l2_add (f h : Ω → ℝ) :
    eLpNorm (fun ω => f ω + h ω) 2 P ≤ eLpNorm f 2 P + eLpNorm h 2 P :=
  eLpNorm_add_le (p := 2) (by norm_num)

private theorem l2_sum {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ) :
    eLpNorm (fun ω => ∑ i ∈ S, f i ω) 2 P ≤ ∑ i ∈ S, eLpNorm (f i) 2 P := by
  have hf : (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, f i :=
    funext fun ω => (Finset.sum_apply ω S f).symm
  rw [hf]
  exact eLpNorm_sum_le (p := 2) (by norm_num)

private theorem l2_le_of_sq_le {f : Ω → ℝ} (hf : AEMeasurable f P) {C : ℝ≥0∞}
    (hC : (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P) ≤ C) :
    eLpNorm f 2 P ≤ C ^ (1 / 2 : ℝ) := by
  have hpow : (C ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = C := by
    rw [← ENNReal.rpow_ofNat (n := 2), ← ENNReal.rpow_mul]
    norm_num
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num),
    ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, hpow, l2_sq hf]
  simpa only [enorm_sq] using hC

private theorem l2_torus_moment [IsProbabilityMeasure P] {L : ℕ} [NeZero L]
    {m g : ℝ} {u : Ω → TorusField L} (h : HasLaw u (torusGibbs L m g) P)
    (y : TorusSite L) {C : ℝ≥0∞}
    (hC : (∫⁻ ψ, ENNReal.ofReal (ψ y ^ 4) ∂torusGibbs L m g) ≤ C) :
    eLpNorm (fun ω => u ω y) 2 P ≤ (1 + C) ^ (1 / 2 : ℝ) := by
  have hm : AEMeasurable (fun ω => u ω y) P :=
    (measurable_pi_apply y).comp_aemeasurable h.aemeasurable
  apply l2_le_of_sq_le hm
  calc
    (∫⁻ ω, ENNReal.ofReal (u ω y ^ 2) ∂P) ≤
        ∫⁻ ω, 1 + ENNReal.ofReal (u ω y ^ 4) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u ω y ^ 2 - 1)])
    _ = 1 + ∫⁻ ψ, ENNReal.ofReal (ψ y ^ 4) ∂torusGibbs L m g := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      congr 1
      exact h.lintegral_comp ((ENNReal.continuous_ofReal.measurable.comp
        ((measurable_pi_apply y).pow_const 4)).aemeasurable)
    _ ≤ 1 + C := by gcongr

private theorem comparisonSource_continuousOn (S : Finset Site) (m m' : ℝ) (u v : ℝ → Field)
    (hu : ∀ y, ContinuousOn (fun s => u s y) (Set.Ici 0))
    (hv : ∀ y, ContinuousOn (fun s => v s y) (Set.Ici 0)) (y : Site) :
    ContinuousOn (fun s => comparisonSource S m m' u v s y) (Set.Ici 0) := by
  unfold comparisonSource
  apply (continuousOn_const.mul (hv y).abs).add
  apply continuousOn_finsetSum
  intro i _
  split_ifs <;> fun_prop

private theorem comparisonSource_nonneg (S : Finset Site) (m m' : ℝ) (u v : ℝ → Field)
    (s : ℝ) (y : Site) : 0 ≤ comparisonSource S m m' u v s y := by
  unfold comparisonSource
  apply add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> positivity

private theorem comparisonSource_moment (x y : Site) (r : ℕ) (m m' : ℝ)
    (u v : Ω → Field) (hu : ∀ z, AEMeasurable (fun ω => u ω z) P)
    (hv : ∀ z, AEMeasurable (fun ω => v ω z) P)
    {A B : ℝ≥0∞} (hA : ∀ z, eLpNorm (fun ω => u ω z) 2 P ≤ A)
    (hB : ∀ z, eLpNorm (fun ω => v ω z) 2 P ≤ B) :
    let S := localBox x r
    let q := fun ω => comparisonSource S m m' (fun _ => u ω) (fun _ => v ω) 0 y
    AEMeasurable q P ∧ eLpNorm q 2 P ≤
      ENNReal.ofReal |m - m'| * B + if r ≤ siteDistOne x y then 8 * (A+B) else 0 := by
  dsimp only
  let S := localBox x r
  let f (z : Site) (ω : Ω) := if z ∈ S then 0 else |u ω z| + |v ω z|
  have hfm (z : Site) : AEMeasurable (f z) P := by
    by_cases hz : z ∈ S
    · simpa only [f, ite_eq_left hz] using (aemeasurable_const (b := (0 : ℝ)) (μ := P))
    · simpa only [f, ite_eq_right hz] using ((hu z).norm.add (hv z).norm).congr
        (Eventually.of_forall fun ω => by simp only [Pi.add_apply, Real.norm_eq_abs])
  let D := if r ≤ siteDistOne x y then A + B else 0
  have hfn (z : Site) (hz : z ∉ S → r ≤ siteDistOne x y) : eLpNorm (f z) 2 P ≤ D := by
    by_cases h : z ∈ S
    · simp [f, h]
    · simp only [f, ite_eq_right h, D, ite_eq_left (hz h)]
      refine (l2_add (P := P) (fun ω => |u ω z|) (fun ω => |v ω z|)).trans ?_
      rw [l2_abs (hu z), l2_abs (hv z)]
      gcongr
      · exact hA z
      · exact hB z
  let b (i : Fin 4) (ω : Ω) := f (y + unitVec i) ω + f (y - unitVec i) ω
  have hbm (i : Fin 4) : AEMeasurable (b i) P := (hfm _).add (hfm _)
  have hbn (i : Fin 4) : eLpNorm (b i) 2 P ≤ D + D :=
    (l2_add _ _).trans (add_le_add
      (hfn _ fun h => boundary_dist (Or.inl h))
      (hfn _ fun h => boundary_dist (Or.inr h)))
  have hvm : AEMeasurable (fun ω => |v ω y|) P :=
    (hv y).norm.congr (Eventually.of_forall fun ω => Real.norm_eq_abs _)
  have hmass := (aemeasurable_const (b := |m - m'|) (μ := P)).mul hvm
  have hsum := Finset.aemeasurable_sum Finset.univ fun i _ => hbm i
  refine ⟨hmass.add hsum, (l2_add (fun ω => |m - m'| * |v ω y|)
    (fun ω => ∑ i : Fin 4, b i ω)).trans ?_⟩
  rw [l2_mul, abs_abs, l2_abs (hv y)]
  have hs := (l2_sum (P := P) Finset.univ b).trans
    (Finset.sum_le_sum (fun i _ => hbn i))
  have hs' : eLpNorm (fun ω => ∑ i : Fin 4, b i ω) 2 P ≤
      if r ≤ siteDistOne x y then 8 * (A+B) else 0 := by
    refine hs.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases h : r ≤ siteDistOne x y
    · simp only [D, ite_eq_left h]
      ring
    · simp [D, h]
  exact add_le_add (by gcongr; exact hB y) hs'


private theorem comparison_l2 [IsFiniteMeasure P] {x : Site} {r : ℕ} {m m' : ℝ}
    (u v : ℝ → Ω → Field) {T t K : ℝ} (ht : t ∈ Set.Icc 0 T) (hm : |m| ≤ K)
    (hu : ∀ s, 0 ≤ s → ∀ y, AEMeasurable (fun ω => u s ω y) P)
    (hv : ∀ s, 0 ≤ s → ∀ y, AEMeasurable (fun ω => v s ω y) P)
    (huc : ∀ᵐ ω ∂P, ∀ y, ContinuousOn (fun s => u s ω y) (Set.Ici 0))
    (hvc : ∀ᵐ ω ∂P, ∀ y, ContinuousOn (fun s => v s ω y) (Set.Ici 0))
    {A B : ℝ≥0∞}
    (hA : ∀ s ∈ Set.Icc 0 T, ∀ y, eLpNorm (fun ω => u s ω y) 2 P ≤ A)
    (hB : ∀ s ∈ Set.Icc 0 T, ∀ y, eLpNorm (fun ω => v s ω y) 2 P ≤ B)
    (hpath : ∀ᵐ ω ∂P, |u t ω x - v t ω x| ≤
      Real.exp (|m| * t) * ∑ y ∈ localBox x r,
        expTail t (siteDistOne x y) *
          (|u 0 ω y - v 0 ω y| +
            ∫ s in (0 : ℝ)..t,
              comparisonSource (localBox x r) m m' (fun s => u s ω) (fun s => v s ω) s y)) :
    let S := localBox x r
    let N := (S.card : ℝ≥0∞)
    eLpNorm (fun ω => u t ω x - v t ω x) 2 P ≤
      ENNReal.ofReal (Real.exp (K * T)) * ENNReal.ofReal (Real.exp (16 * T)) *
        ((∑ y ∈ S, eLpNorm (fun ω => u 0 ω y - v 0 ω y) 2 P) +
          N * (ENNReal.ofReal T * (ENNReal.ofReal |m - m'| * B)) +
          N * ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * (ENNReal.ofReal T * (8 * (A+B)))) := by
  dsimp only
  let S := localBox x r
  let q (y : Site) (s : ℝ) (ω : Ω) :=
    comparisonSource S m m' (fun s => u s ω) (fun s => v s ω) s y
  let I (y : Site) (ω : Ω) := ∫ s in (0 : ℝ)..t, q y s ω
  let a (y : Site) (ω : Ω) := u 0 ω y - v 0 ω y
  let w (y : Site) := expTail t (siteDistOne x y)
  let c := ENNReal.ofReal (Real.exp (16 * T))
  let d := ENNReal.ofReal ((1 / 2 : ℝ) ^ r)
  let D := ENNReal.ofReal T * (ENNReal.ofReal |m - m'| * B)
  let E := ENNReal.ofReal T * (8 * (A+B))
  have hI (y : Site) : AEMeasurable (I y) P ∧
      eLpNorm (I y) 2 P ≤ D + if r ≤ siteDistOne x y then E else 0 := by
    have hq (s : ℝ) (hs : 0 ≤ s) : AEMeasurable (q y s) P :=
      (comparisonSource_moment x y r m m' (u s) (v s) (hu s hs) (hv s hs)
        (A := ⊤) (B := ⊤) (fun _ => le_top) (fun _ => le_top)).1
    have hqc : ∀ᵐ ω ∂P, ContinuousOn (fun s => q y s ω) (Set.Ici 0) := by
      filter_upwards [huc, hvc] with ω h₁ h₂
      exact comparisonSource_continuousOn S m m' _ _ h₁ h₂ y
    have hn (s : ℝ) (hs : s ∈ Set.Icc 0 t) : eLpNorm (q y s) 2 P ≤
        ENNReal.ofReal |m - m'| * B + if r ≤ siteDistOne x y then 8 * (A+B) else 0 := by
      have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact (comparisonSource_moment x y r m m' (u s) (v s) (hu s hs.1) (hv s hs.1)
        (hA s hs') (hB s hs')).2
    have h := timeAbs_l2 (q y) ht.1 hq hqc hn
    simp only [q, abs_of_nonneg (comparisonSource_nonneg S m m' _ _ _ _)] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have htime := ENNReal.ofReal_le_ofReal ht.2
    calc
      ENNReal.ofReal t *
          (ENNReal.ofReal |m - m'| * B + if r ≤ siteDistOne x y then 8 * (A+B) else 0) ≤
        ENNReal.ofReal T *
          (ENNReal.ofReal |m - m'| * B + if r ≤ siteDistOne x y then 8 * (A+B) else 0) := by
            gcongr
      _ = _ := by
        by_cases hy : r ≤ siteDistOne x y <;> simp [D, E, hy, mul_add]
  have hw (y : Site) : ENNReal.ofReal (w y) ≤ c := by
    simpa only [w, c, pow_zero, mul_one] using
      ENNReal.ofReal_le_ofReal (expTail_le ht.1 ht.2 (Nat.zero_le (siteDistOne x y)))
  have hw' (y : Site) (hy : r ≤ siteDistOne x y) : ENNReal.ofReal (w y) ≤ c * d := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (expTail_le ht.1 ht.2 hy)
  have he : ENNReal.ofReal (Real.exp (|m| * t)) ≤ ENNReal.ofReal (Real.exp (K * T)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul hm ht.2 ht.1 ((abs_nonneg _).trans hm)))
  have hterm (y : Site) :
      eLpNorm (fun ω => w y * (|a y ω| + I y ω)) 2 P ≤
        c * (eLpNorm (a y) 2 P + D + d * E) := by
    rw [l2_mul, abs_of_nonneg (expTail_nonneg ht.1 _)]
    have ha : AEMeasurable (a y) P := (hu 0 le_rfl y).sub (hv 0 le_rfl y)
    calc
      _ ≤ ENNReal.ofReal (w y) *
          (eLpNorm (a y) 2 P + (D + if r ≤ siteDistOne x y then E else 0)) := by
        gcongr
        exact (l2_add (fun ω => |a y ω|) (I y)).trans
          (by rw [l2_abs ha]; gcongr; exact (hI y).2)
      _ ≤ _ := by
        by_cases hy : r ≤ siteDistOne x y
        · simp only [ite_eq_left hy, ← add_assoc, mul_add]
          calc
            _ ≤ c * eLpNorm (a y) 2 P + c * D + (c * d) * E := by
              gcongr
              · exact hw y
              · exact hw y
              · exact hw' y hy
            _ = _ := by ring
        · simp only [ite_eq_right hy, add_zero]
          exact mul_le_mul' (hw y) (le_add_right le_rfl)
  let f (y : Site) (ω : Ω) := w y * (|a y ω| + I y ω)
  calc
    _ ≤ eLpNorm (fun ω => Real.exp (|m| * t) * ∑ y ∈ S, f y ω) 2 P := by
      apply eLpNorm_mono_ae_real ((hu t ht.1 x).sub (hv t ht.1 x)).aestronglyMeasurable
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hpath
    _ ≤ ENNReal.ofReal (Real.exp (K * T)) *
        ∑ y ∈ S, c * (eLpNorm (a y) 2 P + D + d * E) := by
      rw [l2_mul, abs_of_nonneg (Real.exp_nonneg _)]
      gcongr
      exact (l2_sum S f).trans (Finset.sum_le_sum fun y _ => hterm y)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, S, c, d, D, E, a]
      ring

end Moments


private theorem boundary_weight_tendsto (x : Site) :
    Tendsto (fun r : ℕ => ((localBox x r).card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ r))
      atTop (𝓝 0) := by
  have hp := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hbig : Tendsto (fun r : ℕ => (3 : ℝ)^4 * ((r : ℝ)^4 * (1/2 : ℝ)^r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul ((3 : ℝ)^4)
  have h : Tendsto (fun r : ℕ => (2 * (r : ℝ) + 1)^4 * (1/2 : ℝ)^r) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hbig (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ (3 * (r : ℝ))^4 * (1/2 : ℝ)^r := by gcongr; linarith
      _ = _ := by ring
  have he (r : ℕ) :
      ((localBox x r).card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ)^r) =
        ENNReal.ofReal ((2 * (r : ℝ) + 1)^4 * (1/2 : ℝ)^r) := by
    rw [card_localBox, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rfl
  simpa only [he, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

private theorem l2_tendsto_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ M, AEMeasurable (f M) P)
    (h : Tendsto (fun M => ∫⁻ ω, ‖f M ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun M => eLpNorm (f M) 2 P) atTop (𝓝 0) := by
  have h' := h.ennrpow_const (1 / 2)
  have he (M : ℕ) : (∫⁻ ω, ‖f M ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) =
      eLpNorm (f M) 2 P := by
    rw [← l2_sq (hf M), ← ENNReal.rpow_ofNat (n := 2), ← ENNReal.rpow_mul]
    norm_num
  simpa only [he, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2 : ℝ))] using h'

/-- Lemma 13.1, torus convergence on bounded time intervals at each fixed site. -/
public theorem criticalDynamicsTorusLimit_of (h1 : Phi44.WalkBounds.Stmt)
    (h2 : Phi44.TorusLangevinStationaryReversible.Stmt)
    (h3 : Phi44.CriticalLangevinStationaryReversible.Stmt)
    (h4 : Phi44.CriticalDynamicsSupBound.Stmt) : Phi44.CriticalDynamicsTorusLimit.Stmt := by
  obtain ⟨g₃, hg₃, h₃⟩ := h3
  obtain ⟨g₄, hg₄, h₄⟩ := h4
  refine ⟨min g₃ g₄, lt_min hg₃ hg₄, ?_⟩
  intro g hg Ω _ P _ ξ v hv Ls _ lam φT hLs hlam hfour hφT hinit T hT x
  have hg3 : g ∈ Set.Ioo 0 g₃ := ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have hg4 : g ∈ Set.Ioo 0 g₄ := ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  have hstat := ((h₃ g hg3).2 Ω P ξ v hv).1.1
  obtain ⟨C, hC, hfour⟩ := hfour
  obtain ⟨C', hC', hsup⟩ := h₄ g hg4 Ω P ξ v hv T hT
  let A := (1 + C) ^ (1 / 2 : ℝ)
  let B := C' ^ (1 / 2 : ℝ)
  have hAfinite : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC.ne⟩)
  have hBfinite : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC'.ne
  let u (M : ℕ) (s : ℝ) (ω : Ω) (y : Site) := φT M s ω (toTorusSite (Ls M) y)
  have hLaw (M : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      HasLaw (φT M s) (torusGibbs (Ls M) (lam M) g) P :=
    (h2 (Ls M) (lam M) g hg.1 Ω P _ _ (hφT M)).1 s hs
  have hum (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (y : Site) : AEMeasurable (fun ω => u M s ω y) P :=
    (measurable_pi_apply _).comp_aemeasurable (hLaw M s hs).aemeasurable
  have hvm (s : ℝ) (hs : 0 ≤ s) (y : Site) : AEMeasurable (fun ω => v s ω y) P :=
    (measurable_pi_apply y).comp_aemeasurable (hstat s hs)
  have hA (M : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 T) (y : Site) :
      eLpNorm (fun ω => u M s ω y) 2 P ≤ A :=
    l2_torus_moment (hLaw M s hs.1) _ (hfour M _)
  have hB (s : ℝ) (hs : s ∈ Set.Icc 0 T) (y : Site) :
      eLpNorm (fun ω => v s ω y) 2 P ≤ B := by
    apply l2_le_of_sq_le (hvm s hs.1 y)
    refine (lintegral_mono ?_).trans (hsup y)
    intro ω
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  let K := |criticalMass g| + 1
  have hmassabs : Tendsto (fun M => |lam M - criticalMass g|) atTop (𝓝 0) := by
    have h := (hlam.sub_const (criticalMass g)).abs
    simpa only [sub_self, abs_zero] using h
  have hK : ∀ᶠ M in atTop, |lam M| ≤ K := by
    filter_upwards [hmassabs.eventually_lt_const zero_lt_one] with M hM
    dsimp only [K]
    calc
      _ = |(lam M - criticalMass g) + criticalMass g| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (by linarith)
  let e := ENNReal.ofReal (Real.exp (K * T)) * ENNReal.ofReal (Real.exp (16 * T))
  let G (M : ℕ) := ⨆ t ∈ Set.Icc 0 T, eLpNorm (fun ω => u M t ω x - v t ω x) 2 P
  let J (r M : ℕ) := e * ((∑ y ∈ localBox x r, eLpNorm (fun ω => u M 0 ω y - v 0 ω y) 2 P) +
    ((localBox x r).card : ℝ≥0∞) * (ENNReal.ofReal T * (ENNReal.ofReal |lam M - criticalMass g| * B)))
  let R (r : ℕ) := e * (((localBox x r).card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ)^r) *
    (ENNReal.ofReal T * (8 * (A+B))))
  have he : e ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hR : Tendsto R atTop (𝓝 0) := by
    have hf : ENNReal.ofReal T * (8 * (A+B)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hAfinite, hBfinite⟩))
    simpa only [R, zero_mul, mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const (boundary_weight_tendsto x) (Or.inr hf)) (Or.inr he)
  have hJ (r : ℕ) : Tendsto (J r) atTop (𝓝 0) := by
    have hsum : Tendsto (fun M => ∑ y ∈ localBox x r,
        eLpNorm (fun ω => u M 0 ω y - v 0 ω y) 2 P) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum (localBox x r) fun y _ =>
          l2_tendsto_zero (fun M ω => u M 0 ω y - v 0 ω y)
            (fun M => (hum M 0 le_rfl y).sub (hvm 0 le_rfl y)) (hinit y))
    have hm : Tendsto (fun M => ENNReal.ofReal |lam M - criticalMass g|) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hmassabs
    have hmass := ENNReal.Tendsto.mul_const hm (b := B) (Or.inr hBfinite)
    have hmass' := ENNReal.Tendsto.const_mul hmass (a := ENNReal.ofReal T) (Or.inr ENNReal.ofReal_ne_top)
    have hmass'' := ENNReal.Tendsto.const_mul hmass' (a := ((localBox x r).card : ℝ≥0∞))
      (Or.inr (ENNReal.natCast_ne_top _))
    simpa only [J, zero_mul, mul_zero, add_zero] using
      ENNReal.Tendsto.const_mul (hsum.add hmass'') (a := e) (Or.inr he)
  have hGbound (r : ℕ) : ∀ᶠ M in atTop, G M ≤ J r M + R r := by
    filter_upwards [hK, eventually_localBox_in_torus hLs x r] with M hm hbox
    apply iSup₂_le
    intro t ht
    have hpath := ae_periodic_comparison h1 hg.1.le (hφT M) hv (localBox x r) hbox
    have hx : x ∈ localBox x r := mem_localBox.mpr fun k => by omega
    have h := comparison_l2 (u M) v ht hm (hum M) hvm
      ((hφT M).continuous.mono fun _ hω y => hω (toTorusSite (Ls M) y))
      hv.continuous (hA M) hB (hpath.mono fun _ hω => hω t ht.1 x hx)
    simpa only [J, R, e, mul_add, add_assoc] using h
  have hG : Tendsto G atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r, hr⟩ := (hR.eventually_lt_const hε).exists
    have hj : Tendsto (fun M => J r M + R r) atTop (𝓝 (R r)) := by
      simpa only [zero_add] using (hJ r).add tendsto_const_nhds
    filter_upwards [hGbound r, hj.eventually_lt_const hr] with M hM hl
    exact hM.trans hl.le
  have hGsq : Tendsto (fun M => G M ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using ENNReal.Tendsto.pow (n := 2) hG
  refine tendsto_const_nhds.squeeze hGsq (fun _ => zero_le) (fun M => ?_)
  apply iSup₂_le
  intro t ht
  change (∫⁻ ω, ‖(fun ω => u M t ω x - v t ω x) ω‖ₑ ^ (2 : ℕ) ∂P) ≤ _
  have hmeas : AEMeasurable (fun ω => u M t ω x - v t ω x) P :=
    (hum M t ht.1 x).sub (hvm t ht.1 x)
  rw [← l2_sq hmeas]
  have hle : eLpNorm (fun ω => u M t ω x - v t ω x) 2 P ≤ G M :=
    le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  exact pow_le_pow_left' hle 2

end Phi44.Proofs
