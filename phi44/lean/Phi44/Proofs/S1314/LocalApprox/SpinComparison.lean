module

public import Phi44.Statements.Foundations.P1b.Walk
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Same-noise comparison of the spins in the interior of a box

The moment estimate in Theorem D, Step 3 (paper line 4983) uses the torus
moments. Apply (e.iterate) with the box first, so that the mass-mismatch
source involves the torus spin. The box contributes zero on exterior bonds.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.LocalApprox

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

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem l2_sq {f : Ω → ℝ} (hf : AEMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable)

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
public theorem timeAbs_l2 [IsFiniteMeasure P] (f : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t)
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

private theorem box_boundary_dist {ρ r : ℕ} (hr : r ≤ ρ) {x y : Site} (hx : x ∈ box r)
    {i : Fin 4} (hy : y + unitVec i ∉ box ρ ∨ y - unitVec i ∉ box ρ) :
    ρ - r ≤ siteDistOne x y := by
  by_contra! h
  have hd (j : Fin 4) : (x j - y j).natAbs < ρ - r :=
    (Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt h
  have hu (j : Fin 4) : 0 ≤ unitVec i j ∧ unitVec i j ≤ 1 := by
    simp only [unitVec, Pi.single_apply]
    split <;> omega
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy
  rcases hy with hp | hm
  · apply hp
    intro j
    have := hd j
    have := hx j
    have := hu j
    simp only [Pi.add_apply]
    omega
  · apply hm
    intro j
    have := hd j
    have := hx j
    have := hu j
    simp only [Pi.sub_apply]
    omega

private theorem box_comparisonSource_moment (ρ r : ℕ) (hr : r ≤ ρ)
    {x : Site} (hx : x ∈ box r) (y : Site) (mb m : ℝ)
    (u v : Ω → Field) (hv : ∀ z, AEMeasurable (fun ω => v ω z) P)
    (hout : ∀ ω z, z ∉ box ρ → u ω z = 0)
    {B : ℝ≥0∞} (hB : ∀ z, eLpNorm (fun ω => v ω z) 2 P ≤ B) :
    let q := fun ω => comparisonSource (box ρ) mb m (fun _ => u ω) (fun _ => v ω) 0 y
    AEMeasurable q P ∧ eLpNorm q 2 P ≤
      ENNReal.ofReal |mb - m| * B + if ρ - r ≤ siteDistOne x y then 8 * B else 0 := by
  dsimp only
  let f (z : Site) (ω : Ω) := if z ∈ box ρ then 0 else |v ω z|
  have hfm (z : Site) : AEMeasurable (f z) P := by
    by_cases hz : z ∈ box ρ
    · simpa only [f, ite_eq_left hz] using (aemeasurable_const (b := (0 : ℝ)) (μ := P))
    · simpa only [f, ite_eq_right hz, ← Real.norm_eq_abs] using (hv z).norm
  let D := if ρ - r ≤ siteDistOne x y then B else 0
  have hfn (z : Site) (hz : z ∉ box ρ → ρ - r ≤ siteDistOne x y) : eLpNorm (f z) 2 P ≤ D := by
    by_cases h : z ∈ box ρ
    · simp [f, h]
    · simpa only [f, ite_eq_right h, D, ite_eq_left (hz h), l2_abs (hv z)] using hB z
  let b (i : Fin 4) (ω : Ω) := f (y + unitVec i) ω + f (y - unitVec i) ω
  have hbn (i : Fin 4) : eLpNorm (b i) 2 P ≤ D + D :=
    (l2_add _ _).trans (add_le_add
      (hfn _ fun h => box_boundary_dist hr hx (Or.inl h))
      (hfn _ fun h => box_boundary_dist hr hx (Or.inr h)))
  have he (ω : Ω) :
      comparisonSource (box ρ) mb m (fun _ => u ω) (fun _ => v ω) 0 y =
        |mb - m| * |v ω y| + ∑ i, b i ω := by
    unfold comparisonSource
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b, f]
    split_ifs with hp hm hm <;> simp_all
  simp_rw [he]
  refine ⟨?_, (l2_add _ _).trans ?_⟩
  · apply AEMeasurable.add
    · simpa only [Real.norm_eq_abs] using
        (aemeasurable_const (b := |mb - m|)).fun_mul (hv y).norm
    · exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hfm _).fun_add (hfm _)
  rw [l2_mul, abs_abs, l2_abs (hv y)]
  refine add_le_add (by gcongr; exact hB y) ((l2_sum _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => hbn i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs with h
  · rw [show D = B from ite_eq_left h]
    ring
  · simp [D, h]

/-- At each interior site, the coupled box-torus spin difference has a uniform
second-moment bound. The two errors come from the mass mismatch and the missing
bonds. The moment input concerns only the torus path. -/
public theorem box_torus_spin_comparison [IsFiniteMeasure P] (hwalk : WalkBounds.Stmt)
    {ρ r : ℕ} (hr : r ≤ ρ) {x : Site} (hx : x ∈ box r)
    {mb m g : ℝ} (hg : 0 ≤ g) (u v : ℝ → Ω → Field)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hu : ∀ s, 0 ≤ s → ∀ y, AEMeasurable (fun ω => u s ω y) P)
    (hv : ∀ s, 0 ≤ s → ∀ y, AEMeasurable (fun ω => v s ω y) P)
    (hc : ∀ ω y, Continuous (fun s => u s ω y) ∧ Continuous (fun s => v s ω y))
    (hout : ∀ s ω z, z ∉ box ρ → u s ω z = 0)
    (hinit : ∀ ω y, y ∈ box ρ → u 0 ω y = v 0 ω y)
    (hnoise : ∀ ω y, y ∈ box ρ → ∀ s, 0 ≤ s →
      u s ω y - u 0 ω y - ∫ a in (0 : ℝ)..s, langevinDrift mb g (u a ω) y =
        v s ω y - v 0 ω y - ∫ a in (0 : ℝ)..s, langevinDrift m g (v a ω) y)
    {B : ℝ≥0∞} (hB : ∀ s ∈ Set.Icc 0 T, ∀ y, eLpNorm (fun ω => v s ω y) 2 P ≤ B) :
    eLpNorm (fun ω => u t ω x - v t ω x) 2 P ≤
      ENNReal.ofReal (Real.exp ((|mb| + 16) * T)) * (box ρ).card * ENNReal.ofReal T *
        ((ENNReal.ofReal |mb - m| + 8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ (ρ - r))) * B) := by
  let S := box ρ
  let q (y : Site) (s : ℝ) (ω : Ω) :=
    comparisonSource S mb m (fun s => u s ω) (fun s => v s ω) s y
  let I (y : Site) (ω : Ω) := ∫ s in (0 : ℝ)..t, q y s ω
  let w (y : Site) := expTail t (siteDistOne x y)
  let c := ENNReal.ofReal (Real.exp (16 * T))
  let d := ENNReal.ofReal ((1 / 2 : ℝ) ^ (ρ - r))
  let D := ENNReal.ofReal |mb - m| * B
  let E := 8 * B
  have hI (y : Site) :
      eLpNorm (I y) 2 P ≤ ENNReal.ofReal T * (D + if ρ - r ≤ siteDistOne x y then E else 0) := by
    have hq (s : ℝ) (hs : 0 ≤ s) : AEMeasurable (q y s) P :=
      (box_comparisonSource_moment ρ r hr hx y mb m (u s) (v s) (hv s hs)
        (hout s) (B := ⊤) (fun _ => le_top)).1
    have hqc : ∀ᵐ ω ∂P, ContinuousOn (fun s => q y s ω) (Set.Ici 0) :=
      ae_of_all _ fun ω => comparisonSource_continuousOn S mb m _ _
        (fun i => (hc ω i).1.continuousOn) (fun i => (hc ω i).2.continuousOn) y
    have hn (s : ℝ) (hs : s ∈ Set.Icc 0 t) : eLpNorm (q y s) 2 P ≤
        D + if ρ - r ≤ siteDistOne x y then E else 0 :=
      (box_comparisonSource_moment ρ r hr hx y mb m (u s) (v s) (hv s hs.1)
        (hout s) (hB s ⟨hs.1, hs.2.trans ht.2⟩)).2
    have h := (timeAbs_l2 (q y) ht.1 hq hqc hn).2
    simpa only [q, abs_of_nonneg (comparisonSource_nonneg S mb m _ _ _ _)] using
      h.trans (by gcongr; exact ht.2)
  have hw (y : Site) : ENNReal.ofReal (w y) ≤ c := by
    simpa only [w, c, pow_zero, mul_one] using
      ENNReal.ofReal_le_ofReal (expTail_le ht.1 ht.2 (Nat.zero_le (siteDistOne x y)))
  have hw' (y : Site) (hy : ρ - r ≤ siteDistOne x y) : ENNReal.ofReal (w y) ≤ c * d := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (expTail_le ht.1 ht.2 hy)
  have he : ENNReal.ofReal (Real.exp (|mb| * t)) ≤ ENNReal.ofReal (Real.exp (|mb| * T)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
  have hterm (y : Site) :
      eLpNorm (fun ω => w y * I y ω) 2 P ≤ c * ENNReal.ofReal T * (D + d * E) := by
    rw [l2_mul, abs_of_nonneg (expTail_nonneg ht.1 _)]
    refine le_trans (b := ENNReal.ofReal (w y) *
      (ENNReal.ofReal T * (D + if ρ - r ≤ siteDistOne x y then E else 0))) ?_ ?_
    · gcongr; exact hI y
    by_cases hy : ρ - r ≤ siteDistOne x y
    · simp only [ite_eq_left hy, mul_add]
      calc
        _ ≤ c * (ENNReal.ofReal T * D) + (c * d) * (ENNReal.ofReal T * E) :=
          add_le_add (by gcongr; exact hw y) (by gcongr; exact hw' y hy)
        _ = _ := by ring
    · simp only [ite_eq_right hy, add_zero]
      rw [mul_assoc]
      have hsum : D ≤ D + d * E := le_add_right le_rfl
      gcongr
      exact hw y
  have hx' : x ∈ S := by
    simp only [S, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro i
    have := hx i
    omega
  let f (y : Site) (ω : Ω) := w y * I y ω
  calc
    _ ≤ eLpNorm (fun ω => Real.exp (|mb| * t) * ∑ y ∈ S, f y ω) 2 P := by
      apply eLpNorm_mono_ae_real ((hu t ht.1 x).sub (hv t ht.1 x)).aestronglyMeasurable
      refine ae_of_all _ fun ω => ?_
      have hwk := hwalk.1 mb m g hg S (fun s => u s ω) (fun s => v s ω)
        (fun i => (hc ω i).1) (fun i => (hc ω i).2) (hnoise ω) t ht.1 x hx'
      rw [Real.norm_eq_abs]
      refine hwk.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun y hy => by rw [hinit ω y hy, sub_self, abs_zero, zero_add]; rfl
    _ ≤ ENNReal.ofReal (Real.exp (|mb| * T)) *
        ∑ y ∈ S, c * ENNReal.ofReal T * (D + d * E) := by
      rw [l2_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul' he ((l2_sum S f).trans (Finset.sum_le_sum fun y _ => hterm y))
    _ = _ := by
      have hexp : ENNReal.ofReal (Real.exp (|mb| * T)) * c =
          ENNReal.ofReal (Real.exp ((|mb| + 16) * T)) := by
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← hexp]
      dsimp only [D, E, d, S]
      ring

end Phi44.Proofs.LocalApprox
