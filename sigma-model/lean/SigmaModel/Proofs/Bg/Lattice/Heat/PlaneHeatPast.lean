module

public import SigmaModel.Proofs.Bg.Lattice.Heat.PastSpatial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Square integrability and time increments of the anchored heat profile

The distant-past estimate of L8148–L8153 and the anchored increment bound at L8266.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel.Bg

namespace Heat

local notation "E" => Amb 2
local notation "S" => planeHeat

private theorem heat_joint {f : E → ℝ} (hf : Integrable f)
    {θ : ℝ → ℝ} (hθ : Measurable θ) :
    AEStronglyMeasurable (fun z : ℝ × E => S (θ z.1) f z.2) (volume.prod volume) := by
  let F := fun p : (ℝ × E) × E => planeHeatKernel (θ p.1.1) (p.1.2 - p.2) * f p.2
  have hk : Measurable fun p : (ℝ × E) × E =>
      planeHeatKernel (θ p.1.1) (p.1.2 - p.2) := by
    unfold planeHeatKernel
    fun_prop
  have hF : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).prod volume) :=
    hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  exact AEStronglyMeasurable.piecewise
    (s := {z : ℝ × E | 0 < θ z.1}) (measurableSet_lt measurable_const (hθ.comp measurable_fst))
    (hF.integral_prod_right'.mono_measure Measure.restrict_le_self)
    (hf.aestronglyMeasurable.comp_snd.mono_measure Measure.restrict_le_self)

private theorem profile_aesm {f h : E → ℝ} (hf : Integrable f) (hh : Integrable h) (t : ℝ) :
    AEStronglyMeasurable (limitKernel h t f) (volume : Measure (ℝ × E)) := by
  rw [Measure.volume_eq_prod]
  exact
    ((heat_joint hf (θ := fun u => t - u) (by fun_prop)).indicator
      (s := {z : ℝ × E | z.1 ≤ t}) (measurableSet_le measurable_fst measurable_const)).sub
      (((heat_joint hh (θ := fun u => -u) (by fun_prop)).indicator
        (s := {z : ℝ × E | z.1 ≤ 0}) (measurableSet_le measurable_fst measurable_const)).const_mul
        (∫ x, f x))

private theorem heat_difference_sq {g : E → ℝ} (hg : Integrable g) (hg₂ : MemLp g 2 volume)
    {d : ℝ} (hd : 0 ≤ d) :
    (∫ x, (S d g x - g x) ^ 2) ≤ (∫ x, g x ^ 2) - (∫ x, S d g x ^ 2) := by
  let a := d / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs : S a (S a g) = S d g := by
    rw [semigroup hg ha ha, show a + a = d by dsimp [a]; ring]
  have h₁ := heat_l1 hg ha
  have h₂ := heat_l2 hg hg₂ ha
  have h₃ := heat_l2 h₁.1 h₂.1 ha
  rw [hs] at h₃
  have hs' := heat_symmetric h₁.1 hg ha
  rw [hs] at hs'
  have hsq : (∫ x, g x * S d g x) = ∫ x, S a g x ^ 2 := by
    rw [hs']
    simp only [pow_two]
  have hprod : Integrable (fun x => g x * S d g x) :=
    memLp_one_iff_integrable.mp (hg₂.mul h₃.1)
  have he : (∫ x, (S d g x - g x) ^ 2) =
      (∫ x, S d g x ^ 2) + (∫ x, g x ^ 2) - 2 * (∫ x, g x * S d g x) := by
    rw [← integral_const_mul, ← integral_add' h₃.1.integrable_sq hg₂.integrable_sq,
      ← integral_sub' (h₃.1.integrable_sq.add hg₂.integrable_sq) (hprod.const_mul 2)]
    congr 1
    ext x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [he, hsq]
  linarith only [h₃.2]

private theorem energy_interval {B : ℝ → ℝ} {L : ℝ}
    (hm : AEStronglyMeasurable B volume) (hB : ∀ u, 0 ≤ B u ∧ B u ≤ L) (a b : ℝ) :
    IntervalIntegrable B volume a b := by
  apply (intervalIntegrable_const (c := L)).mono_fun'
    (hm.mono_measure Measure.restrict_le_self)
  exact Filter.Eventually.of_forall fun u => by
    change ‖B u‖ ≤ L
    rw [Real.norm_of_nonneg (hB u).1]
    exact (hB u).2

private theorem time_difference_integral {B D : ℝ → ℝ} {L t d : ℝ} (hd : 0 ≤ d)
    (hm : AEStronglyMeasurable B volume) (hB : ∀ u, 0 ≤ B u ∧ B u ≤ L)
    (hi : Integrable D) (hD : ∀ u ≤ t, D u ≤ B u - B (u - d)) :
    (∫ u in Iic t, D u) ≤ d * L := by
  have hbound (a : ℝ) (ha : a ≤ t) : (∫ u in a..t, D u) ≤ d * L := by
    have hshift : IntervalIntegrable (fun u => B (u - d)) volume a t := by
      simpa only [sub_add_cancel] using
        (energy_interval hm hB (a - d) (t - d)).comp_sub_right d
    have he : (∫ u in a..t, B u - B (u - d)) =
        (∫ u in t - d..t, B u) - ∫ u in a - d..a, B u := by
      rw [intervalIntegral.integral_sub (energy_interval hm hB _ _) hshift,
        intervalIntegral.integral_comp_sub_right]
      have h₁ := intervalIntegral.integral_add_adjacent_intervals
        (energy_interval hm hB (a - d) a) (energy_interval hm hB a t)
      have h₂ := intervalIntegral.integral_add_adjacent_intervals
        (energy_interval hm hB (a - d) (t - d)) (energy_interval hm hB (t - d) t)
      linarith only [h₁, h₂]
    calc
      _ ≤ ∫ u in a..t, B u - B (u - d) := by
        apply intervalIntegral.integral_mono_on ha hi.intervalIntegrable
          ((energy_interval hm hB a t).sub hshift)
        exact fun u hu => hD u hu.2
      _ ≤ _ := by
        rw [he]
        have hleft : 0 ≤ ∫ u in a - d..a, B u :=
          intervalIntegral.integral_nonneg (by linarith) (fun u _ => (hB u).1)
        have hright : (∫ u in t - d..t, B u) ≤ d * L := by
          calc
            _ ≤ ∫ _ : ℝ in t - d..t, L :=
              intervalIntegral.integral_mono_on (by linarith)
                (energy_interval hm hB _ _) intervalIntegrable_const (fun u _ => (hB u).2)
            _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
        linarith only [hleft, hright]
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Iic t hi.integrableOn tendsto_id)
    ((eventually_le_atBot t).mono hbound)

private theorem profile_eq_zero {f h : E → ℝ} {t u : ℝ} (ht : 0 ≤ t) (hu : t < u)
    (x : E) : limitKernel h t f (u, x) = 0 := by
  have hu₀ : 0 < u := ht.trans_lt hu
  simp [limitKernel, not_le.mpr hu, not_le.mpr hu₀]

private theorem profile_memLp {f h : E → ℝ} (hf : Integrable f) (hh : Integrable h)
    (hf₂ : MemLp f 2 volume) (hh₂ : MemLp h 2 volume) {t : ℝ} (ht : 0 ≤ t)
    {A : ℝ}
    (htail : ∀ v : ℝ, 1 ≤ v → v * planeL2 (fun x => limitKernel h t f (-v, x)) ≤ A) :
    MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E)) := by
  let Q := limitKernel h t f
  let L := 2 * ((∫ x, f x ^ 2) + (∫ x, f x) ^ 2 * (∫ x, h x ^ 2))
  let B := fun u : ℝ => ∫ x, Q (u, x) ^ 2
  have hQ : AEStronglyMeasurable Q (volume : Measure (ℝ × E)) := profile_aesm hf hh t
  refine (memLp_two_iff_integrable_sq hQ).2 ?_
  rw [Measure.volume_eq_prod] at hQ ⊢
  have hQ₂ : AEStronglyMeasurable (fun z => Q z ^ 2) (volume.prod volume) := hQ.pow 2
  apply (integrable_prod_iff hQ₂).2
  refine ⟨Filter.Eventually.of_forall fun u => (slice_l2 hf hh hf₂ hh₂ t u).1.integrable_sq, ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
  change Integrable B
  have hbi : Integrable (fun u : ℝ => (2 * A ^ 2) * (1 + u ^ 2)⁻¹ +
      (Ioc (-1 : ℝ) t).indicator (fun _ => L) u) :=
    (integrable_inv_one_add_sq.const_mul _).add
      (integrable_indicator_iff measurableSet_Ioc |>.2
        (integrableOn_const (by simp [Real.volume_Ioc])))
  refine hbi.mono' hQ₂.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
  have hBn : 0 ≤ B u := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hBn]
  have hbase : 0 ≤ (2 * A ^ 2) * (1 + u ^ 2)⁻¹ := by positivity
  by_cases hu : u ≤ -1
  · rw [indicator_of_notMem (show u ∉ Ioc (-1 : ℝ) t from fun hm => not_lt_of_ge hu hm.1),
      add_zero]
    have hv : 1 ≤ -u := by linarith
    have h := htail (-u) hv
    rw [neg_neg] at h
    have hmul : (-u) * Real.sqrt (B u) ≤ A := by
      simpa only [planeL2, sq_abs, B, Q] using h
    have hsq := pow_le_pow_left₀ (show 0 ≤ (-u) * Real.sqrt (B u) by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt hBn, neg_sq] at hsq
    have hu₂ : 1 ≤ u ^ 2 := by nlinarith only [hu, sq_nonneg (u + 1)]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hsq, mul_nonneg hBn (sub_nonneg.mpr hu₂)]
  · by_cases hut : u ≤ t
    · rw [indicator_of_mem (show u ∈ Ioc (-1 : ℝ) t from ⟨lt_of_not_ge hu, hut⟩)]
      exact (slice_l2 hf hh hf₂ hh₂ t u).2.trans (le_add_of_nonneg_left hbase)
    · have hz : B u = 0 := by simp [B, Q, profile_eq_zero ht (lt_of_not_ge hut)]
      rw [hz, indicator_of_notMem (show u ∉ Ioc (-1 : ℝ) t from fun hm => hut hm.2), add_zero]
      exact hbase

private theorem profile_increment {f h : E → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (h₀ : MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E)))
    (h₁ : MemLp (limitKernel h (t + d) f) 2 (volume : Measure (ℝ × E))) :
    (∫ z : ℝ × E, |limitKernel h (t + d) f z - limitKernel h t f z| ^ 2) ≤
      2 * d * planeL2 f ^ 2 := by
  let F := fun z : ℝ × E => (limitKernel h (t + d) f z - limitKernel h t f z) ^ 2
  let D := fun u : ℝ => ∫ x, F (u, x)
  let B := fun u : ℝ => ∫ x, S (t - u) f x ^ 2
  let L := ∫ x, f x ^ 2
  have hF : Integrable F ((volume : Measure ℝ).prod (volume : Measure E)) := by
    rw [← Measure.volume_eq_prod]
    exact (h₁.sub h₀).integrable_sq
  have hD : Integrable D := hF.integral_prod_left
  have hB : ∀ u, 0 ≤ B u ∧ B u ≤ L := by
    intro u
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    by_cases hu : u ≤ t
    · exact (heat_l2 hf hf₂ (sub_nonneg.mpr hu)).2
    · change (∫ x, S (t - u) f x ^ 2) ≤ _
      rw [apply_nonpos (sub_nonpos.mpr (le_of_not_ge hu))]
  have hBm : AEStronglyMeasurable B volume := by
    have hm := (heat_joint hf (θ := fun u => t - u) (by fun_prop)).pow 2
    exact hm.integral_prod_right'
  have hprev (u : ℝ) (hu : u ≤ t) : D u ≤ B u - B (u - d) := by
    have hu' : u ≤ t + d := hu.trans (le_add_of_nonneg_right hd)
    have he : (fun x => limitKernel h (t + d) f (u, x) - limitKernel h t f (u, x)) =
        fun x => S d (S (t - u) f) x - S (t - u) f x := by
      ext x
      rw [semigroup hf hd (sub_nonneg.mpr hu)]
      simp only [limitKernel, ite_eq_left hu', ite_eq_left hu]
      rw [show d + (t - u) = t + d - u by ring]
      ring
    have hineq := heat_difference_sq (heat_l1 hf (sub_nonneg.mpr hu)).1
      (heat_l2 hf hf₂ (sub_nonneg.mpr hu)).1 hd
    have hEq : S d (S (t - u) f) = S (t - (u - d)) f := by
      rw [semigroup hf hd (sub_nonneg.mpr hu), show d + (t - u) = t - (u - d) by ring]
    change (∫ x, (limitKernel h (t + d) f (u, x) - limitKernel h t f (u, x)) ^ 2) ≤ _
    simp only [congrFun he]
    rw [hEq] at hineq ⊢
    exact hineq
  have hnext (u : ℝ) (hu : u ∈ Ioc t (t + d)) : D u ≤ L := by
    have hu₀ : 0 < u := ht.trans_lt hu.1
    have he (x : E) : F (u, x) = S (t + d - u) f x ^ 2 := by
      change (limitKernel h (t + d) f (u, x) - limitKernel h t f (u, x)) ^ 2 = _
      rw [profile_eq_zero ht hu.1, sub_zero]
      simp only [limitKernel, ite_eq_left hu.2, ite_eq_right (not_le.mpr hu₀),
        mul_zero, sub_zero]
    simp_rw [D, he]
    exact (heat_l2 hf hf₂ (sub_nonneg.mpr hu.2)).2
  have hz (u : ℝ) (hu : u ∉ Iic (t + d)) : D u = 0 := by
    have hu' : t + d < u := lt_of_not_ge hu
    simp [D, F, profile_eq_zero (add_nonneg ht hd) hu',
      profile_eq_zero ht ((le_add_of_nonneg_right hd).trans_lt hu')]
  have hsplit : (∫ u, D u) = (∫ u in Iic t, D u) + ∫ u in Ioc t (t + d), D u := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← Iic_union_Ioc_eq_Iic (le_add_of_nonneg_right hd),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hD.integrableOn hD.integrableOn]
  have htail : (∫ u in Ioc t (t + d), D u) ≤ d * L := by
    calc
      _ ≤ ∫ _ : ℝ in Ioc t (t + d), L :=
        setIntegral_mono_on hD.integrableOn (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc hnext
      _ = _ := by simp [hd, smul_eq_mul]
  simp only [sq_abs, planeL2_sq]
  rw [Measure.volume_eq_prod]
  change (∫ z, F z ∂volume.prod volume) ≤ _
  rw [integral_prod _ hF]
  change (∫ u, D u) ≤ 2 * d * L
  rw [hsplit]
  linarith only [htail, time_difference_integral hd hBm hB hD hprev]

end Heat


theorem PlaneHeatPast.proof : PlaneHeatPast.Stmt := by
  intro T hT
  let C := 2 * (1 + 4 * T) * (1 + Real.sqrt ((4 * Real.pi)⁻¹))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun f h hf hh hf₂ hh₂ hmass M _ hw hM t ht htT => ?_⟩
  have hpast {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (v : ℝ) (hv : 1 ≤ v) :=
    Heat.past_slice hf hh hmass hw hM hr hrT hv
  have hLp {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
      MemLp (limitKernel h r f) 2 (volume : Measure (ℝ × Amb 2)) := by
    refine Heat.profile_memLp hf hh hf₂ hh₂ hr (A := C * M) fun v hv => ?_
    have hnonneg : 0 ≤ Real.sqrt v * (∫ x, |limitKernel h r f (-v, x)|) :=
      mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
    exact (le_add_of_nonneg_left hnonneg).trans (hpast hr hrT v hv).2.2.2
  exact ⟨hLp ht htT, hpast ht htT, fun d hd hdT =>
    Heat.profile_increment hf hf₂ ht hd (hLp ht htT) (hLp (add_nonneg ht hd) hdT)⟩
