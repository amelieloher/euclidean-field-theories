module

public import KPZ.Proofs.Foundations.Flow.Existence.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A single anchored primitive on the open time half-line

Countably many compact windows provide the integrable spatial bounds.
The primitive can be anchored at one time, using oriented integrals, and
its regularity is checked on any window containing the anchor.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.Foundations.FlowExistence

private noncomputable def lower (s : ℝ) (n : ℕ) : ℝ := s + ((n : ℝ) + 1)⁻¹
private noncomputable def upper (s : ℝ) (n : ℕ) : ℝ := s + 2 + n

public theorem exists_interior_windows (s : ℝ) :
    ∃ a b : ℕ → ℝ, (∀ n, s < a n ∧ a n ≤ s + 1 ∧ s + 1 ≤ b n) ∧
      ∀ r t : ℝ, s < r → ∃ n, Icc r t ⊆ Ioo (a n) (b n) := by
  refine ⟨lower s, upper s, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
  · change s + ((n : ℝ) + 1)⁻¹ ≤ s + 1
    have hn : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    linarith only [hn]
  · dsimp [upper]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  · intro r t hr
    have H : Tendsto (lower s) atTop (𝓝 s) := by
      change Tendsto (fun n : ℕ => s + ((n : ℝ) + 1)⁻¹) atTop (𝓝 s)
      simpa only [Function.comp_def, add_zero] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_add s
    have HB : Tendsto (upper s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    obtain ⟨n, hn₁, hn₂⟩ := ((H.eventually_lt_const hr).and (HB.eventually_gt_atTop t)).exists
    exact ⟨n, fun q hq => ⟨hn₁.trans_le hq.1, hq.2.trans_lt hn₂⟩⟩

private theorem restrict_Iic {a b t : ℝ} (ht : t ≤ b) :
    (volume.restrict (Icc a b)).restrict (Iic t) = volume.restrict (Icc a t) := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext q
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht⟩⟩

private theorem intervalIntegrable_on_window {a b r t : ℝ} {f : ℝ → ℝ}
    (hi : Integrable f (volume.restrict (Icc a b))) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume r t := by
  rw [intervalIntegrable_iff]
  have hi' : IntegrableOn f (Icc a b) := hi
  apply hi'.mono_set
  intro q hq
  exact ⟨(le_min hr.1 ht.1).trans hq.1.le, hq.2.trans (max_le hr.2 ht.2)⟩

/-- Smoothness and joint continuity of the spatial jets of an oriented time primitive. -/
public theorem anchored_spatial_primitive {s : ℝ} {a b : ℕ → ℝ}
    (hab : ∀ n, a n ≤ s + 1 ∧ s + 1 ≤ b n)
    (hcover : ∀ r t : ℝ, s < r → ∃ n, Icc r t ⊆ Ioo (a n) (b n))
    {u : ℝ → Plane → ℝ} (hs : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (u q))
    (hm : ∀ j x, Measurable (fun q => iteratedFDeriv ℝ j (u q) x))
    (hB : ∀ n j, ∃ B : ℝ → ℝ, Integrable B (volume.restrict (Icc (a n) (b n))) ∧
      ∀ᵐ q ∂(volume.restrict (Icc (a n) (b n))), ∀ x, ‖iteratedFDeriv ℝ j (u q) x‖ ≤ B q) :
    let V (t : ℝ) (x : Plane) := ∫ q in s + 1..t, u q x
    (∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (V t)) ∧
    (∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (V p.1) p.2) (Ioi s ×ˢ univ)) ∧
    ∀ r t, s < r → s < t → ∀ x, (∫ q in r..t, u q x) = V t x - V r x := by
  intro V
  have hi (n : ℕ) (x : Plane) : Integrable (fun q => u q x) (volume.restrict (Icc (a n) (b n))) := by
    obtain ⟨B, hBi, hB⟩ := hB n 0
    have h₀ : Measurable (fun q => u q x) := by
      have h := (continuous_eval_const (0 : Fin 0 → Plane)).measurable.comp (hm 0 x)
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h
    exact hBi.mono' h₀.aestronglyMeasurable
      (hB.mono fun q hq => by simpa only [norm_iteratedFDeriv_zero] using hq x)
  let J (n : ℕ) (t : ℝ) (x : Plane) := ∫ q in Iic t, u q x ∂(volume.restrict (Icc (a n) (b n)))
  have hJ (n : ℕ) := jet_integral_cutoff (μ := volume.restrict (Icc (a n) (b n))) hs
    (fun j x => (hm j x).aestronglyMeasurable) (hB n)
  have he (n : ℕ) {t : ℝ} (ht : t ∈ Icc (a n) (b n)) :
      V t = J n t - J n (s + 1) := by
    funext x
    have hJ' {q : ℝ} (hq : q ∈ Icc (a n) (b n)) : J n q x = ∫ y in a n..q, u y x := by
      simp only [J, restrict_Iic hq.2, intervalIntegral.integral_of_le hq.1, integral_Icc_eq_integral_Ioc]
    have ha : a n ∈ Icc (a n) (b n) := ⟨le_rfl, (hab n).1.trans (hab n).2⟩
    rw [Pi.sub_apply, hJ' ht, hJ' (hab n)]
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_on_window (hi n x) ha ht)
      (intervalIntegrable_on_window (hi n x) ha (hab n))).symm
  have hwin (t : ℝ) (ht : s < t) : ∃ n, t ∈ Ioo (a n) (b n) := by
    obtain ⟨n, hn⟩ := hcover t t ht
    exact ⟨n, hn ⟨le_rfl, le_rfl⟩⟩
  refine ⟨fun t ht => ?_, fun j => ?_, fun r t hr ht x => ?_⟩
  · obtain ⟨n, hn⟩ := hwin t ht
    rw [he n ⟨hn.1.le, hn.2.le⟩]
    exact ((hJ n).1 t).sub ((hJ n).1 (s + 1))
  · intro p hp
    obtain ⟨n, hn⟩ := hwin p.1 hp.1
    have hcontinuous : Continuous (fun z : ℝ × Plane =>
        iteratedFDeriv ℝ j (J n z.1 - J n (s + 1)) z.2) := by
      have hEq (z : ℝ × Plane) : iteratedFDeriv ℝ j (J n z.1 - J n (s + 1)) z.2 =
          iteratedFDeriv ℝ j (J n z.1) z.2 - iteratedFDeriv ℝ j (J n (s + 1)) z.2 := by
        have h₁ : ContDiff ℝ j (J n z.1) := ((hJ n).1 _).of_le (by simp)
        have h₂ : ContDiff ℝ j (J n (s + 1)) := ((hJ n).1 _).of_le (by simp)
        exact congrFun (iteratedFDeriv_sub h₁ h₂) _
      simp_rw [hEq]
      exact ((hJ n).2 j).sub (((hJ n).1 (s + 1)).continuous_iteratedFDeriv (by simp) |>.comp continuous_snd)
    apply hcontinuous.continuousWithinAt.congr_of_eventuallyEq
    · have hloc : ∀ᶠ z : ℝ × Plane in 𝓝 p, z.1 ∈ Ioo (a n) (b n) :=
        continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hn)
      exact hloc.filter_mono nhdsWithin_le_nhds |>.mono fun z hz => by
        exact congrArg (fun f => iteratedFDeriv ℝ j f z.2) (he n ⟨hz.1.le, hz.2.le⟩)
    · exact congrArg (fun f => iteratedFDeriv ℝ j f p.2) (he n ⟨hn.1.le, hn.2.le⟩)
  · obtain ⟨n, hn⟩ := hcover (min r t) (max r t) (lt_min hr ht)
    have hmem {z : ℝ} (hz : z ∈ Icc (min r t) (max r t)) : z ∈ Icc (a n) (b n) :=
      ⟨(hn hz).1.le, (hn hz).2.le⟩
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_on_window (hi n x) (hab n) (hmem ⟨min_le_right _ _, le_max_right _ _⟩))
      (intervalIntegrable_on_window (hi n x) (hab n) (hmem ⟨min_le_left _ _, le_max_left _ _⟩))).symm

end KPZ.Foundations.FlowExistence
