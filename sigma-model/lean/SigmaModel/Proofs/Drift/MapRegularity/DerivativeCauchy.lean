module

public import SigmaModel.Proofs.Drift.MapRegularity.JetLimit

/-!
# Convergence of derivatives from uniform higher derivative bounds

For `DriftMapRegularity`, L2343–2348. Finite-volume functions converge
pointwise and their higher derivatives are uniformly bounded, so
difference quotients determine the limits of the lower derivatives.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.DriftMapRegularity

theorem derivative_difference_quotient {s : Set ℝ} (_hs : IsOpen s) (hcv : Convex ℝ s)
    {f g : ℝ → ℝ} (hf : ∀ u ∈ s, HasDerivAt f (g u) u)
    {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u v, u ∈ s → v ∈ s → |g u - g v| ≤ M * |u - v|)
    {u t : ℝ} (hu : u ∈ s) (ht : u + t ∈ s) (ht₀ : 0 < t) :
    |(f (u + t) - f u) / t - g u| ≤ M * t := by
  let H := f - fun v : ℝ => g u * v
  have hi : Icc u (u + t) ⊆ s := hcv.ordConnected.out hu ht
  have hd (v : ℝ) (hv : v ∈ Icc u (u + t)) :
      HasDerivWithinAt H (g v - g u) (Icc u (u + t)) v :=
    by
      simpa only [H, id_eq, mul_one] using
        ((hf v (hi hv)).sub ((hasDerivAt_id v).const_mul (g u))).hasDerivWithinAt
          (s := Icc u (u + t))
  have hb (v : ℝ) (hv : v ∈ Ico u (u + t)) : ‖g v - g u‖ ≤ M * t := by
    rw [Real.norm_eq_abs]
    refine (hg v u (hi (Ico_subset_Icc_self hv)) hu).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [hv.2]) hM
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (u+t)
    (right_mem_Icc.mpr (by linarith))
  change ‖f (u+t) - g u * (u+t) - (f u - g u * u)‖ ≤ M * t * (u+t-u) at hh
  rw [Real.norm_eq_abs, show f (u+t) - g u * (u+t) - (f u - g u * u) =
      t * ((f (u+t) - f u) / t - g u) by field_simp; ring,
    abs_mul, abs_of_pos ht₀] at hh
  apply (mul_le_mul_iff_of_pos_left ht₀).mp
  linarith

theorem tends_derivatives_of_pointwise {s : Set ℝ} (hs : IsOpen s) (hcv : Convex ℝ s)
    (F G : ℕ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ n u, u ∈ s → HasDerivAt (F n) (G n u) u)
    (hLip : ∀ n u v, u ∈ s → v ∈ s → |G n u - G n v| ≤ M * |u - v|)
    (hlim : ∀ u ∈ s, ∃ L, Tendsto (fun n => F n u) atTop (𝓝 L)) (u : ℝ) (hu : u ∈ s) :
    ∃ L, Tendsto (fun n => G n u) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs u hu
  let t := min (r / 2) (ε / (6 * (M + 1)))
  have ht : 0 < t := lt_min (half_pos hr) (div_pos hε (by positivity))
  have ht' : u + t ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hMt : M * t ≤ ε / 6 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hM).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 6 * (M + 1) by positivity)]
    nlinarith
  obtain ⟨L, hL⟩ := hlim u hu
  obtain ⟨L', hL'⟩ := hlim (u + t) ht'
  have hq := (hL'.sub hL).div_const t
  have hc := Metric.cauchySeq_iff.mp hq.cauchySeq (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hc
  refine ⟨N, fun n hn m hm => ?_⟩
  have ha := derivative_difference_quotient hs hcv (hder n) hM (hLip n) hu ht' ht
  have hb := derivative_difference_quotient hs hcv (hder m) hM (hLip m) hu ht' ht
  have hq' := hN n hn m hm
  rw [Real.dist_eq] at hq' ⊢
  have htri := abs_add_le (G n u - (F n (u + t) - F n u) / t)
    (((F n (u + t) - F n u) / t - (F m (u + t) - F m u) / t) +
      ((F m (u + t) - F m u) / t - G m u))
  have htri' := abs_add_le (((F n (u + t) - F n u) / t - (F m (u + t) - F m u) / t))
    ((F m (u + t) - F m u) / t - G m u)
  rw [abs_sub_comm (G n u)] at htri
  rw [show G n u - (F n (u+t)-F n u)/t +
    (((F n (u+t)-F n u)/t-(F m (u+t)-F m u)/t) +
      ((F m (u+t)-F m u)/t-G m u)) = G n u - G m u by ring] at htri
  linarith

/-- Uniform bounds through order four transfer the first three line jets. -/
theorem jets_of_value_limits {s : Set ℝ} (hs : IsOpen s) (hcv : Convex ℝ s)
    (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (k : ℕ)
    (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hder : ∀ n j, j ≤ k → ∀ u ∈ s, HasDerivAt (iteratedDeriv j (F n))
      (iteratedDeriv (j + 1) (F n) u) u)
    (hbound : ∀ n j, j ≤ k → ∀ u ∈ s, |iteratedDeriv (j + 1) (F n) u| ≤ M j)
    (hlim : ∀ u ∈ s, Tendsto (fun n => F n u) atTop (𝓝 (G u))) :
    ContDiffOn ℝ k G s ∧
      ∀ j ≤ k, ∀ u ∈ s, Tendsto (fun n => iteratedDeriv j (F n) u)
        atTop (𝓝 (iteratedDeriv j G u)) := by
  have hL (j : ℕ) (hj : j ≤ k) (u : ℝ) (hu : u ∈ s) :
      ∃ a, Tendsto (fun n => iteratedDeriv j (F n) u) atTop (𝓝 a) := by
    induction j generalizing u with
    | zero => exact ⟨G u, hlim u hu⟩
    | succ j ih =>
      have hj' : j < k := hj
      apply tends_derivatives_of_pointwise hs hcv
        (fun n => iteratedDeriv j (F n)) (fun n => iteratedDeriv (j + 1) (F n))
        (hM (j+1)) (fun n v hv => hder n j hj'.le v hv) _ _ u hu
      · intro n x y hx hy
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun v hv => (hder n (j+1) hj v hv).hasFDerivAt.hasFDerivWithinAt)
          (fun v hv => by simpa [Real.norm_eq_abs] using hbound n (j+1) hj v hv) hy hx
      · intro v hv
        exact ih hj'.le v hv
  classical
  let G' (j : ℕ) (u : ℝ) := if h : j ≤ k ∧ u ∈ s then (hL j h.1 u h.2).choose else 0
  have hG' (j : ℕ) (hj : j ≤ k) (u : ℝ) (hu : u ∈ s) :
      Tendsto (fun n => iteratedDeriv j (F n) u) atTop (𝓝 (G' j u)) := by
    have h : j ≤ k ∧ u ∈ s := ⟨hj, hu⟩
    dsimp only [G']
    rw [dite_eq_left h]
    exact (hL j hj u hu).choose_spec
  have hEq : Set.EqOn (G' 0) G s := fun u hu =>
    tendsto_nhds_unique (hG' 0 (Nat.zero_le _) u hu) (hlim u hu)
  obtain ⟨hCD, hjet⟩ := line_jets_of_quotient_limits hs hcv F G' k M hM hder hbound hG'
  refine ⟨hCD.congr hEq.symm, fun j hj u hu => ?_⟩
  have hEqj (l : ℕ) : Set.EqOn (iteratedDeriv l G) (iteratedDeriv l (G' 0)) s := by
    induction l with
    | zero => exact hEq.symm
    | succ l ih =>
      intro v hv
      simp only [iteratedDeriv_succ]
      have he : iteratedDeriv l G =ᶠ[𝓝 v] iteratedDeriv l (G' 0) :=
        eventually_of_mem (hs.mem_nhds hv) fun t ht => ih ht
      exact (Filter.EventuallyEq.deriv_eq he)
  rw [hEqj j hu, hjet j hj u hu]
  exact hG' j hj u hu

end SigmaModel.DriftMapRegularity
