module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# x.taylorrules (d), part 1: smooth parametric integrals

`contDiffOn_intervalIntegral`: if `f θ` is `C^{n+1}` on an open set `s` for `θ ∈ [a, b]`, its derivatives of
order `≤ n + 1` are continuous in `θ` and bounded uniformly, then `x ↦ ∫_a^b f θ x dθ` is `C^n` on `s` with
derivatives the integrals of the derivatives (differentiation under the integral, order by order, as a
Taylor series on `s`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open Set MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {f : ℝ → E → ℝ} {s : Set E} {a b : ℝ} {n : ℕ}

theorem mem_Icc_of_uIoc (hab : a ≤ b) {θ : ℝ} (h : θ ∈ uIoc a b) : θ ∈ Icc a b := by
  rw [uIoc_of_le hab] at h
  exact Ioc_subset_Icc_self h

theorem intervalIntegrable_of_continuousOn {G : Type} [NormedAddCommGroup G] {F : ℝ → G} (hab : a ≤ b)
    (h : ContinuousOn F (Icc a b)) : IntervalIntegrable F volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rwa [uIcc_of_le hab]

theorem aesm_of_continuousOn {G : Type} [NormedAddCommGroup G] {F : ℝ → G} (hab : a ≤ b)
    (h : ContinuousOn F (Icc a b)) : AEStronglyMeasurable F (volume.restrict (uIoc a b)) :=
  (h.mono fun _ hθ => mem_Icc_of_uIoc hab hθ).aestronglyMeasurable measurableSet_uIoc

theorem intervalIntegral_mlm_apply {k : ℕ} {φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ}
    (hab : a ≤ b) (h : ContinuousOn φ (Icc a b)) (w : Fin k → E) :
    (∫ θ in a..b, φ θ) w = ∫ θ in a..b, φ θ w :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ w).intervalIntegral_comp_comm
    (intervalIntegrable_of_continuousOn hab h)).symm

/-- Differentiation under the integral of the `m`-th derivatives. -/
theorem hasFDerivAt_integral_iteratedFDeriv (hab : a ≤ b) (hs : IsOpen s)
    (hf : ∀ θ ∈ Icc a b, ContDiffOn ℝ (n + 1 : ℕ) (f θ) s)
    (hc : ∀ i ≤ n + 1, ∀ x ∈ s, ContinuousOn (fun θ => iteratedFDeriv ℝ i (f θ) x) (Icc a b))
    (hb : ∀ i ≤ n + 1, ∃ C, ∀ θ ∈ Icc a b, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (f θ) x‖ ≤ C)
    {m : ℕ} (hm : m ≤ n) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ θ in a..b, iteratedFDeriv ℝ m (f θ) y)
      (∫ θ in a..b, iteratedFDeriv ℝ (m + 1) (f θ) x).curryLeft x := by
  obtain ⟨C, hC⟩ := hb (m + 1) (by omega)
  have hd : ∀ θ ∈ Icc a b, ∀ y ∈ s, HasFDerivAt (iteratedFDeriv ℝ m (f θ))
      (fderiv ℝ (iteratedFDeriv ℝ m (f θ)) y) y := by
    intro θ hθ y hy
    have h1 : ContDiffAt ℝ (n + 1 : ℕ) (f θ) y := (hf θ hθ).contDiffAt (hs.mem_nhds hy)
    exact ((h1.iteratedFDeriv_right (m := 1) (i := m) (by norm_cast; omega)).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y θ => iteratedFDeriv ℝ m (f θ) y)
    (F' := fun y θ => fderiv ℝ (iteratedFDeriv ℝ m (f θ)) y) (bound := fun _ => C)
    (hs.mem_nhds hx)
    (Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy => aesm_of_continuousOn hab (hc m (by omega) y hy))
    (intervalIntegrable_of_continuousOn hab (hc m (by omega) x hx))
    (by
      simp only [fderiv_iteratedFDeriv]
      exact L.continuous.comp_aestronglyMeasurable
        (aesm_of_continuousOn hab (hc (m + 1) (by omega) x hx)))
    (Filter.Eventually.of_forall fun θ hθ y hy => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hC θ (mem_Icc_of_uIoc hab hθ) y hy)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ y hy => hd θ (mem_Icc_of_uIoc hab hθ) y hy)
  have hcont1 : ContinuousOn (fun θ => fderiv ℝ (iteratedFDeriv ℝ m (f θ)) x) (Icc a b) := by
    simp only [fderiv_iteratedFDeriv]
    exact L.continuous.comp_continuousOn (hc (m + 1) (by omega) x hx)
  have e : ∫ θ in a..b, fderiv ℝ (iteratedFDeriv ℝ m (f θ)) x =
      (∫ θ in a..b, iteratedFDeriv ℝ (m + 1) (f θ) x).curryLeft := by
    ext v w
    rw [ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_of_continuousOn hab hcont1) v,
      intervalIntegral_mlm_apply (φ := fun θ => fderiv ℝ (iteratedFDeriv ℝ m (f θ)) x v) hab
        ((ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn hcont1) w,
      ContinuousMultilinearMap.curryLeft_apply,
      intervalIntegral_mlm_apply hab (hc (m + 1) (by omega) x hx)]
    simp only [fderiv_iteratedFDeriv, Function.comp_apply]
    rfl
  rw [e] at h
  exact h

/-- **Smooth parametric integrals.** -/
theorem contDiffOn_intervalIntegral (hab : a ≤ b) (hs : IsOpen s)
    (hf : ∀ θ ∈ Icc a b, ContDiffOn ℝ (n + 1 : ℕ) (f θ) s)
    (hc : ∀ i ≤ n + 1, ∀ x ∈ s, ContinuousOn (fun θ => iteratedFDeriv ℝ i (f θ) x) (Icc a b))
    (hb : ∀ i ≤ n + 1, ∃ C, ∀ θ ∈ Icc a b, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (f θ) x‖ ≤ C) :
    ContDiffOn ℝ n (fun x => ∫ θ in a..b, f θ x) s ∧
      ∀ i ≤ n, ∀ x ∈ s, iteratedFDeriv ℝ i (fun x => ∫ θ in a..b, f θ x) x =
        ∫ θ in a..b, iteratedFDeriv ℝ i (f θ) x := by
  set p : E → FormalMultilinearSeries ℝ E ℝ := fun x i => ∫ θ in a..b, iteratedFDeriv ℝ i (f θ) x
  have hT : HasFTaylorSeriesUpToOn n (fun x => ∫ θ in a..b, f θ x) p s := by
    refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => ?_⟩
    · set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0
      have := L.intervalIntegral_comp_comm
        (intervalIntegrable_of_continuousOn hab (hc 0 (Nat.zero_le _) x hx))
      simp only [p, ContinuousMultilinearMap.curry0_apply]
      rw [show (∫ θ in a..b, iteratedFDeriv ℝ 0 (f θ) x) 0 =
        L (∫ θ in a..b, iteratedFDeriv ℝ 0 (f θ) x) from rfl, ← this]
      simp [L]
    · have hm0 : m < n := by exact_mod_cast hm
      exact (hasFDerivAt_integral_iteratedFDeriv hab hs hf hc hb hm0.le hx).hasFDerivWithinAt
    · have hm' : m ≤ n := by exact_mod_cast hm
      exact fun x hx =>
        (hasFDerivAt_integral_iteratedFDeriv hab hs hf hc hb hm' hx).continuousAt.continuousWithinAt
  refine ⟨hT.contDiffOn, fun i hi x hx => ?_⟩
  have := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at this
  exact this.symm

end

end YMFlow.M2.Proofs.TaylorRules
