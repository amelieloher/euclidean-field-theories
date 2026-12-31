module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# x.taylorrules: smooth series on an open set, and the norm of a multilinear map on `Fin K → ℝ`

`contDiffOn_tsum'`: a series of `C^n` functions on an open preconnected set with summable bounds on the
derivatives of order `≤ n` is `C^n` there, and its derivatives are the sums of the derivatives
(Mathlib's `hasFDerivAt_tsum_of_isPreconnected` and `continuousOn_tsum`, assembled into a Taylor series).
`norm_le_sum_single`: `‖M‖ ≤ Σ_ι |M(e_ι)|` on `Fin K → ℝ` with the sup norm.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth series on an open preconnected set.** -/
theorem contDiffOn_tsum' {κ : Type} {f : κ → E → ℝ} {s : Set E} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hne : s.Nonempty) {n : ℕ} (hf : ∀ j, ContDiffOn ℝ n (f j) s)
    (u : ℕ → κ → ℝ) (hu : ∀ i ≤ n, Summable (u i))
    (hfu : ∀ i ≤ n, ∀ j, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ u i j) :
    ContDiffOn ℝ n (fun x => ∑' j, f j x) s ∧
      ∀ i ≤ n, ∀ x ∈ s, iteratedFDeriv ℝ i (fun x => ∑' j, f j x) x =
        ∑' j, iteratedFDeriv ℝ i (f j) x := by
  set p : E → FormalMultilinearSeries ℝ E ℝ := fun x i => ∑' j, iteratedFDeriv ℝ i (f j) x
  have hsum : ∀ i ≤ n, ∀ x ∈ s, Summable fun j => iteratedFDeriv ℝ i (f j) x :=
    fun i hi x hx => Summable.of_norm_bounded (hu i hi) fun j => hfu i hi j x hx
  have hca : ∀ j, ∀ x ∈ s, ContDiffAt ℝ n (f j) x := fun j x hx =>
    (hf j x hx).contDiffAt (hs.mem_nhds hx)
  obtain ⟨x₀, hx₀⟩ := hne
  have hT : HasFTaylorSeriesUpToOn n (fun x => ∑' j, f j x) p s := by
    refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => ?_⟩
    · have h0 := hsum 0 (Nat.zero_le _) x hx
      have := (h0.hasSum.map (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0)
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0).continuous).tsum_eq
      simp only [p, ContinuousMultilinearMap.curry0_apply]
      rw [show (∑' j, iteratedFDeriv ℝ 0 (f j) x) 0 = ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 0 => E) ℝ 0 (∑' j, iteratedFDeriv ℝ 0 (f j) x) from rfl, ← this]
      simp
    · have hm0 : m < n := by exact_mod_cast hm
      have hm' : m + 1 ≤ n := hm0
      have hd : ∀ j y, y ∈ s → HasFDerivAt (iteratedFDeriv ℝ m (f j))
          (fderiv ℝ (iteratedFDeriv ℝ m (f j)) y) y := fun j y hy =>
        (((hca j y hy).iteratedFDeriv_right (m := 1) (i := m) (by norm_cast; omega)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hb : ∀ j y, y ∈ s → ‖fderiv ℝ (iteratedFDeriv ℝ m (f j)) y‖ ≤ u (m + 1) j :=
        fun j y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hfu (m + 1) hm' j y hy
      have h := hasFDerivAt_tsum_of_isPreconnected (hu (m + 1) hm') hs hs' hd hb hx₀
        (hsum m (by omega) x₀ hx₀) hx
      have e : ∑' j, fderiv ℝ (iteratedFDeriv ℝ m (f j)) x = (p x (m + 1)).curryLeft := by
        have h1 := hsum (m + 1) hm' x hx
        have := (h1.hasSum.map (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
          ℝ).toContinuousLinearEquiv (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (m + 1) => E) ℝ).continuous).tsum_eq
        simp only [fderiv_iteratedFDeriv, Function.comp_apply]
        exact this
      rw [e] at h
      exact h.hasFDerivWithinAt
    · have hm' : m ≤ n := by exact_mod_cast hm
      refine continuousOn_tsum (fun j => ?_) (hu m hm') (fun j x hx => hfu m hm' j x hx)
      intro x hx
      exact ((hca j x hx).iteratedFDeriv_right (m := 0) (i := m) (by norm_cast; omega)).continuousAt
        |>.continuousWithinAt
  refine ⟨hT.contDiffOn, fun i hi x hx => ?_⟩
  have := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at this
  exact this.symm

/-- A vector of `Fin K → ℝ` in the basis of unit vectors. -/
theorem eq_sum_single {K : ℕ} (v : Fin K → ℝ) : v = ∑ a, v a • (Pi.single a 1 : Fin K → ℝ) := by
  funext b
  simp [Pi.single_apply]

/-- The norm of a multilinear form on `Fin K → ℝ` by its values on unit vectors. -/
theorem norm_le_sum_single {i K : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i => Fin K → ℝ) ℝ) :
    ‖M‖ ≤ ∑ ι : Fin i → Fin K, |M fun l => Pi.single (ι l) 1| := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : M v = ∑ ι : Fin i → Fin K, (∏ l, v l (ι l)) * M fun l => Pi.single (ι l) 1 := by
    conv_lhs => rw [show v = fun l => ∑ a, v l a • (Pi.single a 1 : Fin K → ℝ) from
      funext fun l => eq_sum_single (v l)]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [M.map_smul_univ]
    rfl
  rw [hv, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l _ => by
    have := norm_le_pi_norm (v l) (ι l)
    rwa [Real.norm_eq_abs] at this

end YMFlow.M2.Proofs.TaylorRules
