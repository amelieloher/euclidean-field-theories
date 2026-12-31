module

public import SigmaModel.Proofs.Stiff.WallLimit.Profiles
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Jet bounds used by `RegularNinthDerivative` (P2:L2697–2706)

The formula of Faà di Bruno with a scalar outer function, bounds for derivatives on compact
sets, the derivatives of the wall in terms of the wall, and the flatness of products.
-/

public section

open Set Filter Metric SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalWallLimit
open scoped Topology Nat

namespace SigmaModel.RegularNinthDerivative

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Faà di Bruno with a scalar outer function. -/
theorem iteratedFDeriv_scalar_comp {Ψ : ℝ → ℝ} {u : E → ℝ} {x : E} {k : ℕ}
    (hΨ : ContDiffAt ℝ k Ψ (u x)) (hu : ContDiffAt ℝ k u x) (v : Fin k → E) :
    iteratedFDeriv ℝ k (fun y => Ψ (u y)) x v = ∑ c : OrderedFinpartition k,
      iteratedDeriv c.length Ψ (u x) *
        ∏ m, iteratedFDeriv ℝ (c.partSize m) u x (v ∘ c.emb m) := by
  have e := iteratedFDeriv_comp (𝕜 := ℝ) (g := Ψ) (f := u) (x := x) (n := k) hΨ hu (i := k) le_rfl
  rw [show (fun y => Ψ (u y)) = Ψ ∘ u from rfl, e]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  change iteratedFDeriv ℝ c.length Ψ (u x)
    (fun m => iteratedFDeriv ℝ (c.partSize m) u x (v ∘ c.emb m)) = _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]

/-- The derivatives of a smooth function are uniformly bounded on a compact set. -/
theorem exists_compact_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {s K : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hK : IsCompact K)
    (hKs : K ⊆ s) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have h (j : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    refine hK.exists_bound_of_continuousOn (ContinuousOn.mono ?_ hKs)
    refine (hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      hs.uniqueDiffOn).congr fun x hx => ?_
    exact (iteratedFDerivWithin_of_isOpen j hs hx).symm
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (r + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun j hj x hx => (hC j x hx).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

/-! ## The wall -/

private theorem wall_nonneg' {D : Tests} (hD : WallFacts D) {u : ℝ} (hu : 0 ≤ u)
    (h : u < 2 * D.σ ^ 2) : 0 ≤ D.wall u := by
  rw [← wall_taylor hD hu h]
  refine intervalIntegral.integral_nonneg hu fun t ht => ?_
  exact mul_nonneg (sub_nonneg.2 ht.2) (wall2_nonneg hD (ht.2.trans_lt h))

private theorem iteratedDeriv_pole (j : ℕ) (a c₁ c₂ u : ℝ) (hu : u < a) (hj : 1 ≤ j) :
    |iteratedDeriv j (fun t => (a - t)⁻¹ + c₁ * t + c₂) u| ≤
      (j ! : ℝ) * (a - u)⁻¹ ^ (j + 1) + |c₁| := by
  have hu' : a - u ≠ 0 := (sub_pos.2 hu).ne'
  have h1 : iteratedDeriv j (fun t => (a - t)⁻¹) u = (j ! : ℝ) * (a - u)⁻¹ ^ (j + 1) := by
    rw [iteratedDeriv_comp_const_sub j (fun t => t⁻¹) a]
    simp only [iteratedDeriv_eq_iterate, iter_deriv_inv, smul_eq_mul]
    rw [show (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h2 : iteratedDeriv j (fun t => c₁ * t + c₂) u = if j = 1 then c₁ else 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [iteratedDeriv_succ']
    have h3 : deriv (fun t => c₁ * t + c₂) = fun _ => c₁ := by
      funext t
      exact (((hasDerivAt_id t).const_mul c₁).add_const c₂).deriv.trans (mul_one c₁)
    rw [h3, iteratedDeriv_const]
    simp
  have hc1 : ContDiffAt ℝ j (fun t => (a - t)⁻¹) u :=
    (contDiffAt_const.sub contDiffAt_id).inv hu'
  have hc2 : ContDiffAt ℝ j (fun t => c₁ * t + c₂) u :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  have h4 : (fun t => (a - t)⁻¹ + c₁ * t + c₂) =
      (fun t => (a - t)⁻¹) + fun t => c₁ * t + c₂ := by
    funext t
    simp only [Pi.add_apply]
    ring
  rw [h4, iteratedDeriv_add hc1 hc2, h1, h2]
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ?_)) ?_)
  · have := inv_nonneg.2 (sub_pos.2 hu).le
    positivity
  · split_ifs <;> simp

/-- The derivatives of the wall are powers of the wall. -/
theorem wall_jets_le {D : Tests} (hD : D.Valid) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, 1 ≤ j → j ≤ r → ∀ u, 0 ≤ u → u < 2 * D.σ ^ 2 →
      |iteratedDeriv j D.wall u| ≤ C * (1 + D.wall u) ^ (j + 1) := by
  have hF := wallFacts hD
  obtain ⟨a, ha, c₁, c₂, htop⟩ := hF.top
  have hσ : 0 < 2 * D.σ ^ 2 := by
    have := pow_pos hF.sigma 2
    positivity
  set top := 2 * D.σ ^ 2 with htopdef
  set a' := (max a 0 + top) / 2 with ha'
  have hmax : max a 0 < top := max_lt ha hσ
  have ha'1 : max a 0 < a' := by rw [ha']; linarith
  have ha'2 : a' < top := by rw [ha']; linarith
  have ha'0 : 0 < a' := (le_max_right a 0).trans_lt ha'1
  -- away from the top the derivatives are bounded
  obtain ⟨C₁, hC₁, h1⟩ := exists_compact_jets (f := D.wall) (s := Iio top) (K := Icc 0 a')
    isOpen_Iio hF.smooth isCompact_Icc (fun t ht => ht.2.trans_lt ha'2) r
  set K := 1 + |c₁| * top + |c₂| with hK
  have hK1 : 1 ≤ K := by
    have := mul_nonneg (abs_nonneg c₁) hσ.le
    have := abs_nonneg c₂
    linarith
  refine ⟨C₁ + (r ! : ℝ) * K ^ (r + 1) + |c₁|, by positivity, fun j hj hjr u hu0 hu => ?_⟩
  have hw : 1 ≤ 1 + D.wall u := le_add_of_nonneg_right (wall_nonneg' hF hu0 hu)
  have hpow : 1 ≤ (1 + D.wall u) ^ (j + 1) := one_le_pow₀ hw
  have hA : 0 ≤ (r ! : ℝ) * K ^ (r + 1) := by positivity
  rcases le_or_gt u a' with h | h
  · have h2 := h1 j hjr u ⟨hu0, h⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h2
    refine h2.trans ((?_ : C₁ ≤ C₁ + (r ! : ℝ) * K ^ (r + 1) + |c₁|).trans
      (le_mul_of_one_le_right (by positivity) hpow))
    have := abs_nonneg c₁
    linarith
  · have hau : a < u := (le_max_left a 0).trans_lt (ha'1.trans h)
    have he : D.wall =ᶠ[𝓝 u] fun t => (top - t)⁻¹ + c₁ * t + c₂ := by
      filter_upwards [Ioo_mem_nhds hau hu] with t ht
      exact htop t ht
    rw [he.iteratedDeriv_eq]
    refine (iteratedDeriv_pole j top c₁ c₂ u hu hj).trans ?_
    have hinv0 : 0 ≤ (top - u)⁻¹ := inv_nonneg.2 (sub_pos.2 hu).le
    have hinv : (top - u)⁻¹ ≤ K * (1 + D.wall u) := by
      have h3 : (top - u)⁻¹ = D.wall u - c₁ * u - c₂ := by
        rw [htop u ⟨hau, hu⟩]
        ring
      have h4 : -(c₁ * u) ≤ |c₁| * top := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_of_nonneg hu0]
        exact mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)
      have h5 := neg_le_abs c₂
      have h6 : D.wall u + (|c₁| * top + |c₂|) ≤ K * (1 + D.wall u) := by
        have h7 : 0 ≤ (|c₁| * top + |c₂|) * D.wall u :=
          mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hσ.le) (abs_nonneg _))
            (wall_nonneg' hF hu0 hu)
        rw [hK]
        nlinarith only [h7]
      linarith only [h3, h4, h5, h6]
    have h8 : (j ! : ℝ) * (top - u)⁻¹ ^ (j + 1) ≤
        (r ! : ℝ) * K ^ (r + 1) * (1 + D.wall u) ^ (j + 1) := by
      have h9 := pow_le_pow_left₀ hinv0 hinv (j + 1)
      rw [mul_pow] at h9
      have h10 : K ^ (j + 1) ≤ K ^ (r + 1) := pow_le_pow_right₀ hK1 (by omega)
      rw [mul_assoc]
      refine mul_le_mul (by exact_mod_cast Nat.factorial_le hjr)
        (h9.trans (mul_le_mul_of_nonneg_right h10 (by positivity))) (pow_nonneg hinv0 _)
        (Nat.cast_nonneg _)
    have h11 : |c₁| ≤ |c₁| * (1 + D.wall u) ^ (j + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) hpow
    have h12 : 0 ≤ C₁ * (1 + D.wall u) ^ (j + 1) := mul_nonneg hC₁ (by positivity)
    nlinarith only [h8, h11, h12]

/-! ## Flat factors -/

/-- A smooth function which vanishes outside a ball has all derivatives zero there too. -/
theorem iteratedFDeriv_eq_zero_of_outside [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {r : ℝ} (hr : r ≠ 0) (h0 : ∀ z, r < ‖z‖ → f z = 0) (j : ℕ)
    {z : E} (hz : r ≤ ‖z‖) : iteratedFDeriv ℝ j f z = 0 := by
  have hc : IsClosed {y : E | iteratedFDeriv ℝ j f y = 0} :=
    isClosed_eq (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)) continuous_const
  have hsub : (closedBall (0 : E) r)ᶜ ⊆ {y : E | iteratedFDeriv ℝ j f y = 0} := by
    intro y hy
    have he : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with t ht
      exact h0 t (by simpa using ht)
    change iteratedFDeriv ℝ j f y = 0
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    simp
  have h1 := closure_minimal hsub hc
  rw [closure_compl, interior_closedBall _ hr] at h1
  exact h1 (by simpa using hz)

/-- A product with a flat factor is flat. -/
theorem iteratedFDeriv_mul_flat {f g : E → ℝ} {x : E} {k : ℕ} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) (hflat : ∀ j ≤ k, iteratedFDeriv ℝ j g x = 0) :
    iteratedFDeriv ℝ k (fun y => f y * g y) x = 0 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := _root_.mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_mul_le (hfs.mono (fun _ hy => (hu hy).1))
    (hgt.mono (fun _ hy => (hu hy).2)) huo.uniqueDiffOn hxu (n := k) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ huo hxu] at h
  rw [Finset.sum_eq_zero fun i _ => by rw [hflat (k - i) (by omega), norm_zero, mul_zero]] at h
  exact norm_le_zero_iff.1 h

/-- Composition with a map which lands where the outer function is flat. -/
theorem iteratedFDeriv_comp_flat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {δ : E → F} {x : E} {k : ℕ} (hf : ContDiffAt ℝ k f (δ x))
    (hδ : ContDiffAt ℝ k δ x) (hflat : ∀ j ≤ k, iteratedFDeriv ℝ j f (δ x) = 0) :
    iteratedFDeriv ℝ k (fun y => f (δ y)) x = 0 := by
  have e := iteratedFDeriv_comp (𝕜 := ℝ) (g := f) (f := δ) (x := x) (n := k) hf hδ (i := k) le_rfl
  rw [show (fun y => f (δ y)) = f ∘ δ from rfl, e]
  simp only [FormalMultilinearSeries.taylorComp]
  refine Finset.sum_eq_zero fun c _ => ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  change iteratedFDeriv ℝ c.length f (δ x) _ = 0
  rw [hflat c.length c.length_le]
  rfl

/-- A power below the twentieth is controlled by the twentieth at the scale `lam`. -/
theorem pow_le_scaled {w lam : ℝ} (hw : 0 ≤ w) (hlam : 0 < lam) {p : ℕ} (hp : p ≤ 20) :
    w ^ p ≤ lam ^ p * (1 + (w / lam) ^ 20) := by
  have h1 : (w / lam) ^ p ≤ 1 + (w / lam) ^ 20 := by
    have h0 : 0 ≤ w / lam := div_nonneg hw hlam.le
    rcases le_total (w / lam) 1 with h | h
    · exact (pow_le_one₀ h0 h).trans (le_add_of_nonneg_right (pow_nonneg h0 _))
    · exact (pow_le_pow_right₀ h hp).trans (le_add_of_nonneg_left zero_le_one)
  calc w ^ p = lam ^ p * (w / lam) ^ p := by rw [← mul_pow, mul_div_cancel₀ _ hlam.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg hlam.le _)

end

end SigmaModel.RegularNinthDerivative
