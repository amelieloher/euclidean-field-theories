module

public import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Derivative bounds in Proposition 7.4

The odd increment at zero recovers the fifth derivative. For the growing third
derivative bound, use the fourth derivative along the segment from zero to the field
as in paper line 893.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

private theorem third_at_zero (hs : ContDiff ℝ ∞ H) (he : ∀ φ, H (-φ) = H φ)
    (xs : Fin 3 → TorusSite N) : derivEntry 3 H 0 xs = 0 := by
  have hfun : (fun z => H ((-1 : ℝ) • z)) = H := by
    funext z
    simpa only [neg_one_smul] using he z
  have h := iteratedFDeriv_comp_const_smul (-1 : ℝ) (hs.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp))
  rw [hfun] at h
  have h₀ := congrFun h (0 : TorusField N)
  have heval := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TorusField N) ℝ =>
    A (fun i => Pi.single (xs i) 1)) h₀
  simp only [smul_zero, smul_apply, smul_eq_mul] at heval
  unfold derivEntry
  linarith only [heval]

private theorem fifth_linear (L : TorusField N →L[ℝ] ℝ) :
    iteratedFDeriv ℝ 5 (⇑L) 0 = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right (n := 4)]
  simp only [Function.comp_apply, ContinuousLinearMap.fderiv, iteratedFDeriv_succ_const, Pi.zero_apply]
  exact LinearIsometryEquiv.map_zero _

private theorem fifth_odd_part (G : TorusField N → ℝ) (hG : ContDiff ℝ 5 G)
    (L : TorusField N →L[ℝ] ℝ) :
    iteratedFDeriv ℝ 5 (fun z => (1 / 2 : ℝ) • (G z - G ((-1 : ℝ) • z)) - L z) 0 =
      iteratedFDeriv ℝ 5 G 0 := by
  let J : TorusField N → ℝ := fun z => G ((-1 : ℝ) • z)
  have hJ : ContDiff ℝ 5 J := hG.comp (contDiff_id.const_smul (-1 : ℝ))
  have hs : ContDiff ℝ 5 (fun z => G z - J z) := hG.sub hJ
  have hh : ContDiffAt ℝ 5 (fun z => (1 / 2 : ℝ) • (G z - J z)) 0 :=
    (hs.const_smul (1 / 2 : ℝ)).contDiffAt
  have hsub : iteratedFDeriv ℝ 5 (fun z => G z - J z) 0 =
      iteratedFDeriv ℝ 5 G 0 - iteratedFDeriv ℝ 5 J 0 :=
    iteratedFDeriv_sub_apply hG.contDiffAt hJ.contDiffAt
  have hsmul : iteratedFDeriv ℝ 5 (fun z => (1 / 2 : ℝ) • (G z - J z)) 0 =
      (1 / 2 : ℝ) • iteratedFDeriv ℝ 5 (fun z => G z - J z) 0 :=
    iteratedFDeriv_const_smul_apply' (a := (1 / 2 : ℝ)) (x := (0 : TorusField N)) hs.contDiffAt
  have hreflect : iteratedFDeriv ℝ 5 J 0 = (-1 : ℝ) ^ 5 • iteratedFDeriv ℝ 5 G 0 := by
    simpa only [J, smul_zero] using congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) hG) 0
  change iteratedFDeriv ℝ 5 ((fun z => (1 / 2 : ℝ) • (G z - J z)) - ⇑L) 0 = _
  rw [iteratedFDeriv_sub_apply hh L.contDiff.contDiffAt, hsmul, hsub, fifth_linear, sub_zero, hreflect]
  have hscalar : (1 / 2 : ℝ) * (1 - (-1 : ℝ) ^ 5) = 1 := by norm_num
  calc
    _ = ((1 / 2 : ℝ) * (1 - (-1 : ℝ) ^ 5)) • iteratedFDeriv ℝ 5 G 0 := by
      rw [mul_smul, sub_smul, one_smul]
    _ = _ := by rw [hscalar, one_smul]

private theorem fifth_odd_at_zero (hs : ContDiff ℝ ∞ H) (φ : TorusField N)
    (xs : Fin 5 → TorusSite N) : derivEntry 5 (oddIncrement H φ) 0 xs = derivEntry 5 H φ xs := by
  let G : TorusField N → ℝ := fun z => H (z + φ)
  have h5 : ContDiff ℝ 5 H := hs.of_le (by simp)
  have hG : ContDiff ℝ 5 G := h5.comp (contDiff_id.add contDiff_const)
  have hfun : oddIncrement H φ = fun z =>
      (1 / 2 : ℝ) • (G z - G ((-1 : ℝ) • z)) - fderiv ℝ H φ z := by
    funext z
    simp only [oddIncrement, G, neg_one_smul, smul_eq_mul, sub_eq_add_neg,
      add_comm z φ, add_comm (-z) φ, div_eq_mul_inv, one_mul]
    rw [mul_comm (2 : ℝ)⁻¹]
  have htranslate : iteratedFDeriv ℝ 5 G 0 = iteratedFDeriv ℝ 5 H φ := by
    simpa only [G, zero_add] using iteratedFDeriv_comp_add_right (f := H) 5 φ 0
  unfold derivEntry
  rw [hfun, fifth_odd_part G hG, htranslate]

private theorem third_growth (hs : ContDiff ℝ ∞ H) (he : ∀ φ, H (-φ) = H φ)
    (r K : ℝ) (hK : 0 ≤ K) (φ : TorusField N)
    (hfour : ∀ ψ xs, |derivEntry 4 H ψ xs| ≤ K * env r 1 xs)
    (xs : Fin 3 → TorusSite N) :
    |derivEntry 3 H φ xs| ≤ K * envGrowth r 1 xs φ := by
  let ψ (s : ℝ) := s • φ
  let D (s : ℝ) := derivEntry 3 H (ψ s) xs
  let F (s : ℝ) := fderiv ℝ (fun y => derivEntry 3 H y xs) (ψ s)
  have hd (s : ℝ) : HasDerivAt D (F s φ) s := by
    have hg : DifferentiableAt ℝ (fun y => derivEntry 3 H y xs) (ψ s) :=
      (hs.differentiable_iteratedFDeriv (m := 3) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 3))).differentiableAt.continuousMultilinear_apply_const _
    have hψ : HasDerivAt ψ φ s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const φ
    exact hg.hasFDerivAt.comp_hasDerivAt s hψ
  have hcoord (s : ℝ) (u : TorusSite N) :
      F s (Pi.single u 1) = derivEntry 4 H (ψ s) (Fin.cons u xs) := by
    unfold F derivEntry
    rw [(hs.differentiable_iteratedFDeriv (m := 3) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 3))).differentiableAt.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
  have hbound (s : ℝ) : ‖F s φ‖ ≤ K * envGrowth r 1 xs φ := by
    have hexpand : F s φ = ∑ u, φ u * derivEntry 4 H (ψ s) (Fin.cons u xs) := by
      rw [congrArg (F s) (pi_eq_sum_univ' φ)]
      simp only [map_sum, map_smul, smul_eq_mul, hcoord]
    rw [Real.norm_eq_abs, hexpand]
    calc
      _ ≤ ∑ u, |φ u * derivEntry 4 H (ψ s) (Fin.cons u xs)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, |φ u| * (K * env r 1 (Fin.cons u xs)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hfour _ _) (abs_nonneg _)
      _ = K * ∑ x, Real.exp (-r * ∑ i, torusDist x (xs i)) *
          ∑ u, Real.exp (-r * torusDist x u) * |φ u| := by
        unfold env
        simp only [Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          mul_add, Real.exp_add, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        ring
      _ ≤ _ := by
        unfold envGrowth
        simp only [Pi.one_apply, one_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hK
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (Real.exp_nonneg _)
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_nonneg _)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hbound s)
  simpa only [D, ψ, one_smul, zero_smul, third_at_zero hs he, sub_zero, Real.norm_eq_abs] using hh

public theorem convex_derivative_bounds {K : AdmConstants} {b : ℕ} [NeZero b] {m : ℕ} {ε : ℝ}
    (h : IsAdmissible K b m N ε H) (hr : 0 < K.ϱ') (hΛ : 0 ≤ K.Λ') (φ : TorusField N) :
    (∀ xs : Fin 3 → TorusSite N, |derivEntry 3 H φ xs| ≤ ε * env K.ϱ' 1 xs) ∧
    (∀ xs : Fin 4 → TorusSite N, |derivEntry 4 H φ xs| ≤
      (K.ς ^ 2 + K.Λ' + 1) * ε ^ 2 * env K.ϱ' 1 xs) ∧
    (∀ xs : Fin 5 → TorusSite N, |derivEntry 5 H φ xs| ≤
      convexExpMass K.ϱ' * (ε ^ 2 * √ε) * env K.ϱ' 1 xs) ∧
    (∀ xs : Fin 3 → TorusSite N, |derivEntry 3 H φ xs| ≤
      (K.ς ^ 2 + K.Λ' + 1) * ε ^ 2 * envGrowth K.ϱ' 1 xs φ) ∧
    (∀ xs : Fin 4 → TorusSite N, |derivEntry 4 H φ xs| ≤
      (K.ς ^ 2 + K.Λ' + 1) * ε ^ 2 * envGrowth K.ϱ' 1 xs φ) ∧
    (∀ xs : Fin 5 → TorusSite N, |derivEntry 5 H φ xs| ≤
      (K.ς ^ 2 + K.Λ' + 1) * ε ^ 2 * envGrowth K.ϱ' 1 xs φ) := by
  obtain ⟨hε, ⟨hs, he, _, _⟩, ⟨ν, t, _, _, _, hbase4, hbase5⟩, hfields⟩ := h
  have hfour (ψ : TorusField N) (xs : Fin 4 → TorusSite N) :
      |derivEntry 4 H ψ xs| ≤ (K.ς ^ 2 + K.Λ' + 1) * ε ^ 2 * env K.ϱ' 1 xs := by
    obtain ⟨w, hw, _, _, hp, _, _⟩ := hfields ψ
    have hp' := (hp xs).trans (mul_le_mul_of_nonneg_left
      (convex_env_le K.ϱ' xs (fun x => (hw x).2)) (mul_nonneg hΛ (sq_nonneg _)))
    have hh := (abs_sub_abs_le_abs_sub (derivEntry 4 H ψ xs) (derivEntry 4 H 0 xs)).trans hp'
    have hpos : 0 ≤ ε ^ 2 * env K.ϱ' 1 xs := mul_nonneg (sq_nonneg _) (convex_env_nonneg ..)
    change _ ≤ K.Λ' * ε ^ 2 * env K.ϱ' 1 xs at hh
    linarith only [hh, hbase4 xs, hpos]
  have hCb : 0 ≤ K.ς ^ 2 + K.Λ' + 1 := by positivity
  obtain ⟨w, hw, _, hthird, _, _, hodd⟩ := hfields φ
  have hwroot (x) : √(w x) ≤ (1 : TorusField N) x := by
    simpa using Real.sqrt_le_sqrt (hw x).2
  refine ⟨?_, hfour φ, ?_, ?_, ?_, ?_⟩
  · intro xs
    exact (hthird xs).trans (mul_le_mul_of_nonneg_left (convex_env_le _ _ hwroot) hε.1.le)
  · intro xs
    rw [← fifth_odd_at_zero hs φ xs]
    calc
      _ ≤ (ε ^ 2 * √ε) * envGrowth K.ϱ' (fun x => √(w x)) xs 0 := (hodd 0 xs).1
      _ ≤ (ε ^ 2 * √ε) * (convexExpMass K.ϱ' * env K.ϱ' 1 xs) :=
        mul_le_mul_of_nonneg_left ((convex_envGrowth_le _ _ _ hwroot).trans (convex_growth_zero_le _ hr _))
          (by positivity)
      _ = _ := by ring
  · exact third_growth hs he _ _ (mul_nonneg hCb (sq_nonneg _)) φ hfour
  · intro xs
    exact (hfour φ xs).trans (mul_le_mul_of_nonneg_left (convex_env_le_growth _ _ _) (by positivity))
  · intro xs
    refine (hbase5 φ xs).trans (mul_le_mul_of_nonneg_right ?_
      ((convex_env_nonneg K.ϱ' xs).trans (convex_env_le_growth _ _ _)))
    rw [pow_succ, mul_comm (ε ^ 2)]
    exact mul_le_mul_of_nonneg_right (hε.2.trans (by linarith only [sq_nonneg K.ς, hΛ])) (sq_nonneg _)

end Phi44.Proofs
