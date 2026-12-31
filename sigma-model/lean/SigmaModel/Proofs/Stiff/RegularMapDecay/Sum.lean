module

public import SigmaModel.Proofs.Stiff.RegularMapDecay.Moments

/-!
# The finite corrections of two families of local action monomials decay

For `RegularMapDecay` (P2:L2735–2736). The actions are sums of monomials, each with a centre,
and the coefficients weighted by the spread of the slots are summable at each centre. The
corrections then decay in the diameter of the outer labels, uniformly in the number of sites.
-/

public section

namespace SigmaModel.RegularMapDecay

open Finset MeasureTheory
open SigmaModel.DriftMapFold SigmaModel.Bg
open scoped Matrix

namespace Field

variable {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] (F : Field d X Y)

/-- The weight of one monomial with a centre. -/
@[expose] noncomputable def weight (A : ActionMonomial d X Y) (c : Y) : ℝ :=
  |A.coefficient| * Real.exp (13 * F.s * F.spread A c)

theorem weight_nonneg (A : ActionMonomial d X Y) (c : Y) : 0 ≤ F.weight A c :=
  mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

/-- A family with centres whose weights at each centre are at most `N`. -/
structure Family (A : Type) [Fintype A] [DecidableEq Y] (N : ℝ) where
  /-- The monomials. -/
  V : A → ActionMonomial d X Y
  /-- Their centres. -/
  c : A → Y
  degree_le : ∀ a, (V a).degree ≤ 6
  sum_le : ∀ y, ∑ a with c a = y, F.weight (V a) (c a) ≤ N

private theorem Family.sum_exp_le [Fintype Y] [DecidableEq Y] {A : Type} [Fintype A] {N M : ℝ}
    (V : F.Family A N) (hN : 0 ≤ N) (hM : ∀ y, ∑ z, Real.exp (-(F.s / 2) * F.δ y z) ≤ M)
    (y₀ : Y) {r : ℝ} (hr : F.s / 2 ≤ r) :
    ∑ a, F.weight (V.V a) (V.c a) * Real.exp (-r * F.δ (V.c a) y₀) ≤ N * M := by
  have hterm (a : A) : F.weight (V.V a) (V.c a) * Real.exp (-r * F.δ (V.c a) y₀) ≤
      F.weight (V.V a) (V.c a) * Real.exp (-(F.s / 2) * F.δ y₀ (V.c a)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (F.weight_nonneg _ _)
    rw [F.δ_comm y₀]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (F.δ_nonneg _ _)
  refine (sum_le_sum fun a _ => hterm a).trans ?_
  rw [← sum_fiberwise univ V.c]
  have hfib (y : Y) :
      ∑ a with V.c a = y, F.weight (V.V a) (V.c a) * Real.exp (-(F.s / 2) * F.δ y₀ (V.c a)) ≤
        N * Real.exp (-(F.s / 2) * F.δ y₀ y) := by
    have he : ∑ a with V.c a = y,
        F.weight (V.V a) (V.c a) * Real.exp (-(F.s / 2) * F.δ y₀ (V.c a)) =
        (∑ a with V.c a = y, F.weight (V.V a) (V.c a)) *
          Real.exp (-(F.s / 2) * F.δ y₀ y) := by
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]
    rw [he]
    exact mul_le_mul_of_nonneg_right (V.sum_le y) (Real.exp_pos _).le
  refine (sum_le_sum fun y _ => hfib y).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hM y₀) hN

private theorem prod_exp_le {m : ℕ} (I : Fin m → Y) (c : Y) (j k i₀ : Fin m) :
    ∏ i, Real.exp (-F.s * F.δ c (I i)) ≤
      Real.exp (-(F.s / 2) * F.δ (I j) (I k)) * Real.exp (-(F.s / 2) * F.δ c (I i₀)) := by
  have h₁ : F.δ c (I i₀) ≤ ∑ i, F.δ c (I i) :=
    single_le_sum (f := fun i => F.δ c (I i)) (fun _ _ => F.δ_nonneg _ _) (mem_univ i₀)
  have h₂ : F.δ (I j) (I k) ≤ ∑ i, F.δ c (I i) := by
    by_cases h : j = k
    · rw [h, F.δ_self]
      exact sum_nonneg fun _ _ => F.δ_nonneg _ _
    have hp := sum_le_univ_sum_of_nonneg (s := {j, k}) (f := fun i => F.δ c (I i))
      (fun _ => F.δ_nonneg _ _)
    rw [sum_pair h] at hp
    have ht := F.δ_triangle (I j) c (I k)
    rw [F.δ_comm (I j) c] at ht
    exact ht.trans hp
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← mul_sum]
  nlinarith [F.s_nonneg]

/-- The two corrections decay in every distance between two outer labels. -/
theorem corrections_bound [Fintype Y] [DecidableEq Y] {A B : Type} [Fintype A] [Fintype B]
    {N M : ℝ} (hN : 0 ≤ N) (hM : ∀ y, ∑ z, Real.exp (-(F.s / 2) * F.δ y z) ≤ M)
    (V : F.Family A N) (W : F.Family B N)
    (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (hT : ∀ u v, driftActionTerms Q T u v =
      (∑ a, (V.V a).eval u v, ∑ b, (W.V b).eval u v))
    (hS : F.S = Matrix.of fun x y : X × Fin d =>
      if x.2 = y.2 then (Matrix.of T.K + Qᵀ * Q)⁻¹ x.1 y.1 else 0)
    (hP : F.P = fun x y => ((Matrix.of T.K + Qᵀ * Q)⁻¹ * Qᵀ) x y)
    (fallback : X × Fin d) {m : ℕ} (hm : m ≤ 6) (I : Fin m → Y) (w : Fin m → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) (j k : Fin m) :
    |(driftFiniteCorrections Q T m).1 I w| + |(driftFiniteCorrections Q T m).2 I w| ≤
      (2 * (meanBudget F.KC F.KP * (N * M)) + covBudget F.KC F.KP * (N * M) ^ 2) *
        Real.exp (-(F.s / 2) * F.δ (I j) (I k)) := by
  classical
  set E := Real.exp (-(F.s / 2) * F.δ (I j) (I k)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hMC : 0 ≤ meanBudget F.KC F.KP :=
    (meanBudget_pos (zero_lt_one.trans_le F.one_le_KC) (zero_lt_one.trans_le F.one_le_KP)).le
  have hCC : 0 ≤ covBudget F.KC F.KP :=
    (covBudget_pos (zero_lt_one.trans_le F.one_le_KC) (zero_lt_one.trans_le F.one_le_KP)).le
  set mc := meanBudget F.KC F.KP with hmc
  set cc := covBudget F.KC F.KP with hcc
  clear_value mc cc
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hM (I j))
  have hNM : 0 ≤ N * M := mul_nonneg hN hM0
  have hs := F.s_nonneg
  have hmean {A : Type} [Fintype A] (V : F.Family A N) :
      |∑ a, driftDerivative (fun v => ∫ z, (V.V a).eval
          (ActionMonomial.gaussianField F.P z v) v ∂gaussianCoords 0 F.S) I w| ≤
        mc * (N * M) * E := by
    have hterm (a : A) : |driftDerivative (fun v => ∫ z, (V.V a).eval
        (ActionMonomial.gaussianField F.P z v) v ∂gaussianCoords 0 F.S) I w| ≤
        mc * E *
          (F.weight (V.V a) (V.c a) * Real.exp (-(F.s / 2) * F.δ (V.c a) (I j))) := by
      refine (F.mean_bound (V.V a) (V.degree_le a) fallback (V.c a) hm I w hw).trans ?_
      rw [← hmc]
      have hexp : |(V.V a).coefficient| * Real.exp (F.s * F.spread (V.V a) (V.c a)) ≤
          F.weight (V.V a) (V.c a) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith) (F.spread_nonneg _ _)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp hMC)
        (F.prod_exp_le I (V.c a) j k j) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
        (mul_nonneg hMC (F.weight_nonneg _ _))).trans_eq ?_
      rw [← hE]
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hterm a).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (V.sum_exp_le F hN hM (I j) le_rfl)
      (mul_nonneg hMC hE0)).trans_eq ?_
    ring
  have hcov : |∑ a, ∑ b, driftDerivative
      ((V.V a).gaussianPairCovariance (V.V b) F.P F.S) I w| ≤
        cc * (N * M) ^ 2 * E := by
    have hterm (a b : A) : |driftDerivative
        ((V.V a).gaussianPairCovariance (V.V b) F.P F.S) I w| ≤
        cc * E *
          (F.weight (V.V a) (V.c a) * Real.exp (-(F.s / 2) * F.δ (V.c a) (I j))) *
          (F.weight (V.V b) (V.c b) * Real.exp (-(6 * F.s) * F.δ (V.c b) (V.c a))) := by
      refine (F.covariance_bound (V.V a) (V.V b) (V.degree_le a) (V.degree_le b) fallback
        (V.c a) (V.c b) hm I w hw).trans ?_
      rw [← hcc, F.δ_comm (V.c b)]
      refine (mul_le_mul_of_nonneg_left (F.prod_exp_le I (V.c a) j k j)
        (mul_nonneg (mul_nonneg (mul_nonneg hCC (F.weight_nonneg _ _))
          (F.weight_nonneg _ _)) (Real.exp_pos _).le)).trans_eq ?_
      rw [← hE]
      unfold weight
      ring
    have hinner (a : A) : |∑ b, driftDerivative
        ((V.V a).gaussianPairCovariance (V.V b) F.P F.S) I w| ≤
        cc * E * (N * M) *
          (F.weight (V.V a) (V.c a) * Real.exp (-(F.s / 2) * F.δ (V.c a) (I j))) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => hterm a b).trans ?_)
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (V.sum_exp_le F hN hM (V.c a) (r := 6 * F.s) (by linarith))
        (mul_nonneg (mul_nonneg hCC hE0)
          (mul_nonneg (F.weight_nonneg _ _) (Real.exp_pos _).le))).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hinner a).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (V.sum_exp_le F hN hM (I j) le_rfl)
      (mul_nonneg (mul_nonneg hCC hE0) hNM)).trans_eq ?_
    ring
  have hPSD := F.posSemidef
  rw [hS] at hPSD
  have h := finite_corrections_of_action_family Q T V.V W.V hT fallback I w hPSD
  dsimp only at h
  have h₁ := hmean V
  have h₂ := hmean W
  rw [hS, hP] at h₁ h₂ hcov
  rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  refine (add_le_add h₁ ((abs_sub _ _).trans (add_le_add h₂ (show _ ≤
    cc * (N * M) ^ 2 * E from ?_)))).trans_eq (by ring)
  rw [abs_div, abs_two]
  exact (half_le_self (abs_nonneg _)).trans hcov

end Field

end SigmaModel.RegularMapDecay
