module

public import SigmaModel.Proofs.Loc.Near.FoldedRoot
public import SigmaModel.Proofs.Loc.Near.DistanceSums
import Mathlib.Tactic.Linarith

/-! Restricting a derivative to the sites of its rotation word for
`LocDerivativeNear` (L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

open ContinuousLinearMap

variable {G : Type} [Fintype G] {n : ℕ}

open Classical in
noncomputable def supportMap (S : Finset G) : (G → Amb n) →L[ℝ] (G → Amb n) :=
  pi fun x => if x ∈ S then (proj x : (G → Amb n) →L[ℝ] Amb n) else 0

omit [Fintype G] in
@[simp] theorem supportMap_apply (S : Finset G) (v : G → Amb n) (x : G) [Decidable (x ∈ S)] :
    supportMap S v x = if x ∈ S then v x else 0 := by
  unfold supportMap
  rw [pi_apply]
  by_cases hx : x ∈ S <;> simp [hx]

theorem supportMap_norm (S : Finset G) : ‖supportMap (n := n) S‖ ≤ 1 := by
  classical
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro x
  by_cases hx : x ∈ S
  · simpa [hx] using norm_le_pi_norm v x
  · simp [hx]

variable [AddCommGroup G] (T : Periods G)

open Classical in
private theorem support_root_tail {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {K : StepGeometry} (hv : K.IsValid φ L C) (i : ℕ) (e : EdgeOf G) (S : Finset G)
    (d : ℝ) (h : ∀ x ∈ S, d ≤ (T.graphDist e.1 x : ℝ)) :
    ‖(rootMap (n := n) T K i e).comp (supportMap S)‖ ≤
      2 * C * Real.exp (-(2 / K.rStar) * (d - 1)) := by
  have hC : 0 ≤ C := by simpa using hv.bound i e.2 ∅
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have hb := rootMap_tail T hv i e (supportMap S v) d (fun x hx =>
    h x (by by_contra hn; exact hx (by simp [hn])))
  change ‖rootMap T K i e (supportMap S v)‖ ≤ _
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact ((supportMap S).le_opNorm v).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (supportMap_norm S) (norm_nonneg v))

open Classical in
theorem root_restriction_budget {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {K : StepGeometry} (hv : K.IsValid φ L C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
      (T : Periods G) (i : ℕ) (S : Finset G) (A : Finset (EdgeOf G)) (R : ℝ),
      (∀ e ∈ A, ∀ x ∈ S, R ≤ (T.graphDist e.1 x : ℝ)) →
      ∑ e ∈ A, ‖(rootMap (n := n) T K i e).comp (supportMap S)‖ ≤
        D * S.card * Real.exp (-R / K.rStar) := by
  let a := 2 / K.rStar
  have ha : 0 < a := div_pos (by norm_num) hv.pos.2.2
  obtain ⟨D, hD, hsum⟩ := edge_distance_sum a ha
  have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
  refine ⟨(1 + 2 * C) * Real.exp a * D, by positivity, ?_⟩
  intro G _ _ n T i S A R hfar
  let F := fun e : EdgeOf G => (rootMap (n := n) T K i e).comp (supportMap S)
  have hterm (e : EdgeOf G) :
      ‖F e‖ ≤ (2 * C * Real.exp a) * ∑ x ∈ S, Real.exp (-a * T.graphDist e.1 x) := by
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image S (fun x => T.graphDist e.1 x) hS
      refine (support_root_tail T hv i e S (T.graphDist e.1 x) (fun y hy => by
        exact_mod_cast hxmin y hy)).trans ?_
      rw [show -(2 / K.rStar) * ((T.graphDist e.1 x : ℝ) - 1) =
          a + (-a * T.graphDist e.1 x) by dsimp [a]; ring, Real.exp_add, ← mul_assoc]
      gcongr
      exact Finset.single_le_sum (f := fun y => Real.exp (-a * (T.graphDist e.1 y : ℝ)))
        (fun _ _ => (Real.exp_pos _).le) hx
    · have hS' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hF : F e = 0 := by
        ext v
        have he : supportMap S v = 0 := by ext x; simp [hS']
        simp [F, he]
      simp [hS', hF]
  have hF' (x : G) (hx : x ∈ S) :
      (∑ e ∈ A, Real.exp (-a * T.graphDist e.1 x)) ≤ D * Real.exp (-a / 2 * R) := by
    have he : (∑ e ∈ A, Real.exp (-a * T.graphDist e.1 x)) =
        ∑ e ∈ A, if R ≤ (T.graphDist e.1 x : ℝ) then Real.exp (-a * T.graphDist e.1 x)
          else 0 := Finset.sum_congr rfl fun e he => by rw [ite_eq_left (hfar e he x hx)]
    exact he.trans_le ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => by positivity)).trans (hsum T x R))
  calc
    _ ≤ ∑ e ∈ A, (2 * C * Real.exp a) * ∑ x ∈ S, Real.exp (-a * T.graphDist e.1 x) :=
      Finset.sum_le_sum fun e _ => hterm e
    _ = (2 * C * Real.exp a) * ∑ x ∈ S, ∑ e ∈ A, Real.exp (-a * T.graphDist e.1 x) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 * C * Real.exp a) * ∑ _x ∈ S, D * Real.exp (-a / 2 * R) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF') (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [show -a / 2 * R = -R / K.rStar by dsimp [a]; ring]
      have hh : 2 * C ≤ 1 + 2 * C := by linarith
      have hnon : 0 ≤ Real.exp a * D * (S.card : ℝ) * Real.exp (-R / K.rStar) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hh hnon]

end SigmaModel.LocNear
