module

public import SigmaModel.Proofs.Loc.Near.SupportMap
public import SigmaModel.Proofs.Loc.Near.QuadraticJets
import Mathlib.Tactic.Linarith

/-! Jets of the restricted kinetic quadratic forms in `LocDerivativeNear`
(L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

open ContinuousLinearMap

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

noncomputable def restrictedQuadratic (S : Finset G) (q : Config G n)
    (L : (G → Amb n) →L[ℝ] Amb n) (p : G → Amb n) : ℝ :=
  ‖(L.comp (supportMap S)) p + L (Bg.ambientConfig q - supportMap S (Bg.ambientConfig q))‖ ^ 2

omit [AddCommGroup G] in
theorem restrictedQuadratic_smooth (S : Finset G) (q : Config G n)
    (L : (G → Amb n) →L[ℝ] Amb n) :
    ContDiff ℝ (⊤ : ℕ∞) (restrictedQuadratic S q L) := affine_norm_sq_smooth _ _

omit [Fintype G] [AddCommGroup G] in
theorem restrictedQuadratic_eq (S : Finset G) (q p : Config G n)
    (L : (G → Amb n) →L[ℝ] Amb n) (hp : ∀ x ∉ S, p x = q x) :
    restrictedQuadratic S q L (Bg.ambientConfig p) = ‖L (Bg.ambientConfig p)‖ ^ 2 := by
  classical
  have h : supportMap S (Bg.ambientConfig p) +
      (Bg.ambientConfig q - supportMap S (Bg.ambientConfig q)) = Bg.ambientConfig p := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx, hp, Bg.ambientConfig]
  unfold restrictedQuadratic
  rw [ContinuousLinearMap.comp_apply, ← map_add, h]

omit [AddCommGroup G] in
private theorem restrictedQuadratic_jet (S : Finset G) (q : Config G n)
    (L : (G → Amb n) →L[ℝ] Amb n) (j : ℕ) (hj : 1 ≤ j) {D : ℝ} (hD : ‖L‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (restrictedQuadratic S q L) (Bg.ambientConfig q)‖ ≤
      (2 : ℝ) ^ j * D * ‖L.comp (supportMap S)‖ := by
  have hL : ‖L.comp (supportMap S)‖ ≤ D := (L.opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (supportMap_norm S)).trans hD)
  apply affine_norm_sq_jet _ _ _ hL _ j hj
  rw [ContinuousLinearMap.comp_apply, ← map_add, add_comm _ (_ - _), sub_add_cancel]
  refine (L.le_opNorm _).trans ?_
  have hq : ‖Bg.ambientConfig q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun x => by simp [Bg.ambientConfig])
  exact mul_le_of_le_one_right (norm_nonneg _) hq |>.trans hD

@[expose] noncomputable def kineticQuadratic (α γ : EdgeOf G → ℝ) (K : StepGeometry) (i : ℕ)
    (S : Finset G) (q : Config G n) (p : G → Amb n) : ℝ :=
  ∑ e : EdgeOf G, (α e * restrictedQuadratic S q (chordMap T e) p +
    γ e * restrictedQuadratic S q (rootMap T K i e) p)

theorem kineticQuadratic_smooth (α γ : EdgeOf G → ℝ) (K : StepGeometry) (i : ℕ)
    (S : Finset G) (q : Config G n) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticQuadratic T α γ K i S q) := by
  exact ContDiff.sum fun e _ =>
    (contDiff_const.mul (restrictedQuadratic_smooth S q (chordMap T e))).add
      (contDiff_const.mul (restrictedQuadratic_smooth S q (rootMap T K i e)))

theorem kineticQuadratic_jet {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {K : StepGeometry}
    (hK : K.IsValid φ L C) (α γ : EdgeOf G → ℝ) (i : ℕ)
    (S : Finset G) (q : Config G n) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (kineticQuadratic T α γ K i S q) (Bg.ambientConfig q)‖ ≤
      (2 : ℝ) ^ j * (2 * ∑ e, |α e| * ‖(chordMap (n := n) T e).comp (supportMap S)‖) +
      (2 : ℝ) ^ j * ((2 * C) * ∑ e, |γ e| * ‖(rootMap (n := n) T K i e).comp (supportMap S)‖) := by
  let p := Bg.ambientConfig q
  let f := fun (e : EdgeOf G) => restrictedQuadratic S q (chordMap T e)
  let g := fun (e : EdgeOf G) => restrictedQuadratic S q (rootMap T K i e)
  have hf (e) : ContDiffAt ℝ j (fun v => α e • f e v) p :=
    ((restrictedQuadratic_smooth S q _).contDiffAt.of_le (by simp)).const_smul _
  have hg (e) : ContDiffAt ℝ j (fun v => γ e • g e v) p :=
    ((restrictedQuadratic_smooth S q _).contDiffAt.of_le (by simp)).const_smul _
  change ‖iteratedFDeriv ℝ j (fun v => ∑ e, (α e • f e v + γ e • g e v)) p‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun e _ => (hf e).add (hg e))]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show (fun v => α e • f e v + γ e • g e v) =
    (fun v => α e • f e v) + (fun v => γ e • g e v) from rfl,
    iteratedFDeriv_add_apply (hf e) (hg e), iteratedFDeriv_const_smul_apply'
      ((restrictedQuadratic_smooth S q (chordMap T e)).contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply'
      ((restrictedQuadratic_smooth S q (rootMap T K i e)).contDiffAt.of_le (by simp))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (restrictedQuadratic_jet S q (chordMap T e) j hj (norm_chordMap T e)) (abs_nonneg _)
        ).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (restrictedQuadratic_jet S q (rootMap T K i e) j hj (rootMap_norm T hK i e)) (abs_nonneg _)
        ).trans_eq (by ring)

end SigmaModel.LocNear
