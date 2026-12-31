module

public import SigmaModel.Proofs.Stiff.Convexity.RegularJets
public import SigmaModel.Proofs.Stiff.Convexity.Envelope
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Derivative bounds of the regular potential

P2:L2523–2536. The mixed jets of the remainder give the gradient and the site blocks of
the potential without the form; the form is coercive by the precision hypothesis.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset Filter Set SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

variable {g : Grid} {d : ℕ}

/-- A linear bound checked on the unit ball holds everywhere. -/
theorem bound_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E →L[ℝ] ℝ)
    {C : ℝ} (h : ∀ u : E, ‖u‖ ≤ 1 → |f u| ≤ C) (w : E) : |f w| ≤ C * ‖w‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0 (by simp))
  have h1 : ‖f‖ ≤ C := f.opNorm_le_bound hC fun u => by
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h2 := h (‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_eq_div,
      div_le_iff₀ hn] at h2
    exact h2
  exact (f.le_opNorm w).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

namespace Setup

variable (S : Setup g d)

/-- The jet bounds of the remainder, as given by `ConditionalTaylor`. -/
@[expose] def JetBounds (C rate : ℝ) : Prop :=
  ∀ (z : EuclidCoords g.X d) (m : ℕ), 1 ≤ m → m ≤ 4 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
      (∃ i, (I i).isLeft) → (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      |conditionalJet (conditionalRemainder S.D S.V S.E) S.V z I v| ≤
        C * S.D.tests.τ^(4-m) * Real.exp (-rate * diameter (blockLabel g ∘ I))

private theorem jet_eq (z : EuclidCoords g.X d) {m : ℕ} (I : Fin m → g.X ⊕ g.Y)
    (v : Fin m → Amb d × Amb (d+1)) :
    conditionalJet (conditionalRemainder S.D S.V S.E) S.V z I v =
      iteratedFDeriv ℝ m (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        S.outer (p.1, S.cutMap p.2)) (S.base, z)
        (fun i => match I i with
          | .inl x => (0, fun c => if c.1 = x then (v i).1 c.2 else 0)
          | .inr Y => (Pi.single Y (v i).2, 0)) := by
  unfold conditionalJet
  rw [show (fun Y => (S.V Y : Amb (d+1))) = S.base from rfl,
    ((S.remainder_eventually z).iteratedFDeriv ℝ m).eq_of_nhds]
  rfl

private theorem psi_contDiffAt (z : EuclidCoords g.X d) :
    ContDiffAt ℝ 2 (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.outer (p.1, S.cutMap p.2)) (S.base, z) := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.outer (p.1, S.cutMap p.2)) (S.base, z) :=
    ContDiffAt.comp (g := S.outer)
      (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => (p.1, S.cutMap p.2))
      (S.base, z) (S.outer_contDiffAt z)
      (contDiffAt_fst.prodMk (S.cutMap_contDiff.contDiffAt.comp _ contDiffAt_snd))
  exact h.of_le (by exact WithTop.coe_le_coe.mpr le_top)

private theorem rest_affine :
    S.rest = fun z => (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.outer (p.1, S.cutMap p.2))
        ((S.base, 0) + ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d) z) := by
  funext z
  simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rfl

private theorem base_add (z : EuclidCoords g.X d) :
    ((S.base, 0) : (g.Y → Amb (d+1)) × EuclidCoords g.X d) +
      ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d) z = (S.base, z) := by
  simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]

private theorem dir_eq (x : g.X) (w : Amb d) :
    (fun c : g.X × Fin d => if c.1 = x then w c.2 else 0) = insL x w :=
  funext fun c => (insL_apply x w c).symm

theorem rest_grad_bound {C rate : ℝ} (hC : 0 ≤ C) (hrate : 0 ≤ rate) (h : S.JetBounds C rate)
    (z : EuclidCoords g.X d) (x : g.X) (w : Amb d) :
    |fderiv ℝ S.rest z (insL x w)| ≤ C * S.D.tests.τ^3 * ‖w‖ := by
  have hτ := S.tau_pos.le
  refine bound_of_ball ((fderiv ℝ S.rest z).comp (insL x)) (fun u hu => ?_) w
  have hj := h z 1 le_rfl (by norm_num) ![.inl x] ![(u, 0)] ⟨0, rfl⟩
    (fun i => by fin_cases i; exact ⟨hu, by simp⟩)
  rw [jet_eq, iteratedFDeriv_one_apply] at hj
  simp only [Matrix.cons_val_fin_one] at hj
  have hd : DifferentiableAt ℝ (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.outer (p.1, S.cutMap p.2))
      ((S.base, 0) + ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d) z) := by
    rw [base_add]
    exact (S.psi_contDiffAt z).differentiableAt (by simp)
  have h1 := fderiv_comp_affine (ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1))
    (EuclidCoords g.X d)) (S.base, 0) hd (insL x u)
  rw [base_add, ← S.rest_affine, ContinuousLinearMap.inr_apply] at h1
  change |fderiv ℝ S.rest z (insL x u)| ≤ _
  rw [h1, ← dir_eq]
  refine hj.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (Nat.cast_nonneg _)

theorem rest_hess_bound {C rate : ℝ} (hC : 0 ≤ C) (hrate : 0 ≤ rate) (h : S.JetBounds C rate)
    (z : EuclidCoords g.X d) (x y : g.X) (v w : Amb d) :
    |fderiv ℝ (fderiv ℝ S.rest) z (insL x v) (insL y w)| ≤
      C * S.D.tests.τ^2 * Real.exp (-rate * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
  have hτ := S.tau_pos.le
  set B := fderiv ℝ (fderiv ℝ S.rest) z with hB
  set R := C * S.D.tests.τ^2 * Real.exp (-rate * siteDist (g.index x) (g.index y)) with hR
  have hunit : ∀ a b : Amb d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |B (insL x a) (insL y b)| ≤ R := by
    intro a b ha hb
    have hj := h z 2 (by norm_num) (by norm_num) ![.inl x, .inl y] ![(a, 0), (b, 0)] ⟨0, rfl⟩
      (fun i => by
        fin_cases i
        · exact ⟨ha, by simp⟩
        · exact ⟨hb, by simp⟩)
    rw [jet_eq, iteratedFDeriv_two_apply] at hj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj
    have hd : ContDiffAt ℝ 2 (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        S.outer (p.1, S.cutMap p.2))
        ((S.base, 0) + ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d) z) := by
      rw [base_add]
      exact S.psi_contDiffAt z
    have h1 := fderiv2_comp_affine (ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1))
      (EuclidCoords g.X d)) (S.base, 0) hd (insL x a) (insL y b)
    rw [base_add, ← S.rest_affine, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inr_apply] at h1
    rw [hB, h1, ← dir_eq, ← dir_eq]
    refine hj.trans ?_
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hd := CompactLocalCentres.siteDist_le_diameter
      (blockLabel g ∘ ![(Sum.inl x : g.X ⊕ g.Y), Sum.inl y]) 0 1
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hd) (neg_nonpos.mpr hrate)
  have hfirst : ∀ a b : Amb d, ‖b‖ ≤ 1 → |B (insL x a) (insL y b)| ≤ R * ‖a‖ := by
    intro a b hb
    exact bound_of_ball ((ContinuousLinearMap.apply ℝ ℝ (insL y b)).comp (B.comp (insL x)))
      (fun u hu => hunit u b hu hb) a
  have h2 := bound_of_ball ((B (insL x v)).comp (insL y)) (fun u hu => hfirst v u hu) w
  exact h2

theorem aform_insL (x y : g.X) (v w : Amb d) :
    S.aform (insL x v) (insL y w) =
      g.A S.D.φ S.D.incoming.K x y * inner ℝ (S.e x v) (S.e y w) := by
  rw [aform_apply, sum_eq_single x, sum_eq_single y]
  · rw [siteL_insL, ite_eq_left rfl, siteL_insL, ite_eq_left rfl]
  · intro c _ hc
    rw [siteL_insL c y, ite_eq_right hc, map_zero, inner_zero_right, mul_zero]
  · simp
  · intro c _ hc
    refine sum_eq_zero fun c' _ => ?_
    rw [siteL_insL c x, ite_eq_right hc, map_zero, inner_zero_left, mul_zero]
  · simp

theorem aform_block (x y : g.X) (v w : Amb d) :
    |S.aform (insL x v) (insL y w)| ≤ |g.A S.D.φ S.D.incoming.K x y| * ‖v‖ * ‖w‖ := by
  rw [aform_insL, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [(S.e x).norm_map, (S.e y).norm_map]

/-- The form is coercive, component by component. -/
theorem aform_coercive {c : ℝ}
    (hA : ∀ f, c * ∑ x, f x^2 ≤ quadratic (g.A S.D.φ S.D.incoming.K) f)
    (h : EuclidCoords g.X d) : c * ∑ x, ‖siteL x h‖^2 ≤ S.aform h h := by
  set u : g.X → Amb (d+1) := fun x => S.e x (siteL x h) with hu
  have h1 : S.aform h h =
      ∑ j, quadratic (g.A S.D.φ S.D.incoming.K) (fun x => u x j) := by
    rw [aform_apply]
    unfold quadratic
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    change g.A S.D.φ S.D.incoming.K x y * inner ℝ (u x) (u y) = _
    rw [PiLp.inner_apply, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change g.A S.D.φ S.D.incoming.K x y * (u y j * u x j) =
      u x j * g.A S.D.φ S.D.incoming.K x y * u y j
    ring
  have h2 : ∑ x, ‖siteL x h‖^2 = ∑ j, ∑ x, (u x j)^2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← (S.e x).norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [h1, h2, mul_sum]
  exact sum_le_sum fun j _ => hA _

end Setup

end SigmaModel.ConditionalConvexity
