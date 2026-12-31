module

public import Phi44.Proofs.S7b.SmoothContCont.Envelopes
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform coordinate derivative bounds for the potentials in
the transfer equations at paper lines 1588–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {P X : Type*} [Fintype X] [DecidableEq X]

/-- Bounds for a family of potentials when its parameters range over a bounded
neighbourhood. -/
public structure UniformPotential (W : P → (X → ℝ) → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (W p)
  bounded : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ p z, ‖iteratedFDeriv ℝ n (W p) z‖ ≤ C
  origin : ∃ D : ℝ, 0 ≤ D ∧ ∀ p x, |sitePartial x (W p) 0| ≤ D

public theorem UniformPotential.hasBoundedHigherDerivs {W : P → (X → ℝ) → ℝ}
    (hW : UniformPotential W) (p : P) : HasBoundedHigherDerivs (W p) :=
  ⟨hW.smooth p, fun n hn => by
    obtain ⟨C, _, hC⟩ := hW.bounded n hn
    exact ⟨C, hC p⟩⟩

private noncomputable def entry (n : ℕ) (W : (X → ℝ) → ℝ) (I : Fin n → X) (z : X → ℝ) : ℝ :=
  iteratedFDeriv ℝ n W z (fun j => Pi.single (I j) 1)

private theorem entry_succ {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) {n : ℕ}
    (I : Fin n → X) (x : X) :
    sitePartial x (entry n W I) = entry (n + 1) W (Fin.cons x I) := by
  funext z
  have hd := hW.differentiable_iteratedFDeriv (m := n)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  unfold entry sitePartial
  rw [(hd z).iteratedFDeriv_succ_apply_left']
  simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ]

private theorem entry_one (W : (X → ℝ) → ℝ) (x : X) :
    entry 1 W (fun _ => x) = sitePartial x W := by
  funext z
  simp only [entry, iteratedFDeriv_one_apply, sitePartial]

private theorem entry_le {W : (X → ℝ) → ℝ} {n : ℕ} (I : Fin n → X) (z : X → ℝ) :
    ‖entry n W I z‖ ≤ ‖iteratedFDeriv ℝ n W z‖ := by
  simpa only [entry, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ n W z).le_opNorm (fun j => Pi.single (I j) 1)

private theorem entry_jet {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W)
    (m n : ℕ) (hn : 2 ≤ n) (I : Fin n → X) :
    FieldJet (fun _ => 1) (fun p => entry n (W p) I) m := by
  have h (n : ℕ) (hn : 2 ≤ n) (I : Fin n → X) :
      FieldEnvelope (fun _ => 1) (fun p => entry n (W p) I) := by
    obtain ⟨C, hC, h⟩ := hW.bounded n hn
    refine ⟨C, 0, hC, fun p z => ?_⟩
    simpa only [pow_zero, mul_one] using (entry_le I z).trans (h p z)
  induction m generalizing n with
  | zero => exact h n hn I
  | succ m ih =>
    refine ⟨h n hn I, fun x => ?_⟩
    simp_rw [entry_succ (hW.smooth _)]
    exact ih _ (by omega) _

/-- All field derivatives of each Hessian entry have uniform polynomial bounds. -/
public theorem UniformPotential.hessianJet {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W)
    (m : ℕ) (x y : X) :
    FieldJet (fun _ => 1) (fun p => sitePartial x (sitePartial y (W p))) m := by
  simp_rw [← entry_one (W _) y, entry_succ (hW.smooth _)]
  exact entry_jet hW m 2 le_rfl _

/-- All field derivatives of every third derivative have uniform polynomial bounds. -/
public theorem UniformPotential.thirdJet {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W)
    (m : ℕ) (x y w : X) :
    FieldJet (fun _ => 1) (fun p => sitePartial x (sitePartial y (sitePartial w (W p)))) m := by
  exact (hW.hessianJet (m + 1) y w).2 x

/-- A bounded Hessian gives a linear envelope on the drift. -/
private theorem UniformPotential.gradientBound {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W)
    (x : X) : FieldEnvelope (fun _ => 1) (fun p => sitePartial x (W p)) := by
  obtain ⟨C, hC, hb⟩ := hW.bounded 2 le_rfl
  obtain ⟨D, hD, hd⟩ := hW.origin
  refine ⟨D + Fintype.card X * C, 1, by positivity, fun p z => ?_⟩
  have hs := contDiff_sitePartial x (hW.smooth p)
  have he (v : X → ℝ) : ‖fderiv ℝ (sitePartial x (W p)) v‖ ≤ Fintype.card X * C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' w
    conv_lhs => arg 1; arg 2; rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    have hpart (j : X) : ‖sitePartial j (sitePartial x (W p)) v‖ ≤ C := by
      rw [← entry_one (W p) x, entry_succ (hW.smooth p)]
      exact (entry_le _ _).trans (hb p v)
    calc
      _ ≤ ∑ _j : X, ‖w‖ * C := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm w j) (hpart j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hn := (convex_univ : Convex ℝ (Set.univ : Set (X → ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hs.differentiable (by simp) t) (fun t _ => he t) (Set.mem_univ (0 : X → ℝ))
    (Set.mem_univ z)
  have h₀ : ‖sitePartial x (W p) 0‖ ≤ D := hd p x
  simp only [sub_zero] at hn
  simp only [pow_one]
  calc
    _ ≤ ‖sitePartial x (W p) z - sitePartial x (W p) 0‖ + ‖sitePartial x (W p) 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (Fintype.card X * C) * ‖z‖ + D := add_le_add hn h₀
    _ ≤ _ := by nlinarith only [mul_nonneg hD (norm_nonneg z),
      mul_nonneg (Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ _) hC]

public theorem UniformPotential.gradientJet {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W)
    (m : ℕ) (x : X) :
    FieldJet (fun _ => 1) (fun p => sitePartial x (W p)) m := by
  cases m with
  | zero => exact hW.gradientBound x
  | succ m => exact ⟨hW.gradientBound x, fun y => hW.hessianJet m y x⟩

end Phi44.Proofs.SmoothContCont
