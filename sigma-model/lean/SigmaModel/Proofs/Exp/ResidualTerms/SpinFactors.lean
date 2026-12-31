module

public import SigmaModel.Proofs.Exp.ResidualTerms.SpinJet

/-!
# Polynomial factors of the residual contractions (L1606, L1616)

The estimates for parent-spin chords, tangent coordinates and endpoint scalar
products use the constant-one factorial jet product rule.
-/

public section

namespace SigmaModel.ResidualWalks

open Bg ContinuousLinearMap

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem jet_const_vec (r : ℕ) (z : E) (a : V) :
    jetNorm r (fun _ : E => a) z = ‖a‖ := by
  unfold jetNorm jetNormOver
  rw [Finset.sum_eq_single 0]
  · simp [norm_iteratedFDeriv_zero]
  · intro k _ hk
    rw [iteratedFDeriv_const_of_ne hk]
    simp
  · simp

theorem jet_neg (r : ℕ) (f : E → V) (z : E) :
    jetNorm r (fun v => -f v) z = jetNorm r f z := by
  change jetNorm r (-f) z = jetNorm r f z
  unfold jetNorm jetNormOver
  simp_rw [iteratedFDeriv_neg_apply, norm_neg]

theorem jet_sub_le (r : ℕ) (f g : E → V) (z : E)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z) :
    jetNorm r (fun v => f v - g v) z ≤ jetNorm r f z + jetNorm r g z := by
  simpa only [sub_eq_add_neg, jet_neg] using JetNormAdd.proof r f (fun v => -g v) z hf hg.neg

private theorem inner_opNorm_le : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  simp only [innerSL_apply_apply, Real.norm_eq_abs]
  exact abs_real_inner_le_norm x y

private theorem smul_opNorm_le : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  simp [norm_smul]

theorem jet_inner_le (r : ℕ) (f g : E → V) (z : E)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z) :
    jetNorm r (fun v => inner ℝ (f v) (g v)) z ≤ jetNorm r f z * jetNorm r g z := by
  refine (JetNormBilinear.proof (innerSL ℝ) r f g z hf hg).trans ?_
  exact mul_le_of_le_one_left
    (mul_nonneg (JetNormNonneg.proof r f z) (JetNormNonneg.proof r g z)) inner_opNorm_le

theorem jet_smul_le (r : ℕ) (f : E → ℝ) (g : E → V) (z : E)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z) :
    jetNorm r (fun v => f v • g v) z ≤ jetNorm r f z * jetNorm r g z := by
  refine (JetNormBilinear.proof (lsmul ℝ ℝ) r f g z hf hg).trans ?_
  exact mul_le_of_le_one_left
    (mul_nonneg (JetNormNonneg.proof r f z) (JetNormNonneg.proof r g z)) smul_opNorm_le

theorem jet_tang_le {n : ℕ} (r : ℕ) (f g : E → Amb n) (z : E)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z) :
    jetNorm r (fun v => tang (f v) (g v)) z ≤
      (1 + jetNorm r f z ^ 2) * jetNorm r g z := by
  unfold tang
  have hi : ContDiffAt ℝ r (fun v => inner ℝ (f v) (g v)) z := ContDiffAt.inner ℝ hf hg
  refine (jet_sub_le r g (fun v => inner ℝ (f v) (g v) • f v) z hg (hi.smul hf)).trans ?_
  have h := (jet_smul_le r _ f z hi hf).trans
    (mul_le_mul_of_nonneg_right (jet_inner_le r f g z hf hg) (JetNormNonneg.proof r f z))
  exact (add_le_add_right h _).trans_eq (by ring)

variable {n m : ℕ} {G : Type}

theorem spin_jet (A : Fin m → G → Skew n) (V : Config G n) (x : G)
    (u : ℝ) (hu : 0 < u) (hw : u * (m + 1) ≤ 1)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (r : ℕ) :
    jetNorm r (fun z => (rotateSpins A z V x : Amb n)) 0 ≤ 1 + (r + 1 : ℕ) * (u * (m + 1)) := by
  let f := fun z => (rotateSpins A z V x : Amb n) - V x
  let g := fun _ : Fin m → ℝ => (V x : Amb n)
  have he : (fun z => (rotateSpins A z V x : Amb n)) = fun z => f z + g z := by
    funext z
    simp [f, g]
  rw [he]
  refine (JetNormAdd.proof r f g 0 ((spin_smooth A V x r).contDiffAt.sub contDiffAt_const)
    contDiffAt_const).trans ?_
  unfold g
  rw [jet_const_vec]
  have hv : ‖(V x : Amb n)‖ = 1 := by simp
  rw [hv]
  linarith [spin_displacement_jet A V x u hu hw hA r]

end SigmaModel.ResidualWalks
