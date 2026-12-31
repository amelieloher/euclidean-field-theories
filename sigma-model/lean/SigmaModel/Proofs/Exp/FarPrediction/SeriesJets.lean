module

public import SigmaModel.Proofs.Exp.FarPrediction.KernelAction
public import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Jets of an absolutely summable kernel action in `FarPrediction` (L1385–L1395). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof ObsFold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I J : Type}

theorem act_jet {A : I → J → ℝ} (x : I) (hA : Summable fun j => ‖A x j‖)
    {f : J → E → F} {B D R : ℝ} {z : E}
    (hf : ∀ j, ContDiff ℝ 8 (f j))
    (hg : ∀ j v k, k ≤ 8 → ‖iteratedFDeriv ℝ k (f j) v‖ ≤ D)
    (hB : 0 ≤ B) (hb : ∀ j k, k ≤ 8 → ‖iteratedFDeriv ℝ k (f j) z‖ ≤ B)
    (hR : (∑' j, ‖A x j‖) ≤ R) :
    PointJets 8 z (R * B) (fun v => act A (fun j => f j v) x) := by
  let g (j : J) (v : E) := A x j • f j v
  have hgs (j : J) : ContDiff ℝ 8 (g j) := (hf j).const_smul _
  have hg' (k : ℕ) (j : J) (v : E) (hk : (k : ℕ∞) ≤ 8) :
      ‖iteratedFDeriv ℝ k (g j) v‖ ≤ ‖A x j‖ * D := by
    have hk' : k ≤ 8 := by exact_mod_cast hk
    rw [show g j = A x j • f j from rfl,
      iteratedFDeriv_const_smul_apply ((hf j).contDiffAt.of_le (by exact_mod_cast hk')), norm_smul]
    exact mul_le_mul_of_nonneg_left (hg j v k hk') (norm_nonneg _)
  have hs : Summable (fun j => ‖A x j‖ * D) := hA.mul_right D
  simp only [act]
  change PointJets 8 z (R * B) (fun v => ∑' j, g j v)
  refine ⟨(contDiff_tsum (v := fun _ j => ‖A x j‖ * D) hgs (fun _ _ => hs) hg').contDiffAt,
    fun k hk => ?_⟩
  have hk' : (k : ℕ∞) ≤ 8 := by exact_mod_cast hk
  rw [iteratedFDeriv_tsum_apply hgs (fun _ _ => hs) hg' hk']
  have hj (j : J) : ‖iteratedFDeriv ℝ k (g j) z‖ ≤ ‖A x j‖ * B := by
    rw [show g j = A x j • f j from rfl,
      iteratedFDeriv_const_smul_apply ((hf j).contDiffAt.of_le (by exact_mod_cast hk)), norm_smul]
    exact mul_le_mul_of_nonneg_left (hb j k hk) (norm_nonneg _)
  have hsum := (hA.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hj
  refine (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hj (hA.mul_right B)).trans ?_)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hR hB

/-- A family of smooth functions with a common global jet bound and a sharper bound at zero. -/
structure FieldJets (f : J → E → F) (D B : ℝ) : Prop where
  global : ∀ j z, PointJets 8 z D (f j)
  atZero : ∀ j, PointJets 8 0 B (f j)
  bound_nonneg : 0 ≤ B

namespace FieldJets

omit [CompleteSpace F] in
theorem sub {f g : J → E → F} {D B D' B' : ℝ}
    (hf : FieldJets f D B) (hg : FieldJets g D' B') :
    FieldJets (fun j z => f j z - g j z) (D + D') (B + B') :=
  ⟨fun j z => (hf.global j z).sub (hg.global j z),
    fun j => (hf.atZero j).sub (hg.atZero j), add_nonneg hf.bound_nonneg hg.bound_nonneg⟩

theorem map {f : J → E → F} {D B R : ℝ} (hf : FieldJets f D B)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (A : I → J → ℝ)
    (hA : ∀ x, Summable (fun j => ‖A x j‖) ∧ (∑' j, ‖A x j‖) ≤ R) :
    FieldJets (fun x z => act A (fun j => f j z) x) (R * D) (R * B) := by
  have hs (j : J) : ContDiff ℝ 8 (f j) :=
    contDiff_iff_contDiffAt.mpr fun z => (hf.global j z).smooth
  have hg (j : J) (z : E) (k : ℕ) (hk : k ≤ 8) := (hf.global j z).bound k hk
  exact ⟨fun x z => act_jet x (hA x).1 hs hg hD (fun j k hk => hg j z k hk) (hA x).2,
    fun x => act_jet x (hA x).1 hs hg hf.bound_nonneg
      (fun j k hk => (hf.atZero j).bound k hk) (hA x).2,
    mul_nonneg hR hf.bound_nonneg⟩

omit [CompleteSpace F] in
theorem congr {f g : J → E → F} {D B : ℝ} (hf : FieldJets f D B)
    (h : ∀ j z, f j z = g j z) : FieldJets g D B := by
  have he : f = g := funext fun j => funext (h j)
  simpa only [← he] using hf

end FieldJets

end SigmaModel.FarPrediction
