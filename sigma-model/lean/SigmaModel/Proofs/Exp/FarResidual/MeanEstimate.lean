module

public import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds
import SigmaModel.Proofs.Exp.FarResidual.FiniteAlgebra
public import SigmaModel.Defs.Obs.Tangent
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quantitative moving-projection and window comparison (FarResidual, L1390–L1395)
-/

public section

namespace SigmaModel.FarResidual

open LiftFlatProof ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

theorem point_weighted {I : Type*} (S : Finset I) (a : I → ℝ) (f : I → E → F)
    {B C : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ S, a i ≠ 0 → PointJets 8 x B (f i))
    (hC : ∑ i ∈ S, |a i| ≤ C) :
    PointJets 8 x (C * B) (fun z => ∑ i ∈ S, a i • f i z) := by
  classical
  let S' := S.filter fun i => a i ≠ 0
  have hs := PointJets.finiteSum S' (fun i hi =>
    (hf i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).smul (a i))
  have hs' := hs.weaken (show ∑ i ∈ S', |a i| * B ≤ C * B by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => abs_nonneg _)).trans hC) hB)
  have he : (fun z => ∑ i ∈ S', a i • f i z) = fun z => ∑ i ∈ S, a i • f i z := by
    funext z
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hz : a i = 0 := by
      by_contra! hne
      exact hn (Finset.mem_filter.mpr ⟨hi, hne⟩)
    simp [hz]
  rwa [he] at hs'

theorem point_inner {n : ℕ} {f g : E → Amb n} {B C : ℝ}
    (hf : PointJets 8 x B f) (hg : PointJets 8 x C g) :
    PointJets 8 x (256 * B * C) (fun z => inner ℝ (f z) (g z)) := by
  have h := hf.bilinear hg (innerSL ℝ) (norm_innerSL_le ℝ)
  change PointJets 8 x ((2 : ℝ) ^ 8 * B * C) (fun z => inner ℝ (f z) (g z)) at h
  simpa only [show (2 : ℝ) ^ 8 = 256 by norm_num] using h

theorem point_smul {f : E → ℝ} {g : E → F} {B C : ℝ}
    (hf : PointJets 8 x B f) (hg : PointJets 8 x C g) :
    PointJets 8 x (256 * B * C) (fun z => f z • g z) := by
  have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun a => ?_
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖a • v‖ ≤ (1 * ‖a‖) * ‖v‖
    rw [norm_smul, one_mul]
  have h := hf.bilinear hg (lsmul ℝ ℝ) hL
  change PointJets 8 x ((2 : ℝ) ^ 8 * B * C) (fun z => f z • g z) at h
  simpa only [show (2 : ℝ) ^ 8 = 256 by norm_num] using h

theorem point_tang {n : ℕ} {e g : E → Amb n} {B C : ℝ}
    (he : PointJets 8 x B e) (hg : PointJets 8 x C g) :
    PointJets 8 x ((1 + 65536 * B ^ 2) * C) (fun z => tang (e z) (g z)) := by
  have h := hg.sub (point_smul (point_inner he hg) he)
  exact h.weaken (by ring_nf; exact le_rfl)

theorem point_tang_difference {n : ℕ} {e p g : E → Amb n} {A B C : ℝ}
    (he : PointJets 8 x A e) (hp : PointJets 8 x A p) (hg : PointJets 8 x B g)
    (hd : PointJets 8 x C (fun z => p z - e z)) :
    PointJets 8 x (131072 * A * B * C) (fun z => tang (p z) (g z) - tang (e z) (g z)) := by
  have h1 := point_smul (point_inner hd hg) hp
  have h2 := point_smul (point_inner he hg) hd
  have h := (h1.add h2).smul (-1)
  have heq : (fun z => (-1 : ℝ) • (inner ℝ (p z - e z) (g z) • p z +
        inner ℝ (e z) (g z) • (p z - e z))) =
      fun z => tang (p z) (g z) - tang (e z) (g z) := by
    funext z
    simp only [tang, inner_sub_left, sub_smul, smul_sub, neg_smul, one_smul]
    abel
  rw [heq] at h
  exact h.weaken (by rw [abs_neg, abs_one, one_mul]; ring_nf; exact le_rfl)

private theorem tangL_apply' {n : ℕ} (e v : Amb n) : tangL e v = tang e v := by
  simp [tangL, tang]

private theorem tang_sub' {n : ℕ} (e v w : Amb n) :
    tang e (v - w) = tang e v - tang e w := by
  simp only [← tangL_apply', map_sub]

private theorem tang_sum' {n : ℕ} {I : Type*} (S : Finset I) (e : Amb n) (v : I → Amb n) :
    tang e (∑ i ∈ S, v i) = ∑ i ∈ S, tang e (v i) := by
  simp only [← tangL_apply', map_sum]

private theorem tang_smul' {n : ℕ} (e v : Amb n) (a : ℝ) :
    tang e (a • v) = a • tang e v := by
  simp only [← tangL_apply', map_smul]

private theorem tang_idem' {n : ℕ} (e : Sph n) (v : Amb n) :
    tang (e : Amb n) (tang (e : Amb n) v) = tang (e : Amb n) v := by
  have hi : inner ℝ (e : Amb n) (tang (e : Amb n) v) = 0 := by
    simp [tang, inner_sub_right, inner_smul_right]
  change tang (e : Amb n) v - inner ℝ (e : Amb n) (tang (e : Amb n) v) •
    (e : Amb n) = _
  rw [hi, zero_smul, sub_zero]

open scoped Matrix

theorem finite_mean_comparison {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    {n : ℕ} (D : Matrix R I ℝ) (C : Matrix I I ℝ)
    (p : I → E → Sph n) (F : R → E → Amb n) (w : I → E → Amb n) (i : I)
    {A H K B ε δ η : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (_hK : 0 ≤ K)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (_hη : 0 ≤ η)
    (hp : ∀ y, PointJets 8 x A (fun z => (p y z : Amb n)))
    (hd : ∀ y, C i y ≠ 0 → PointJets 8 x δ (fun z => (p y z : Amb n) - p i z))
    (hw : ∀ y, PointJets 8 x B (w y))
    (hDrow : ∀ r, ∑ y, |D r y| ≤ H) (hDcol : ∀ y, ∑ r, |D r y| ≤ H)
    (hC : ∑ y, |C i y| ≤ K)
    (hdef : ∑ y, |(C * (Dᵀ * D) - (1 : Matrix I I ℝ)) i y| ≤ η)
    (hF : ∀ y, C i y ≠ 0 → ∀ r, D r y ≠ 0 →
      PointJets 8 x ε (fun z => F r z - ∑ j, D r j • w j z)) :
    PointJets 8 x ((1 + 65536 * A ^ 2) *
      (K * (131072 * A * (H * (H * B + ε)) * δ) + (K * (H * ε) + η * B)))
      (fun z => tangentMean D C (fun y => p y z) (fun r => F r z) i +
        tang (p i z : Amb n) (w i z)) := by
  classical
  let g (y : I) (z : E) := ∑ r, D r y • F r z
  let Dw (r : R) (z : E) := ∑ j, D r j • w j z
  let g' (y : I) (z : E) := ∑ r, D r y • Dw r z
  have hg (y : I) (hy : C i y ≠ 0) : PointJets 8 x (H * (H * B + ε)) (g y) := by
    apply point_weighted Finset.univ _ _ (by positivity) _ (hDcol y)
    intro r _ hr
    have hDw : PointJets 8 x (H * B) (Dw r) :=
      point_weighted Finset.univ _ _ hB (fun j _ _ => hw j) (hDrow r)
    have h := hDw.add (hF y hy r hr)
    convert h using 1
    funext z
    dsimp [Dw]
    abel
  let U := fun z => ∑ y, C i y • tang (p y z : Amb n) (g y z)
  let V := fun z => ∑ y, C i y • g y z
  let W := fun z => ∑ y, C i y • g' y z
  have hproj : PointJets 8 x (K * (131072 * A * (H * (H * B + ε)) * δ))
      (fun z => U z - tang (p i z : Amb n) (V z)) := by
    have hb := point_weighted (Finset.univ : Finset I) (C i)
      (fun y z => tang (p y z : Amb n) (g y z) - tang (p i z : Amb n) (g y z))
      (by positivity) (fun y _ hy => point_tang_difference (hp i) (hp y) (hg y hy) (hd y hy))
      hC
    convert hb using 1
    funext z
    simp only [U, V, tang_sum', tang_smul', smul_sub, Finset.sum_sub_distrib]
  have hVW : PointJets 8 x (K * (H * ε)) (fun z => V z - W z) := by
    have h := point_weighted (Finset.univ : Finset I) (C i)
      (fun y z => ∑ r, D r y • (F r z - Dw r z)) (by positivity)
      (fun y _ hy => point_weighted Finset.univ _ _ hε (fun r _ hr => hF y hy r hr)
        (hDcol y)) hC
    convert h using 1
    funext z
    simp [V, W, g, g', smul_sub, Finset.sum_sub_distrib]
  have hWw : PointJets 8 x (η * B) (fun z => W z - w i z) := by
    have h := point_weighted (Finset.univ : Finset I)
      (fun y => (C * (Dᵀ * D) - (1 : Matrix I I ℝ)) i y)
      w hB (fun y _ _ => hw y) hdef
    convert h using 1
    funext z
    exact window_defect_action D C (fun y => w y z) i
  have hVw := hVW.add hWw
  have hVw' : PointJets 8 x (K * (H * ε) + η * B) (fun z => V z - w i z) := by
    convert hVw using 1
    funext z
    abel
  have h₁ := point_tang (hp i) hproj
  have h₂ := point_tang (hp i) hVw'
  have h := (h₁.add h₂).smul (-1)
  have he : (fun z => (-1 : ℝ) •
      (tang (p i z : Amb n) (U z - tang (p i z : Amb n) (V z)) +
        tang (p i z : Amb n) (V z - w i z))) =
      fun z => tangentMean D C (fun y => p y z) (fun r => F r z) i +
        tang (p i z : Amb n) (w i z) := by
    funext z
    simp only [tang_sub', tang_idem', tangentMean, U, g, neg_smul, one_smul]
    abel
  rw [he] at h
  exact h.weaken (by rw [abs_neg, abs_one, one_mul]; ring_nf; exact le_rfl)

end SigmaModel.FarResidual

