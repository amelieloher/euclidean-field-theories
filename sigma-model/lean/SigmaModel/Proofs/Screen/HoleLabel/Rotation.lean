module

public import SigmaModel.Defs.Screen.Analytic
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Oper.Kernels.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotation classes in the proof of ScreenHoleLabelEnergy

L5871–L5886. Restriction and finite sums act on the rotation coefficients
before taking the minimal pair.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenHoleLabelEnergy

open FormCalc Bg

variable {ι κ : Type} [Fintype ι] {n : ℕ}

theorem plane_skew (a : Fin n × Fin n) :
    (planeGen a.1 a.2).transpose = -planeGen a.1 a.2 := by
  rw [planeGen, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

omit [Fintype ι] in
theorem continuous_rot (A : Matrix (Fin n) (Fin n) ℝ) (f : ι → ℝ) :
    Continuous (rotArr f (fun _ => A) : Config ι n → Idx ι n 1 → ℝ) := by
  apply continuous_pi
  intro I
  let x := (I 0).1
  have hq : Continuous fun q : Config ι n => (q x : Amb n) :=
    continuous_subtype_val.comp (continuous_apply x)
  have hA := (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp hq
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ (I 0).2).comp hA)

theorem continuous_arr {p : ℕ} {U : Config ι n → Idx ι n p → ℝ} (hU : Continuous U) :
    Continuous fun q => arr (U q) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun I => continuous_const.mul ((continuous_apply I).comp hU)

private theorem orthogonal_rot (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (u : Amb n) : ⟪u, Matrix.toEuclideanLin A u⟫_ℝ = 0 := by
  have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A) u u
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA, map_neg, LinearMap.neg_apply,
    inner_neg_right, real_inner_comm (Matrix.toEuclideanLin A u) u] at h
  rw [real_inner_comm (Matrix.toEuclideanLin A u) u]
  linarith

/-- The L² projection defining cls preserves the array of a skew rotation. -/
theorem rotation_class (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (f : ι → ℝ) :
    IsClass (cls ν (rotArr f fun _ => A)) (rotArr f fun _ => A) := by
  let W (q : Config ι n) (x : ι) := f x • Matrix.toEuclideanLin A (q x : Amb n)
  have hW : IsOneForm ν W := by
    constructor
    · intro x
      have hq : Continuous fun q : Config ι n => (q x : Amb n) :=
        continuous_subtype_val.comp (continuous_apply x)
      have hv := (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp hq
      have hc : Continuous fun q => W q x := (continuous_const_smul (f x)).comp hv
      exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro q x
      simp [W, real_inner_smul_right, orthogonal_rot A hA]
  change IsClass (oneCls ℝ ν W) (fun q => oneArr fun x i => W q x i)
  exact Bg.FormLinks.one_isClass hW

/-- Two fields whose coefficient arrays differ by a site multiplier have the same relation in L². -/
theorem rotation_multiplier (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (f g : ι → ℝ) :
    IsLabelMul (fun l => g (l 0)) (cls ν (rotArr f fun _ => A))
      (cls ν (rotArr (fun x => g x * f x) fun _ => A)) := by
  filter_upwards [rotation_class ν A hA f, rotation_class ν A hA (fun x => g x * f x)]
    with q hf hg
  intro I
  rw [hf, hg]
  simp [arr, labels, rotArr, oneArr, mul_assoc]

private theorem cls_add {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    {U V : Config ι n → Idx ι n 1 → ℝ} (hU : Continuous U) (hV : Continuous V) :
    cls ν (U + V) = cls ν U + cls ν V := by
  have hu : MemLp (fun q => arr (U q)) 2 ν := (continuous_arr hU).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv : MemLp (fun q => arr (V q)) 2 ν := (continuous_arr hV).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he : (fun q => arr ((U + V) q)) = (fun q => arr (U q)) + fun q => arr (V q) := by
    funext q
    apply PiLp.ext
    intro I
    simp [arr, mul_add]
  have hs : MemLp (fun q => arr ((U + V) q)) 2 ν := he ▸ hu.add hv
  simp only [cls, dite_eq_left hs, dite_eq_left hu, dite_eq_left hv]
  have hLp : hs.toLp _ = hu.toLp _ + hv.toLp _ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun he))
  rw [hLp, map_add]

private theorem cls_zero {ν : Measure (Config ι n)} :
    cls ν (0 : Config ι n → Idx ι n 1 → ℝ) = 0 := by
  have he : (fun q : Config ι n => arr (0 : Idx ι n 1 → ℝ)) = 0 := by
    funext q
    apply PiLp.ext
    simp [arr]
  simp [cls, he]

private theorem cls_sum {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (S : Finset κ) (U : κ → Config ι n → Idx ι n 1 → ℝ) (hU : ∀ k, Continuous (U k)) :
    cls ν (∑ k ∈ S, U k) = ∑ k ∈ S, cls ν (U k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cls_zero]
  | insert k S hk ih =>
    have hc : Continuous (∑ l ∈ S, U l) := by
      simpa only [Finset.sum_fn] using continuous_finsetSum S (fun l _ => hU l)
    rw [Finset.sum_insert hk, Finset.sum_insert hk, cls_add (hU k) hc, ih]

/-- The source on a disjoint union is the sum of the sources on its pieces. -/
theorem rotation_partition [DecidableEq ι] {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (β : ℝ) (s : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset κ) (D : κ → Finset ι) (T : Finset ι)
    (hD : ∀ x, x ∈ T ↔ ∃! k, k ∈ S ∧ x ∈ D k)
    (hDT : ∀ k ∈ S, D k ⊆ T) :
    screenRotation ν β s T A = ∑ k ∈ S, screenRotation ν β s (D k) A := by
  classical
  simp only [screenRotation]
  rw [← cls_sum _ _ (fun _ => continuous_rot _ _)]
  congr 1
  funext q I
  simp only [Finset.sum_apply, rotArr, oneArr]
  by_cases hx : (I 0).1 ∈ T
  · obtain ⟨k, ⟨hk, hxk⟩, hu⟩ := (hD _).mp hx
    rw [ite_eq_left hx, Finset.sum_eq_single_of_mem k hk]
    · rw [ite_eq_left hxk]
    · intro j hj hne
      rw [ite_eq_right (fun hjx => hne (hu j ⟨hj, hjx⟩)), zero_mul]
  · rw [ite_eq_right hx, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [ite_eq_right (fun hkx => hx (hDT k hk hkx)), zero_mul]

end SigmaModel.ScreenHoleLabelEnergy
