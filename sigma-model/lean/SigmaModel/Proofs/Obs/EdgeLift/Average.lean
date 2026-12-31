module

public import SigmaModel.Proofs.Obs.EdgeLift.Symmetry
public import SigmaModel.Proofs.Obs.EdgeLift.Geometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted bounds and kernel identities under square averaging (EdgeLift, L871, L6701)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open scoped Matrix

private def quarterEquiv : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun x := ![x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by ext i; fin_cases i <;> simp [quarterTurn]

private def swapEquiv : Lattice ≃ Lattice where
  toFun := swapAxes
  invFun := swapAxes
  left_inv := swapAxes_swapAxes
  right_inv := swapAxes_swapAxes

private theorem flip_twice (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> decide

private theorem flip_eq_iff (i j : Fin 2) : 1 - i = 1 - j ↔ i = j :=
  ⟨fun h => by simpa only [flip_twice] using congrArg (fun k : Fin 2 => 1 - k) h,
    congrArg (fun k => 1 - k)⟩

private def turnEdgeEquiv : EdgeOf Lattice ≃ EdgeOf Lattice where
  toFun := turnEdge
  invFun e := (quarterEquiv.symm (e.1 - shift (1 - e.2)), 1 - e.2)
  left_inv e := by
    rw [turnEdge_eq]
    simp [show ∀ x, quarterTurn x = quarterEquiv x from fun _ => rfl]
  right_inv e := by
    rw [turnEdge_eq]
    simp [show ∀ x, quarterTurn x = quarterEquiv x from fun _ => rfl]

private def swapEdgeEquiv : EdgeOf Lattice ≃ EdgeOf Lattice where
  toFun := swapEdge
  invFun := swapEdge
  left_inv e := by simp [swapEdge, swapAxes_swapAxes]
  right_inv e := by simp [swapEdge, swapAxes_swapAxes]

private theorem lower_signed_relabel {β β' : EdgeCoef} {c : ℝ}
    (E : EdgeOf Lattice ≃ EdgeOf Lattice) (s : EdgeOf Lattice → ℝ)
    (hs : ∀ e, s e ^ 2 = 1)
    (he : ∀ e f, edgeKer β' e f = s e * s f * edgeKer β (E e) (E f))
    (hβ : EdgeLower β c) : EdgeLower β' c := by
  intro S h
  let h' (e : EdgeOf Lattice) := s (E.symm e) * h (E.symm e)
  have h'val (e : EdgeOf Lattice) : h' (E e) = s e * h e := by simp [h']
  have H := hβ (S.map E.toEmbedding) h'
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, h'val, mul_pow, hs, one_mul] at H
  exact H.trans_eq (Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => by rw [he]; ring)

theorem lower_rotate {β : EdgeCoef} {c : ℝ} (h : EdgeLower β c) : EdgeLower (rotate β) c :=
  lower_signed_relabel turnEdgeEquiv (fun e => turnSign e.2)
    (fun e => by rcases e with ⟨_, i⟩; fin_cases i <;> norm_num [turnSign])
    (edgeKer_rotate β) h

theorem lower_swap {β : EdgeCoef} {c : ℝ} (h : EdgeLower β c) : EdgeLower β.swap c := by
  apply lower_signed_relabel swapEdgeEquiv (fun _ => 1) (by simp) _ h
  intro e f
  simp [edgeKer, swapEdgeEquiv, swapEdge, EdgeCoef.swap, swapAxes_sub]

theorem lower_adjoint {β : EdgeCoef} {c : ℝ} (h : EdgeLower β c) : EdgeLower (adjoint β) c := by
  intro S v
  refine (h S v).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  have he : edgeKer (adjoint β) e f = edgeKer β f e := by simp [edgeKer, adjoint, neg_sub]
  rw [he]
  ring

private def rotationShift (i j : Fin 2) : Lattice ≃ Lattice :=
  quarterEquiv.trans (Equiv.addRight (shift j - shift i))

private theorem rotationShift_apply (i j : Fin 2) (z : Lattice) :
    rotationShift i j z = quarterTurn z + shift j - shift i := by
  change quarterTurn z + (shift j - shift i) = _
  abel

private theorem euclNorm_quarter (z : Lattice) : euclNorm (quarterTurn z) = euclNorm z := by
  simp [euclNorm, quarterTurn, add_comm]

private theorem rotate_size_le (i j : Fin 2) (z : Lattice) :
    euclNorm z ≤ euclNorm (rotationShift i j z) + 2 := by
  have hs (i : Fin 2) : euclNorm (shift i) ≤ 1 := by
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [shift, euclNorm, unitStep]
  rw [← euclNorm_quarter z]
  calc
    _ = euclNorm (rotationShift i j z + (shift i - shift j)) := by
      rw [rotationShift_apply]
      congr 1
      abel
    _ ≤ euclNorm (rotationShift i j z) + euclNorm (shift i - shift j) := euclNorm_triangle _ _
    _ ≤ _ := by
      have h := euclNorm_triangle (shift i) (-shift j)
      rw [euclNorm_neg, ← sub_eq_add_neg] at h
      linarith [hs i, hs j]

private theorem dist_entry {β β' : EdgeCoef} {a t : ℝ} (h : β.DistLe β' a t)
    (i j : Fin 2) (S : Finset Lattice) :
    ∑ z ∈ S, Real.exp (a * euclNorm z) * |β z i j - β' z i j| ≤ t := by
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans (h S)
  have hcol : |β z i j - β' z i j| ≤ ∑ j', |β z i j' - β' z i j'| :=
    Finset.single_le_sum (f := fun j' => |β z i j' - β' z i j'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact hcol.trans (Finset.single_le_sum
    (f := fun i' => ∑ j', |β z i' j' - β' z i' j'|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

private theorem dist_transform {a t δ : ℝ} {β β' H H' : EdgeCoef} (ha : 0 ≤ a)
    (h : β.DistLe β' a t) (P Q : Fin 2 → Fin 2) (E : Fin 2 → Fin 2 → Lattice ≃ Lattice)
    (hd : ∀ i j z, euclNorm z ≤ euclNorm (E i j z) + δ)
    (he : ∀ i j z, |H z i j - H' z i j| = |β (E i j z) (P i) (Q j) - β' (E i j z) (P i) (Q j)|) :
    H.DistLe H' a (4 * Real.exp (a * δ) * t) := by
  intro S
  have hentry (i j : Fin 2) :
      ∑ z ∈ S, Real.exp (a * euclNorm z) * |H z i j - H' z i j| ≤ Real.exp (a * δ) * t := by
    calc
      _ ≤ ∑ z ∈ S, Real.exp (a * δ) *
          (Real.exp (a * euclNorm (E i j z)) *
            |β (E i j z) (P i) (Q j) - β' (E i j z) (P i) (Q j)|) := by
        apply Finset.sum_le_sum
        intro z _
        rw [he, ← mul_assoc, ← Real.exp_add, ← mul_add]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((hd i j z).trans_eq (add_comm _ _)) ha)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa only [Finset.sum_map, Equiv.toEmbedding_apply] using
          dist_entry h (P i) (Q j) (S.map (E i j).toEmbedding)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S)]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  linarith only [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]

theorem dist_rotate {a t : ℝ} {β β' : EdgeCoef} (ha : 0 ≤ a) (h : β.DistLe β' a t) :
    EdgeCoef.DistLe (rotate β) (rotate β') a (4 * Real.exp (a * 2) * t) := by
  apply dist_transform ha h (fun i => 1 - i) (fun i => 1 - i) rotationShift rotate_size_le
  intro i j z
  rw [rotate, rotate, ← mul_sub, abs_mul, abs_mul, rotationShift_apply]
  have he (k : Fin 2) : |turnSign k| = 1 := by fin_cases k <;> norm_num [turnSign]
  rw [he, he, one_mul, one_mul]

theorem dist_adjoint {a t : ℝ} {β β' : EdgeCoef} (h : β.DistLe β' a t) :
    EdgeCoef.DistLe (adjoint β) (adjoint β') a t := by
  intro S
  have hs := h (S.map (Equiv.neg Lattice).toEmbedding)
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Equiv.neg_apply, euclNorm_neg] at hs
  refine le_trans ?_ hs
  apply le_of_eq
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) Finset.sum_comm

theorem dist_swap {a t : ℝ} {β β' : EdgeCoef} (h : β.DistLe β' a t) :
    β.swap.DistLe β'.swap a t := by
  intro S
  have hs := h (S.map swapEquiv.toEmbedding)
  simpa [Finset.sum_map, swapEquiv, euclNorm_swap, EdgeCoef.swap, Fin.sum_univ_two,
    add_assoc, add_left_comm, add_comm] using hs

noncomputable def mean (β β' : EdgeCoef) (z : Lattice) (i j : Fin 2) : ℝ :=
  (β z i j + β' z i j) / 2

theorem dist_mean {a t u : ℝ} {A B C D : EdgeCoef} (h₁ : A.DistLe B a t)
    (h₂ : C.DistLe D a u) : EdgeCoef.DistLe (mean A C) (mean B D) a ((t + u) / 2) := by
  intro S
  have h (z : Lattice) (i j : Fin 2) :
      |mean A C z i j - mean B D z i j| ≤ (|A z i j - B z i j| + |C z i j - D z i j|) / 2 := by
    rw [show mean A C z i j - mean B D z i j =
      ((A z i j - B z i j) + (C z i j - D z i j)) / 2 by unfold mean; ring,
      abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  refine (Finset.sum_le_sum (fun z _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => h z i j) (Real.exp_pos _).le)).trans ?_
  simp only [← Finset.sum_div, ← mul_div_assoc, Finset.sum_add_distrib, mul_add]
  linarith only [h₁ S, h₂ S]

theorem lower_mean {A B : EdgeCoef} {c : ℝ} (h₁ : EdgeLower A c) (h₂ : EdgeLower B c) :
    EdgeLower (mean A B) c := by
  intro S h
  have he (e f : EdgeOf Lattice) :
      h e * edgeKer (mean A B) e f * h f =
        (h e * edgeKer A e f * h f + h e * edgeKer B e f * h f) / 2 := by
    simp only [edgeKer, mean]
    ring
  simp only [he, ← Finset.sum_div, Finset.sum_add_distrib]
  linarith only [h₁ S h, h₂ S h]

theorem form_mean (A B : EdgeCoef) (z : Lattice) :
    formOfEdge (mean A B) z = (formOfEdge A z + formOfEdge B z) / 2 := by
  let f (C : EdgeCoef) (i j : Fin 2) :=
    C (z + unitStep i - unitStep j) i j - C (z + unitStep i) i j -
      C (z - unitStep j) i j + C z i j
  have he (i j : Fin 2) : f (mean A B) i j = (f A i j + f B i j) / 2 := by
    simp only [f, mean]
    ring
  change (∑ i, ∑ j, f (mean A B) i j) = _
  simp only [he, ← Finset.sum_div, Finset.sum_add_distrib]
  rfl

def EdgeMass (β : EdgeCoef) : Prop :=
  ∀ i j, HasSum (fun z => β z i j) (if i = j then 1 else 0)

theorem mass_rotate {β : EdgeCoef} (h : EdgeMass β) : EdgeMass (rotate β) := by
  intro i j
  have hr := ((rotationShift i j).hasSum_iff.mpr (h (1 - i) (1 - j))).mul_left
    (turnSign i * turnSign j)
  have hsign : turnSign i * turnSign j * (if 1 - i = 1 - j then 1 else 0) =
      (if i = j then 1 else 0) := by
    by_cases he : i = j
    · subst j
      fin_cases i <;> norm_num [turnSign]
    · have he' := (flip_eq_iff i j).not.mpr he
      simp [he, he']
  rw [hsign] at hr
  simpa only [Function.comp_def, rotationShift_apply, rotate] using hr

theorem mass_adjoint {β : EdgeCoef} (h : EdgeMass β) : EdgeMass (adjoint β) := by
  intro i j
  simpa [adjoint, Function.comp_def, eq_comm] using (Equiv.neg Lattice).hasSum_iff.mpr (h j i)

theorem mass_swap {β : EdgeCoef} (h : EdgeMass β) : EdgeMass β.swap := by
  intro i j
  simpa only [EdgeCoef.swap, Function.comp_def, swapEquiv, Equiv.coe_fn_mk, flip_eq_iff] using
    swapEquiv.hasSum_iff.mpr (h (1 - i) (1 - j))

theorem mass_mean {A B : EdgeCoef} (h₁ : EdgeMass A) (h₂ : EdgeMass B) : EdgeMass (mean A B) := by
  intro i j
  have h := ((h₁ i j).add (h₂ i j)).div_const (2 : ℝ)
  simpa [mean] using h

theorem selfAdjoint_as_mean (β : EdgeCoef) : selfAdjointAverage β = mean β (adjoint β) := rfl

theorem rotate_as_mean (β : EdgeCoef) : rotateAverage β =
    mean (mean β (rotate β)) (mean (rotate (rotate β)) (rotate (rotate (rotate β)))) := by
  ext z i j
  unfold rotateAverage mean
  ring

theorem swap_mean (A B : EdgeCoef) : EdgeCoef.swap (mean A B) = mean A.swap B.swap := rfl

theorem mean_comm (A B : EdgeCoef) : mean A B = mean B A := by
  ext z i j
  simp [mean, add_comm]

theorem mean_self (A : EdgeCoef) : mean A A = A := by
  ext z i j
  simp [mean]

theorem rotate_mean (A B : EdgeCoef) : rotate (mean A B) = mean (rotate A) (rotate B) := by
  ext z i j
  unfold mean rotate
  ring

theorem adjoint_mean (A B : EdgeCoef) :
    adjoint (mean A B) = mean (adjoint A) (adjoint B) := rfl

theorem identity_rotate : rotate (edgeScalar 1) = edgeScalar 1 := by
  ext z i j
  by_cases hij : i = j
  · subst j
    have hzero : quarterTurn z = 0 ↔ z = 0 := by
      change quarterEquiv z = 0 ↔ _
      have he : quarterEquiv 0 = 0 := by decide
      conv_lhs => rw [← he, Equiv.apply_eq_iff_eq]
    have hsign : turnSign i * turnSign i = 1 := by fin_cases i <;> norm_num [turnSign]
    simp [rotate, edgeScalar, hzero, hsign]
  · simp [rotate, edgeScalar, hij]

theorem identity_adjoint : adjoint (edgeScalar 1) = edgeScalar 1 := by
  ext z i j
  simp [adjoint, edgeScalar, eq_comm]

theorem identity_swap : EdgeCoef.swap (edgeScalar 1) = edgeScalar 1 := by
  ext z i j
  simp [EdgeCoef.swap, edgeScalar, swapAxes_eq_zero]

theorem laplace_swap : (fun z => laplaceForm (swapAxes z)) = laplaceForm := by
  funext z
  simp [laplaceForm, swapAxes_eq_zero, stepNorm_swap]

end SigmaModel.ObsEdgeLift
