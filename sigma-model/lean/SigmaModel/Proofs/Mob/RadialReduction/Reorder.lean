module

public import SigmaModel.Proofs.Mob.RadialReduction.TestAlgebra
public import SigmaModel.Proofs.Mob.RadialReduction.Slots
public import SigmaModel.Proofs.Mob.RadialReduction.GroupTelescope

/-! L5192–L5194 and L5237. Restore the original slot order after the final merger. -/

public section

namespace SigmaModel.MobRadialReduction

open Bg
open scoped ENNReal

noncomputable section

/-- The induced equivalence of coordinate labels for a permutation of slots. -/
def tupleIndexEquiv {n a b : ℕ} (e : Fin a ≃ Fin b) : (Fin a → Fin n) ≃ (Fin b → Fin n) where
  toFun J := J ∘ e.symm
  invFun J := J ∘ e
  left_inv J := by ext i; simp
  right_inv J := by ext i; simp

/-- Reordering is an isometry for the Euclidean tensor norm. -/
def tensorReorder {n a b : ℕ} (e : Fin a ≃ Fin b) :
    Tensor n a ≃ₗᵢ[ℝ] Tensor n b :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (tupleIndexEquiv e)

theorem tensorReorder_apply {n a b : ℕ} (e : Fin a ≃ Fin b)
    (v : Tensor n a) (J : Fin b → Fin n) :
    tensorReorder e v J = v (J ∘ e) := by rfl

private theorem rotate_apply {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : Tensor n l) (J : Fin l → Fin n) :
    tensorRot g v J = ∑ K, v K * ∏ i, g (EuclideanSpace.single (K i) 1) (J i) := rfl

/-- Slot reordering commutes with rotation. -/
theorem tensorReorder_rotate {n a b : ℕ} (e : Fin a ≃ Fin b)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Tensor n a) :
    tensorReorder e (tensorRot g v) = tensorRot g (tensorReorder e v) := by
  ext J
  simp only [tensorReorder_apply,rotate_apply]
  refine Fintype.sum_equiv (tupleIndexEquiv e) _ _ fun K => ?_
  have h : ((tupleIndexEquiv e) K) ∘ e = K := (tupleIndexEquiv e).left_inv K
  rw [h]
  congr 1
  rw [← e.prod_comp (fun i => g (EuclideanSpace.single ((tupleIndexEquiv e) K i) 1) (J i))]
  simp [tupleIndexEquiv,Function.comp_apply]

/-- Reorder a local test, preserving all of its local bounds. -/
def LocalTest.reorder {S : Type} [Fintype S] [DecidableEq S]
    {n a b : ℕ} {A B : ℝ} (F : LocalTest S n a A B) (e : Fin a ≃ Fin b) :
    LocalTest S n b A B where
  test q := tensorReorder e (F.test q)
  smooth := by
    obtain ⟨U,hU,hF,hq⟩ := F.smooth
    exact ⟨U,hU,(tensorReorder (n := n) e).toContinuousLinearEquiv.contDiff.comp_contDiffOn hF,hq⟩
  equivariant g q := by
    change tensorReorder e (F.test (ambientConfig (rotConfig g q))) =
      tensorRot g (tensorReorder e (F.test (ambientConfig q)))
    rw [F.equivariant,tensorReorder_rotate]
  bound q := by rw [LinearIsometryEquiv.norm_map]; exact F.bound q
  derivative q y := by
    let R := tensorReorder (n := n) e
    have hd : fderiv ℝ (fun q => R (F.test q)) (ambientConfig q) =
        R.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ F.test (ambientConfig q)) :=
      (R.toContinuousLinearEquiv.hasFDerivAt.comp _
        (SpinGrouped.cOne_diff F.smooth q).hasFDerivAt).fderiv
    change spinSiteDeriv (fun q => R (F.test q)) q y ≤ _
    unfold spinSiteDeriv
    simp_rw [hd,ContinuousLinearMap.comp_apply]
    change (⨆ v, ⨆ (_ : ‖v‖ ≤ 1), ⨆ (_ : inner ℝ (q y : Amb n) v = 0),
      ENNReal.ofReal ‖R ((fderiv ℝ F.test (ambientConfig q)) (Pi.single y v))‖) ≤ _
    simp only [LinearIsometryEquiv.norm_map]
    exact F.derivative q y

theorem LocalTest.reorder_read {S : Type} [Fintype S] [DecidableEq S]
    {n a b : ℕ} {A B : ℝ} (F : LocalTest S n a A B) (e : Fin a ≃ Fin b)
    (q : S → Amb n) (J : Fin b → Fin n) :
    (F.reorder e).test q J = F.test q (J ∘ e) := by
  exact tensorReorder_apply e (F.test q) J

theorem change_local_window {S S' : Finset Lattice} {n l : ℕ} {B B' : ℝ}
    (hS : S = S') (hB : B = B') (F : LocalTest S n l 1 B) :
    ∃ G : LocalTest S' n l 1 B', ∀ (q : Lattice → Amb n),
      G.test (fun y => q y.1) = F.test (fun y => q y.1) := by
  subst S' B'
  exact ⟨F,fun _ => rfl⟩

/-- Restore the original tensor order when every centre has merged into one. -/
theorem finish_group_state {d n r : ℕ} {B : ℝ} (hd : 0 < d)
    {o : Fin d → Lattice}
    (F : GroupState (Finset.univ : Finset (Fin d)) o r n B) (y : Lattice)
    (ho : ∀ i, o i = y) :
    ∃ G : LocalTest (spinWindow y (24^d*r)) n d 1 ((d:ℝ)*B),
      ∀ q J, groupProduct F q J = G.test (fun z => q z.1) J := by
  classical
  have hs : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  obtain ⟨C,hC,hcentre,hA,hread⟩ := end_state hs F y (fun i _ => ho i)
  have hcard : C.1.card = d := by rw [hC]; simp
  let e : Fin C.1.card ≃ Fin d := Equiv.ofBijective
    (fun i => (slotEnum C.1 i).1) ⟨
      fun a b h => (slotEnum C.1).injective (Subtype.ext h),
      fun x => by
        have hx : x ∈ C.1 := by rw [hC]; simp
        exact ⟨(slotEnum C.1).symm ⟨x,hx⟩,by simp⟩⟩
  have hS : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) =
      spinWindow y (24^d*r) := by rw [hcentre,groupRadius_one,hcard]
  have hB : (C.1.card:ℝ)*B = (d:ℝ)*B := by rw [hcard]
  obtain ⟨G,hG⟩ := change_local_window hS hB ((F.1.2 C).reorder e)
  refine ⟨G,fun q J => ?_⟩
  rw [hread,hG,LocalTest.reorder_read]
  rfl

end

end SigmaModel.MobRadialReduction
