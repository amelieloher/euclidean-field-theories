module

public import SigmaModel.Defs.Pin.Local

/-! Local coefficient algebra for the first-index divergence and the physical source,
used in the good-patch comparison L4551–L4557. -/

public section

open scoped Matrix
namespace SigmaModel.PinGoodPatch

open Bg Classical

variable {G : Type} [Fintype G] {n : ℕ}

omit [Fintype G] in
/-- Inserting a unit rotation label gives the generator at that site alone. -/
theorem generator_basis (a : LiftLabel G n) (x : G) :
    liftGenerator (pinBasis a) x = if x = a.1 then planeGenerator a.2 else 0 := by
  classical
  unfold liftGenerator
  by_cases hx : x = a.1
  · subst x
    rw [ite_eq_left rfl, Finset.sum_eq_single a.2]
    · simp [pinBasis]
    · intro τ _ hτ
      have hne : (a.1, τ) ≠ a := fun h => hτ (congrArg Prod.snd h)
      rw [show pinBasis a (_, τ) = 0 from by simp [pinBasis, hne]]
      exact zero_smul ℝ (planeGenerator τ)
    · simp
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro τ _
    have hne : (x, τ) ≠ a := fun h => hx (congrArg Prod.fst h)
    rw [show pinBasis a (_, τ) = 0 from by simp [pinBasis, hne]]
    exact zero_smul ℝ (planeGenerator τ)

omit [Fintype G] in
/-- Matrix multiplication by a unit coefficient is the indicated column. -/
theorem mul_basis {H : Type} [Fintype H]
    (U : Matrix (LiftLabel G n) (LiftLabel H n) ℝ) (a : LiftLabel H n) :
    U *ᵥ pinBasis a = fun x => U x a := by
  classical
  unfold pinBasis
  funext x
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

omit [Fintype G] in
/-- A commutator of two unit rotations vanishes unless both rotations act at the read site. -/
theorem comm_basis (a b c : LiftLabel G n) :
    pinComm (pinBasis a) (pinBasis b) c =
      if c.1 = a.1 ∧ c.1 = b.1 then liftPlaneCoord c.2
        (planeGenerator a.2 * planeGenerator b.2 - planeGenerator b.2 * planeGenerator a.2)
      else 0 := by
  classical
  unfold pinComm
  rw [generator_basis, generator_basis]
  have hzero : liftPlaneCoord c.2 (0 : Amb n →L[ℝ] Amb n) = 0 := by
    simp [liftPlaneCoord, Bg.spinMatrix]
  by_cases ha : c.1 = a.1 <;> by_cases hb : c.1 = b.1
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩]
  · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right (fun h => hb h.2),
      mul_zero, zero_mul, sub_self, hzero]
  · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right (fun h => ha h.1),
      mul_zero, zero_mul, sub_self, hzero]
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (fun h => ha h.1),
      mul_zero, sub_self, hzero]

omit [Fintype G] in
theorem vertical_basis (q : Config G n) (a b : LiftLabel G n) :
    pinVertical q (pinBasis a) b =
      if b.1 = a.1 then
        FormCalc.verticalPart (q b.1) (Bg.spinMatrix (planeGenerator a.2)) b.2.1.2 b.2.1.1
      else 0 := by
  classical
  unfold pinVertical
  rw [generator_basis]
  by_cases h : b.1 = a.1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hzero : Bg.spinMatrix (0 : Amb n →L[ℝ] Amb n) = 0 := by ext; simp [Bg.spinMatrix]
    simp [hzero, FormCalc.verticalPart, FormCalc.horizontalPart]

/-- The algebraic commutator in the divergence uses only the diagonal site block. -/
theorem pinDiv_site (U : Config G n → ℝ)
    (C : Config G n → Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (q : Config G n)
    (x : G) (τ : RotPlane n) :
    pinDiv U C q (x, τ) = liftDiv U (fun r b => C r b (x, τ)) q +
      (∑ α : RotPlane n, ∑ β : RotPlane n, C q (x, α) (x, β) *
        liftPlaneCoord τ (planeGenerator α * planeGenerator β -
          planeGenerator β * planeGenerator α)) / 2 := by
  classical
  unfold pinDiv
  congr 2
  simp only [comm_basis, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- A finite sum with support in an injectively labelled set may be read on the labels. -/
theorem sum_on_labels {R I : Type} [Fintype I] [DecidableEq I] (S : Finset R) (f : R → I)
    (hf : Set.InjOn f (S : Set R)) (u : I → ℝ)
    (hu : ∀ x, x ∉ S.image f → u x = 0) : ∑ x, u x = ∑ r ∈ S, u (f r) := by
  rw [← Finset.sum_subset (Finset.subset_univ (S.image f)) (fun x _ => hu x),
    Finset.sum_image hf]

/-- The directional derivative with a single outgoing rotation has one outgoing term. -/
theorem along_basis {H : Type} [Fintype H] (U : LiftKernel G H n)
    (a b : LiftLabel H n) (c : LiftLabel G n) (q : Config G n) (V : Config H n) :
    liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) c) q V =
      (∑ x, U q V x a * liftBasisDeriv x (fun r => U r V c b) q) +
        liftBasisDeriv a (fun W => U q W c b) V := by
  classical
  unfold liftAlong
  simp_rw [mul_basis]
  congr 1
  unfold pinBasis
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

omit [Fintype G] in
/-- Vertical projection of a unit source contracts only one outgoing site. -/
theorem vertical_source {H : Type} [Fintype H] (U : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (V : Config H n) (a : LiftLabel H n) (x : LiftLabel G n) :
    (U *ᵥ pinVertical V (pinBasis a)) x =
      ∑ τ : RotPlane n, U x (a.1, τ) *
        FormCalc.verticalPart (V a.1) (Bg.spinMatrix (planeGenerator a.2)) τ.1.2 τ.1.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, vertical_basis, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

omit [Fintype G] in
/-- The outgoing commutator contracts only the common site of the two sources. -/
theorem comm_source {H : Type} [Fintype H] (U : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (a b : LiftLabel H n) (x : LiftLabel G n) :
    (U *ᵥ pinComm (pinBasis a) (pinBasis b)) x =
      if a.1 = b.1 then ∑ τ : RotPlane n, U x (a.1, τ) * liftPlaneCoord τ
        (planeGenerator a.2 * planeGenerator b.2 - planeGenerator b.2 * planeGenerator a.2)
      else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, comm_basis, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a.1 = b.1 <;> simp [h]
  · intro y _ hy
    simp [hy]
  · simp

end SigmaModel.PinGoodPatch




