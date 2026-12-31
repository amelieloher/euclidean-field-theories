module

public import SigmaModel.Proofs.Pin.UncutLocal.Source
public import SigmaModel.Proofs.Lift.Gluing.Translation

/-! Permutation covariance of the physical sources and vector inverse, L4517–L4522. -/

public section

open scoped Matrix
namespace SigmaModel.PinUncutLocal

open LiftGluingTools MeasureTheory

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev labelPerm (e : Equiv.Perm X) (n : ℕ) : Equiv.Perm (LiftLabel X n) :=
  e.prodCongr (Equiv.refl _)

@[expose] def sourcePerm (p : Equiv.Perm Y) : PinSource Y n → PinSource Y n
  | .inl a => .inl (labelPerm p n a)
  | .inr (a,b) => .inr (labelPerm p n a, labelPerm p n b)

omit [Fintype X] [Fintype Y] in
theorem basis_reindex {G : Type} (p : Equiv.Perm G) (a : LiftLabel G n) :
    pinBasis a = pinBasis (labelPerm p n a) ∘ labelPerm p n := by
  classical
  funext i
  change pinBasis a i = pinBasis (labelPerm p n a) (labelPerm p n i)
  simp only [pinBasis, Pi.single_apply, Equiv.apply_eq_iff_eq]
  split <;> simp_all

omit [Fintype X] [Fintype Y] in
theorem generator_reindex {G : Type} (p : Equiv.Perm G) (A : LiftLabel G n → ℝ) (x : G) :
    liftGenerator (A ∘ labelPerm p n) x = liftGenerator A (p x) := rfl

omit [Fintype X] [Fintype Y] in
theorem comm_reindex {G : Type} (p : Equiv.Perm G) (A B : LiftLabel G n → ℝ) :
    pinComm (A ∘ labelPerm p n) (B ∘ labelPerm p n) =
      pinComm A B ∘ labelPerm p n := rfl

omit [Fintype X] [Fintype Y] in
theorem vertical_reindex {G : Type} (p : Equiv.Perm G) (V : Config G n)
    (A : LiftLabel G n → ℝ) :
    pinVertical (V ∘ p) (A ∘ labelPerm p n) = pinVertical V A ∘ labelPerm p n := rfl

omit [Fintype X] [Fintype Y] in
theorem basisDeriv_reindex {G : Type} (p : Equiv.Perm G) (a : LiftLabel G n)
    (q : Config G n) (F K : Config G n → ℝ) (h : ∀ r, F (r ∘ p) = K r) :
    liftBasisDeriv a F (q ∘ p) = liftBasisDeriv (labelPerm p n a) K q := by
  apply basisDeriv_congr (c := 0)
  filter_upwards [] with t
  rw [siteCurve_reindex, h, add_zero]
  rfl

variable {U : LiftKernel X Y n} {e : Equiv.Perm X} {p : Equiv.Perm Y}

structure KernelRelabel (U : LiftKernel X Y n) (e : Equiv.Perm X) (p : Equiv.Perm Y) :
    Prop where
  entry : ∀ q V x a, U (q ∘ e) (V ∘ p) x a = U q V (labelPerm e n x) (labelPerm p n a)

namespace KernelRelabel

variable (h : KernelRelabel U e p)

include h in
omit [Fintype X] in
theorem mulVec (q : Config X n) (V : Config Y n) (A : LiftLabel Y n → ℝ) :
    U (q ∘ e) (V ∘ p) *ᵥ (A ∘ labelPerm p n) =
      (U q V *ᵥ A) ∘ labelPerm e n := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv (labelPerm p n) _ _ fun a => by rw [h.entry]

include h in
theorem along (q : Config X n) (V : Config Y n) (A : LiftLabel Y n → ℝ)
    (F K : Config X n → Config Y n → ℝ)
    (hF : ∀ r W, F (r ∘ e) (W ∘ p) = K r W) :
    liftAlong U (A ∘ labelPerm p n) F (q ∘ e) (V ∘ p) = liftAlong U A K q V := by
  unfold liftAlong
  rw [h.mulVec]
  congr 1
  · apply Fintype.sum_equiv (labelPerm e n)
    intro x
    rw [basisDeriv_reindex e x q _ _ fun r => hF r V]
    rfl
  · apply Fintype.sum_equiv (labelPerm p n)
    intro a
    rw [basisDeriv_reindex p a V _ _ fun W => hF q W]
    rfl

include h in
theorem bracket (q : Config X n) (V : Config Y n) (A B : LiftLabel Y n → ℝ)
    (x : LiftLabel X n) :
    pinBracket U (A ∘ labelPerm p n) (B ∘ labelPerm p n) (q ∘ e) (V ∘ p) x =
      pinBracket U A B q V (labelPerm e n x) := by
  unfold pinBracket
  rw [comm_reindex, h.mulVec, h.mulVec, h.mulVec, comm_reindex]
  rw [h.along q V A _ (fun r W => (U r W *ᵥ B) (labelPerm e n x))
    (fun r W => congrFun (h.mulVec r W B) x),
    h.along q V B _ (fun r W => (U r W *ᵥ A) (labelPerm e n x))
    (fun r W => congrFun (h.mulVec r W A) x)]
  rfl

include h in
theorem source (q : Config X n) (V : Config Y n) (S : PinSource Y n) :
    pinSource U (q ∘ e) (V ∘ p) S =
      pinSource U q V (sourcePerm p S) ∘ labelPerm e n := by
  rcases S with a | ⟨a,b⟩
  · simp only [pinSource, sourcePerm]
    rw [basis_reindex p a, vertical_reindex, h.mulVec]
  · simp only [pinSource, sourcePerm]
    rw [basis_reindex p a, basis_reindex p b]
    exact funext (h.bracket q V _ _)

end KernelRelabel

section Gaussian

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem gaussianG1_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ)
    (F : (J → ℝ) → J → ℝ) (z : J → ℝ) (i j : I) :
    Bg.gaussianG1 (P.submatrix e e) (m ∘ e)
      (fun x => F (x ∘ e.symm) ∘ e) (z ∘ e) i j = Bg.gaussianG1 P m F z (e i) (e j) := by
  unfold Bg.gaussianG1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  have h := ExpTranslation.gaussianCoords_reindex e.symm P
  simp only [Equiv.symm_symm] at h
  rw [← h]
  let A : (J → ℝ) ≃ᵐ (I → ℝ) :=
    { toFun := fun x => x ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp
      measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (e i)
      measurable_invFun := Measurable.of_eval fun j => measurable_pi_apply (e.symm j) }
  dsimp only
  congr 1
  change (∫ ζ, Bg.wedgeCoeffs ζ
    (F (Bg.gaussianAngle (m ∘ e) (z ∘ e) ζ θ ∘ e.symm) ∘ e) i j
      ∂(Bg.gaussianCoords 0 P).map A) = _
  rw [integral_map_equiv A]
  congr 1
  funext ζ
  have he : Bg.gaussianAngle (m ∘ e) (z ∘ e) (A ζ) θ ∘ e.symm =
      Bg.gaussianAngle m z ζ θ := by
    funext k
    simp [A, Bg.gaussianAngle, Function.comp_def]
  rw [he]
  rfl

theorem vectorStep_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ)
    (W : (J → ℝ) → ℝ) (F : (J → ℝ) → J → ℝ) :
    liftInverseVectorStep (P.submatrix e e) (m ∘ e) (fun x => W (x ∘ e.symm))
        (fun x => F (x ∘ e.symm) ∘ e) =
      fun x => liftInverseVectorStep P m W F (x ∘ e.symm) ∘ e := by
  funext x i
  let z : J → ℝ := x ∘ e.symm
  have he : x = z ∘ e := by funext j; simp [z]
  conv_lhs => rw [he]
  unfold liftInverseVectorStep
  simp_rw [coordDeriv_reindex, gaussianG1_reindex]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem vectorInverse_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ)
    (W : (J → ℝ) → ℝ) (F : (J → ℝ) → J → ℝ) (N : ℕ) (z : J → ℝ) (i j : I) :
    liftInverseVector (P.submatrix e e) (m ∘ e) (fun x => W (x ∘ e.symm))
        (fun x => F (x ∘ e.symm) ∘ e) N (z ∘ e) i j =
      liftInverseVector P m W F N z (e i) (e j) := by
  have h (k : ℕ) :
      (liftInverseVectorStep (P.submatrix e e) (m ∘ e) (fun x => W (x ∘ e.symm)))^[k]
          (fun x => F (x ∘ e.symm) ∘ e) =
        fun x => ((liftInverseVectorStep P m W)^[k] F) (x ∘ e.symm) ∘ e := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, vectorStep_reindex, Function.iterate_succ_apply']
  unfold liftInverseVector
  simp_rw [h, gaussianG1_reindex]

end Gaussian

end SigmaModel.PinUncutLocal

