module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Proofs.Lift.Gluing.Derivative

/-! Support and argument dependence of the physical pin sources, L4400–L4405,
L4502 and L4517. -/

public section

open scoped Matrix
namespace SigmaModel.PinUncutLocal

open LiftGluingTools Filter

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

structure ColumnPatch (U : LiftKernel X Y n) (a : LiftLabel Y n)
    (A : Set X) (B : Set Y) : Prop where
  support : ∀ q V x, x.1 ∉ A → U q V x a = 0
  agree : ∀ q q' V V', Set.EqOn q q' A → Set.EqOn V V' B →
    ∀ x, U q V x a = U q' V' x a

omit [Fintype X] in
theorem basis_mulVec (M : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ)
    (a : LiftLabel Y n) (x : LiftLabel X n) :
    (M *ᵥ pinBasis a) x = M x a := by
  classical
  simp [Matrix.mulVec, dotProduct, pinBasis, Pi.single_apply, mul_ite]

omit [Fintype X] [Fintype Y] in
theorem generator_basis_off {G : Type} (a : LiftLabel G n) (x : G) (hx : x ≠ a.1) :
    liftGenerator (pinBasis a) x = 0 := by
  classical
  unfold liftGenerator
  apply Finset.sum_eq_zero
  intro τ _
  have he : (x, τ) ≠ a := fun h => hx (congrArg Prod.fst h)
  simp only [pinBasis, Pi.single_apply, ite_eq_right he]
  exact zero_smul ℝ (Bg.planeGenerator τ)

omit [Fintype X] [Fintype Y] in
theorem planeCoord_zero (τ : Bg.RotPlane n) : liftPlaneCoord τ 0 = 0 := by
  simp [liftPlaneCoord, Bg.spinMatrix]

omit [Fintype X] [Fintype Y] in
theorem comm_zero_left {G : Type} (A B : LiftLabel G n → ℝ) (x : LiftLabel G n)
    (h : ∀ τ, A (x.1, τ) = 0) : pinComm A B x = 0 := by
  have he : liftGenerator A x.1 = 0 := by
    unfold liftGenerator
    apply Finset.sum_eq_zero
    intro τ _
    rw [h]
    exact zero_smul ℝ (Bg.planeGenerator τ)
  simp [pinComm, he, planeCoord_zero]

omit [Fintype X] [Fintype Y] in
theorem comm_zero_right {G : Type} (A B : LiftLabel G n → ℝ) (x : LiftLabel G n)
    (h : ∀ τ, B (x.1, τ) = 0) : pinComm A B x = 0 := by
  have he : liftGenerator B x.1 = 0 := by
    unfold liftGenerator
    apply Finset.sum_eq_zero
    intro τ _
    rw [h]
    exact zero_smul ℝ (Bg.planeGenerator τ)
  simp [pinComm, he, planeCoord_zero]

omit [Fintype X] [Fintype Y] in
theorem vertical_basis_off {G : Type} (V : Config G n) (a x : LiftLabel G n)
    (hx : x.1 ≠ a.1) : pinVertical V (pinBasis a) x = 0 := by
  rw [pinVertical, generator_basis_off a x.1 hx]
  have hz : Bg.spinMatrix (0 : Amb n →L[ℝ] Amb n) = 0 := by
    ext i j
    simp [Bg.spinMatrix]
  simp [hz, FormCalc.verticalPart, FormCalc.horizontalPart]

omit [Fintype X] [Fintype Y] in
theorem vertical_basis_eq {G : Type} (V V' : Config G n) (a x : LiftLabel G n)
    (h : V a.1 = V' a.1) :
    pinVertical V (pinBasis a) x = pinVertical V' (pinBasis a) x := by
  by_cases hx : x.1 = a.1
  · simp [pinVertical, hx, h]
  · rw [vertical_basis_off V a x hx, vertical_basis_off V' a x hx]

namespace ColumnPatch

variable {U : LiftKernel X Y n} {a : LiftLabel Y n} {A : Set X} {B : Set Y}
    (h : ColumnPatch U a A B)

include h in
omit [Fintype X] [Fintype Y] in
theorem mono {A' : Set X} {B' : Set Y} (hA : A ⊆ A') (hB : B ⊆ B') :
    ColumnPatch U a A' B' :=
  ⟨fun q V x hx => h.support q V x (fun he => hx (hA he)),
    fun q q' V V' hq hV => h.agree q q' V V' (hq.mono hA) (hV.mono hB)⟩

include h in
omit [Fintype X] [Fintype Y] in
theorem derivative_left (q q' : Config X n) (V V' : Config Y n)
    (hq : Set.EqOn q q' A) (hV : Set.EqOn V V' B) (x i : LiftLabel X n) :
    liftBasisDeriv i (fun r => U r V x a) q =
      liftBasisDeriv i (fun r => U r V' x a) q' := by
  classical
  apply basisDeriv_congr (c := 0)
  filter_upwards [] with t
  rw [add_zero]
  apply h.agree _ _ _ _ _ hV
  intro y hy
  apply Subtype.ext
  rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew i.2),
    LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew i.2), hq hy]
  split <;> rename_i he
  · rw [hq (he ▸ hy)]
  · rfl

include h in
omit [Fintype X] [Fintype Y] in
theorem derivative_right (q q' : Config X n) (V V' : Config Y n)
    (hq : Set.EqOn q q' A) (hV : Set.EqOn V V' B) (x : LiftLabel X n)
    (i : LiftLabel Y n) :
    liftBasisDeriv i (fun r => U q r x a) V =
      liftBasisDeriv i (fun r => U q' r x a) V' := by
  classical
  apply basisDeriv_congr (c := 0)
  filter_upwards [] with t
  rw [add_zero]
  apply h.agree _ _ _ _ hq
  intro y hy
  apply Subtype.ext
  rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew i.2),
    LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew i.2), hV hy]
  split <;> rename_i he
  · rw [hV (he ▸ hy)]
  · rfl

private theorem basisDeriv_zero {G : Type} (i : LiftLabel G n) (v : Config G n)
    (F : Config G n → ℝ) (c : ℝ)
    (he : ∀ t, F (LocScore.siteCurve i.1 (Bg.planeGenerator i.2) v t) = c) :
    liftBasisDeriv i F v = 0 := by
  have h := basisDeriv_congr i i v v F (fun _ => 0) c
    (Filter.Eventually.of_forall fun t => by simpa using he t)
  rw [h]
  simp [liftBasisDeriv, locWordDeriv]

include h in
omit [Fintype X] [Fintype Y] in
theorem derivative_left_zero (q : Config X n) (V : Config Y n) (x i : LiftLabel X n)
    (hi : i.1 ∉ A ∨ x.1 ∉ A) :
    liftBasisDeriv i (fun r => U r V x a) q = 0 := by
  classical
  rcases hi with hi | hx
  · apply basisDeriv_zero i q _ (U q V x a)
    intro t
    apply h.agree _ _ _ _ _ (Set.eqOn_refl _ _)
    intro y hy
    apply Subtype.ext
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew i.2),
      ite_eq_right (show y ≠ i.1 from fun he => hi (he ▸ hy))]
  · exact basisDeriv_zero i q _ 0 fun t => h.support _ _ _ hx

include h in
omit [Fintype X] [Fintype Y] in
theorem derivative_right_zero (q : Config X n) (V : Config Y n) (x : LiftLabel X n)
    (i : LiftLabel Y n) (hi : i.1 ∉ B ∨ x.1 ∉ A) :
    liftBasisDeriv i (fun r => U q r x a) V = 0 := by
  classical
  rcases hi with hi | hx
  · apply basisDeriv_zero i V _ (U q V x a)
    intro t
    apply h.agree _ _ _ _ (Set.eqOn_refl _ _)
    intro y hy
    apply Subtype.ext
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew i.2),
      ite_eq_right (show y ≠ i.1 from fun he => hi (he ▸ hy))]
  · exact basisDeriv_zero i V _ 0 fun t => h.support _ _ _ hx

end ColumnPatch

omit [Fintype X] [Fintype Y] in
theorem comm_basis_off {G : Type} (a b x : LiftLabel G n)
    (hx : x.1 ≠ a.1 ∨ x.1 ≠ b.1) : pinComm (pinBasis a) (pinBasis b) x = 0 := by
  rcases hx with h | h
  · simp [pinComm, generator_basis_off a x.1 h, planeCoord_zero]
  · simp [pinComm, generator_basis_off b x.1 h, planeCoord_zero]

theorem along_basis (U : LiftKernel X Y n) (a b : LiftLabel Y n)
    (q : Config X n) (V : Config Y n) (x : LiftLabel X n) :
    liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) x) q V =
      (∑ i, U q V i a * liftBasisDeriv i (fun r => U r V x b) q) +
        liftBasisDeriv a (fun W => U q W x b) V := by
  classical
  unfold liftAlong
  simp_rw [basis_mulVec]
  simp [pinBasis, Pi.single_apply, ite_mul]

theorem bracket_formula (U : LiftKernel X Y n) (a b : LiftLabel Y n)
    (q : Config X n) (V : Config Y n) (x : LiftLabel X n) :
    pinBracket U (pinBasis a) (pinBasis b) q V x =
      (U q V *ᵥ pinComm (pinBasis a) (pinBasis b)) x -
      pinComm (fun i => U q V i a) (fun i => U q V i b) x +
      ((∑ i, U q V i a * liftBasisDeriv i (fun r => U r V x b) q) +
        liftBasisDeriv a (fun W => U q W x b) V) -
      ((∑ i, U q V i b * liftBasisDeriv i (fun r => U r V x a) q) +
        liftBasisDeriv b (fun W => U q W x a) V) := by
  unfold pinBracket
  rw [along_basis, along_basis]
  have he (a : LiftLabel Y n) : U q V *ᵥ pinBasis a = fun i => U q V i a :=
    funext (basis_mulVec (U q V) a)
  rw [he a, he b]

variable {U : LiftKernel X Y n} {A : Set X} {B : Set Y}

/-- Support and dependence of a one-pole vertical source. -/
theorem vertical_source_patch (a : LiftLabel Y n) (ha : a.1 ∈ B)
    (h : ∀ τ, ColumnPatch U (a.1, τ) A B) :
    (∀ q V x, x.1 ∉ A → pinSource U q V (.inl a) x = 0) ∧
    ∀ q q' V V', Set.EqOn q q' A → Set.EqOn V V' B →
      pinSource U q V (.inl a) = pinSource U q' V' (.inl a) := by
  constructor
  · intro q V x hx
    simp only [pinSource, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.1 = a.1
    · rw [show i = (a.1, i.2) from Prod.ext hi rfl, (h i.2).support q V x hx, zero_mul]
    · rw [vertical_basis_off V a i hi, mul_zero]
  · intro q q' V V' hq hV
    funext x
    simp only [pinSource, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change U q V x i * _ = U q' V' x i * _
    rw [vertical_basis_eq V V' a i (hV ha)]
    by_cases hi : i.1 = a.1
    · rw [show i = (a.1, i.2) from Prod.ext hi rfl, (h i.2).agree q q' V V' hq hV x]
    · rw [vertical_basis_off V' a i hi, mul_zero, mul_zero]

private theorem along_support (a b : LiftLabel Y n) (hb : ColumnPatch U b A B)
    (q : Config X n) (V : Config Y n) (x : LiftLabel X n) (hx : x.1 ∉ A) :
    liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) x) q V = 0 := by
  rw [along_basis, hb.derivative_right_zero q V x a (Or.inr hx), add_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [hb.derivative_left_zero q V x i (Or.inr hx), mul_zero]

private theorem along_agree (a b : LiftLabel Y n) (ha : ColumnPatch U a A B)
    (hb : ColumnPatch U b A B) (q q' : Config X n) (V V' : Config Y n)
    (hq : Set.EqOn q q' A) (hV : Set.EqOn V V' B) (x : LiftLabel X n) :
    liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) x) q V =
      liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) x) q' V' := by
  rw [along_basis, along_basis, hb.derivative_right q q' V V' hq hV x a]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ha.agree q q' V V' hq hV i, hb.derivative_left q q' V V' hq hV x i]

/-- The two-source bracket reads the union of the column patches. -/
theorem bracket_source_patch (a b : LiftLabel Y n)
    (ha : ∀ τ, ColumnPatch U (a.1, τ) A B)
    (hb : ∀ τ, ColumnPatch U (b.1, τ) A B) :
    (∀ q V x, x.1 ∉ A → pinSource U q V (.inr (a,b)) x = 0) ∧
    ∀ q q' V V', Set.EqOn q q' A → Set.EqOn V V' B →
      pinSource U q V (.inr (a,b)) = pinSource U q' V' (.inr (a,b)) := by
  have ha' : ColumnPatch U a A B := by simpa using ha a.2
  have hb' : ColumnPatch U b A B := by simpa using hb b.2
  constructor
  · intro q V x hx
    simp only [pinSource, pinBracket]
    rw [along_support a b hb' q V x hx, along_support b a ha' q V x hx]
    have he (a : LiftLabel Y n) : U q V *ᵥ pinBasis a = fun i => U q V i a :=
      funext (basis_mulVec (U q V) a)
    rw [he a, he b]
    rw [comm_zero_left _ _ _ (fun τ => ha'.support q V (x.1, τ) hx), sub_zero, add_zero, sub_zero]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.1 = a.1
    · rw [show i = (a.1, i.2) from Prod.ext hi rfl, (ha i.2).support q V x hx, zero_mul]
    · rw [comm_basis_off _ _ _ (Or.inl hi), mul_zero]
  · intro q q' V V' hq hV
    funext x
    change pinBracket U (pinBasis a) (pinBasis b) q V x =
      pinBracket U (pinBasis a) (pinBasis b) q' V' x
    unfold pinBracket
    rw [along_agree a b ha' hb' q q' V V' hq hV x,
      along_agree b a hb' ha' q q' V V' hq hV x]
    have he (q : Config X n) (V : Config Y n) (a : LiftLabel Y n) :
        U q V *ᵥ pinBasis a = fun i => U q V i a := funext (basis_mulVec (U q V) a)
    rw [he q V a, he q V b, he q' V' a, he q' V' b]
    have hea : (fun i => U q V i a) = fun i => U q' V' i a :=
      funext (ha'.agree q q' V V' hq hV)
    have heb : (fun i => U q V i b) = fun i => U q' V' i b :=
      funext (hb'.agree q q' V V' hq hV)
    rw [hea, heb]
    congr 3
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.1 = a.1
    · rw [show i = (a.1, i.2) from Prod.ext hi rfl, (ha i.2).agree q q' V V' hq hV x]
    · rw [comm_basis_off _ _ _ (Or.inl hi), mul_zero, mul_zero]

/-- The bracket is identically zero for disjoint input patches and mutually exterior outputs. -/
theorem bracket_disjoint (a b : LiftLabel Y n) {A' : Set X} {B' : Set Y}
    (ha : ColumnPatch U a A B) (hb : ColumnPatch U b A' B')
    (hAB : Disjoint A A') (haB : a.1 ∉ B') (hbB : b.1 ∉ B)
    (hne : a.1 ≠ b.1) (q : Config X n) (V : Config Y n) :
    pinSource U q V (.inr (a,b)) = 0 := by
  have hcomm : pinComm (pinBasis a) (pinBasis b) = 0 := by
    funext i
    by_cases hi : i.1 = a.1
    · exact comm_basis_off _ _ _ (Or.inr (hi ▸ hne))
    · exact comm_basis_off _ _ _ (Or.inl hi)
  funext x
  simp only [pinSource, Pi.zero_apply]
  rw [bracket_formula, hcomm, Matrix.mulVec_zero, Pi.zero_apply,
    ha.derivative_right_zero q V x b (Or.inl hbB),
    hb.derivative_right_zero q V x a (Or.inl haB), add_zero, add_zero]
  have hc : pinComm (fun i => U q V i a) (fun i => U q V i b) x = 0 := by
    by_cases hx : x.1 ∈ A
    · exact comm_zero_right _ _ _ fun τ => hb.support q V _ (fun hx' =>
        Set.disjoint_left.mp hAB hx hx')
    · exact comm_zero_left _ _ _ fun τ => ha.support q V _ hx
  have hs (a b : LiftLabel Y n) (A A' : Set X) (B B' : Set Y)
      (ha : ColumnPatch U a A B) (hb : ColumnPatch U b A' B')
      (hd : Disjoint A A') :
      (∑ i, U q V i a * liftBasisDeriv i (fun r => U r V x b) q) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.1 ∈ A
    · rw [hb.derivative_left_zero q V x i (Or.inl (fun hi' =>
        Set.disjoint_left.mp hd hi hi')), mul_zero]
    · rw [ha.support q V i hi, zero_mul]
  rw [hc, hs a b A A' B B' ha hb hAB, hs b a A' A B' B hb ha hAB.symm]
  simp

end SigmaModel.PinUncutLocal

