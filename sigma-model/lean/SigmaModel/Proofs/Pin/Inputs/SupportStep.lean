module

public import SigmaModel.Proofs.Pin.Inputs.LocalAlgebra
public import SigmaModel.Proofs.Pin.Inputs.SmoothStep

/-! A step of the primitive recursion preserves the enlarged coefficient support
(L4587, L4604–L4618, L4699). -/

public section

namespace SigmaModel.PinInputs

open scoped Matrix
open Classical
noncomputable section

variable {n : ℕ} {I Y : Type} [Fintype I] [Fintype Y]

omit [Fintype I] in
private theorem generator_zero {A : LiftLabel I n → ℝ} {x : I}
    (h : ∀ τ, A (x,τ) = 0) : liftGenerator A x = 0 := by
  unfold liftGenerator
  exact Finset.sum_eq_zero fun τ _ => by rw [h τ]; exact zero_smul ℝ (Bg.planeGenerator τ)

omit [Fintype I] in
private theorem comm_zero {A B : LiftLabel I n → ℝ} {a : LiftLabel I n}
    (h : (∀ τ, A (a.1,τ) = 0) ∨ (∀ τ, B (a.1,τ) = 0)) : pinComm A B a = 0 := by
  unfold pinComm liftPlaneCoord Bg.spinMatrix
  rcases h with h | h <;> simp [generator_zero h]

omit [Fintype I] in
private theorem basis_zero {a b : LiftLabel I n} (h : a.1 ≠ b.1) :
    pinBasis a b = 0 := by
  unfold pinBasis
  have he : b ≠ a := fun e => h (congrArg Prod.fst e.symm)
  simp [he]

omit [Fintype I] in
private theorem basisDeriv_zero (a : LiftLabel I n) (q : Config I n) :
    liftBasisDeriv a (fun _ => 0) q = 0 := by
  simp [liftBasisDeriv, locWordDeriv]

omit [Fintype I] in
theorem vertical_support (q : Config I n) {S : Set I} {A : LiftLabel I n → ℝ}
    (h : PinOneSupport S A) : PinOneSupport S (pinVertical q A) := by
  intro a ha
  have hz := generator_zero (fun τ => h (a.1,τ) ha)
  simp [pinVertical, hz, Bg.spinMatrix, FormCalc.verticalPart, FormCalc.horizontalPart,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec]

omit [Fintype I] in
theorem mulVec_support {U : Matrix (LiftLabel I n) (LiftLabel Y n) ℝ}
    {A : LiftLabel Y n → ℝ} {S : Set I} {T : Set Y}
    (hu : ∀ a b, a.1 ∉ S → b.1 ∈ T → U a b = 0) (hA : PinOneSupport T A) :
    PinOneSupport S (U *ᵥ A) := by
  intro a ha
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro b _
  change U a b * A b = 0
  by_cases hb : b.1 ∈ T
  · rw [hu a b ha hb, zero_mul]
  · rw [hA b hb, mul_zero]

omit [Fintype I] in
theorem liftTensor_support {U : Matrix (LiftLabel I n) (LiftLabel Y n) ℝ}
    {C : Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ} {S : Set I} {T : Set Y}
    (hu : ∀ a b, a.1 ∉ S → b.1 ∈ T → U a b = 0) (hC : PinTwoSupport T C) :
    PinTwoSupport S (liftTensor U C) := by
  intro a b hab
  simp only [liftTensor, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z.1 ∈ T
  · by_cases hy : y.1 ∈ T
    · rcases hab with ha | hb
      · rw [hu a z ha hz, zero_mul, zero_mul]
      · rw [hu b y hb hy, mul_zero]
    · rw [hC z y (Or.inr hy), mul_zero, zero_mul]
  · rw [hC z y (Or.inl hz), mul_zero, zero_mul]

theorem div_support (D : Config I n → ℝ)
    (C : Config I n → Matrix (LiftLabel I n) (LiftLabel I n) ℝ)
    (S : Set I) (hC : ∀ r, PinTwoSupport S (C r)) (q : Config I n) :
    PinOneSupport S (pinDiv D C q) := by
  intro a ha
  unfold pinDiv liftDiv
  have h1 : (∑ b, (C q b a * liftBasisDeriv b D q -
      liftBasisDeriv b (fun v => C v b a) q)) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    have he : (fun v => C v b a) = fun _ => 0 := funext fun v => hC v b a (Or.inr ha)
    rw [he, basisDeriv_zero, hC q b a (Or.inr ha), zero_mul, sub_zero]
  have h2 : (∑ b, ∑ c, C q b c * pinComm (pinBasis b) (pinBasis c) a) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hb : b.1 ∈ S
    · have hne : b.1 ≠ a.1 := fun he => ha (he ▸ hb)
      rw [comm_zero (Or.inl fun τ => basis_zero hne), mul_zero]
    · rw [hC q b c (Or.inl hb), zero_mul]
  rw [h1,h2]
  norm_num

omit [Fintype I] in
private theorem column_zero {U : LiftKernel I Y n} {a : LiftLabel I n} {b : LiftLabel Y n}
    (h : ∀ q V, U q V a b = 0) (q : Config I n) (V : Config Y n) :
    (U q V *ᵥ pinBasis b) a = 0 := by
  simp [pinBasis, h]

private theorem along_zero {U : LiftKernel I Y n} (A : LiftLabel Y n → ℝ)
    (q : Config I n) (V : Config Y n) :
    liftAlong U A (fun _ _ => 0) q V = 0 := by
  simp [liftAlong, basisDeriv_zero]

theorem bracket_support {U : LiftKernel I Y n} {S : Set I} {T : Set Y}
    (hu : ∀ a b, a.1 ∉ S → b.1 ∈ T → ∀ q V, U q V a b = 0)
    (C : Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ) (hC : PinTwoSupport T C)
    (q : Config I n) (V : Config Y n) :
    PinOneSupport S (pinBracketTwo U C q V) := by
  intro a ha
  unfold pinBracketTwo
  suffices he : (∑ b, ∑ c, C b c * pinBracket U (pinBasis b) (pinBasis c) q V a) = 0 by
    rw [he, zero_div]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  by_cases hb : b.1 ∈ T
  · by_cases hc : c.1 ∈ T
    · have hB : ∀ r W, (U r W *ᵥ pinBasis b) a = 0 := column_zero (hu a b ha hb)
      have hC' : ∀ r W, (U r W *ᵥ pinBasis c) a = 0 := column_zero (hu a c ha hc)
      have eB : (fun r W => (U r W *ᵥ pinBasis b) a) = fun _ _ => 0 :=
        funext fun r => funext (hB r)
      have eC : (fun r W => (U r W *ᵥ pinBasis c) a) = fun _ _ => 0 :=
        funext fun r => funext (hC' r)
      have hcomm := comm_zero (a := a) (Or.inl fun τ =>
        column_zero (hu (a.1,τ) b ha hb) q V :
        (∀ τ, (U q V *ᵥ pinBasis b) (a.1,τ) = 0) ∨
        (∀ τ, (U q V *ᵥ pinBasis c) (a.1,τ) = 0))
      have hbc : PinOneSupport T (pinComm (pinBasis b) (pinBasis c)) := by
        intro d hd
        exact comm_zero (Or.inl fun τ => basis_zero (fun e => hd (e ▸ hb)))
      have hz := mulVec_support (fun a b ha hb => hu a b ha hb q V) hbc a ha
      unfold pinBracket
      rw [hz, hcomm, eC, eB, along_zero, along_zero]
      ring
    · rw [hC b c (Or.inr hc), zero_mul]
  · rw [hC b c (Or.inl hb), zero_mul]

section OneStep

variable {L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i order : ℕ}
variable {S : Set (X.Grp i)} {T : Set (X.Grp (i+1))}

theorem local_support (hD : PinPatchCoefficients D order X i)
    (hnear : ∀ x Y, x ∉ S → Y ∈ T →
      Real.log D.strength ^ 22 < X.liftParentDist D.grid i x Y)
    {h : LiftLabel (X.Grp (i+1)) n → ℝ}
    {C : Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : PinOneSupport T h) (hC : PinTwoSupport T C)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) :
    PinTwoSupport S (D.pinLocal order X i q V h C) := by
  have hz (a b : LiftLabel (X.Grp i) n) (ha : a.1 ∉ S) :
      D.pinLocal order X i q V h C a b = 0 := by
    by_contra hne
    rcases pinLocal_source hD q V h C a b hne with ⟨c,hc,hr⟩ | ⟨c,d,hcd,hr⟩
    · have hcT : c.1 ∈ T := by
        by_contra he
        exact hc (hh c he)
      exact (not_lt_of_ge hr) (hnear _ _ ha hcT)
    · have hcT : c.1 ∈ T := by
        by_contra he
        exact hcd (hC c d (Or.inl he))
      exact not_lt_of_ge ((le_max_left _ _).trans hr) (hnear _ _ ha hcT)
  intro a b hab
  rcases hab with ha | hb
  · exact hz a b ha
  · rw [pinLocal_alternating hD q V h C a b, hz b a hb, neg_zero]

omit [NeZero L] in
theorem transport_support (K : ℝ)
    (hP : ∀ x Y, x ∉ S → Y ∈ T →
      foldKernel (X.per i).lift (X.per (i+1)).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength)) x Y = 0)
    {h : LiftLabel (X.Grp (i+1)) n → ℝ} (hh : PinOneSupport T h)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) :
    PinOneSupport S (D.pinTransport K X i q V h) := by
  intro a ha
  unfold LiftStepData.pinTransport
  apply Finset.sum_eq_zero
  intro Y _
  dsimp only
  by_cases hY : Y ∈ T
  · rw [hP a.1 Y ha hY, zero_mul]
  · rw [generator_zero (fun τ => hh (Y,τ) hY)]
    have hz : Bg.spinMatrix (0 : Amb n →L[ℝ] Amb n) = 0 := by ext x y; rfl
    rw [hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, mul_zero]

theorem source_support
    (hu : ∀ a b, a.1 ∉ S → b.1 ∈ T → ∀ q V, D.kernel X i q V a b = 0)
    {h : LiftLabel (X.Grp (i+1)) n → ℝ}
    {C : Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : PinOneSupport T h) (hC : PinTwoSupport T C)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) :
    PinOneSupport S (D.pinFieldSource X i q V (h,C)) := by
  intro a ha
  have h1 := mulVec_support (fun a b ha hb => hu a b ha hb q V)
    (vertical_support V hh) a ha
  have h2 := bracket_support hu C hC q V a ha
  unfold LiftStepData.pinFieldSource
  change (D.kernel X i q V *ᵥ pinVertical V h) a + pinBracketTwo (D.kernel X i) C q V a = 0
  rw [h1,h2,add_zero]

theorem step_support (hD : PinPatchCoefficients D order X i)
    (hnear : ∀ x Y, x ∉ S → Y ∈ T →
      Real.log D.strength ^ 22 < X.liftParentDist D.grid i x Y)
    (hu : ∀ a b, a.1 ∉ S → b.1 ∈ T → ∀ q V, D.kernel X i q V a b = 0)
    (hP : ∀ x Y, x ∉ S → Y ∈ T →
      foldKernel (X.per i).lift (X.per (i+1)).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength)) x Y = 0)
    {h : LiftLabel (X.Grp (i+1)) n → ℝ}
    {C : Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : PinOneSupport T h) (hC : PinTwoSupport T C)
    (K : ℝ) (U : Config (X.Grp i) n → ℝ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) :
    let P := D.pinStep order K X i U q V (h,C)
    PinOneSupport S P.1 ∧ PinTwoSupport S P.2 := by
  have hs := source_support hu hh hC q V
  have ht := transport_support K hP hh q V
  have hd := div_support U _ S (fun r => local_support hD hnear hh hC r V) q
  have he : PinOneSupport S (D.pinFieldSource X i q V (h,C) -
      pinDiv U (fun r => D.pinLocal order X i r V h C) q - D.pinTransport K X i q V h) := by
    intro a ha
    change D.pinFieldSource X i q V (h,C) a -
      pinDiv U (fun r => D.pinLocal order X i r V h C) q a -
      D.pinTransport K X i q V h a = 0
    rw [hs a ha, hd a ha, ht a ha]
    norm_num
  have hv := vertical_support q he
  constructor
  · intro a ha
    simp only [LiftStepData.pinStep, ht a ha, hv a ha, mul_zero, add_zero]
  · intro a b hab
    change D.pinLocal order X i q V h C a b + liftTensor (D.kernel X i q V) C a b = 0
    rw [local_support hD hnear hh hC q V a b hab,
      liftTensor_support (fun a b ha hb => hu a b ha hb q V) hC a b hab, add_zero]

end OneStep

end
end SigmaModel.PinInputs

