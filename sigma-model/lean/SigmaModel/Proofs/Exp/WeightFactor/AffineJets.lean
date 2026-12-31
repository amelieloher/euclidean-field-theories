module

public import SigmaModel.Proofs.Exp.WeightFactor.AffineFormula
public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets
public import SigmaModel.Proofs.Exp.WeightFactor.ReadGeometry

/-! # Moving affine-source jet comparisons (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open FarPrediction
local notation "PointJet" => LiftFlatScore.JetAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- Joint budgets for the finite kernel actions of two nearby steps. -/
structure KernelComparison (X Y : StepOn 𝕜 n G G') (B t : ℝ) : Prop where
  root : ∀ e f, |X.ker.root e f| ≤ B ∧ |Y.ker.root e f| ≤ B ∧
    |X.ker.root e f - Y.ker.root e f| ≤ t
  root' : ∀ e f, |X.ker.root' e f| ≤ B ∧ |Y.ker.root' e f| ≤ B ∧
    |X.ker.root' e f - Y.ker.root' e f| ≤ t
  isoM : ∀ e f, |X.ker.isoM e f| ≤ B ∧ |Y.ker.isoM e f| ≤ B ∧
    |X.ker.isoM e f - Y.ker.isoM e f| ≤ t
  isoN : ∀ e f, |X.ker.isoN e f| ≤ B ∧ |Y.ker.isoN e f| ≤ B ∧
    |X.ker.isoN e f - Y.ker.isoN e f| ≤ t
  row : ∀ h x, |X.rowK h x| ≤ B ∧ |Y.rowK h x| ≤ B ∧
    |X.rowK h x - Y.rowK h x| ≤ t
  sqrt : |√X.S.c₀| ≤ B

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : StepOn 𝕜 n G G'} {s : StepState n G G'} {V : E → Config G' n}
    {r : ℕ} {z₀ : E} {B t A : ℝ}
    (h : Common X Y) (hk : KernelComparison X Y B t)
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hA : 0 ≤ A)

@[expose] def varyingState (s : StepState n G G') (V : E → Config G' n) (z : E) :
    StepState n G G' := { s with V := V z }

local notation "s₁" => varyingState s V

include h hk hB ht hA in
/-- The fine regional row and its perturbation have a common finite jet budget. -/
theorem fine_row_jet
    (hf : ∀ e, PointJet r (fun z => X.T.diff (X.parent (V z)) e) z₀ A)
    (i : RowOf G ⊕ G') :
    PointJet r (fun z => regionalFine X (s₁ z) i) z₀
      ((1+(X.edges s.B).card : ℝ)*(B*A)) ∧
    PointJet r (fun z => regionalFine X (s₁ z) i - regionalFine Y (s₁ z) i) z₀
      ((X.edges s.B).card * (t*A)) := by
  classical
  have hT : Y.T = X.T := by rw [h.same]
  have hP (z : E) := (h.parent (V z)).symm
  have hz : PointJet r (fun _ : E => (0 : Amb n)) z₀ 0 := by
    simpa using LiftFlatScore.JetAt.const r (0 : Amb n) z₀
  have hbound : 0 ≤ (1+(X.edges s.B).card : ℝ)*(B*A) := by positivity
  have hdiff : 0 ≤ (X.edges s.B).card * (t*A) := by positivity
  cases i with
  | inr o =>
    exact ⟨hz.mono hbound, by simpa only [regionalFine, sub_self] using hz.mono hdiff⟩
  | inl i =>
    by_cases hi : i.1 = 0
    · simp only [regionalFine, varyingState, hi, ite_true, ← h.c₀, hT, hP, sub_self]
      refine ⟨((hf i.2).smul √X.S.c₀).mono ?_, hz.mono hdiff⟩
      rw [Real.norm_eq_abs]
      have h := hk.sqrt
      calc
        _ ≤ B*A := mul_le_mul_of_nonneg_right h hA
        _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hB hA)
          (by linarith [Nat.cast_nonneg (α := ℝ) (X.edges s.B).card])
    · simp only [regionalFine, varyingState, hi, ite_false, ← h.edges s.B, hT, hP]
      have h1 := weighted_jet (X.edges s.B) hA
        (a := X.ker.root i.2) (fun e _ => by simpa only [Real.norm_eq_abs] using (hk.root i.2 e).1)
        (fun e _ => hf e)
      refine ⟨h1.mono ?_, weighted_jet_coeff_difference (X.edges s.B) hA
        (fun e _ => by simpa only [Real.norm_eq_abs] using (hk.root i.2 e).2.2)
        (fun e _ => hf e)⟩
      gcongr
      linarith

include h hk hB ht hA in
/-- The same comparison for the coarse regional row. -/
theorem coarse_row_jet
    (hf : ∀ e, PointJet r (fun z => X.T'.diff (V z) e) z₀ A)
    (i : RowOf G') :
    PointJet r (fun z => regionalCoarse X (s₁ z) i) z₀
      ((1+(X.T'.bondsIn s.B).card : ℝ)*(B*A)) ∧
    PointJet r (fun z => regionalCoarse X (s₁ z) i - regionalCoarse Y (s₁ z) i) z₀
      ((X.T'.bondsIn s.B).card * (t*A)) := by
  classical
  have hT : Y.T' = X.T' := by rw [h.same]
  have hz : PointJet r (fun _ : E => (0 : Amb n)) z₀ 0 := by
    simpa using LiftFlatScore.JetAt.const r (0 : Amb n) z₀
  by_cases hi : i.1 = 0
  · simp only [regionalCoarse, varyingState, hi, ite_true, ← h.c₀, hT, sub_self]
    refine ⟨((hf i.2).smul √X.S.c₀).mono ?_, hz.mono (by positivity)⟩
    rw [Real.norm_eq_abs]
    calc
      _ ≤ B*A := mul_le_mul_of_nonneg_right hk.sqrt hA
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hB hA)
        (by linarith [Nat.cast_nonneg (α := ℝ) (X.T'.bondsIn s.B).card])
  · simp only [regionalCoarse, varyingState, hi, ite_false, hT]
    have h1 := weighted_jet (X.T'.bondsIn s.B) hA
      (a := X.ker.root' i.2) (fun e _ => by simpa only [Real.norm_eq_abs] using (hk.root' i.2 e).1)
      (fun e _ => hf e)
    refine ⟨h1.mono ?_, weighted_jet_coeff_difference (X.T'.bondsIn s.B) hA
      (fun e _ => by simpa only [Real.norm_eq_abs] using (hk.root' i.2 e).2.2)
      (fun e _ => hf e)⟩
    gcongr
    linarith

/-- The source budget in terms of the fixed finite region. -/
@[expose] noncomputable def affineAmplitude (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (B A : ℝ) : ℝ :=
  (1+(X.edges s.B).card : ℝ)*(B*A) +
  (2*(X.T'.bondsIn s.B).card : ℝ)*(B*((1+(X.T'.bondsIn s.B).card : ℝ)*(B*A))) +
  (X.fixed s.B s.m).card * (B*A)

/-- The source perturbation budget, linear in the common kernel tolerance. -/
@[expose] noncomputable def affineDifferenceAmplitude
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (B A t : ℝ) : ℝ :=
  (X.edges s.B).card * (t*A) +
  (2*(X.T'.bondsIn s.B).card : ℝ) *
    (t*((1+(X.T'.bondsIn s.B).card : ℝ)*(B*A)) +
      B*((X.T'.bondsIn s.B).card * (t*A))) +
  (X.fixed s.B s.m).card * (t*A)

open Classical in
include h hk hB ht hA in
/-- At fixed physical spins the source jets differ by the finite row-entry modulus. -/
theorem affine_jet_difference {Ag : ℕ → ℝ}
    (hg : X.g.IsRegular Ag) (hg' : Y.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (hc' : Y.T.IsCoarse Y.g Y.T')
    (hf : ∀ e, PointJet r (fun z => X.T.diff (X.parent (V z)) e) z₀ A)
    (hf' : ∀ e, PointJet r (fun z => X.T'.diff (V z) e) z₀ A)
    (hq : ∀ x ∈ X.fixed s.B s.m, PointJet r
      (fun z => X.cutA (X.turnSq (V z) s.q x) • X.coord (V z) s.q x) z₀ A)
    (i : RowOf G ⊕ G') (hi : i ∈ ((Finset.univ ×ˢ X.edges s.B).disjSum s.B)) :
    PointJet r (fun z => X.affine (s₁ z) i) z₀ (affineAmplitude X s B A) ∧
    PointJet r (fun z => X.affine (s₁ z) i - Y.affine (s₁ z) i) z₀
      (affineDifferenceAmplitude X s B A t) := by
  let Q := Fin 2 × X.T'.bondsIn s.B
  let F := fun j : Q => fun z => regionalCoarse X (s₁ z) (j.1,j.2)
  let F' := fun j : Q => fun z => regionalCoarse Y (s₁ z) (j.1,j.2)
  let f := fun z => regionalFine X (s₁ z) i
  let f' := fun z => regionalFine Y (s₁ z) i
  let D := X.fixed s.B s.m
  let c := fun x z => X.cutA (X.turnSq (V z) s.q x) • X.coord (V z) s.q x
  let g := fun z => ∑ j : Q, X.ker.isoM i (j.1,j.2) • F j z
  let g' := fun z => ∑ j : Q, Y.ker.isoM i (j.1,j.2) • F' j z
  let d := fun z => ∑ x ∈ D, X.rowK i x • c x z
  let d' := fun z => ∑ x ∈ D, Y.rowK i x • c x z
  have hT : Y.T' = X.T' := by rw [h.same]
  have hfixed : Y.fixed s.B s.m = D := (h.fixed _ _).symm
  have hi' : i ∈ ((Finset.univ ×ˢ Y.edges s.B).disjSum s.B) := by rw [← h.edges]; exact hi
  have hEq : (fun z => X.affine (s₁ z) i) = fun z => f z - g z + d z :=
    funext fun z => affine_formula X (s₁ z) hg hc hi
  have hEq' : (fun z => Y.affine (s₁ z) i) = fun z => f' z - g' z + d' z := by
    funext z
    rw [affine_formula Y (s₁ z) hg' hc' hi']
    dsimp [f',g',d',F',c,Q,D]
    simp only [varyingState] 
    rw [← hT, ← h.fixed s.B s.m]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [← h.cutA, ← h.turnSq, ← h.coord]
  obtain ⟨hf₁,hfd⟩ := fine_row_jet (s := s) h hk hB ht hA hf i
  have hcoarse j := coarse_row_jet (s := s) h hk hB ht hA hf' j
  let C := (1+(X.T'.bondsIn s.B).card : ℝ)*(B*A)
  let C' := (X.T'.bondsIn s.B).card * (t*A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hg₁ : PointJet r g z₀ ((Fintype.card Q : ℝ)*(B*C)) :=
    weighted_jet Finset.univ hC
      (fun j _ => by simpa only [Real.norm_eq_abs] using (hk.isoM i (j.1,j.2)).1)
      (fun j _ => (hcoarse (j.1,j.2)).1) |>.mono (by rw [Finset.card_univ])
  have hgd : PointJet r (fun z => g z - g' z) z₀
      ((Fintype.card Q : ℝ)*(t*C+B*C')) :=
    weighted_jet_difference Finset.univ hC hC'
      (fun j _ => by simpa only [Real.norm_eq_abs] using (hk.isoM i (j.1,j.2)).2.1)
      (fun j _ => by simpa only [Real.norm_eq_abs] using (hk.isoM i (j.1,j.2)).2.2)
      (fun j _ => (hcoarse (j.1,j.2)).1) (fun j _ => (hcoarse (j.1,j.2)).2)
      |>.mono (by rw [Finset.card_univ])
  have hd₁ : PointJet r d z₀ ((D.card : ℝ)*(B*A)) :=
    weighted_jet D hA (fun x _ => by simpa only [Real.norm_eq_abs] using (hk.row i x).1) hq
  have hdd : PointJet r (fun z => d z - d' z) z₀ ((D.card : ℝ)*(t*A)) :=
    weighted_jet_coeff_difference D hA
      (fun x _ => by simpa only [Real.norm_eq_abs] using (hk.row i x).2.2) hq
  have hQcard : (Fintype.card Q : ℝ) = (2*(X.T'.bondsIn s.B).card : ℝ) := by
    dsimp [Q]
    simp
  rw [hEq]
  refine ⟨?_,?_⟩
  · have H := (hf₁.sub hg₁).add hd₁
    simpa only [hQcard, affineAmplitude, C, D] using H
  · have he : (fun z => X.affine (s₁ z) i - Y.affine (s₁ z) i) =
        fun z => (f z - f' z) - (g z - g' z) + (d z - d' z) := by
      funext z
      rw [congrFun hEq z, congrFun hEq' z]
      abel
    rw [he]
    have H := (hfd.sub hgd).add hdd
    simpa only [hQcard, affineDifferenceAmplitude, C, C', D] using H

end SigmaModel.WeightFactor

