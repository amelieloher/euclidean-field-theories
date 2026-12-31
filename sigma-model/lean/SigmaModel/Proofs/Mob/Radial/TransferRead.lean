module

public import SigmaModel.Proofs.Mob.Radial.TransferMoment
public import SigmaModel.Proofs.Mob.Radial.Flow
public import SigmaModel.Proofs.Spin.Contraction.LiftedOutput
public import SigmaModel.Proofs.Spin.Prediction.Basic
public import SigmaModel.Proofs.Drift.Schur.Grid

/-!
# Read the predicted child tests at the actual parent
L5244–L5255. The lifted translations cancel under the auxiliary input
projection and the output is read from the actual parent window.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg MobRadialTranslation SpinPredictionBounds
open scoped Matrix

/-- Read the cutoff remainder with the window centred at a lifted site. -/
@[expose] noncomputable def cutoffRead {n : ℕ} (b : ℝ)
    (R : (spinWindow 0 (spinRadius 1 b) → Amb n) → Tensor n 1)
    (q : Config Lattice n) (o : Lattice) : Tensor n 1 :=
  let u := fun y : spinWindow 0 (spinRadius 1 b) => (q (y.1+o) : Amb n)
  spinChordCutoff (descendingCutoff 1 2) b u • R u

private theorem transfer_input_eq {n L : ℕ} [NeZero L] {b : ℝ}
    (g : StepGrid) (hg : g.IsLawful)
    (R : (spinWindow 0 (spinRadius 1 b) → Amb n) → Tensor n 1)
    (F : ∀ o : Lattice, (spinWindow o (spinRadius 1 b) → Amb n) → Tensor n 1)
    (hf : ∀ o (q : Config Lattice n), F o (fun y => q y.1) = cutoffRead b R q o)
    (x z : Lattice) (hx : g.index x = 0)
    (q : Config ((spinAux L (spinRadius 1 b)).Grp 0) n) :
    let o := x + g.mat *ᵥ z
    F o (fun y => q (SpinContraction.inputLabel g o y.1)) =
      spinChordCutoff (descendingCutoff 1 2) b
        (fun y : spinWindow x (spinRadius 1 b) =>
          (q (((spinAux L (spinRadius 1 b)).per 0).proj (y.1-g.mat *ᵥ g.index x)) : Amb n)) •
      R (fun y => q (((spinAux L (spinRadius 1 b)).per 0).proj
        (y.1+x - g.mat *ᵥ g.index x))) := by
  intro o
  have ho : g.index o = z := by rw [show o = x+g.mat *ᵥ z from rfl,hg.index_add,hx,zero_add]
  let f := fun y : Lattice => q (((spinAux L (spinRadius 1 b)).per 0).proj (y-g.mat *ᵥ z))
  have hh := hf o f
  have h₁ : (fun y : spinWindow o (spinRadius 1 b) =>
      (q (SpinContraction.inputLabel g o y.1) : Amb n)) =
      fun y => (f y.1 : Amb n) := by
    funext y
    simp [f, SpinContraction.inputLabel, ho]
  rw [h₁,hh]
  unfold cutoffRead
  have he (y : Lattice) : f (y+o) = q (((spinAux L (spinRadius 1 b)).per 0).proj (y+x)) := by
    dsimp only [f,o]
    rw [← add_assoc, add_sub_cancel_right]
  simp_rw [he,hx,Matrix.mulVec_zero,sub_zero]
  have hcut (x' : Lattice) (hx' : x' = 0+x) :
      spinChordCutoff (descendingCutoff 1 2) b
        (fun y : spinWindow x' (spinRadius 1 b) =>
          (q (((spinAux L (spinRadius 1 b)).per 0).proj y.1) : Amb n)) =
        spinChordCutoff (descendingCutoff 1 2) b
          (fun y : spinWindow 0 (spinRadius 1 b) =>
            (q (((spinAux L (spinRadius 1 b)).per 0).proj (y.1+x)) : Amb n)) := by
    subst x'
    exact cutoff_up 0 x _ _ _ (fun y => (q (((spinAux L (spinRadius 1 b)).per 0).proj y) : Amb n))
  rw [← hcut x (zero_add x).symm]

open Classical in
/-- Translation of the actual scalar or tensor prediction to its parent. -/
theorem transferQ_child {n L i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (hg : (g i).IsLawful)
    (R : (spinWindow 0 (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (F : ∀ o : Lattice, (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (hf : ∀ o (q : Config Lattice n), F o (fun y => q y.1) = cutoffRead (b i) R q o)
    (hroom : ∀ Y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      ((spinAux L (spinRadius 1 (b i))).per 1).lift Y ∈ spinWindow 0 (spinRadius 1 (b (i+1))))
    (x z : Lattice) (hx : (g i).index x = 0)
    (V : Config (X.Grp (i+1)) n) :
    let o := x + (g i).mat *ᵥ z
    let S := spinWindow o (spinRadius 1 (b i))
    let S' := spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))
    let V₀ := fun y : spinWindow 0 (spinRadius 1 (b (i+1))) =>
      V ((X.per (i+1)).proj (z+y.1))
    transferQ X g b S S' o D (F o) V =
      if spinGood (b (i+1)) 3 V₀ then childPrediction D (g i) R x V₀ else 0 := by
  intro o S S' V₀
  have ho : (g i).index o = z := by
    rw [show o = x+(g i).mat *ᵥ z from rfl, hg.index_add, hx, zero_add]
  have hgood : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) ↔
      spinGood (b (i+1)) 3 V₀ := by
    have key (z' : Lattice) (hz' : z' = 0+z) :
        spinGood (b (i+1)) 3
          (fun y : spinWindow z' (spinRadius 1 (b (i+1))) => V ((X.per (i+1)).proj y.1)) ↔
          spinGood (b (i+1)) 3 V₀ := by
      subst z'
      simpa only [add_comm] using good_up 0 z (spinRadius 1 (b (i+1))) (b (i+1)) 3
        (fun y => V ((X.per (i+1)).proj y))
    unfold S' spinRestrict
    exact key _ (ho.trans (zero_add z).symm)
  unfold transferQ
  rw [if_congr hgood rfl rfl]
  split_ifs <;> try rfl
  unfold childPrediction SpinAuxiliary.predictOn
  have hinput :
      (fun q : Config ((spinAux L (spinRadius 1 (b i))).Grp 0) n =>
        F o (fun y => q (SpinContraction.inputLabel (g i) o y.1))) =
      fun q =>
        spinChordCutoff (descendingCutoff 1 2) (b i)
          (fun y : spinWindow x (spinRadius 1 (b i)) =>
            (q (((spinAux L (spinRadius 1 (b i))).per 0).proj
              (y.1-(g i).mat *ᵥ (g i).index x)) : Amb n)) •
        R (fun y => q (((spinAux L (spinRadius 1 (b i))).per 0).proj
          (y.1+x - (g i).mat *ᵥ (g i).index x))) :=
    funext fun q => transfer_input_eq (g i) hg R F hf x z hx q
  have houtput :
      SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i)) (X.per (i+1)) ((g i).index o) V =
      fun Y =>
        if h : (g i).index x + ((spinAux L (spinRadius 1 (b i))).per 1).lift Y ∈
            spinWindow 0 (spinRadius 1 (b (i+1))) then
          V₀ ⟨_,h⟩ else V₀ (origin (b (i+1))) := by
    funext Y
    have hh : (g i).index x + ((spinAux L (spinRadius 1 (b i))).per 1).lift Y ∈
        spinWindow 0 (spinRadius 1 (b (i+1))) := by simpa [hx] using hroom Y
    rw [dite_eq_left hh]
    change V ((X.per (i+1)).proj ((g i).index o +
      ((spinAux L (spinRadius 1 (b i))).per 1).lift Y)) = _
    simp [V₀, ho, hx]
  rw [hinput,houtput]

/-- Mean of the child predictions at an actual parent. -/
@[expose] noncomputable def parentQ {n L i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (R : (spinWindow 0 (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (V : Config (X.Grp (i+1)) n) (z : Lattice) : Tensor n 1 :=
  open Classical in
  let V₀ := fun y : spinWindow 0 (spinRadius 1 (b (i+1))) =>
    V ((X.per (i+1)).proj (z+y.1))
  if spinGood (b (i+1)) 3 V₀ then
    spinCellMean L 0 none (fun x => childPrediction D (g i) R x V₀)
  else 0

/-- Group the actual predictors by their parents before using the contraction. -/
theorem average_transfer_parent {n L i k : ℕ} [NeZero L] {X : TorusChain}
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (hg : (g i).IsLawful)
    (hg' : g = fun _ => ordinaryGrid φ L)
    (R : (spinWindow 0 (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (F : ∀ o : Lattice, (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (hf : ∀ o (q : Config Lattice n), F o (fun y => q y.1) = cutoffRead (b i) R q o)
    (hroom : ∀ Y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      ((spinAux L (spinRadius 1 (b i))).per 1).lift Y ∈ spinWindow 0 (spinRadius 1 (b (i+1))))
    (hik : i < k) (a : Lattice) (V : Config (X.Grp (i+1)) n) :
    let Q := fun o => transferQ X g b (spinWindow o (spinRadius 1 (b i)))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) o D (F o) V
    spinCellMean (L^(k-i)) a none Q =
      spinCellMean (L^(k-(i+1))) a none (parentQ X g b D R V) := by
  classical
  intro Q
  rw [show L^(k-i) = L * L^(k-(i+1)) from by rw [← pow_succ']; congr 1; omega,
    ← cellMean_nested]
  congr 1
  funext z
  rw [show z = 0+z from (zero_add z).symm]
  rw [cellMean_translate]
  simp only [zero_add]
  have hmat : (g i).mat *ᵥ z = (L : ℤ) • z := by
    rw [hg']
    funext j
    exact DriftSchur.ordinaryMat_apply φ L z j
  unfold spinCellMean parentQ
  dsimp only
  have hEq (x : Lattice) (hx : x ∈ spinDescendants L 0 none) :
      Q (x+(L:ℤ) • z) =
        if spinGood (b (i+1)) 3 (fun y : spinWindow 0 (spinRadius 1 (b (i+1))) =>
          V ((X.per (i+1)).proj (z+y.1))) then
          childPrediction (b' := b (i+1)) D (g i) R x
            (fun y => V ((X.per (i+1)).proj (z+y.1))) else 0 := by
    have hindex : (g i).index x = 0 := by
      rw [hg']
      have he := SpinMeanProof.descendant_ancestor (φ := φ) (k := 0) (m := 1)
        (Y := 0) (x := x) (line := none) (NeZero.pos L) (by
          convert hx using 1
          exact congrArg (fun d => spinDescendants d 0 none) (pow_one L))
      simpa [ancestor] using he
    rw [← hmat]
    exact transferQ_child D hg R F hf hroom x z hindex V
  rw [Finset.sum_congr rfl hEq]
  split_ifs <;> simp [spinCellMean]

end SigmaModel.MobRadialBounds
