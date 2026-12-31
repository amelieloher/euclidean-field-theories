module

public import SigmaModel.Defs.Spin.Auxiliary

/-!
# Translation of lifted predictions
L5173 and L5192–L5212.

-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.MobRadialReduction

noncomputable section

/-- The window about `o + Z` is the shifted window. -/
def windowShift (o Z : Lattice) (r : ℕ) : spinWindow o r ≃ spinWindow (o + Z) r where
  toFun y := ⟨y.1 + Z, by
    have := y.2
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply] at this ⊢
    intro μ; have := this μ; omega⟩
  invFun y := ⟨y.1 - Z, by
    have := y.2
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply,
      Pi.sub_apply] at this ⊢
    intro μ; have := this μ; omega⟩
  left_inv y := by simp
  right_inv y := by simp

@[simp] theorem windowShift_val (o Z : Lattice) (r : ℕ) (y : spinWindow o r) :
    (windowShift o Z r y).1 = y.1+Z := by rfl

@[simp] theorem windowShift_symm_val (o Z : Lattice) (r : ℕ)
    (y : spinWindow (o+Z) r) : ((windowShift o Z r).symm y).1 = y.1-Z := by rfl

theorem bonds_up (o Z : Lattice) (r : ℕ) (e : spinWindow o r × spinWindow o r) :
    (windowShift o Z r e.1, windowShift o Z r e.2) ∈ spinBonds (spinWindow (o + Z) r) ↔
      e ∈ spinBonds (spinWindow o r) := by
  simp only [spinBonds, Finset.mem_filter, Finset.mem_univ, true_and, windowShift, Equiv.coe_fn_mk]
  refine exists_congr fun μ => ?_
  rw [add_right_comm, add_left_inj]

theorem good_up {n : ℕ} (o Z : Lattice) (r : ℕ) (b a : ℝ) (q : Config Lattice n) :
    spinGood b a (fun y : spinWindow (o + Z) r => q y.1) ↔
      spinGood b a (fun y : spinWindow o r => q (y.1 + Z)) := by
  unfold spinGood
  rw [← ((windowShift o Z r).prodCongr (windowShift o Z r)).forall_congr_right]
  refine forall_congr' fun e => ?_
  exact imp_congr (bonds_up o Z r e) Iff.rfl

theorem cutoff_up {n : ℕ} (o Z : Lattice) (r : ℕ) (χ : ℝ → ℝ) (b : ℝ) (q : Lattice → Amb n) :
    spinChordCutoff χ b (fun y : spinWindow (o + Z) r => q y.1) =
      spinChordCutoff χ b (fun y : spinWindow o r => q (y.1 + Z)) := by
  unfold spinChordCutoff
  symm
  refine Finset.prod_equiv ((windowShift o Z r).prodCongr (windowShift o Z r))
    (fun e => (bonds_up o Z r e).symm) fun e _ => rfl

/-- One prediction of translated tests. -/
theorem predictOn_up {L r n : ℕ} [NeZero L] (A : SpinAuxiliary L r n)
    {g : StepGrid} (hg : g.IsLawful)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (o O Z : Lattice) (R R' : ℕ)
    (F : (spinWindow o R → Amb n) → E) (F' : (spinWindow (o + g.mat *ᵥ Z) R → Amb n) → E)
    (hF : ∀ q : Config Lattice n, F' (fun y => q y.1) = F (fun y => q (y.1 + g.mat *ᵥ Z)))
    (Y : spinWindow O R') (q : Config Lattice n) :
    A.predictOn g (o + g.mat *ᵥ Z) (windowShift O Z R' Y) F' (fun y => q y.1) =
      A.predictOn g o Y F (fun y => q (y.1 + Z)) := by
  unfold SpinAuxiliary.predictOn
  dsimp only
  have h1 : (fun q : Config ((spinAux L r).Grp 0) n => F' (fun x =>
      q (((spinAux L r).per 0).proj (x.1 - g.mat *ᵥ g.index (o + g.mat *ᵥ Z))))) =
      fun q => F (fun x => q (((spinAux L r).per 0).proj (x.1 - g.mat *ᵥ g.index o))) := by
    funext q
    rw [hF fun x => q (((spinAux L r).per 0).proj (x - g.mat *ᵥ g.index (o + g.mat *ᵥ Z)))]
    simp only [hg.index_add, Matrix.mulVec_add, add_sub_add_right_eq_sub]
  rw [h1]
  congr 1
  funext y
  have hy : (g.index (o + g.mat *ᵥ Z) + ((spinAux L r).per 1).lift y ∈ spinWindow (O + Z) R') ↔
      g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow O R' := by
    rw [hg.index_add, add_right_comm]
    simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
    exact forall_congr' fun μ => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases h : g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow O R'
  · rw [dite_eq_left (hy.2 h), dite_eq_left h, hg.index_add, add_right_comm]
  · rw [dite_eq_right (fun h' => h (hy.1 h')), dite_eq_right h]
    rfl


open Classical in
/-- Translating the input and output centres through one grid step preserves
the entire cutoff formula, including its exceptional set. -/
theorem cutoff_prediction_up {L r n : ℕ} [NeZero L] (A : SpinAuxiliary L r n)
    {g : StepGrid} (hg : g.IsLawful)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o O Z : Lattice) (R R' : ℕ)
    (F : (spinWindow o R → Amb n) → E)
    (F' : (spinWindow (o + g.mat *ᵥ Z) R → Amb n) → E)
    (hF : ∀ q : Config Lattice n,
      F' (fun y => q y.1) = F (fun y => q (y.1 + g.mat *ᵥ Z)))
    (Y : spinWindow O R') (b : ℝ) (q : Config Lattice n) :
    (if spinGood b 3 (fun y : spinWindow (O+Z) R' => q y.1) then
      spinChordCutoff (Bg.descendingCutoff 1 2) b
        (fun y : spinWindow (O+Z) R' => (q y.1 : Amb n)) •
        A.predictOn g (o+g.mat *ᵥ Z) (windowShift O Z R' Y) F' (fun y => q y.1)
      else 0) =
    (if spinGood b 3 (fun y : spinWindow O R' => q (y.1+Z)) then
      spinChordCutoff (Bg.descendingCutoff 1 2) b
        (fun y : spinWindow O R' => (q (y.1+Z) : Amb n)) •
        A.predictOn g o Y F (fun y => q (y.1+Z)) else 0) := by
  rw [good_up O Z R' b 3 q,
    cutoff_up O Z R' (Bg.descendingCutoff 1 2) b (fun y : Lattice => (q y : Amb n)),
    predictOn_up A hg o O Z R R' F F' hF Y q]

end

end SigmaModel.MobRadialReduction
