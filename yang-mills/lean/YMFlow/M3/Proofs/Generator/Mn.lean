module

public import YMFlow.M3.Proofs.Generator.Low
public import YMFlow.Lib.Torus.Torus05

/-!
# l.generator, helper: the kernels of a single order in transport frames on the coarse lattice, and their leads
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward YMFlow.M3 YMFlow.Lib.Taylor

variable {N : ℕ}

/-- The functions of a lead on the labels of `JSpace`. -/
abbrev LFam (N : ℕ) : Type :=
  Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ

/-- **Lead functions from symbols.** -/
theorem lead_of_sym {X : Lie N} {a : ℤ} {Fl : LFam N} {c : ℕ}
    (hs : ∀ j : Fin 3, SymF lr ((a : ℝ) - 4 + 2 * (j : ℕ)) c fun (R : Rg) (o : Option Dir) (τ : TyJ) => Fl o R.1 j τ)
    (hc : ∀ o (R : ℝ) j τ y, 2 ≤ R → Commute (adMat X) (Matrix.of fun α β => Fl o R j τ α β y)) : Compositions.IsLeadFun X a Fl := by
  choose C Cq hC hCq hb using fun j => Rep.sym_class (hs j)
  have hC1 : ∀ j, C j ≤ ∑ i, C i := fun j => Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ j)
  have hC0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨max c (∑ i, C i), fun q => ∑ i, Cq i q, fun o R j τ hR => ⟨fun y => hc o R j τ y hR, fun α β =>
    ⟨(hs j).smooth (⟨R, hR⟩, o, τ, α, β), fun y hy => ?_, fun q y hy => ?_⟩⟩⟩
  · have hl : 1 / 2 ≤ Real.log R := lr_half ⟨R, hR⟩
    refine ((hb j ⟨R, hR⟩ o τ α β).1 _ hy).trans ?_
    exact mul_le_mul ((hC1 j).trans (le_max_right _ _)) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
      (Real.rpow_nonneg (by linarith) _) (hC0.trans (le_max_right _ _))
  · refine ((hb j ⟨R, hR⟩ o τ α β).2 q y hy).trans ?_
    have hl : 1 ≤ Real.log R + Real.log (2 + enorm4 y) := one_le_Lg (lr_half ⟨R, hR⟩) (zero_le_one.trans hy)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => Cq i q) (fun i _ => hCq i q)
      (Finset.mem_univ j)) (Real.rpow_nonneg (zero_le_one.trans hy) _)) ?_
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (Finset.sum_nonneg fun i _ => hCq i q) (Real.rpow_nonneg (zero_le_one.trans hy) _))
    exact (Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _)).trans
      (Real.rpow_le_rpow (by linarith) (by linarith) ((Nat.cast_nonneg c).trans (le_max_left _ _)))

/-- The label spaces of the coarse lattice. -/
structure Cs (b : ℕ) (κ : JSpace) : Prop where
  len : ∀ s, κ.len b s = 1
  typ : ∀ s, κ.typ b s = (false, 0, κ.dir s)
  sh : YMFlow.Lib.Torus.ShiftPos (κ.sites b)
  dir : ∀ u s, κ.dir ((κ.sites b).shift u s) = κ.dir s

theorem cs_L (b : ℕ) : Cs b .coarseL := ⟨fun _ => rfl, fun _ => rfl, YMFlow.Lib.Torus.shiftPos_link, fun _ _ => rfl⟩

theorem cs_P (b : ℕ) : Cs b .coarseP := ⟨fun _ => rfl, fun _ => rfl, YMFlow.Lib.Torus.shiftPos_pt, fun _ _ => rfl⟩

/-- The kernel at `t = 0` of functions of the displacement. -/
def kd (b : ℕ) (κ κ' : JSpace) (ψ : Fam N (Option Dir) (Option Dir)) : κ.Ty → κ'.Ty → LieEnd N := fun s s' α β =>
  ψ (κ.dir s) (κ'.dir s') α β ((κ.sites b).pos s - (κ'.sites b).pos s')

/-- The kernels of the single order `n` in transport frames. -/
def Mn (X : Lie N) (b : ℕ) (κ κ' : JSpace) (n : Fin 3) (ψ : ℝ → Fam N (Option Dir) (Option Dir)) (R : ℝ) :
    TKer N κ.Ty κ'.Ty := oF X (κ.sites b) (κ'.sites b) (zn n (kd b κ κ' (ψ R)))

section MnL

variable {X : Lie N} {b : ℕ} {κ κ' : JSpace} {n : Fin 3} {ψ : ℝ → Fam N (Option Dir) (Option Dir)} {a : ℤ} {c : ℕ}

theorem Mn_comm (hκ : Cs b κ) (hκ' : Cs b κ') (hc : ∀ R o o' x, Commute (Matrix.of fun α β => ψ R o o' α β x) (adMat X))
    (R : ℝ) : (Mn X b κ κ' n ψ R).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (Mn X b κ κ' n ψ R).CommColourX X := by
  have hC : (zn n (kd b κ κ' (ψ R))).CommColourX X := fun k s s' => by
    unfold zn
    split_ifs
    · exact (hc R _ _ _).symm.eq
    · rw [mul_zero, zero_mul]
  refine ⟨YMFlow.Lib.Torus.commMagnetic_ofFrame hκ.sh hκ'.sh (fun s s' => smM_eval _ s s')
    (fun t s s' => YMFlow.Lib.Torus.commute_eval hC t s s') fun t u s s' => ?_,
    YMFlow.Lib.Torus.commColourX_ofFrame _ _ (fun s s' => smM_eval _ s s') fun t s s' => YMFlow.Lib.Torus.commute_eval hC t s s'⟩
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  unfold zn kd
  rw [hκ.dir, hκ'.dir, hκ.sh, hκ'.sh, add_sub_add_right_eq_sub]

theorem Mn_rep (hκ : Cs b κ) (hκ' : Cs b κ') (hs : SymF lr ((a : ℝ) - 4 + 2 * (n : ℕ)) c fun R : Rg => ψ R.1)
    (hc : ∀ R o o' x, Commute (Matrix.of fun α β => ψ R o o' α β x) (adMat X)) : Rep X b κ κ' a (Mn X b κ κ' n ψ) := by
  refine ⟨fun R _ => Mn_comm hκ hκ' hc R, c, fun j R τ τ' α β x => if j = n then ψ R.1 τ.2.2 τ'.2.2 α β x else 0,
    fun j => ?_, fun j R s s' α β => ?_⟩
  · by_cases h : j = n
    · subst h
      simp only [if_true]
      exact hs.comp fun p : Rg × TyJ × TyJ × LieIdx N × LieIdx N => (p.1, p.2.1.2.2, p.2.2.1.2.2, p.2.2.2)
    · simp only [if_neg h]; exact Sym.zero
  · refine (congrFun (congrFun (fc_oF X _ _ _ j s s') α) β).trans ?_
    rw [hκ.typ, hκ'.typ]
    unfold zn kd
    beta_reduce
    split_ifs <;> rfl

/-- The lead functions of the kernels of a single order. -/
def lfN (n : Fin 3) (ψ : ℝ → Fam N (Option Dir) (Option Dir)) : LFam N :=
  fun o R j τ α β x => if j = n then ψ R o τ.2.2 α β x else 0

theorem lfN_lead (hs : SymF lr ((a : ℝ) - 4 + 2 * (n : ℕ)) c fun R : Rg => ψ R.1)
    (hc : ∀ R o o' x, Commute (Matrix.of fun α β => ψ R o o' α β x) (adMat X)) : Compositions.IsLeadFun X a (lfN n ψ) := by
  refine lead_of_sym (c := c) (fun j => ?_) fun o R j τ y _ => ?_
  · unfold lfN
    by_cases h : j = n
    · subst h
      simp only [if_true]
      exact hs.comp fun p : Rg × Option Dir × TyJ × LieIdx N × LieIdx N => (p.1, p.2.1, p.2.2.1.2.2, p.2.2.2)
    · simp only [if_neg h]; exact Sym.zero
  · unfold lfN
    by_cases h : j = n
    · simp only [if_pos h]; exact (hc R _ _ y).symm
    · simp only [if_neg h]; exact Commute.zero_right _

/-- The kernel is its own lead at the first label. -/
theorem Mn_leadL (hκ : Cs b κ) (hκ' : Cs b κ') (R : ℝ) :
    Compositions.leadL b X κ κ' (lfN n ψ) R = Mn X b κ κ' n ψ R := by
  unfold Compositions.leadL Mn oF
  congr 1
  funext t s s'
  rw [hκ.len, one_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  funext α β
  unfold lfN zn kd
  rw [hκ'.typ]
  split_ifs <;> rfl

/-- The functions with the two labels exchanged. -/
def swp (ψ : ℝ → Fam N (Option Dir) (Option Dir)) : ℝ → Fam N (Option Dir) (Option Dir) := fun R o o' => ψ R o' o

/-- The kernel is its own lead at the second label. -/
theorem Mn_leadR (hκ : Cs b κ) (hκ' : Cs b κ') (R : ℝ) :
    Compositions.leadR b X κ κ' (lfN n (swp ψ)) R = Mn X b κ κ' n ψ R := by
  unfold Compositions.leadR Mn oF
  congr 1
  funext t s s'
  rw [hκ'.len, one_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  funext α β
  unfold lfN zn kd swp
  rw [hκ.typ]
  split_ifs <;> rfl

end MnL

end YMFlow.M3.Proofs.Generator
