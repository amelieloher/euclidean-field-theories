module

public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Misc.Misc05

/-!
# YMFlow.Lib.Ward.Ward01

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.FormalZ.Alg`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

/-- The parity of a family of kernels: the kernel of degree `l` vanishes when `l + i` is odd. -/
def MPar {S : Type} (P : (d : ℕ) → (Fin d → S) → ℝ) (i : ℕ) : Prop := ∀ l, Odd (l + i) → P l = 0

theorem lap_zero (Γ : Fi → Fi → ℝ) {d : ℕ} : MKern.lap Γ (0 : MKern Fi Co N (d + 2)) = 0 := by
  funext s; simp [MKern.lap, MKern.trace]

theorem lapF_apply (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) (d : ℕ) :
    MFam.lapF Γ P d = MKern.lap Γ (P (d + 2)).sym := rfl

theorem lapF_zero_of (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) (d : ℕ) (h : P (d + 2) = 0) :
    MFam.lapF Γ P d = 0 := by
  rw [lapF_apply, h, YMFlow.Lib.Misc.sym_zero, lap_zero]

theorem iterate_lapF_zero_of (Γ : Fi → Fi → ℝ) (P : MFam Fi Co N) (Z : ℕ → Prop)
    (hZ : ∀ d, Z d → Z (d + 2)) (hP : ∀ d, Z d → P d = 0) :
    ∀ k d, Z d → ((MFam.lapF Γ)^[k] P) d = 0
  | 0, d, h => hP d h
  | k + 1, d, h => by
    rw [Function.iterate_succ_apply']
    exact lapF_zero_of Γ _ d (iterate_lapF_zero_of Γ P Z hZ hP k (d + 2) (hZ d h))

theorem heat_zero_of (Γ : Fi → Fi → ℝ) (t : ℝ) (P : MFam Fi Co N) (Z : ℕ → Prop)
    (hZ : ∀ d, Z d → Z (d + 2)) (hP : ∀ d, Z d → P d = 0) (d : ℕ) (hd : Z d) :
    MFam.heat Γ t P d = 0 := by
  funext s
  have h1 : ∀ d, Z d → P.symF d = 0 := fun d h => by simp [MFam.symF, hP d h, YMFlow.Lib.Misc.sym_zero]
  simp [MFam.heat, iterate_lapF_zero_of Γ P.symF Z hZ h1 _ d hd]

theorem substSlots_zero [DecidableEq Fi] [DecidableEq Co] (σ : Fi ⊕ Co → Fi ⊕ Co → ℝ) {d : ℕ} :
    MKern.substSlots σ (0 : MKern Fi Co N d) = 0 := by
  funext s; simp [MKern.substSlots]

theorem substJ_zero [DecidableEq Co] (J : Fi → Co → ℝ) {d : ℕ} :
    MKern.substJ J (0 : MKern Fi Co N d) = 0 := by
  funext s; simp [MKern.substJ, substTerm]

theorem dfine_zero_of (P : MFam Fi Co N) (x : Fi) (α : LieIdx N) (d : ℕ) (h : P (d + 1) = 0) :
    MFam.dfine P x α d = 0 := by
  funext s; simp [MFam.dfine, h, YMFlow.Lib.Misc.sym_zero]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}
variable [DecidableEq Fi] [DecidableEq Co]

theorem bracket_zero_of (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (f : MFam Fi Co N) (x : Fi) (α : LieIdx N)
    (Z : ℕ → Prop) (hZ : ∀ d, Z d → Z (d + 2)) (hf : ∀ d, Z d → MFam.dfine f x α d = 0) (d : ℕ) (hd : Z d) :
    MFam.bracket Γ J f x α d = 0 := by
  funext s
  have h : ∀ ϑ : ℝ, MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine f x α) d = 0 := fun ϑ =>
    heat_zero_of Γ _ _ Z hZ hf d hd
  simp [MFam.bracket, h, substSlots_zero]

omit [DecidableEq Fi] in
theorem gaussAvg_zero_of (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (f : MFam Fi Co N) (Z : ℕ → Prop)
    (hZ : ∀ d, Z d → Z (d + 2)) (hf : ∀ d, Z d → f d = 0) (d : ℕ) (hd : Z d) :
    MFam.gaussAvg Γ J f d = 0 := by
  show MKern.substJ J (MFam.heat Γ 1 f d) = 0
  rw [heat_zero_of Γ 1 f Z hZ hf d hd, substJ_zero]

omit [DecidableEq Fi] [DecidableEq Co] in
theorem seed_deg {Y : ℕ → MFam Fi Co N} (hY : HeatSeedDeg Y) (i d : ℕ) (hd : i + 3 < d) : Y (i + 1) d = 0 :=
  hY (i + 1) (by omega) d (Or.inl (by omega))

theorem toFine_zero_of {b : ℕ} (f : ZPoly N) (d : ℕ) (h : f d = 0) : f.toFine b d = 0 := by
  funext s
  simp only [ZPoly.toFine, fineSlots, h]
  split_ifs <;> rfl

end YMFlow.Lib.Ward
