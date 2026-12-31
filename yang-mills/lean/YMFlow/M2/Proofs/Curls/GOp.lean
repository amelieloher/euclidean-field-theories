module

public import YMFlow.M2.Proofs.Curls.NormOps

/-!
# l.curls: bundled operators on chains

A `GOp n m` is a linear map of chains with a bounded majorant which keeps good chains good. The slot
operators are such operators, and so are their compositions and differences.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- A linear operator of chains with a bounded majorant, which keeps good chains good. -/
structure GOp (n m : ℕ) where
  /-- The operator. -/
  T : Ch n →ₗ[ℝ] Ch m
  /-- Its majorant. -/
  TM : En n → En m
  ok : MOk TM
  pt : ∀ u cs, ‖T u cs‖ₑ ≤ TM (fun cs => ‖u cs‖ₑ) cs
  good : ∀ u, Good u → Good (T u)

/-- The composition. -/
def GOp.comp {n m k : ℕ} (B : GOp m k) (A : GOp n m) (l : Fin m) : GOp n k where
  T := B.T ∘ₗ A.T
  TM := B.TM ∘ A.TM
  ok := B.ok.comp A.ok l
  pt u cs := (B.pt _ cs).trans (B.ok.1 (fun cs => A.pt u cs) cs)
  good u hu := B.good _ (A.good u hu)

/-- The difference. -/
def GOp.sub {n m : ℕ} (A B : GOp n m) : GOp n m where
  T := A.T - B.T
  TM := fun f cs => A.TM f cs + B.TM f cs
  ok := A.ok.add B.ok
  pt u cs := enorm_sub_le.trans (add_le_add (A.pt u cs) (B.pt u cs))
  good u hu := good_sub (A.good u hu) (B.good u hu)

theorem MOk_zero {n m : ℕ} : MOk (fun (_ : En n) (_ : Fin m → Cell) => (0 : ℝ≥0∞)) :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => rfl, fun ν hν =>
    ⟨ν, hν, 1, ENNReal.one_ne_top, fun f _ i j => by simp [Nm]⟩⟩

/-- The zero operator. -/
def GOp.zero (n m : ℕ) : GOp n m where
  T := 0
  TM := fun _ _ => 0
  ok := MOk_zero
  pt _ _ := by simp
  good _ _ := good_zero

/-- An operator in the slot `s`, centred at the slot `t`. -/
def liftG {n : ℕ} {T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)} {TM : EC → EC} (hT : Maj T TM) (hW : WB TM)
    {s t : Fin n} (hst : s ≠ t) : GOp n n where
  T := lift T s t
  TM := liftM TM s t
  ok := liftM_ok hT.1 hW hst
  pt u cs := enorm_lift_le hT s t u cs
  good _ hu := good_map (liftM_ok hT.1 hW hst) (fun u cs => enorm_lift_le hT s t u cs) hu
    (TI_lift T s t hu.1) s

/-- The homotopy in the slot `s`, centred at the slot `t`. -/
def QsG {n : ℕ} {s t : Fin n} (hst : s ≠ t) : GOp n n := liftG maj_Qh WB_QhM hst

/-- The boundary in the slot `s` (`t ≠ s` is any other slot). -/
def bdSG {n : ℕ} {s t : Fin n} (hst : s ≠ t) : GOp n n where
  T := bdS s
  TM := bdSM s
  ok := bdSM_ok hst
  pt u cs := enorm_bdS_le s u cs
  good _ hu := good_map (bdSM_ok hst) (fun u cs => enorm_bdS_le s u cs) hu (TI_bdS s hu.1) s

/-- The sum over the position of the slot `0`. -/
def S1G (n : ℕ) : GOp (n + 2) (n + 1) where
  T := S1
  TM := S1M
  ok := S1M_ok
  pt u cs := enorm_S1_le u cs
  good _ hu := good_map S1M_ok (fun u cs => enorm_S1_le u cs) hu
    (TI_S1 hu.1 (good_slSum hu (j := (0 : Fin (n + 1)).succ) (Fin.succ_ne_zero _))) 0

/-- The insertion. -/
def insG (n : ℕ) : GOp (n + 1) (n + 2) where
  T := ins
  TM := insM
  ok := insM_ok
  pt u cs := enorm_ins_le u cs
  good _ hu := good_map insM_ok (fun u cs => enorm_ins_le u cs) hu (TI_ins hu.1) 0

end YMFlow.M2.Proofs.Curls
