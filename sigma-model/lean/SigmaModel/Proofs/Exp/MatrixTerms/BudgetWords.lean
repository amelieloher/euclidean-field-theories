module

public import SigmaModel.Proofs.Exp.MatrixTerms.Products
public import SigmaModel.Proofs.Exp.MatrixTerms.Jets

/-!
# Order of the alternating link budgets (L1608–L1614)

Each radial insertion costs two powers of the chord scale. The two endpoint
links of the tangent term supply an additional pair of small factors.
-/

public section

namespace SigmaModel.ExpMatrixTerms

@[expose] noncomputable def pairedBudget (a b : ℝ) : (j : ℕ) → Fin (2 * j) → ℝ
  | 0 => Fin.elim0
  | j + 1 => Fin.cons a (Fin.cons b (pairedBudget a b j))

@[expose] noncomputable def finalBudget (a b c : ℝ) : (j : ℕ) → Fin (2 * j + 2) → ℝ
  | 0 => Fin.cons a (Fin.cons c Fin.elim0)
  | j + 1 => Fin.cons a (Fin.cons b (finalBudget a b c j))

theorem pairedBudget_prod (a b : ℝ) (j : ℕ) :
    (∏ i, pairedBudget a b j i) = (a * b) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    change (∏ i : Fin (2 * j + 2), Fin.cons a (Fin.cons b (pairedBudget a b j)) i) = _
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih, pow_succ']
    ring

theorem finalBudget_prod (a b c : ℝ) (j : ℕ) :
    (∏ i, finalBudget a b c j i) = (a * b) ^ j * (a * c) := by
  induction j with
  | zero => simp [finalBudget, Fin.prod_univ_succ]
  | succ j ih =>
    change (∏ i : Fin (2 * j + 2 + 2), Fin.cons a (Fin.cons b (finalBudget a b c j)) i) = _
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [ih, pow_succ']
    ring

theorem pairedBudget_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ)
    (i : Fin (2 * j)) : 0 ≤ pairedBudget a b j i := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact ha
    · exact hb
    · exact ih

theorem finalBudget_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (j : ℕ)
    (i : Fin (2 * j + 2)) : 0 ≤ finalBudget a b c j i := by
  induction j with
  | zero => fin_cases i <;> assumption
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact ha
    · exact hb
    · exact ih

variable {G I : Type} {n : ℕ} {V : Config G n} {u a b c : ℝ}
  (C N Z : Config G n → Matrix I I ℝ) (x y : I)

theorem pairedLinks_jet
    (hC : JetAt 8 u (fun W => C W x y) V a)
    (hN : JetAt 8 u (fun W => N W x y) V b) (j : ℕ) (i : Fin (2 * j)) :
    JetAt 8 u (fun W => pairedLinks (C W) (N W) j i x y) V (pairedBudget a b j i) := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact hC
    · exact hN
    · exact ih

theorem finalLinks_jet
    (hC : JetAt 8 u (fun W => C W x y) V a)
    (hN : JetAt 8 u (fun W => N W x y) V b)
    (hZ : JetAt 8 u (fun W => Z W x y) V c) (j : ℕ) (i : Fin (2 * j + 2)) :
    JetAt 8 u (fun W => finalLinks (C W) (N W) (Z W) j i x y) V (finalBudget a b c j i) := by
  induction j with
  | zero => fin_cases i <;> assumption
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact hC
    · exact hN
    · exact ih

theorem pairedLinks_zero {I : Type} (C N : Matrix I I ℝ) (x y : I)
    (hC : C x y = 0) (hN : N x y = 0) (j : ℕ) (i : Fin (2 * j)) :
    pairedLinks C N j i x y = 0 := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact hC
    · exact hN
    · exact ih

theorem finalLinks_zero {I : Type} (C N Z : Matrix I I ℝ) (x y : I)
    (hC : C x y = 0) (hN : N x y = 0) (hZ : Z x y = 0) (j : ℕ) (i : Fin (2 * j + 2)) :
    finalLinks C N Z j i x y = 0 := by
  induction j with
  | zero => fin_cases i <;> assumption
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact hC
    · exact hN
    · exact ih

theorem tangentBudget_prod (a b c : ℝ) (j : ℕ) :
    (∏ i : Fin (2 * j + 3), Fin.cons c (finalBudget a b c j) i) =
      (a * b) ^ j * (a * c ^ 2) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, finalBudget_prod]
  ring

end SigmaModel.ExpMatrixTerms
