module

public import YMFlow.M3.Proofs.Graphs.GraphT
public import YMFlow.M3.Proofs.Graphs.PairD

/-!
# x.graphs, stage 6p: traces of blocks in rotated coordinates

The traces `Tr(𝒩𝒟_is)` and `Tr(𝒩𝒟_i𝒩𝒟_j)` written with the blocks of `𝒩` and of the derivatives of `𝒟` (`T1`, `T2`). If the blocks are
rotated by orthogonal matrices at the sites (`BR`), the rotations at the summed sites cancel and the ones at the slots remain
(`BR.ld`). This is used for the change of coordinates at `Ũ^{(t)}` and for the translations by `bℤ⁴`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

variable {N : ℕ}

theorem sum_two {I : Type} [Fintype I] (f : (Fin 2 → I) → T3) : ∑ β : Fin 2 → I, f β = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv I) _ _ fun β => ?_
  refine congrArg f (funext fun r => ?_)
  fin_cases r <;> rfl

/-- The colour matrices. -/
abbrev CM (N : ℕ) : Type := Matrix (LieIdx N) (LieIdx N) T3

/-- Families of blocks of derivatives of `𝒟`. -/
abbrev DF (N : ℕ) : Type := (d : ℕ) → (Fin d → FLab N) → Link ℤ → Pt ℤ → CM N

/-- The ends of a link. -/
def eQ (e : Link ℤ) : Finset (Pt ℤ) := {e.1, e.tgt}

/-- The trace with one factor, of given blocks. -/
def T1 (b : ℕ) (NN : Pt ℤ → Link ℤ → CM N) (DD : Link ℤ → Pt ℤ → CM N) (e : Link ℤ) : T3 :=
  ∑ x ∈ eQ e, if InCoarseZ b x then 0 else (NN x e * DD e x).trace

/-- The trace with two factors, of given blocks. -/
def T2 (b : ℕ) (NN : Pt ℤ → Link ℤ → CM N) (DD DD' : Link ℤ → Pt ℤ → CM N) (e e' : Link ℤ) : T3 :=
  ∑ x ∈ eQ e', ∑ y ∈ eQ e, if InCoarseZ b x ∨ InCoarseZ b y then 0 else (NN x e * DD e y * (NN y e' * DD' e' x)).trace

/-- The vertices of `-log|det|` with one and two slots. -/
def LD (b : ℕ) (NN : Pt ℤ → Link ℤ → CM N) (DD : DF N) : (d : ℕ) → (Fin d → FLab N) → T3
  | 1, is => -T1 b NN (DD 1 is) (is 0).1
  | 2, is => -T1 b NN (DD 2 is) (is 0).1 + T2 b NN (DD 1 ![is 0]) (DD 1 ![is 1]) (is 0).1 (is 1).1
  | _, _ => 0

/-- The blocks `NN'`, `DD'` are `NN`, `DD` in rotated coordinates. -/
structure BR (NN' NN : Pt ℤ → Link ℤ → CM N) (DD' DD : DF N) (P : Pt ℤ → CM N) (R : Link ℤ → CM N) : Prop where
  nn : ∀ x e, NN' x e = (P x).transpose * NN x e * R e
  dd : ∀ d (js : Fin d → FLab N) e x, DD' d js e x =
    ∑ δ : Fin d → LieIdx N, (∏ r, R (js r).1 (δ r) (js r).2) • ((R e).transpose * DD d (fun r => ((js r).1, δ r)) e x * P x)
  rr : ∀ e, R e * (R e).transpose = 1
  pp : ∀ x, P x * (P x).transpose = 1

namespace BR

variable {NN' NN : Pt ℤ → Link ℤ → CM N} {DD' DD : DF N} {P : Pt ℤ → CM N} {R : Link ℤ → CM N} (h : BR NN' NN DD' DD P R)

include h

theorem nd {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (x y : Pt ℤ) : NN' x e * DD' d js e y =
    ∑ δ : Fin d → LieIdx N, (∏ r, R (js r).1 (δ r) (js r).2) •
      ((P x).transpose * (NN x e * DD d (fun r => ((js r).1, δ r)) e y) * P y) := by
  rw [h.nn, h.dd, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Matrix.mul_smul]
  refine congrArg _ ?_
  calc _ = (P x).transpose * NN x e * (R e * (R e).transpose) * DD d (fun r => ((js r).1, δ r)) e y * P y := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h.rr, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem tr_conj (x : Pt ℤ) (M : CM N) : ((P x).transpose * M * P x).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.pp, Matrix.one_mul]

theorem t1 (b : ℕ) {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) : T1 b NN' (DD' d js) e =
    ∑ δ : Fin d → LieIdx N, (∏ r, R (js r).1 (δ r) (js r).2) * T1 b NN (DD d fun r => ((js r).1, δ r)) e := by
  unfold T1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · simp
  · rw [h.nd, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, h.tr_conj]

theorem nd_one (p : FLab N) (x y : Pt ℤ) : NN' x p.1 * DD' 1 ![p] p.1 y =
    ∑ a, R p.1 a p.2 • ((P x).transpose * (NN x p.1 * DD 1 ![(p.1, a)] p.1 y) * P y) := by
  rw [h.nd]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (LieIdx N)) _ _ fun δ => ?_
  rw [Fin.prod_univ_one]
  have e1 : (fun r => ((![p] r).1, δ r)) = ![(p.1, δ 0)] := by funext r; rw [Subsingleton.elim r 0]; rfl
  rw [e1]
  rfl

theorem t2 (b : ℕ) (p q : FLab N) : T2 b NN' (DD' 1 ![p]) (DD' 1 ![q]) p.1 q.1 =
    ∑ a, ∑ a', R p.1 a p.2 * R q.1 a' q.2 * T2 b NN (DD 1 ![(p.1, a)]) (DD 1 ![(q.1, a')]) p.1 q.1 := by
  have key : ∀ x y, (NN' x p.1 * DD' 1 ![p] p.1 y * (NN' y q.1 * DD' 1 ![q] q.1 x)).trace =
      ∑ a, ∑ a', R p.1 a p.2 * R q.1 a' q.2 *
        (NN x p.1 * DD 1 ![(p.1, a)] p.1 y * (NN y q.1 * DD 1 ![(q.1, a')] q.1 x)).trace := fun x y => by
    rw [h.nd_one, h.nd_one, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    refine congrArg _ ?_
    set M := NN x p.1 * DD 1 ![(p.1, a)] p.1 y
    set M' := NN y q.1 * DD 1 ![(q.1, a')] q.1 x
    have e1 : (P x).transpose * M * P y * ((P y).transpose * M' * P x) =
        (P x).transpose * (M * (P y * (P y).transpose) * M') * P x := by simp only [Matrix.mul_assoc]
    rw [e1, h.tr_conj, h.pp, Matrix.mul_one]
  unfold T2
  simp only [Finset.mul_sum]
  have e2 : ∀ f : LieIdx N → LieIdx N → Pt ℤ → Pt ℤ → T3, ∑ a, ∑ a', ∑ x ∈ eQ q.1, ∑ y ∈ eQ p.1, f a a' x y =
      ∑ x ∈ eQ q.1, ∑ y ∈ eQ p.1, ∑ a, ∑ a', f a a' x y := fun f => by
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (LieIdx N))) (t := eQ q.1),
      Finset.sum_comm (s := (Finset.univ : Finset (LieIdx N))) (t := eQ p.1)]
  rw [e2]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · exact key x y

/-- **The rotation of the vertices.** -/
theorem ld (b : ℕ) {d : ℕ} (hd : d = 1 ∨ d = 2) (is : Fin d → FLab N) : LD b NN' DD' d is =
    ∑ β : Fin d → LieIdx N, (∏ r, R (is r).1 (β r) (is r).2) * LD b NN DD d fun r => ((is r).1, β r) := by
  rcases hd with rfl | rfl
  · refine (congrArg Neg.neg (h.t1 b is _)).trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ => (mul_neg _ _).symm
  · refine (congrArg₂ (· + ·) (congrArg Neg.neg (h.t1 b is _)) (h.t2 b (is 0) (is 1))).trans ?_
    have e := sum_two (I := LieIdx N) fun β => R (is 0).1 (β 0) (is 0).2 * R (is 1).1 (β 1) (is 1).2 *
        T2 b NN (DD 1 ![((is 0).1, β 0)]) (DD 1 ![((is 1).1, β 1)]) (is 0).1 (is 1).1
    rw [← Finset.sum_neg_distrib]
    refine (congrArg₂ (· + ·) rfl e.symm).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fin.prod_univ_two, ← mul_neg, ← mul_add]
    rfl

end BR

end YMFlow.M3.Proofs.Graphs
