module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Ward.Ward02

/-!
# YMFlow.Lib.Ward.Ward03

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Mat`
- `YMFlow.M3.Proofs.Ward.Alg`
- `YMFlow.M3.Proofs.Ward.HaarE`
- `YMFlow.M3.Proofs.Ward.Wid`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- Decay – growth – decay. -/
theorem trip_dgd (hv : IsWt v) (hz : IsWt z) {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (hu : Vd v u)
    (hB : GG v z B) (hu' : Vd z u') : Trip u B u' := by
  refine ⟨fun c => sm_vd_vg hv hu (hB.col hz c), fun b => sm_vg_vd hz (hB.row hv b) hu', ?_⟩
  obtain ⟨K, C, hC, h1⟩ := hB
  obtain ⟨C1, hC1, h2⟩ := hu (K + 6)
  obtain ⟨C2, hC2, h3⟩ := hu' (K + 6)
  refine ((hv.prod hz).sm_of (C := C1 * C2 * C) fun p => ?_).1
  have p6 := ((hv.prod hz).pow_pos p 6).le
  have q1 := mul_nonneg (n3_nonneg (u p.1)) (hv.pow_pos p.1 (K + 6)).le
  calc n3 (u p.1 * B p.1 p.2 * u' p.2) * (v p.1 * z p.2) ^ 6
      ≤ n3 (u p.1) * n3 (B p.1 p.2) * n3 (u' p.2) * (v p.1 * z p.2) ^ 6 := n3_mul4_le _ _ _ p6
    _ ≤ n3 (u p.1) * (C * (v p.1 ^ K * z p.2 ^ K)) * n3 (u' p.2) * (v p.1 * z p.2) ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 _ _) (n3_nonneg _))
          (n3_nonneg _)) p6
    _ = n3 (u p.1) * v p.1 ^ (K + 6) * (n3 (u' p.2) * z p.2 ^ (K + 6)) * C := by ring
    _ ≤ C1 * C2 * C := mul_le_mul_of_nonneg_right (mul_le_mul (h2 _) (h3 _)
        (mul_nonneg (n3_nonneg _) (hz.pow_pos _ _).le) hC1) hC

/-- Growth – decay – growth. -/
theorem trip_gdg (hv : IsWt v) (hz : IsWt z) {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (hu : Vg v u)
    (hB : DD v z B) (hu' : Vg z u') : Trip u B u' := by
  refine ⟨fun c => sm_vg_vd hv hu (hB.col hz c), fun b => sm_vd_vg hz (hB.row hv b) hu', ?_⟩
  obtain ⟨K1, C1, hC1, h2⟩ := hu
  obtain ⟨K2, C2, hC2, h3⟩ := hu'
  obtain ⟨C, hC, h1⟩ := hB (K1 + K2 + 6)
  refine ((hv.prod hz).sm_of (C := C1 * C2 * C) fun p => ?_).1
  have p6 := ((hv.prod hz).pow_pos p 6).le
  have a1 := (hv.pow_pos p.1 K1).le; have a2 := (hz.pow_pos p.2 K2).le
  calc n3 (u p.1 * B p.1 p.2 * u' p.2) * (v p.1 * z p.2) ^ 6
      ≤ n3 (u p.1) * n3 (B p.1 p.2) * n3 (u' p.2) * (v p.1 * z p.2) ^ 6 := n3_mul4_le _ _ _ p6
    _ ≤ (C1 * v p.1 ^ K1) * n3 (B p.1 p.2) * (C2 * z p.2 ^ K2) * (v p.1 * z p.2) ^ 6 := by
        refine mul_le_mul_of_nonneg_right ?_ p6
        exact mul_le_mul (mul_le_mul_of_nonneg_right (h2 _) (n3_nonneg _)) (h3 _) (n3_nonneg _)
          (mul_nonneg (mul_nonneg hC1 a1) (n3_nonneg _))
    _ = C1 * C2 * (n3 (B p.1 p.2) * (v p.1 ^ (K1 + 6) * z p.2 ^ (K2 + 6))) := by ring
    _ ≤ C1 * C2 * (n3 (B p.1 p.2) * (v p.1 ^ (K1 + K2 + 6) * z p.2 ^ (K1 + K2 + 6))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (hv.pow_le _ (by omega))
          (hz.pow_le _ (by omega)) (hz.pow_pos _ _).le (hv.pow_pos _ _).le) (n3_nonneg _)) (mul_nonneg hC1 hC2)
    _ ≤ C1 * C2 * C := mul_le_mul_of_nonneg_left (h1 _ _) (mul_nonneg hC1 hC2)

/-- Decay – local – growth. -/
theorem trip_dlg (hv : IsWt v) (hz : IsWt z) {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (hu : Vd v u)
    (hB : GD v z B) (hu' : Vg z u') : Trip u B u' := by
  refine ⟨fun c => sm_vd_vg hv hu ((hB.gg hz hv).col hz c), fun b => sm_vd_vg hz (hB.row hv b) hu', ?_⟩
  obtain ⟨K2, C2, hC2, h3⟩ := hu'
  obtain ⟨m, C, hC, h1⟩ := hB (K2 + 6)
  obtain ⟨C1, hC1, h2⟩ := hu (m + 6)
  refine ((hv.prod hz).sm_of (C := C1 * C2 * C) fun p => ?_).1
  have p6 := ((hv.prod hz).pow_pos p 6).le
  have q := mul_nonneg (mul_nonneg (n3_nonneg (u p.1)) (hv.pow_pos p.1 6).le) hC2
  calc n3 (u p.1 * B p.1 p.2 * u' p.2) * (v p.1 * z p.2) ^ 6
      ≤ n3 (u p.1) * n3 (B p.1 p.2) * n3 (u' p.2) * (v p.1 * z p.2) ^ 6 := n3_mul4_le _ _ _ p6
    _ ≤ n3 (u p.1) * n3 (B p.1 p.2) * (C2 * z p.2 ^ K2) * (v p.1 * z p.2) ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h3 _)
          (mul_nonneg (n3_nonneg _) (n3_nonneg _))) p6
    _ = n3 (u p.1) * v p.1 ^ 6 * C2 * (n3 (B p.1 p.2) * z p.2 ^ (K2 + 6)) := by ring
    _ ≤ n3 (u p.1) * v p.1 ^ 6 * C2 * (C * v p.1 ^ m) := mul_le_mul_of_nonneg_left (h1 _ _) q
    _ = n3 (u p.1) * v p.1 ^ (m + 6) * (C2 * C) := by ring
    _ ≤ C1 * (C2 * C) := mul_le_mul_of_nonneg_right (h2 _) (mul_nonneg hC2 hC)
    _ = C1 * C2 * C := by ring

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Trip

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem symm {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (h : Trip u' (tp B) u) : Trip u B u' := by
  refine ⟨fun c => ?_, fun b => ?_, ?_⟩
  · have := h.2.1 c; simpa only [tp, mul_comm] using this
  · have := h.1 b; simpa only [tp, mul_comm] using this
  · have := h.2.2.swap
    refine this.comp_inj (g := id) Function.injective_id |>.congr fun p => ?_
    show n3 (u' p.2 * B p.1 p.2 * u p.1) = n3 (u p.1 * B p.1 p.2 * u' p.2)
    congr 1; ring

end YMFlow.Lib.Ward.Trip

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- Growth – local – decay. -/
theorem trip_gld (hv : IsWt v) (hz : IsWt z) {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (hu : Vg v u)
    (hB : LL v z B) (hu' : Vd z u') : Trip u B u' := (trip_dlg hz hv hu' hB.2 hu).symm

theorem mm_assoc_of {A : α → β → T3} {B : β → γ → T3} {C : γ → δ → T3}
    (h : ∀ a d, Trip (A a) B fun c => C c d) : mm (mm A B) C = mm A (mm B C) := by
  funext a d; exact (h a d).assoc

theorem assoc_gdg (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : α → β → T3} {B : β → γ → T3}
    {C : γ → δ → T3} (hA : GG w v A) (hB : DD v z B) (hC : GG z y C) : mm (mm A B) C = mm A (mm B C) :=
  mm_assoc_of fun a d => trip_gdg hv hz (hA.row hw a) hB (hC.col hy d)

theorem assoc_dgd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : α → β → T3} {B : β → γ → T3}
    {C : γ → δ → T3} (hA : LL w v A) (hB : GG v z B) (hC : LL z y C) : mm (mm A B) C = mm A (mm B C) :=
  mm_assoc_of fun a d => trip_dgd hv hz (hA.row hw a) hB (hC.col hy d)

theorem assoc_dlg (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : α → β → T3} {B : β → γ → T3}
    {C : γ → δ → T3} (hA : LL w v A) (hB : LL v z B) (hC : GG z y C) : mm (mm A B) C = mm A (mm B C) :=
  mm_assoc_of fun a d => trip_dlg hv hz (hA.row hw a) hB.1 (hC.col hy d)

theorem assoc_gld (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : α → β → T3} {B : β → γ → T3}
    {C : γ → δ → T3} (hA : GG w v A) (hB : LL v z B) (hC : LL z y C) : mm (mm A B) C = mm A (mm B C) :=
  mm_assoc_of fun a d => trip_gld hv hz (hA.row hw a) hB (hC.col hy d)

/-- The double sum of `tr(PQ)`. -/
theorem sm_tr (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {Q : β → α → T3} (hP : GG w v P) (hQ : DD v w Q) :
    Sm fun p : α × β => P p.1 p.2 * Q p.2 p.1 := by
  obtain ⟨K, C, hC, h1⟩ := hP
  obtain ⟨C', hC', h2⟩ := hQ (K + 6)
  refine ((hw.prod hv).sm_of (C := C * C') fun p => ?_).1
  have p6 := ((hw.prod hv).pow_pos p 6).le
  calc n3 (P p.1 p.2 * Q p.2 p.1) * (w p.1 * v p.2) ^ 6 ≤ n3 (P p.1 p.2) * n3 (Q p.2 p.1) * (w p.1 * v p.2) ^ 6 :=
        n3_mul3_le _ _ p6
    _ ≤ C * (w p.1 ^ K * v p.2 ^ K) * n3 (Q p.2 p.1) * (w p.1 * v p.2) ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 _ _) (n3_nonneg _)) p6
    _ = C * (n3 (Q p.2 p.1) * (v p.2 ^ (K + 6) * w p.1 ^ (K + 6))) := by ring
    _ ≤ C * C' := mul_le_mul_of_nonneg_left (h2 _ _) hC

theorem tr_mm (P : α → β → T3) (Q : β → α → T3) : tr (mm P Q) = ∑' a, ∑' b, P a b * Q b a := rfl

theorem tr_comm (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {Q : β → α → T3} (hP : GG w v P) (hQ : DD v w Q) :
    tr (mm P Q) = tr (mm Q P) := by
  rw [tr_mm, tr_mm, (sm_tr hw hv hP hQ).tsum_comm (f := fun p : α × β => P p.1 p.2 * Q p.2 p.1)]
  simp only [mul_comm]

theorem tr_eq_prod (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {Q : β → α → T3} (hP : GG w v P)
    (hQ : DD v w Q) : tr (mm P Q) = ∑' p : α × β, P p.1 p.2 * Q p.2 p.1 :=
  ((sm_tr hw hv hP hQ).tsum_prod (f := fun p : α × β => P p.1 p.2 * Q p.2 p.1)).symm

theorem tr_tp (A : α → α → T3) : tr (tp A) = tr A := rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.DD

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem sm_diag (hw : IsWt w) {A : α → α → T3} (h : DD w w A) : Sm fun a => A a a := by
  obtain ⟨C, hC, h1⟩ := h 3
  exact (hw.sm_of (C := C) fun a => (le_of_eq (by ring)).trans (h1 a a)).1

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem tr_add {A B : α → α → T3} (hA : Sm fun a => A a a) (hB : Sm fun a => B a a) :
    tr (fun a b => A a b + B a b) = tr A + tr B := hA.summable.tsum_add hB.summable

theorem tr_sub {A B : α → α → T3} (hA : Sm fun a => A a a) (hB : Sm fun a => B a a) :
    tr (fun a b => A a b - B a b) = tr A - tr B := hA.summable.tsum_sub hB.summable

/-- `tr(P(QR)) = tr((RP)Q)`-type exchange for a product of decaying matrices. -/
theorem sm_diag_mm (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {Q : β → α → T3} (hP : GG w v P)
    (hQ : DD v w Q) : Sm fun a => mm P Q a a :=
  (sm_tr hw hv hP hQ).iter (f := fun p : α × β => P p.1 p.2 * Q p.2 p.1)

theorem mm_add_right {A : α → β → T3} {B C : β → γ → T3} (hB : ∀ a c, Sm fun b => A a b * B b c)
    (hC : ∀ a c, Sm fun b => A a b * C b c) :
    mm A (fun b c => B b c + C b c) = fun a c => mm A B a c + mm A C a c := by
  funext a c; unfold mm
  simp only [mul_add]
  exact (hB a c).summable.tsum_add (hC a c).summable

theorem mm_add_left {A B : α → β → T3} {C : β → γ → T3} (hA : ∀ a c, Sm fun b => A a b * C b c)
    (hB : ∀ a c, Sm fun b => B a b * C b c) :
    mm (fun a b => A a b + B a b) C = fun a c => mm A C a c + mm B C a c := by
  funext a c; unfold mm
  simp only [add_mul]
  exact (hA a c).summable.tsum_add (hB a c).summable

theorem mm_sub_left {A B : α → β → T3} {C : β → γ → T3} (hA : ∀ a c, Sm fun b => A a b * C b c)
    (hB : ∀ a c, Sm fun b => B a b * C b c) :
    mm (fun a b => A a b - B a b) C = fun a c => mm A C a c - mm B C a c := by
  funext a c; unfold mm
  simp only [sub_mul]
  exact (hA a c).summable.tsum_sub (hB a c).summable

theorem mm_neg_right (A : α → β → T3) (B : β → γ → T3) : mm A (fun b c => -B b c) = fun a c => -mm A B a c := by
  funext a c; unfold mm; simp only [mul_neg]; exact tsum_neg

theorem mm_neg_left (A : α → β → T3) (B : β → γ → T3) : mm (fun a b => -A a b) B = fun a c => -mm A B a c := by
  funext a c; unfold mm; simp only [neg_mul]; exact tsum_neg

/-- The identity matrix. -/
def I3 [DecidableEq α] : α → α → T3 := fun a b => if a = b then 1 else 0

theorem mm_one_left [DecidableEq α] (B : α → γ → T3) : mm I3 B = B := by
  funext a c; unfold mm I3
  rw [tsum_eq_single a fun b hb => by rw [if_neg (Ne.symm hb), zero_mul]]
  rw [if_pos rfl, one_mul]

theorem mm_one_right [DecidableEq γ] (B : α → γ → T3) : mm B I3 = B := by
  funext a c; unfold mm I3
  rw [tsum_eq_single c fun b hb => by rw [if_neg hb, mul_zero]]
  rw [if_pos rfl, mul_one]

/-- `L P X = tr(PX)`. -/
def L (P : α → β → T3) (X : β → α → T3) : T3 := tr (mm P X)

theorem L_eq (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X : β → α → T3} (hP : GG w v P) (hX : DD v w X) :
    L P X = ∑' p : α × β, P p.1 p.2 * X p.2 p.1 := tr_eq_prod hw hv hP hX

theorem L_comm (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X : β → α → T3} (hP : GG w v P) (hX : DD v w X) :
    L P X = tr (mm X P) := tr_comm hw hv hP hX

theorem L_add (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X X' : β → α → T3} (hP : GG w v P) (hX : DD v w X)
    (hX' : DD v w X') : L P (fun b a => X b a + X' b a) = L P X + L P X' := by
  rw [L_eq hw hv hP hX, L_eq hw hv hP hX', L_eq hw hv hP (hX.add hv hw hX'),
    ← (sm_tr hw hv hP hX).summable.tsum_add (sm_tr hw hv hP hX').summable]
  exact tsum_congr fun p => mul_add _ _ _

theorem L_neg (P : α → β → T3) (X : β → α → T3) : L P (fun b a => -X b a) = -L P X := by
  unfold L tr mm
  simp only [mul_neg, tsum_neg]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.DD

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem neg {A : α → β → T3} (hA : DD w v A) : DD w v fun a b => -A a b := by
  have := hA.smul (-1); simpa only [neg_smul, one_smul] using this

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem L_sub (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X X' : β → α → T3} (hP : GG w v P) (hX : DD v w X)
    (hX' : DD v w X') : L P (fun b a => X b a - X' b a) = L P X - L P X' := by
  have := L_add hw hv hP hX hX'.neg
  simp only [← sub_eq_add_neg] at this
  rw [this, L_neg, sub_eq_add_neg]

theorem L_mul (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X : β → α → T3} (c : T3) (hP : GG w v P)
    (hX : DD v w X) : L P (fun b a => c * X b a) = c * L P X := by
  rw [L_eq hw hv hP hX, L_eq hw hv hP (hX.mul c hv hw), ← (sm_tr hw hv hP hX).summable.tsum_mul_left]
  exact tsum_congr fun p => by ring

theorem L_zero (P : α → β → T3) : L P (fun _ _ => 0) = 0 := by
  unfold L tr mm; simp

theorem L_sum {ι : Type*} (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} (s : Finset ι) {X : ι → β → α → T3}
    (hP : GG w v P) (hX : ∀ i ∈ s, DD v w (X i)) :
    L P (fun b a => ∑ i ∈ s, X i b a) = ∑ i ∈ s, L P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L_zero P
  | insert j s hj ih =>
    have h1 := hX j (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, DD v w (X i) := fun i hi => hX i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    rw [L_add hw hv hP h1 (DD.sum hv hw s h2), ih h2]

theorem L_tp (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X : β → α → T3} (hP : GG w v P) (hX : DD v w X) :
    L (tp P) (tp X) = L P X := by
  rw [L_comm hw hv hP hX]
  unfold L
  rw [← tr_tp, tp_mm]
  rfl

/-- `tr(P(XY)) = tr((YP)X)`. -/
theorem cyc3 (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {P : γ → α → T3} {X : α → β → T3} {Y : β → γ → T3}
    (hP : GG z w P) (hX : DD w v X) (hY : LL v z Y) : L P (mm X Y) = L (mm Y P) X := by
  rw [L_comm hz hw hP (hX.mm_ll hw hv hz hY), L_comm hv hw (hY.mm_gg hv hz hw hP) hX,
    assoc_dlg hw hv hz hw (hX.ll hw hv) hY hP]

/-- `tr(P(YX)) = tr((PY)X)`. -/
theorem cyc3' (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {P : α → β → T3} {Y : β → γ → T3} {X : γ → α → T3}
    (hP : GG w v P) (hY : LL v z Y) (hX : DD z w X) : L P (mm Y X) = L (mm P Y) X := by
  unfold L; rw [assoc_gld hw hv hz hw hP hY (hX.ll hz hw)]

/-- Polynomial growth of a fixed order in the first label, decay in the second. -/
def GU (w : α → ℝ) (v : β → ℝ) (A : α → β → T3) : Prop :=
  ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, n3 (A a b) * v b ^ K ≤ C * w a ^ m

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GG

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem mm_dd_gu (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : GG w v A) (hB : DD v z B) : GU w z (mm A B) := by
  obtain ⟨K, C, hC, h1⟩ := hA
  refine ⟨K, fun Q => ?_⟩
  obtain ⟨C', hC', h2⟩ := hB (Q + K + 6)
  refine ⟨C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a c => ?_⟩
  have hzQ := hz.pow_pos c Q
  rw [← le_div_iff₀ hzQ]
  refine ((hv.sm_of (C := C * C' * w a ^ K / z c ^ Q) fun b => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ hzQ]
  have p6 := (hv.pow_pos b 6).le
  have hA0 := mul_nonneg hC (hw.pow_pos a K).le
  calc n3 (A a b * B b c) * v b ^ 6 * z c ^ Q ≤ n3 (A a b) * n3 (B b c) * v b ^ 6 * z c ^ Q :=
        mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) hzQ.le
    _ ≤ C * (w a ^ K * v b ^ K) * n3 (B b c) * v b ^ 6 * z c ^ Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a b)
          (n3_nonneg _)) p6) hzQ.le
    _ = C * w a ^ K * (n3 (B b c) * (v b ^ (K + 6) * z c ^ Q)) := by ring
    _ ≤ C * w a ^ K * (n3 (B b c) * (v b ^ (Q + K + 6) * z c ^ (Q + K + 6))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (hv.pow_le b (by omega))
          (hz.pow_le c (by omega)) hzQ.le (hv.pow_pos b _).le) (n3_nonneg _)) hA0
    _ ≤ C * w a ^ K * C' := mul_le_mul_of_nonneg_left (h2 b c) hA0
    _ = C * C' * w a ^ K := by ring

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- The double sum of `tr(AB)` for `A`, `B` in `GU`. -/
theorem sm_tr_gu (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} {B : β → α → T3} (hA : GU w v A)
    (hB : GU v w B) : Sm fun p : α × β => A p.1 p.2 * B p.2 p.1 := by
  obtain ⟨m, h1⟩ := hA
  obtain ⟨m', h2⟩ := hB
  obtain ⟨C, hC, h1⟩ := h1 (m' + 6)
  obtain ⟨C', hC', h2⟩ := h2 (m + 6)
  refine ((hw.prod hv).sm_of (C := C * C') fun p => ?_).1
  have hm := hw.pow_pos p.1 m
  have hm' := hv.pow_pos p.2 m'
  have key : n3 (A p.1 p.2) * n3 (B p.2 p.1) * (w p.1 * v p.2) ^ 6 * (w p.1 ^ m * v p.2 ^ m') ≤
      C * C' * (w p.1 ^ m * v p.2 ^ m') := by
    calc _ = n3 (A p.1 p.2) * v p.2 ^ (m' + 6) * (n3 (B p.2 p.1) * w p.1 ^ (m + 6)) := by ring
      _ ≤ C * w p.1 ^ m * (C' * v p.2 ^ m') := mul_le_mul (h1 _ _) (h2 _ _)
          (mul_nonneg (n3_nonneg _) (hw.pow_pos _ _).le) (mul_nonneg hC hm.le)
      _ = _ := by ring
  exact (n3_mul3_le _ _ ((hw.prod hv).pow_pos p 6).le).trans (le_of_mul_le_mul_right key (mul_pos hm hm'))

/-- `tr(P(X(QY))) = tr(Q(Y(PX)))`. -/
theorem cyc4 (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {P : α → β → T3} {X : β → γ → T3}
    {Q : γ → δ → T3} {Y : δ → α → T3} (hP : GG w v P) (hX : DD v z X) (hQ : GG z y Q) (hY : DD y w Y) :
    L P (mm X (mm Q Y)) = L Q (mm Y (mm P X)) := by
  have e1 := assoc_gdg hw hv hz hw hP hX ((hQ.mm_dd hz hy hw hY).gg hw hz)
  have e2 := assoc_gdg hz hy hw hz hQ hY ((hP.mm_dd hw hv hz hX).gg hz hw)
  unfold L
  rw [← e1, ← e2, tr_mm, tr_mm, (sm_tr_gu hw hz (hP.mm_dd_gu hw hv hz hX) (hQ.mm_dd_gu hz hy hw hY)).tsum_comm
    (f := fun p : α × γ => mm P X p.1 p.2 * mm Q Y p.2 p.1)]
  simp only [mul_comm]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

/-- The vertices on a space with field labels `F` and gauge labels `Gp`. -/
structure VD (F Gp : Type) where
  /-- The weight of a field label. -/
  wF : F → ℝ
  /-- The weight of a gauge label. -/
  wG : Gp → ℝ
  /-- The second derivatives of `Φ`. -/
  K : F → F → T3
  /-- `𝒟(k,φ)`. -/
  D : F → Gp → T3
  /-- The third derivatives of `Φ`. -/
  S : F → F → F → T3
  /-- The fourth derivatives of `Φ`. -/
  V4 : F → F → F → F → T3
  /-- `𝒟_i(k,φ)`. -/
  D1 : F → F → Gp → T3
  /-- `𝒟_{ij}(k,φ)`. -/
  D2 : F → F → F → Gp → T3
  /-- `∂_i𝒲`. -/
  W1 : F → T3
  /-- `∂_i∂_j𝒲`. -/
  W2 : F → F → T3
  /-- The structure constants: `[φ,ψ] = Σ_ω (CC φ ω ψ) ω`. -/
  CC : Gp → Gp → Gp → T3
  /-- The field labels at a gauge label. -/
  supp : Gp → Finset F

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} (v : VD F Gp)

/-- `B_φ(k,a) = 𝒟_a(k,φ)`. -/
def B (φ : Gp) : F → F → T3 := fun k a => v.D1 a k φ

/-- `B_{iφ}(k,b) = 𝒟_{ib}(k,φ)`. -/
def Bi (i : F) (φ : Gp) : F → F → T3 := fun k b => v.D2 i b k φ

/-- `H_c(a,ψ) = 𝒟_a(c,ψ)`. -/
def H (c : F) : F → Gp → T3 := fun a ψ => v.D1 a c ψ

/-- `𝒟_{··}(k,φ)`. -/
def DD2 (k : F) (φ : Gp) : F → F → T3 := fun a b => v.D2 a b k φ

/-- `R_i(a,ψ) = Σ_c 𝒦_{ic}𝒟_a(c,ψ)`. -/
def R (i : F) : F → Gp → T3 := fun a ψ => ∑' c, v.K i c * v.D1 a c ψ

/-- The bounds, the symmetries and the identities of the vertices. -/
structure Ok : Prop where
  hF : IsWt v.wF
  hG : IsWt v.wG
  K_ll : LL v.wF v.wF v.K
  K_symm : ∀ i j, v.K i j = v.K j i
  D_ll : LL v.wF v.wG v.D
  S_dd : ∀ i, DD v.wF v.wF (v.S i)
  S_symm : ∀ i a b, v.S i a b = v.S a i b
  S_symm' : ∀ i a b, v.S i a b = v.S i b a
  V_dd : ∀ i j, DD v.wF v.wF (v.V4 i j)
  V_symm : ∀ i j a b, v.V4 i j a b = v.V4 i j b a
  V_symm' : ∀ i j a b, v.V4 i j a b = v.V4 j i a b
  E_dd : ∀ i, DD v.wF v.wG (v.D1 i)
  B_dd : ∀ φ, DD v.wF v.wF (v.B φ)
  H_dd : ∀ c, DD v.wF v.wG (v.H c)
  D1_dec : ∀ K : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ a c ψ, n3 (v.D1 a c ψ) * (v.wF a ^ K * v.wG ψ ^ K) ≤ C * v.wF c ^ m
  E2_dd : ∀ i j, DD v.wF v.wG (v.D2 i j)
  Bi_dd : ∀ i φ, DD v.wF v.wF (v.Bi i φ)
  DD2_dd : ∀ k φ, DD v.wF v.wF (v.DD2 k φ)
  D2_symm : ∀ i j k φ, v.D2 i j k φ = v.D2 j i k φ
  W2_symm : ∀ i j, v.W2 i j = v.W2 j i
  C_dd : ∀ φ, DD v.wG v.wG (v.CC φ)
  D_supp : ∀ φ k, k ∉ v.supp φ → v.D k φ = 0
  D1_supp : ∀ φ i k, k ∉ v.supp φ → v.D1 i k φ = 0
  D2_supp : ∀ φ i j k, k ∉ v.supp φ → v.D2 i j k φ = 0
  S2 : ∀ φ i j, ∑ k ∈ v.supp φ, (v.S i j k * v.D k φ + v.D1 i k φ * v.K k j + v.K i k * v.D1 j k φ) = 0
  S3 : ∀ φ i a b, ∑ k ∈ v.supp φ, (v.V4 i k a b * v.D k φ + v.S i a k * v.D1 b k φ + v.S i b k * v.D1 a k φ +
    v.S a b k * v.D1 i k φ + v.K i k * v.D2 a b k φ + v.K a k * v.D2 i b k φ + v.K b k * v.D2 i a k φ) = 0
  H0 : ∀ φ, ∑ k ∈ v.supp φ, v.W1 k * v.D k φ = ∑ k ∈ v.supp φ, v.D1 k k φ
  H1 : ∀ φ i, ∑ k ∈ v.supp φ, (v.W2 i k * v.D k φ + v.W1 k * v.D1 i k φ) = ∑ k ∈ v.supp φ, v.D2 i k k φ
  C0 : ∀ φ ψ k, ∑ j ∈ v.supp φ, v.D j φ * v.D1 j k ψ =
    ∑ j ∈ v.supp ψ, v.D j ψ * v.D1 j k φ + ∑' ω, v.D k ω * v.CC φ ω ψ
  C1 : ∀ φ ψ i k, ∑ j ∈ v.supp φ, (v.D1 i j φ * v.D1 j k ψ + v.D j φ * v.D2 i j k ψ) =
    ∑ j ∈ v.supp ψ, (v.D1 i j ψ * v.D1 j k φ + v.D j ψ * v.D2 i j k φ) + ∑' ω, v.D1 i k ω * v.CC φ ω ψ
  trC : ∀ φ, ∑' ψ, v.CC φ ψ ψ = 0

open Classical in
/-- A pair. -/
structure IsP (G : F → F → T3) (Nk : Gp → F → T3) : Prop where
  G_gg : GG v.wF v.wF G
  G_symm : ∀ i j, G i j = G j i
  N_gg : GG v.wG v.wF Nk
  GK : ∀ i j, mm G v.K i j + mm v.D Nk i j = I3 i j
  ND : mm Nk v.D = I3

/-- The tadpole. -/
def P (G : F → F → T3) (Nk : Gp → F → T3) (i : F) : T3 :=
  v.W1 i + (1 / 2 : ℝ) • L G (v.S i) - L Nk (v.D1 i)

/-- `Σ_{ij}`. -/
def Sig (G : F → F → T3) (Nk : Gp → F → T3) (i j : F) : T3 :=
  v.W2 i j + (1 / 2 : ℝ) • L G (v.V4 i j) - (1 / 2 : ℝ) • L G (mm (v.S i) (mm G (v.S j))) - L Nk (v.D2 i j) +
    L Nk (mm (v.D1 i) (mm Nk (v.D1 j)))

/-- `𝒴`. -/
def Y (G : F → F → T3) (Nk : Gp → F → T3) (k : F) (φ : Gp) : T3 :=
  L G (mm (v.H k) (mm Nk (v.B φ))) - (1 / 2 : ℝ) • L G (v.DD2 k φ)

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem expSU_mem_image_neg (H : HaarChart N) {V : SU N} (hV : V ∈ expSU '' Metric.ball (0 : Lie N) H.r) :
    V⁻¹ ∈ expSU '' Metric.ball (0 : Lie N) H.r := by
  obtain ⟨X, hX, rfl⟩ := hV
  exact ⟨-X, by simpa using hX, YMFlow.Lib.SUChart.expSU_neg X⟩

theorem continuous_mul_of_tsupport {E : Type*} [TopologicalSpace E] {g h : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : Continuous g) (hsub : tsupport g ⊆ U) (hh : ContinuousOn h U) : Continuous fun x => g x * h x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hg.continuousAt.mul (hh.continuousAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport g := fun h' => hx (hsub h')
    have h0 : (fun y => g y * h y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    exact (continuousAt_const.congr h0.symm)

/-- Haar measure of the compact group `SU(N)` is inversion invariant (a left invariant probability measure is
`haarSU N`; right translates and the inverse of `haarSU N` are such). -/
theorem haarSU_isInvInvariant : (haarSU N).IsInvInvariant := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : (haarSU N).IsHaarMeasure := by unfold haarSU; infer_instance
  have key : ∀ ν : Measure (SU N), IsMulLeftInvariant ν → IsProbabilityMeasure ν → ν = haarSU N := by
    intro ν _ _
    have h := isMulInvariant_eq_smul_of_compactSpace ν (haarSU N)
    have hu := congrArg (fun m : Measure (SU N) => m Set.univ) h
    simp only [Measure.smul_apply, measure_univ] at hu
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    have hc : ν.haarScalarFactor (haarSU N) = 1 := by exact_mod_cast hu.symm
    rw [h, hc, one_smul]
  haveI : IsMulRightInvariant (haarSU N) :=
    ⟨fun g => key _ inferInstance (Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable)⟩
  exact ⟨key _ inferInstance (Measure.isProbabilityMeasure_map measurable_inv.aemeasurable)⟩

/-- `∫_B g(-X)J(X) = ∫_B g(X)J(X)` (Haar measure is inversion invariant). -/
theorem setIntegral_comp_neg_J (H : HaarChart N) (g : Lie N → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∫ X in Metric.ball (0 : Lie N) H.r, g (-X) * H.J X = ∫ X in Metric.ball (0 : Lie N) H.r, g X * H.J X := by
  haveI := isProbabilityMeasure_haarSU N
  haveI := haarSU_isInvInvariant (N := N)
  set B := Metric.ball (0 : Lie N) H.r
  set Im := expSU '' B
  have hIm : MeasurableSet Im := H.image_open.measurableSet
  classical
  set f : SU N → ℝ := Im.piecewise (fun V => g (H.inv (V : YMFlow.Lib.SUChart.Mat N))) fun _ => 0
  have hcont : ContinuousOn (fun V : SU N => g (H.inv (V : YMFlow.Lib.SUChart.Mat N))) Im := by
    rintro V ⟨X, hX, rfl⟩
    exact (hg.continuousAt.comp ((H.inv_smooth X hX).continuousAt.comp
      continuous_subtype_val.continuousAt)).continuousWithinAt
  have hmeas : Measurable f := hcont.measurable_piecewise continuousOn_const hIm
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
  have hfi : Integrable f (haarSU N) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall fun V => ?_)
    by_cases hV : V ∈ Im
    · simp only [f, Set.piecewise_eq_of_mem _ _ _ hV]; exact hC _
    · simp only [f, Set.piecewise_eq_of_notMem _ _ _ hV, norm_zero]
      exact le_trans (norm_nonneg _) (hC 0)
  have hf0 : ∀ V, V ∉ Im → f V = 0 := fun V hV => Set.piecewise_eq_of_notMem _ _ _ hV
  have hfe : ∀ X ∈ B, f (expSU X) = g X := fun X hX => by
    rw [show f (expSU X) = g (H.inv (expSU X : YMFlow.Lib.SUChart.Mat N)) from
      Set.piecewise_eq_of_mem _ _ _ (Set.mem_image_of_mem _ hX)]
    exact congrArg g (H.inv_left X hX)
  have e1 := H.changeVariables f hfi hf0
  have e2 := H.changeVariables (fun V => f V⁻¹) hfi.comp_inv (fun V hV => hf0 _ fun h' => hV (by
    simpa using expSU_mem_image_neg H h'))
  rw [integral_inv_eq_self, e1] at e2
  have h1 : ∫ X in B, f (expSU X) * H.J X = ∫ X in B, g X * H.J X :=
    setIntegral_congr_fun measurableSet_ball fun X hX => by simp only [hfe X hX]
  have h2 : ∫ X in B, f (expSU X)⁻¹ * H.J X = ∫ X in B, g (-X) * H.J X :=
    setIntegral_congr_fun measurableSet_ball fun X hX => by
      simp only [← YMFlow.Lib.SUChart.expSU_neg, hfe (-X) (by simpa [B] using hX)]
  rw [← h1, ← h2, e2]

/-- `∫_B g(-X)J(X) = ∫_B g(X)J(-X)` (Lebesgue measure is invariant under `X ↦ -X`). -/
theorem setIntegral_neg_ball (H : HaarChart N) (F : Lie N → ℝ) :
    ∫ X in Metric.ball (0 : Lie N) H.r, F (-X) = ∫ X in Metric.ball (0 : Lie N) H.r, F X := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_neg_eq_self]
  congr 1
  funext X
  by_cases hX : X ∈ Metric.ball (0 : Lie N) H.r
  · have hX' : -X ∈ Metric.ball (0 : Lie N) H.r := by simpa using hX
    rw [Set.indicator_of_mem hX', Set.indicator_of_mem hX, neg_neg]
  · have hX' : -X ∉ Metric.ball (0 : Lie N) H.r := by simpa using hX
    rw [Set.indicator_of_notMem hX', Set.indicator_of_notMem hX]

theorem continuousOn_J (H : HaarChart N) : ContinuousOn H.J (Metric.ball (0 : Lie N) H.r) :=
  H.J_smooth.continuousOn

theorem continuousOn_J_neg (H : HaarChart N) : ContinuousOn (fun X => H.J (-X)) (Metric.ball (0 : Lie N) H.r) :=
  (continuousOn_J H).comp continuous_neg.continuousOn fun X hX => by simpa using hX

/-- **`J` is even on the ball.** -/
theorem J_neg (H : HaarChart N) {X : Lie N} (hX : X ∈ Metric.ball (0 : Lie N) H.r) : H.J (-X) = H.J X := by
  set B := Metric.ball (0 : Lie N) H.r
  have hB : IsOpen B := Metric.isOpen_ball
  set f : Lie N → ℝ := fun X => H.J (-X) - H.J X
  have hfc : ContinuousOn f B := (continuousOn_J_neg H).sub (continuousOn_J H)
  have hae : ∀ᵐ x ∂(volume : Measure (Lie N)), x ∈ B → f x = 0 := by
    refine hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hfc.locallyIntegrableOn (μ := volume) measurableSet_ball) ?_
    intro g hg hgs hsub
    have c1 := continuous_mul_of_tsupport hB hg.continuous hsub (continuousOn_J_neg H)
    have c2 := continuous_mul_of_tsupport hB hg.continuous hsub (continuousOn_J H)
    have i1 := c1.integrable_of_hasCompactSupport (μ := volume) (hgs.mul_right (f' := fun X => H.J (-X)))
    have i2 := c2.integrable_of_hasCompactSupport (μ := volume) (hgs.mul_right (f' := H.J))
    have hz : ∀ x ∉ B, g x • f x = 0 := fun x hx => by
      have : x ∉ tsupport g := fun h' => hx (hsub h')
      rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simp only [f, smul_eq_mul, mul_sub]
    rw [integral_sub i1.integrableOn i2.integrableOn, ← setIntegral_comp_neg_J H g hg.continuous hgs]
    have := setIntegral_neg_ball H (fun X => g X * H.J (-X))
    simp only [neg_neg] at this
    rw [this, sub_self]
  by_contra hne
  have hne' : f X ≠ 0 := sub_ne_zero.2 hne
  have hopen : IsOpen (B ∩ f ⁻¹' {0}ᶜ) := hfc.isOpen_inter_preimage hB isOpen_compl_singleton
  have hpos : 0 < volume (B ∩ f ⁻¹' {0}ᶜ) := IsOpen.measure_pos (volume : Measure (Lie N)) hopen ⟨X, hX, hne'⟩
  have hzero : volume (B ∩ f ⁻¹' {0}ᶜ) = 0 := by
    rw [ae_iff] at hae
    refine le_antisymm (le_trans (measure_mono ?_) hae.le) bot_le
    rintro x ⟨hx1, hx2⟩
    exact fun h' => hx2 (h' hx1)
  exact absurd hzero hpos.ne'

/-- `-log(J(-X)/J(0)) = -log(J(X)/J(0))` on the ball. -/
theorem logUpsilonNeg_neg (H : HaarChart N) {X : Lie N} (hX : X ∈ Metric.ball (0 : Lie N) H.r) :
    logUpsilonNeg H (-X) = logUpsilonNeg H X := by
  unfold logUpsilonNeg; rw [J_neg H hX]

theorem logUpsilonNeg_zero (H : HaarChart N) : logUpsilonNeg H (0 : Lie N) = 0 := by
  have h := H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  unfold logUpsilonNeg; rw [div_self h.ne', Real.log_one, neg_zero]

/-- The derivative at `0` of a function which is even near `0` vanishes. -/
theorem fderiv_eq_zero_of_even {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : f =ᶠ[𝓝 0] fun x => f (-x)) : fderiv ℝ f 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ f 0
  · have h0 : HasFDerivAt f (fderiv ℝ f 0) (-0) := by rw [neg_zero]; exact hd.hasFDerivAt
    have h1 := h0.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
    have h2 : HasFDerivAt f ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ E)) 0 :=
      h1.congr_of_eventuallyEq hf
    have h3 := hd.hasFDerivAt.unique h2
    ext v
    have h5 : fderiv ℝ f 0 v = -fderiv ℝ f 0 v := by
      have := congrArg (fun L => L v) h3
      simpa using this
    have h4 : (2 : ℝ) • fderiv ℝ f 0 v = 0 := by
      rw [two_smul]; nth_rewrite 1 [h5]; exact neg_add_cancel (fderiv ℝ f 0 v)
    simpa using (smul_eq_zero.1 h4).resolve_left two_ne_zero
  · exact fderiv_zero_of_not_differentiableAt hd

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD.Ok

variable {F Gp : Type} {v : VD F Gp}

theorem mm_supp (h : v.Ok) {α : Type} (A : α → F → T3) (f : F → Gp → T3)
    (hf : ∀ φ k, k ∉ v.supp φ → f k φ = 0) (a : α) (φ : Gp) :
    mm A f a φ = ∑ k ∈ v.supp φ, A a k * f k φ := by
  have := h.hF
  unfold mm
  exact tsum_eq_sum fun k hk => by rw [hf φ k hk, mul_zero]

theorem R_eq (h : v.Ok) (i a : F) (φ : Gp) : v.R i a φ = ∑ k ∈ v.supp φ, v.K i k * v.D1 a k φ := by
  unfold R
  exact tsum_eq_sum fun k hk => by rw [h.D1_supp φ a k hk, mul_zero]

theorem SD (h : v.Ok) (i : F) :
    mm (v.S i) v.D = fun b ψ => -(v.R i b ψ + mm v.K (v.D1 i) b ψ) := by
  funext b ψ
  rw [h.mm_supp _ _ h.D_supp, h.R_eq, h.mm_supp _ _ (fun φ k hk => h.D1_supp φ i k hk), eq_neg_iff_add_eq_zero,
    ← h.S2 ψ i b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.K_symm b k]; ring

theorem Sphi (h : v.Ok) (φ : Gp) (a b : F) :
    ∑ j ∈ v.supp φ, v.D j φ * v.S j a b = -(mm v.K (v.B φ) a b + mm v.K (v.B φ) b a) := by
  have e : ∀ a b, mm v.K (v.B φ) a b = ∑ k ∈ v.supp φ, v.K a k * v.D1 b k φ := fun a b =>
    tsum_eq_sum fun k hk => by rw [show v.B φ k b = 0 from h.D1_supp φ b k hk, mul_zero]
  rw [e, e, eq_neg_iff_add_eq_zero, ← h.S2 φ a b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.K_symm b k, h.S_symm' a b k, h.S_symm a k b]; ring

theorem Ephi (h : v.Ok) (φ ψ : Gp) (k : F) :
    ∑ j ∈ v.supp φ, v.D j φ * v.D1 j k ψ = mm (v.B φ) v.D k ψ + mm v.D (v.CC φ) k ψ := by
  rw [h.C0, h.mm_supp _ _ h.D_supp]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem E2phi (h : v.Ok) (i : F) (φ ψ : Gp) (k : F) :
    ∑ j ∈ v.supp φ, v.D j φ * v.D2 i j k ψ = mm (v.B φ) (v.D1 i) k ψ + mm (v.Bi i φ) v.D k ψ +
      mm (v.D1 i) (v.CC φ) k ψ - ∑ j ∈ v.supp φ, v.D1 i j φ * v.D1 j k ψ := by
  have hC := h.C1 φ ψ i k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hC
  rw [h.mm_supp _ _ h.D_supp, h.mm_supp _ _ (fun φ k hk => h.D1_supp φ i k hk)]
  have e1 : ∑ j ∈ v.supp ψ, v.B φ k j * v.D1 i j ψ = ∑ j ∈ v.supp ψ, v.D1 i j ψ * v.D1 j k φ :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e2 : ∑ j ∈ v.supp ψ, v.Bi i φ k j * v.D j ψ = ∑ j ∈ v.supp ψ, v.D j ψ * v.D2 i j k φ :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e1, e2, eq_sub_iff_add_eq, add_comm, hC]
  rfl

theorem Vphi (h : v.Ok) (i : F) (φ : Gp) (a b : F) :
    ∑ j ∈ v.supp φ, v.D j φ * v.V4 i j a b = -((mm (v.S i) (v.B φ) a b + mm (v.S i) (v.B φ) b a) +
      (mm v.K (v.Bi i φ) a b + mm v.K (v.Bi i φ) b a) + (∑ k ∈ v.supp φ, v.D1 i k φ * v.S k a b +
      ∑ k ∈ v.supp φ, v.K i k * v.DD2 k φ a b)) := by
  have e : ∀ a b, mm (v.S i) (v.B φ) a b = ∑ k ∈ v.supp φ, v.S i a k * v.D1 b k φ := fun a b =>
    tsum_eq_sum fun k hk => by rw [show v.B φ k b = 0 from h.D1_supp φ b k hk, mul_zero]
  have e' : ∀ a b, mm v.K (v.Bi i φ) a b = ∑ k ∈ v.supp φ, v.K a k * v.D2 i b k φ := fun a b =>
    tsum_eq_sum fun k hk => by rw [show v.Bi i φ k b = 0 from h.D2_supp φ i b k hk, mul_zero]
  rw [e, e, e', e', eq_neg_iff_add_eq_zero, ← h.S3 φ i a b]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.S_symm' a b k, h.S_symm a k b, show v.DD2 k φ a b = v.D2 a b k φ from rfl]; ring

end YMFlow.Lib.Ward.VD.Ok

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp}

theorem I3_gg {α : Type} {w : α → ℝ} [DecidableEq α] : GG w w (I3 : α → α → T3) := by
  refine ⟨0, 1, zero_le_one, fun a b => ?_⟩
  unfold I3
  split_ifs <;> simp [n3]

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

theorem GK_eq [DecidableEq F] (hp : v.IsP G Nk) : mm G v.K = fun i j => I3 i j - mm v.D Nk i j := by
  funext i j
  rw [eq_sub_iff_add_eq, hp.GK]
  unfold I3
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij]

theorem DN_gg (h : v.Ok) (hp : v.IsP G Nk) : GG v.wF v.wF (mm v.D Nk) :=
  h.D_ll.mm_gg h.hF h.hG h.hF hp.N_gg

/-- `tr(𝒢𝒦X) = tr X - tr(𝒟𝒩X)`. -/
theorem L_GK (h : v.Ok) (hp : v.IsP G Nk) {X : F → F → T3} (hX : DD v.wF v.wF X) :
    L G (mm v.K X) = tr X - L (mm v.D Nk) X := by
  classical
  rw [cyc3' h.hF h.hF h.hF hp.G_gg h.K_ll hX, hp.GK_eq]
  unfold L
  rw [mm_sub_left (fun a c => sm_vg_vd h.hF (I3_gg.row h.hF a) (hX.col h.hF c))
    (fun a c => sm_vg_vd h.hF ((hp.DN_gg h).row h.hF a) (hX.col h.hF c)), mm_one_left,
    tr_sub (hX.sm_diag h.hF) (sm_diag_mm h.hF h.hF (hp.DN_gg h) hX)]

theorem L_G_tp (h : v.Ok) (hp : v.IsP G Nk) {X : F → F → T3} (hX : DD v.wF v.wF X) :
    L G (tp X) = L G X := by
  have e : tp G = G := by funext a b; exact hp.G_symm b a
  rw [← L_tp h.hF h.hF hp.G_gg hX, e]

/-- `tr(𝒩X𝒟) = tr(𝒟𝒩X)`. -/
theorem L_ND (h : v.Ok) (hp : v.IsP G Nk) {X : F → F → T3} (hX : DD v.wF v.wF X) :
    L Nk (mm X v.D) = L (mm v.D Nk) X := cyc3 h.hF h.hF h.hG hp.N_gg hX h.D_ll

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

theorem contr {α β ι : Type} {w : α → ℝ} {z : β → ℝ} (hw : IsWt w) (hz : IsWt z) {P : α → β → T3} (s : Finset ι)
    (c : ι → T3) {X : ι → β → α → T3} (hP : GG w z P) (hX : ∀ i ∈ s, DD z w (X i)) :
    ∑ i ∈ s, c i * L P (X i) = L P (fun b a => ∑ i ∈ s, c i * X i b a) := by
  rw [L_sum hw hz s hP fun i hi => (hX i hi).mul (c i) hz hw]
  exact Finset.sum_congr rfl fun i hi => (L_mul hw hz (c i) hP (hX i hi)).symm

theorem smul_mul_T3 (r : ℝ) (a b : T3) : r • a * b = r • (a * b) := by
  refine T3.ext3 ?_ ?_ ?_ <;> simp <;> ring

theorem mul_smul_T3 (r : ℝ) (a b : T3) : a * r • b = r • (a * b) := by
  rw [mul_comm, smul_mul_T3, mul_comm]

theorem half_add_self (x : T3) : (1 / 2 : ℝ) • (x + x) = x := by module

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

/-- `½tr(𝒢(X+Xᵀ)) = tr(𝒢X)`. -/
theorem half_sym (h : v.Ok) (hp : v.IsP G Nk) {X : F → F → T3} (hX : DD v.wF v.wF X) :
    (1 / 2 : ℝ) • L G (fun a b => X a b + X b a) = L G X := by
  have e := L_add h.hF h.hF hp.G_gg hX hX.tp
  rw [hp.L_G_tp h hX] at e
  exact (congrArg ((1 / 2 : ℝ) • ·) e).trans (half_add_self _)

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

theorem tr_B (h : v.Ok) (φ : Gp) : tr (v.B φ) = ∑ k ∈ v.supp φ, v.D1 k k φ :=
  tsum_eq_sum fun k hk => h.D1_supp φ k k hk

theorem tr_Bi (h : v.Ok) (i : F) (φ : Gp) : tr (v.Bi i φ) = ∑ k ∈ v.supp φ, v.D2 i k k φ :=
  tsum_eq_sum fun k hk => h.D2_supp φ i k k hk

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

/-- **`𝒟*𝔭 = 0`.** -/
theorem ward1 (h : v.Ok) (hp : v.IsP G Nk) (φ : Gp) : ∑ i ∈ v.supp φ, v.D i φ * v.P G Nk i = 0 := by
  have hKB : DD v.wF v.wF (mm v.K (v.B φ)) := h.K_ll.mm_dd h.hF h.hF h.hF (h.B_dd φ)
  have e0 : ∀ i, v.D i φ * v.P G Nk i =
      v.W1 i * v.D i φ + (1 / 2 : ℝ) • (v.D i φ * L G (v.S i)) - v.D i φ * L Nk (v.D1 i) := fun i => by
    unfold P; rw [mul_sub, mul_add, mul_smul_T3, mul_comm (v.D i φ) (v.W1 i)]
  simp only [e0]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, h.H0,
    contr h.hF h.hF _ _ hp.G_gg fun i _ => h.S_dd i, contr h.hG h.hF _ _ hp.N_gg fun i _ => h.E_dd i]
  have e1 : (fun a b => ∑ j ∈ v.supp φ, v.D j φ * v.S j a b) =
      fun a b => -(mm v.K (v.B φ) a b + mm v.K (v.B φ) b a) := by funext a b; exact h.Sphi φ a b
  have e2 : (fun k ψ => ∑ j ∈ v.supp φ, v.D j φ * v.D1 j k ψ) =
      fun k ψ => mm (v.B φ) v.D k ψ + mm v.D (v.CC φ) k ψ := by funext k ψ; exact h.Ephi φ ψ k
  rw [e1, e2, L_neg, smul_neg, hp.half_sym h hKB, hp.L_GK h (h.B_dd φ),
    L_add h.hG h.hF hp.N_gg ((h.B_dd φ).mm_ll h.hF h.hF h.hG h.D_ll)
      (h.D_ll.mm_dd h.hF h.hG h.hG (h.C_dd φ)), hp.L_ND h (h.B_dd φ),
    cyc3' h.hG h.hF h.hG hp.N_gg h.D_ll (h.C_dd φ), tr_B h]
  have e3 : L (mm Nk v.D) (v.CC φ) = 0 := by
    classical
    rw [hp.ND]; unfold L
    rw [mm_one_left]; exact h.trC φ
  rw [e3]; abel

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward.VD.Ok

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

/-- `R_i` decays in both labels. -/
theorem R_dd (h : v.Ok) (i : F) : DD v.wF v.wG (v.R i) := fun Q => by
  obtain ⟨m, C, hC, h1⟩ := h.D1_dec Q
  obtain ⟨C', hC', h2⟩ := (h.K_ll.row h.hF i) (m + 6)
  refine ⟨C' * C * IsWt.Z v.wF, mul_nonneg (mul_nonneg hC' hC) h.hF.Z_nonneg, fun a ψ => ?_⟩
  have hq := mul_pos (h.hF.pow_pos a Q) (h.hG.pow_pos ψ Q)
  rw [← le_div_iff₀ hq]
  refine ((h.hF.sm_of (C := C' * C / (v.wF a ^ Q * v.wG ψ ^ Q)) fun c => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ hq]
  have p6 := (h.hF.pow_pos c 6).le
  calc n3 (v.K i c * v.D1 a c ψ) * v.wF c ^ 6 * (v.wF a ^ Q * v.wG ψ ^ Q)
      ≤ n3 (v.K i c) * n3 (v.D1 a c ψ) * v.wF c ^ 6 * (v.wF a ^ Q * v.wG ψ ^ Q) :=
        mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) hq.le
    _ = n3 (v.K i c) * v.wF c ^ 6 * (n3 (v.D1 a c ψ) * (v.wF a ^ Q * v.wG ψ ^ Q)) := by ring
    _ ≤ n3 (v.K i c) * v.wF c ^ 6 * (C * v.wF c ^ m) :=
        mul_le_mul_of_nonneg_left (h1 a c ψ) (mul_nonneg (n3_nonneg _) p6)
    _ = n3 (v.K i c) * v.wF c ^ (m + 6) * C := by ring
    _ ≤ C' * C := mul_le_mul_of_nonneg_right (h2 c) hC

end YMFlow.Lib.Ward.VD.Ok

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

/-- `(S_iG)X = S_i(GX)`. -/
theorem assoc_dlg_dd (h : v.Ok) (hp : v.IsP G Nk) (i : F) {X : F → F → T3} (hX : DD v.wF v.wF X) :
    mm (mm (v.S i) G) X = mm (v.S i) (mm G X) :=
  assoc_dgd h.hF h.hF h.hF h.hF ((h.S_dd i).ll h.hF h.hF) hp.G_gg (hX.ll h.hF h.hF)

end YMFlow.Lib.Ward.VD
