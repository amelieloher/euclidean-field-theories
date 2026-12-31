module

public import YMFlow.M3.Proofs.Graphs.LogR
public import YMFlow.M3.Proofs.Graphs.TreeT

/-!
# x.graphs, stage 6p: the series of the vertices of `-log|det(𝔨𝒟(A))|`

The series by insertion of the vertices with one and two slots at `Ũ^{(t)}` are the finite traces of the kernels `𝒩` and `𝒟_is` of the
fine lattice, in the rotated coordinates of the slots (`tr_ld`): the rotations at the summed labels cancel.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ}

/-! ## Series of finite sums -/

/-- `F` can be inserted and its series is `v`. -/
def Ser (A : Field ℤ (Lie N)) (F : Field ℤ (Lie N) → ℝ) (v : T3) : Prop := IC F A ∧ insC F A = v

namespace Ser

variable {A : Field ℤ (Lie N)} {F G : Field ℤ (Lie N) → ℝ} {v w : T3}

theorem zero : Ser A (fun _ => 0) 0 := ⟨IC.const 0 A, by rw [insC_const, zero_smul]⟩

theorem add (h : Ser A F v) (h' : Ser A G w) : Ser A (fun B => F B + G B) (v + w) :=
  ⟨h.1.add h'.1, by rw [h.1.ins_add h'.1, h.2, h'.2]⟩

theorem mul (h : Ser A F v) (h' : Ser A G w) : Ser A (fun B => F B * G B) (v * w) :=
  ⟨h.1.mul h'.1, by rw [h.1.ins_mul h'.1, h.2, h'.2]⟩

theorem neg (h : Ser A F v) : Ser A (fun B => -F B) (-v) := by
  have h1 := (IC.const 0 A).sub h.1
  have e : (fun B => -F B) = fun B => 0 - F B := funext fun B => (zero_sub _).symm
  refine ⟨e ▸ h1.1, ?_⟩
  rw [e, h1.2, insC_const, zero_smul, zero_sub, h.2]

theorem sum {ι : Type} (s : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} {v : ι → T3} (h : ∀ i, Ser A (F i) (v i)) :
    Ser A (fun B => ∑ i ∈ s, F i B) (∑ i ∈ s, v i) := by
  have h1 := IC.sum s fun i _ => (h i).1
  exact ⟨h1.1, h1.2.trans (Finset.sum_congr rfl fun i _ => (h i).2)⟩

theorem ite {p : Prop} {_ : Decidable p} (h : Ser A F v) : Ser A (fun B => if p then 0 else F B) (if p then 0 else v) := by
  by_cases q : p
  · simp only [if_pos q]; exact zero
  · simp only [if_neg q]; exact h

end Ser

theorem sum_ite_tr {p : Prop} {_ : Decidable p} (f : LieIdx N → T3) : (∑ α, if p then 0 else f α) = if p then 0 else ∑ α, f α := by
  split_ifs
  · exact Finset.sum_const_zero
  · rfl

section

variable {ε : ℝ} (K : Construction N ε) {δ c : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ K.b) (tgo N K.b) δ c C (gk inv)) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c) (X : Lie N) [Nonempty (LieIdx N)] (H : HaarChart N)

/-! ## Blocks -/

/-- A block of the series of `𝒩`. -/
def NH (x : Pt ℤ) (e : Link ℤ) : CM N := Matrix.of fun α a => (nH hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X).m (x, α) (e, a)

/-- A block of the series of `𝒟_js`. -/
def DH {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (x : Pt ℤ) : CM N := Matrix.of fun a α => dH K.b X js (e, a) (x, α)

/-- A block of `𝒟_js`. -/
def DM {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (x : Pt ℤ) : CM N := Matrix.of fun a α => dM K.b X js (e, a) (x, α)

include H in
theorem ser_fa {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (x x' : Pt ℤ) (α α' : LieIdx N) :
    Ser (magTildeA1 K.b X) (fun B => Fa K.b inv (expField B) js e (x, α) (x', α')) ((NH K hc hN hδ hc0 X x e * DH K X js e x') α α') := by
  unfold Fa
  rw [Matrix.mul_apply]
  exact Ser.sum _ fun a => Ser.mul (ins_nz hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X H (x, α) (e, a)) ⟨ic_D _ _ _ _, rfl⟩

include H in
theorem ser_tr1 {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) :
    Ser (magTildeA1 K.b X) (fun B => Tr1 K.b inv (expField B) js e) (T1 K.b (NH K hc hN hδ hc0 X) (DH K X js) e) := by
  unfold Tr1 T1 eQ Matrix.trace
  simp only [Finset.sum_product, ← sum_ite_tr]
  exact Ser.sum _ fun x => Ser.sum _ fun α => Ser.ite (ser_fa K hc hN hδ hc0 X H js e x x α α)

include H in
theorem ser_tr2 (p q : FLab N) :
    Ser (magTildeA1 K.b X) (fun B => Tr2 K.b inv (expField B) p q) (T2 K.b (NH K hc hN hδ hc0 X) (DH K X ![p]) (DH K X ![q]) p.1 q.1) := by
  have e1 : T2 K.b (NH K hc hN hδ hc0 X) (DH K X ![p]) (DH K X ![q]) p.1 q.1 =
      ∑ x ∈ ({q.1.1, q.1.tgt} : Finset (Pt ℤ)), ∑ α, ∑ y ∈ ({p.1.1, p.1.tgt} : Finset (Pt ℤ)), ∑ β,
        if InCoarseZ K.b x ∨ InCoarseZ K.b y then 0 else (NH K hc hN hδ hc0 X x p.1 * DH K X ![p] p.1 y) α β *
          (NH K hc hN hδ hc0 X y q.1 * DH K X ![q] q.1 x) β α := by
    unfold T2 eQ
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Matrix.trace
    simp only [sum_ite_tr, Matrix.diag_apply, Matrix.mul_apply (M := NH K hc hN hδ hc0 X x p.1 * DH K X ![p] p.1 y)]
  rw [e1]
  unfold Tr2
  simp only [Finset.sum_product]
  exact Ser.sum _ fun x => Ser.sum _ fun α => Ser.sum _ fun y => Ser.sum _ fun β =>
    Ser.ite ((ser_fa K hc hN hδ hc0 X H ![p] p.1 x y α β).mul (ser_fa K hc hN hδ hc0 X H ![q] q.1 y x β α))

/-- The series of the vertex. -/
def aD (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (d : ℕ) (is : Fin d → FLab N) : T3 :=
  T3.mk fun n => insertCoef (fun U => logDetDerivZ (tgo N K.b) (gk inv) K.b U is) n (magTildeA1 K.b X)

include H in
theorem aD_one (is : Fin 1 → FLab N) : aD K X inv 1 is = -T1 K.b (NH K hc hN hδ hc0 X) (DH K X is) (is 0).1 := by
  unfold aD
  rw [insertCoef_T3]
  simp only [ld_one]
  exact (ser_tr1 K hc hN hδ hc0 X H is _).neg.2

include H in
theorem aD_two (is : Fin 2 → FLab N) : aD K X inv 2 is = -T1 K.b (NH K hc hN hδ hc0 X) (DH K X is) (is 0).1 +
    T2 K.b (NH K hc hN hδ hc0 X) (DH K X ![is 0]) (DH K X ![is 1]) (is 0).1 (is 1).1 := by
  unfold aD
  rw [insertCoef_T3]
  simp only [ld_two]
  exact ((ser_tr1 K hc hN hδ hc0 X H is _).neg.add (ser_tr2 K hc hN hδ hc0 X H _ _)).2

/-! ## The rotation -/

variable [Nontrivial (CV N)]

/-- A block of `𝒩`. -/
def NM (x : Pt ℤ) (e : Link ℤ) : CM N := Matrix.of fun α a => (mN K X).m (x, α) (e, a)

/-- The rotation at a link. -/
def Rb (e : Link ℤ) : CM N := Matrix.of fun γ a => Rt K.b X e γ a

/-- The rotation at a point. -/
def Pb (x : Pt ℤ) : CM N := Matrix.of fun β α => Pt3 K.b X x β α

omit [Nonempty (LieIdx N)] [Nontrivial (CV N)] in
theorem Rb_orth (e : Link ℤ) : Rb K X e * (Rb K X e).transpose = 1 := by
  funext a a'
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (Rt_orth K.b X e a a').trans (by congr)

omit [Nonempty (LieIdx N)] [Nontrivial (CV N)] in
theorem Pb_orth (x : Pt ℤ) : Pb K X x * (Pb K X x).transpose = 1 := qE_orth X _

include H in
theorem NH_eq (x : Pt ℤ) (e : Link ℤ) : NH K hc hN hδ hc0 X x e = (Pb K X x).transpose * NM K X x e * Rb K X e := by
  funext α a
  have h1 := congrArg (fun f : Gw N ⟶ Fw N => f.m (x, α) (e, a)) (nH_eq K hc hN hδ hc0 X H)
  refine h1.trans ((tr_mPt K.b (YMFlow.Lib.Misc.K_b_pos K) X (mN K X ≫ mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X) (e, a) (x, α)).trans ?_)
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ => congrArg _ ?_
  rw [Matrix.mul_apply]
  exact comp_mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X (mN K X) (x, β) (e, a)

omit [Nonempty (LieIdx N)] [Nontrivial (CV N)] in
include H in
theorem DH_eq {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (x : Pt ℤ) : DH K X js e x =
    ∑ δ : Fin d → LieIdx N, (∏ r, Rt K.b X (js r).1 (δ r) (js r).2) •
      ((Rb K X e).transpose * DM K X (fun r => ((js r).1, δ r)) e x * Pb K X x) := by
  funext a α
  rw [Matrix.sum_apply]
  refine (dH_eq X (YMFlow.Lib.Misc.K_b_pos K) H js (e, a) (x, α)).trans (Finset.sum_congr rfl fun δ _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun γ _ => congrArg _ ?_)
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun β _ => mul_comm _ _

include H in
/-- The blocks at `Ũ^{(t)}` are those of the fine lattice in rotated coordinates. -/
theorem br_tilde : BR (NH K hc hN hδ hc0 X) (NM K X) (fun _ js => DH K X js) (fun _ js => DM K X js) (Pb K X) (Rb K X) where
  nn := NH_eq K hc hN hδ hc0 X H
  dd _ js e x := DH_eq K X H js e x
  rr := Rb_orth K X
  pp := Pb_orth K X

/-- **The vertices of the fine lattice** with one and two slots. -/
def mLd : (d : ℕ) → (Fin d → FLab N) → T3 := LD K.b (NM K X) fun _ js => DM K X js

include hc hN hδ hc0 H in
/-- **The series of the vertices is the rotated one.** -/
theorem tr_ld {d : ℕ} (hd : d = 1 ∨ d = 2) (is : Fin d → FLab N) : aD K X inv d is =
    ∑ β : Fin d → LieIdx N, (∏ r, Rt K.b X (is r).1 (β r) (is r).2) * mLd K X d fun r => ((is r).1, β r) := by
  refine Eq.trans ?_ ((br_tilde K hc hN hδ hc0 X H).ld K.b hd is)
  rcases hd with rfl | rfl
  · exact aD_one K hc hN hδ hc0 X H is
  · exact aD_two K hc hN hδ hc0 X H is

end

end YMFlow.M3.Proofs.Graphs
