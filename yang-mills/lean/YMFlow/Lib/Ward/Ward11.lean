module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.OneStep.OneStep08
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward10

/-!
# YMFlow.Lib.Ward.Ward11

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Dc`
- `YMFlow.M3.Proofs.Ward.CvG`
- `YMFlow.M3.Proofs.Ward.DcG`
- `YMFlow.M3.Proofs.Ward.CvL`
- `YMFlow.M3.Proofs.Ward.OneA`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward.SOk

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} [Finite C0] {c0 : C0 → A}

/-- The translate of a site back by `u`. -/
theorem back {dS : SiteData S} (h : SOk dS) (u : Pt ℤ) (s : S) :
    dS.shift u (dS.shift (-u) s) = s ∧ dS.pos s = dS.pos (dS.shift (-u) s) + ptR u := by
  have e : dS.shift u (dS.shift (-u) s) = s := by have := h.neg (-u) s; rwa [neg_neg] at this
  exact ⟨e, by rw [← h.pos, e]⟩

end YMFlow.Lib.Ward.SOk

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} [Finite C0] {c0 : C0 → A}

theorem max_unif {ι : Type} [Finite ι] {f : ι → ℝ → Prop} (hm : ∀ i a b, a ≤ b → f i a → f i b) (h : ∀ i, ∃ C, f i C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i C := by
  cases nonempty_fintype ι
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i => hm i _ _ ?_ (hC i)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- The factor of one phase in the decay estimate. -/
def cE (X : Lie N) (P : ℝ) : ℝ := 3 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + P) ^ 4

theorem cE_nonneg (X : Lie N) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ cE X P := by
  have := YMFlow.Lib.Taylor.cA_nonneg (adMat X); unfold cE; positivity

/-- The other label `t` of a vertex, translated back with the first label `s`. -/
theorem back_data {P : ℝ} (hP : 0 ≤ P) (sA : SOk dA) (sB : SOk dB) {u : Pt ℤ} {s0 s : A} (hs : dA.shift u s0 = s)
    (hb : enorm4 (dA.pos s0) ≤ P) (t : B) : dd (dA.pos s0) (dB.pos (dB.shift (-u) t)) = dd (dA.pos s) (dB.pos t) ∧
      ∀ Dt, dd (dA.pos s) (dB.pos t) ≤ Dt → ∀ F : LieIdx N → T3, ∀ r, n3 (tw X u (dB.pos (dB.shift (-u) t)) F r) ≤
        (cE X P * (1 + enorm4 (dA.pos s)) ^ 2 * Dt ^ 2) * ∑ a, n3 (F a) := by
  obtain ⟨e1, e2⟩ := sB.back u t
  have e3 : dA.pos s = dA.pos s0 + ptR u := by rw [← sA.pos, hs]
  have hd : dd (dA.pos s0) (dB.pos (dB.shift (-u) t)) = dd (dA.pos s) (dB.pos t) := by rw [e3, e2, dd_shift]
  refine ⟨hd, fun Dt h F r => n3_tw X _ _ _ _ ?_⟩
  rw [e3]
  exact phase_le (X := X) hP hb (hd.trans_le h)

theorem back_self {P : ℝ} (hP : 0 ≤ P) (sA : SOk dA) {u : Pt ℤ} {s0 s : A} (hs : dA.shift u s0 = s)
    (hb : enorm4 (dA.pos s0) ≤ P) (Dt : ℝ) (hD : 1 ≤ Dt) (F : LieIdx N → T3) (r : LieIdx N) :
    n3 (tw X u (dA.pos s0) F r) ≤ (cE X P * (1 + enorm4 (dA.pos s)) ^ 2 * Dt ^ 2) * ∑ a, n3 (F a) := by
  have e : dA.shift (-u) s = s0 := by rw [← hs, sA.neg]
  have := (back_data (X := X) hP sA sA hs hb s).2 Dt (by unfold dd; rw [sub_self]; simpa [enorm4, esq] using hD) F r
  rwa [e] at this

theorem pow_step {ι : Type} (s : Finset ι) {E : ℝ} (hE : 0 ≤ E) {a b : ι → ℝ} (n : ℕ) (h : ∀ i, a i ≤ E ^ n * b i) :
    E * ∑ i ∈ s, a i ≤ E ^ (n + 1) * ∑ i ∈ s, b i := by
  rw [pow_succ', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hE
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.C2

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} [Finite C0] {c0 : C0 → A}
variable (sA : SOk dA) (hcel : Cel dA c0)
include sA hcel

/-- **Two labels.** -/
theorem dec {f : A × LieIdx N → B × LieIdx N → T3} (h : C2 X dA dB f) (sB : SOk dB)
    (hp : ∀ i (K : ℕ), ∃ E : ℝ, ∀ j, n3 (f i j) * dd (dA.pos i.1) (dB.pos j.1) ^ K ≤ E) :
    Dec (fun p : (A × LieIdx N) × (B × LieIdx N) => f p.1 p.2) (fun p => dd (dA.pos p.1.1) (dB.pos p.2.1))
      fun p => 1 + enorm4 (dA.pos p.1.1) := by
  obtain ⟨P, hP, hb⟩ := exists_posBound dA c0
  choose u q hq using hcel
  have hc := cE_nonneg X hP
  refine dec_step (T := LieIdx N × LieIdx N) 2 (fun a τ => ((c0 (q a.1.1), τ.1), (dB.shift (-u a.1.1) a.2.1, τ.2)))
    hc (fun a => one_le_dd _ _) (fun a => by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dA.pos a.1.1)]) (fun a => ?_)
    (fun a τ => (back_data (X := X) hP sA sB (hq _) (hb _) _).1) fun K => ?_
  · obtain ⟨⟨s, r⟩, ⟨s', r'⟩⟩ := a
    have k := h (u s) (c0 (q s)) (dB.shift (-u s) s') r r'
    rw [hq, (sB.back (u s) s').1] at k
    have o1 := one_le_dd (dA.pos s) (dB.pos s')
    have E0 : 0 ≤ cE X P * (1 + enorm4 (dA.pos s)) ^ 2 * dd (dA.pos s) (dB.pos s') ^ 2 := by positivity
    have p2 := (back_data (X := X) hP sA sB (hq s) (hb (q s)) s').2 _ le_rfl
    simp only [k, Fintype.sum_prod_type]
    exact (back_self hP sA (hq s) (hb _) _ o1 _ _).trans (pow_step _ E0 1 fun a => by rw [pow_one]; exact p2 _ _)
  · obtain ⟨E, hE, h2⟩ := max_unif (ι := C0 × LieIdx N) (f := fun p E => ∀ j,
      n3 (f (c0 p.1, p.2) j) * dd (dA.pos (c0 p.1)) (dB.pos j.1) ^ K ≤ E) (fun i a b hab hi j => (hi j).trans hab)
      fun p => hp (c0 p.1, p.2) K
    exact ⟨E, hE, fun a τ => h2 (q a.1.1, τ.1) _⟩

end YMFlow.Lib.Ward.C2

namespace YMFlow.Lib.Ward.C3

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} [Finite C0] {c0 : C0 → A}
variable (sA : SOk dA) (hcel : Cel dA c0)
include sA hcel

/-- **Three labels.** -/
theorem dec {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → T3} (h : C3 X dA dB dC f) (sB : SOk dB) (sC : SOk dC)
    (hp : ∀ i (K : ℕ), ∃ E : ℝ, ∀ j k, n3 (f i j k) * (dd (dA.pos i.1) (dB.pos j.1) * dd (dA.pos i.1) (dC.pos k.1)) ^ K ≤ E) :
    Dec (fun p : (A × LieIdx N) × (B × LieIdx N) × (C × LieIdx N) => f p.1 p.2.1 p.2.2)
      (fun p => dd (dA.pos p.1.1) (dB.pos p.2.1.1) * dd (dA.pos p.1.1) (dC.pos p.2.2.1))
      fun p => 1 + enorm4 (dA.pos p.1.1) := by
  obtain ⟨P, hP, hb⟩ := exists_posBound dA c0
  choose u q hq using hcel
  have hc := cE_nonneg X hP
  refine dec_step (T := LieIdx N × LieIdx N × LieIdx N) 3 (fun a τ => ((c0 (q a.1.1), τ.1),
    (dB.shift (-u a.1.1) a.2.1.1, τ.2.1), (dC.shift (-u a.1.1) a.2.2.1, τ.2.2)))
    hc (fun a => one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
    (fun a => by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dA.pos a.1.1)]) (fun a => ?_)
    (fun a τ => congrArg₂ (· * ·) (back_data (X := X) hP sA sB (hq _) (hb _) _).1
      (back_data (X := X) hP sA sC (hq _) (hb _) _).1) fun K => ?_
  · obtain ⟨⟨s, r⟩, ⟨s', r'⟩, ⟨s'', r''⟩⟩ := a
    have k := h (u s) (c0 (q s)) (dB.shift (-u s) s') (dC.shift (-u s) s'') r r' r''
    rw [hq, (sB.back (u s) s').1, (sC.back (u s) s'').1] at k
    have o1 := one_le_dd (dA.pos s) (dB.pos s')
    have o2 := one_le_dd (dA.pos s) (dC.pos s'')
    have E0 : 0 ≤ cE X P * (1 + enorm4 (dA.pos s)) ^ 2 * (dd (dA.pos s) (dB.pos s') * dd (dA.pos s) (dC.pos s'')) ^ 2 := by
      positivity
    have p2 := (back_data (X := X) hP sA sB (hq s) (hb (q s)) s').2 _ (le_mul_of_one_le_right (by linarith) o2)
    have p3 := (back_data (X := X) hP sA sC (hq s) (hb (q s)) s'').2 _ (le_mul_of_one_le_left (by linarith) o1)
    simp only [k, Fintype.sum_prod_type]
    exact (back_self hP sA (hq s) (hb _) _ (one_le_mul_of_one_le_of_one_le o1 o2) _ _).trans (pow_step _ E0 2 fun a =>
      (p2 _ _).trans (pow_step _ E0 1 fun b => by rw [pow_one]; exact p3 _ _))
  · obtain ⟨E, hE, h2⟩ := max_unif (ι := C0 × LieIdx N) (f := fun p E => ∀ j k,
      n3 (f (c0 p.1, p.2) j k) * (dd (dA.pos (c0 p.1)) (dB.pos j.1) * dd (dA.pos (c0 p.1)) (dC.pos k.1)) ^ K ≤ E)
      (fun i a b hab hi j k => (hi j k).trans hab) fun p => hp (c0 p.1, p.2) K
    exact ⟨E, hE, fun a τ => h2 (q a.1.1, τ.1) _ _⟩

end YMFlow.Lib.Ward.C3

namespace YMFlow.Lib.Ward.C4

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} [Finite C0] {c0 : C0 → A}
variable (sA : SOk dA) (hcel : Cel dA c0)
include sA hcel

/-- **Four labels.** -/
theorem dec {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → T3} (h : C4 X dA dB dC dD f)
    (sB : SOk dB) (sC : SOk dC) (sD : SOk dD)
    (hp : ∀ i (K : ℕ), ∃ E : ℝ, ∀ j k l, n3 (f i j k l) * (dd (dA.pos i.1) (dB.pos j.1) * dd (dA.pos i.1) (dC.pos k.1) *
      dd (dA.pos i.1) (dD.pos l.1)) ^ K ≤ E) :
    Dec (fun p : (A × LieIdx N) × (B × LieIdx N) × (C × LieIdx N) × (D × LieIdx N) => f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p => dd (dA.pos p.1.1) (dB.pos p.2.1.1) * dd (dA.pos p.1.1) (dC.pos p.2.2.1.1) *
        dd (dA.pos p.1.1) (dD.pos p.2.2.2.1)) fun p => 1 + enorm4 (dA.pos p.1.1) := by
  obtain ⟨P, hP, hb⟩ := exists_posBound dA c0
  choose u q hq using hcel
  have hc := cE_nonneg X hP
  refine dec_step (T := LieIdx N × LieIdx N × LieIdx N × LieIdx N) 4 (fun a τ => ((c0 (q a.1.1), τ.1),
    (dB.shift (-u a.1.1) a.2.1.1, τ.2.1), (dC.shift (-u a.1.1) a.2.2.1.1, τ.2.2.1), (dD.shift (-u a.1.1) a.2.2.2.1, τ.2.2.2)))
    hc (fun a => one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
      (one_le_dd _ _)) (fun a => by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dA.pos a.1.1)]) (fun a => ?_)
    (fun a τ => congrArg₂ (· * ·) (congrArg₂ (· * ·) (back_data (X := X) hP sA sB (hq _) (hb _) _).1
      (back_data (X := X) hP sA sC (hq _) (hb _) _).1) (back_data (X := X) hP sA sD (hq _) (hb _) _).1) fun K => ?_
  · obtain ⟨⟨s, r⟩, ⟨s', r'⟩, ⟨s'', r''⟩, ⟨s3, r3⟩⟩ := a
    have k := h (u s) (c0 (q s)) (dB.shift (-u s) s') (dC.shift (-u s) s'') (dD.shift (-u s) s3) r r' r'' r3
    rw [hq, (sB.back (u s) s').1, (sC.back (u s) s'').1, (sD.back (u s) s3).1] at k
    have o1 := one_le_dd (dA.pos s) (dB.pos s')
    have o2 := one_le_dd (dA.pos s) (dC.pos s'')
    have o3 := one_le_dd (dA.pos s) (dD.pos s3)
    have o12 := one_le_mul_of_one_le_of_one_le o1 o2
    have E0 : 0 ≤ cE X P * (1 + enorm4 (dA.pos s)) ^ 2 * (dd (dA.pos s) (dB.pos s') * dd (dA.pos s) (dC.pos s'') *
      dd (dA.pos s) (dD.pos s3)) ^ 2 := by positivity
    have p2 := (back_data (X := X) hP sA sB (hq s) (hb (q s)) s').2 _
      ((le_mul_of_one_le_right (by linarith) o2).trans (le_mul_of_one_le_right (by linarith) o3))
    have p3 := (back_data (X := X) hP sA sC (hq s) (hb (q s)) s'').2 _
      ((le_mul_of_one_le_left (by linarith) o1).trans (le_mul_of_one_le_right (by linarith) o3))
    have p4 := (back_data (X := X) hP sA sD (hq s) (hb (q s)) s3).2 _ (le_mul_of_one_le_left (by linarith) o12)
    simp only [k, Fintype.sum_prod_type]
    exact (back_self hP sA (hq s) (hb _) _ (one_le_mul_of_one_le_of_one_le o12 o3) _ _).trans (pow_step _ E0 3 fun a =>
      (p2 _ _).trans (pow_step _ E0 2 fun b => (p3 _ _).trans (pow_step _ E0 1 fun c => by rw [pow_one]; exact p4 _ _)))
  · obtain ⟨E, hE, h2⟩ := max_unif (ι := C0 × LieIdx N) (f := fun p E => ∀ j k l,
      n3 (f (c0 p.1, p.2) j k l) * (dd (dA.pos (c0 p.1)) (dB.pos j.1) * dd (dA.pos (c0 p.1)) (dC.pos k.1) *
        dd (dA.pos (c0 p.1)) (dD.pos l.1)) ^ K ≤ E)
      (fun i a b hab hi j k l => (hi j k l).trans hab) fun p => hp (c0 p.1, p.2) K
    exact ⟨E, hE, fun a τ => h2 (q a.1.1, τ.1) _ _ _⟩

end YMFlow.Lib.Ward.C4

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}

/-- The nested transformation of the colour indices of a list of labels. -/
def ntw (X : Lie N) (t : ℝ) (u : Pt ℤ) (pos : Ix → Dir → ℝ) : List (Ix × LieIdx N) → (List (Ix × LieIdx N) → ℝ) → ℝ
  | [], F => F []
  | i :: l, F => ∑ a, YMFlow.Lib.Taylor.phT X t u (pos i.1) a i.2 * ntw X t u pos l fun l' => F ((i.1, a) :: l')

theorem ntw_add (X : Lie N) (t : ℝ) (u : Pt ℤ) (pos : Ix → Dir → ℝ) (l : List (Ix × LieIdx N))
    (F G : List (Ix × LieIdx N) → ℝ) : ntw X t u pos l (fun l => F l + G l) = ntw X t u pos l F + ntw X t u pos l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    simp only [ntw]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [ih, mul_add]

/-- The covariance of the derivatives of an action. -/
def ActCv (X : Lie N) (dF : SiteData Ix) (Φ : List (Ix × LieIdx N) → ℝ → ℝ) : Prop :=
  ∀ (u : Pt ℤ) (t : ℝ) i l, Φ ((i :: l).map fun p => (dF.shift u p.1, p.2)) t = ntw X t u dF.pos (i :: l) fun l => Φ l t

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.ActCv

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}

theorem add {X : Lie N} {dF : SiteData Ix} {Φ Ψ : List (Ix × LieIdx N) → ℝ → ℝ} (h : ActCv X dF Φ) (h' : ActCv X dF Ψ) :
    ActCv X dF fun l t => Φ l t + Ψ l t := fun u t i l => by
  rw [ntw_add, ← h, ← h']

end YMFlow.Lib.Ward.ActCv

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}

/-- The covariance of the gauge transformations and of the Haar density. -/
structure GaugeC (X : Lie N) (dF : SiteData Ix) (dG : SiteData (Pt ℤ)) (v : Ix → GLab N → ℝ → Lie N → Lie N)
    (h : Ix → ℝ → Lie N → ℝ) : Prop where
  cv : ∀ u k x β t, ∀ᶠ Y in 𝓝 (0 : Lie N), v (dF.shift u k) (dG.shift u x, β) t Y =
    YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos k)).transpose (∑ d, YMFlow.Lib.Taylor.phT X t u (dG.pos x) d β • v k (x, d) t (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos k)) Y))
  ch : ∀ u k t, ∀ᶠ Y in 𝓝 (0 : Lie N), h (dF.shift u k) t Y = h k t (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos k)) Y)

theorem inner_matAct_tr (M : LieEnd N) (r : LieIdx N) (V : Lie N) :
    inner ℝ (lieBasis N r) (YMFlow.Lib.SUChart.matActLin M.transpose V) = ∑ a, M a r * inner ℝ (lieBasis N a) V := YMFlow.Lib.Misc.inner_matAct _ _ _

theorem matActL_basis (M : LieEnd N) (r : LieIdx N) : YMFlow.Lib.SUChart.matActLin M (lieBasis N r) = ∑ a, M a r • lieBasis N a :=
  YMFlow.Lib.SUChart.matAct_basis M r

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {ι : Type} [Fintype ι] {f : ι → Lie N → Lie N} (c : ι → ℝ) (L L' : Lie N →L[ℝ] Lie N) {F : Lie N → Lie N}

theorem ev_of_comp {p : Lie N → Prop} (L : Lie N →L[ℝ] Lie N) (h : ∀ᶠ Y in 𝓝 (0 : Lie N), p Y) : ∀ᶠ Y in 𝓝 (0 : Lie N), p (L Y) := by
  have : Tendsto L (𝓝 0) (𝓝 0) := by have := L.continuous.tendsto 0; rwa [map_zero] at this
  exact this.eventually h

/-- The first derivative of `Σ_d c_d L'f_d(LY)`. -/
theorem fderiv_tr (hf : ∀ d, ∀ᶠ Y in 𝓝 (0 : Lie N), HasFDerivAt (f d) (fderiv ℝ (f d) Y) Y)
    (hF : ∀ᶠ Y in 𝓝 (0 : Lie N), F Y = L' (∑ d, c d • f d (L Y))) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), ∀ V, fderiv ℝ F Y V = L' (∑ d, c d • fderiv ℝ (f d) (L Y) (L V)) := by
  filter_upwards [ev_of_comp L (eventually_all.2 hf), hF.eventually_nhds] with Y h1 h2 V
  have h := L'.hasFDerivAt.comp Y (HasFDerivAt.fun_sum (u := Finset.univ)
    fun d _ => ((h1 d).comp Y L.hasFDerivAt).const_smul (c d))
  rw [(show F =ᶠ[𝓝 Y] _ from h2).fderiv_eq]
  have e := h.fderiv
  refine (congrArg (fun T : Lie N →L[ℝ] Lie N => T V) e).trans ?_
  simp

/-- The second derivative at `0`. -/
theorem fderiv2_tr (hf : ∀ d, ∀ᶠ Y in 𝓝 (0 : Lie N), HasFDerivAt (f d) (fderiv ℝ (f d) Y) Y)
    (hf' : ∀ d, HasFDerivAt (fderiv ℝ (f d)) (fderiv ℝ (fderiv ℝ (f d)) 0) 0)
    (hF' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) 0) 0)
    (hF : ∀ᶠ Y in 𝓝 (0 : Lie N), F Y = L' (∑ d, c d • f d (L Y))) (V W : Lie N) :
    fderiv ℝ (fderiv ℝ F) 0 V W = L' (∑ d, c d • fderiv ℝ (fderiv ℝ (f d)) 0 (L V) (L W)) := by
  have h1 : HasFDerivAt (fun Y => fderiv ℝ F Y W) ((ContinuousLinearMap.apply ℝ (Lie N) W).comp (fderiv ℝ (fderiv ℝ F) 0)) 0 :=
    (ContinuousLinearMap.apply ℝ (Lie N) W).hasFDerivAt.comp 0 hF'
  have h2 : ∀ d, HasFDerivAt (fun Y => fderiv ℝ (f d) (L Y) (L W))
      ((ContinuousLinearMap.apply ℝ (Lie N) (L W)).comp ((fderiv ℝ (fderiv ℝ (f d)) 0).comp L)) 0 := fun d => by
    have a : HasFDerivAt (fderiv ℝ (f d)) (fderiv ℝ (fderiv ℝ (f d)) 0) (L 0) := by rw [map_zero]; exact hf' d
    exact (ContinuousLinearMap.apply ℝ (Lie N) (L W)).hasFDerivAt.comp 0 (a.comp 0 L.hasFDerivAt)
  have h3 := L'.hasFDerivAt.comp (0 : Lie N) (HasFDerivAt.fun_sum (u := Finset.univ) fun d _ => (h2 d).const_smul (c d))
  have h4 := h1.unique (h3.congr_of_eventuallyEq ((fderiv_tr c L L' hf hF).mono fun Y h => h W))
  have := congrArg (fun T : Lie N →L[ℝ] Lie N => T V) h4
  refine this.trans ?_
  simp

/-- The second derivative of `h ∘ L` at `0`. -/
theorem fderiv2_comp {g h : Lie N → ℝ} (hh : ContDiffAt ℝ 2 h 0) (hg : ∀ᶠ Y in 𝓝 (0 : Lie N), g Y = h (L Y)) (V W : Lie N) :
    fderiv ℝ (fderiv ℝ g) 0 V W = fderiv ℝ (fderiv ℝ h) 0 (L V) (L W) := by
  have d1 : ∀ᶠ Y in 𝓝 (0 : Lie N), HasFDerivAt h (fderiv ℝ h Y) Y :=
    (hh.eventually (by simp)).mono fun Y hY => (hY.differentiableAt two_ne_zero).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) 0) (L 0) := by
    rw [map_zero]
    exact ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have e1 : fderiv ℝ g =ᶠ[𝓝 0] fun Y => (fderiv ℝ h (L Y)).comp L := by
    filter_upwards [ev_of_comp L d1, hg.eventually_nhds] with Y h1 h2
    rw [(show g =ᶠ[𝓝 Y] _ from h2).fderiv_eq]
    exact (h1.comp Y L.hasFDerivAt).fderiv
  have e2 : HasFDerivAt (fun Y => (fderiv ℝ h (L Y)).comp L)
      (((ContinuousLinearMap.compL ℝ (Lie N) (Lie N) ℝ).flip L).comp ((fderiv ℝ (fderiv ℝ h) 0).comp L)) 0 :=
    ((ContinuousLinearMap.compL ℝ (Lie N) (Lie N) ℝ).flip L).hasFDerivAt.comp (0 : Lie N) (d2.comp 0 L.hasFDerivAt)
  rw [e1.fderiv_eq, e2.fderiv]
  rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GaugeC

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}

theorem r0 (gc : GaugeC X dF dG v h) (u : Pt ℤ) (s : Ix) (x : Pt ℤ) (r β : LieIdx N) (t : ℝ) :
    vD0 v (dF.shift u s, r) (dG.shift u x, β) t =
      ∑ a, YMFlow.Lib.Taylor.phT X t u (dF.pos s) a r * ∑ d, YMFlow.Lib.Taylor.phT X t u (dG.pos x) d β * vD0 v (s, a) (x, d) t := by
  unfold vD0
  rw [(gc.cv u s x β t).self_of_nhds, map_zero, inner_matAct_tr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  simp only [inner_smul_right]

end YMFlow.Lib.Ward.GaugeC

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}

theorem sum_rot4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ d, ∑ c, ∑ b, F a d c b = ∑ b, ∑ c, ∑ a, ∑ d, F a d c b := by
  rw [Finset.sum_congr rfl fun a _ => YMFlow.Lib.Misc.triple_comm (F a), Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => YMFlow.Lib.Misc.triple_comm fun a d c => F a d c b

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GaugeC

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}
variable [DecidableEq Ix]

theorem r1 (gc : GaugeC X dF dG v h) (g : GaugeV supp v h) (sF : SOk dF) (u : Pt ℤ) (s' s : Ix) (x : Pt ℤ)
    (r' r β : LieIdx N) (t : ℝ) : vD1 v (dF.shift u s', r') (dF.shift u s, r) (dG.shift u x, β) t =
      ∑ b, YMFlow.Lib.Taylor.phT X t u (dF.pos s') b r' * ∑ a, YMFlow.Lib.Taylor.phT X t u (dF.pos s) a r *
        ∑ d, YMFlow.Lib.Taylor.phT X t u (dG.pos x) d β * vD1 v (s', b) (s, a) (x, d) t := by
  unfold vD1
  by_cases e : s' = s
  · subst e
    simp only [if_true]
    rw [(fderiv_tr _ _ _ (fun d => g.df s' (x, d) t) (gc.cv u s' x β t)).self_of_nhds, map_zero, inner_matAct_tr, matActL_basis]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
    rw [YMFlow.Lib.Misc.triple_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  · have e' : dF.shift u s' ≠ dF.shift u s := fun q => e ((sF.bij u).1 q)
    simp [e, e']

theorem r2 (gc : GaugeC X dF dG v h) (g : GaugeV supp v h) (sF : SOk dF) (u : Pt ℤ) (s' s'' s : Ix) (x : Pt ℤ)
    (r' r'' r β : LieIdx N) (t : ℝ) :
    vD2 v (dF.shift u s', r') (dF.shift u s'', r'') (dF.shift u s, r) (dG.shift u x, β) t =
      ∑ b, YMFlow.Lib.Taylor.phT X t u (dF.pos s') b r' * ∑ b', YMFlow.Lib.Taylor.phT X t u (dF.pos s'') b' r'' * ∑ a, YMFlow.Lib.Taylor.phT X t u (dF.pos s) a r *
        ∑ d, YMFlow.Lib.Taylor.phT X t u (dG.pos x) d β * vD2 v (s', b) (s'', b') (s, a) (x, d) t := by
  unfold vD2
  by_cases e : s' = s ∧ s'' = s
  · obtain ⟨e1, e2⟩ := e
    subst e1 e2
    simp only [and_self, if_true]
    rw [fderiv2_tr _ _ _ (fun d => g.df s'' (x, d) t) (fun d => g.ddf s'' (x, d) t) (g.ddf _ _ t) (gc.cv u s'' x β t),
      inner_matAct_tr, matActL_basis, matActL_basis]
    simp only [map_sum, map_smul, sum_apply, smul_apply, inner_sum, inner_smul_right, Finset.mul_sum]
    rw [sum_rot4]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun d _ => by ring
  · have e' : ¬(dF.shift u s' = dF.shift u s ∧ dF.shift u s'' = dF.shift u s) :=
      fun q => e ⟨(sF.bij u).1 q.1, (sF.bij u).1 q.2⟩
    simp [e, e']

theorem rh (gc : GaugeC X dF dG v h) (g : GaugeV supp v h) (sF : SOk dF) (u : Pt ℤ) (s' s : Ix)
    (r' r : LieIdx N) (t : ℝ) : vH2 h (dF.shift u s', r') (dF.shift u s, r) t =
      ∑ b, YMFlow.Lib.Taylor.phT X t u (dF.pos s') b r' * ∑ a, YMFlow.Lib.Taylor.phT X t u (dF.pos s) a r * vH2 h (s', b) (s, a) t := by
  unfold vH2
  by_cases e : s' = s
  · subst e
    simp only [if_true]
    rw [fderiv2_comp _ (g.hsm s' t 2) (gc.ch u s' t), matActL_basis, matActL_basis]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  · have e' : dF.shift u s' ≠ dF.shift u s := fun q => e ((sF.bij u).1 q)
    simp [e, e']

end YMFlow.Lib.Ward.GaugeC

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}
variable [DecidableEq Ix]

theorem cd_ph {F : LieIdx N → ℝ → ℝ} (hF : ∀ a, ContDiffAt ℝ 2 (F a) 0) (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (r : LieIdx N) :
    ContDiffAt ℝ 2 (fun t => ∑ a, YMFlow.Lib.Taylor.phT X t u y a r * F a t) 0 :=
  ContDiffAt.sum fun a _ => (contDiff_phT X u y a r).contDiffAt.mul (hF a)

theorem tT_ph {F : LieIdx N → ℝ → ℝ} {G : LieIdx N → T3} (hF : ∀ a, ContDiffAt ℝ 2 (F a) 0) (hG : ∀ a, tT (F a) = G a)
    (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (r : LieIdx N) :
    tT (fun t => ∑ a, YMFlow.Lib.Taylor.phT X t u y a r * F a t) = tw X u y G r := by
  rw [tT_sum _ _ fun a => (contDiff_phT X u y a r).contDiffAt.mul (hF a)]
  exact Finset.sum_congr rfl fun a _ => by rw [tT_mul (contDiff_phT X u y a r).contDiffAt (hF a), hG]; rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.ActCv

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}
variable [DecidableEq Ix]

omit [DecidableEq Ix] in
/-- The covariance of the list of derivatives of an action, at each length. -/
theorem c1 {Φ : List (Ix × LieIdx N) → ℝ → ℝ} (a : ActCv X dF Φ) (cd : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0) :
    C1 X dF fun i => tT (Φ [i]) := fun u s r => by
  refine (congrArg tT (funext fun t => a u t (s, r) [])).trans ?_
  exact tT_ph (fun _ => cd _ _) (fun _ => rfl) _ _ _ _

omit [DecidableEq Ix] in
theorem c2 {Φ : List (Ix × LieIdx N) → ℝ → ℝ} (a : ActCv X dF Φ) (cd : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0) :
    C2 X dF dF fun i j => tT (Φ [i, j]) := fun u s s' r r' => by
  refine (congrArg tT (funext fun t => a u t (s, r) [(s', r')])).trans ?_
  exact tT_ph (fun _ => cd_ph (fun _ => cd _ _) _ _ _ _) (fun _ => tT_ph (fun _ => cd _ _) (fun _ => rfl) _ _ _ _) _ _ _ _

omit [DecidableEq Ix] in
theorem c3 {Φ : List (Ix × LieIdx N) → ℝ → ℝ} (a : ActCv X dF Φ) (cd : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0) :
    C3 X dF dF dF fun i j k => tT (Φ [i, j, k]) := fun u s s' s'' r r' r'' => by
  refine (congrArg tT (funext fun t => a u t (s, r) [(s', r'), (s'', r'')])).trans ?_
  exact tT_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => cd _ _) _ _ _ _) _ _ _ _) (fun _ =>
    tT_ph (fun _ => cd_ph (fun _ => cd _ _) _ _ _ _) (fun _ => tT_ph (fun _ => cd _ _) (fun _ => rfl) _ _ _ _) _ _ _ _) _ _ _ _

omit [DecidableEq Ix] in
theorem c4 {Φ : List (Ix × LieIdx N) → ℝ → ℝ} (a : ActCv X dF Φ) (cd : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0) :
    C4 X dF dF dF dF fun i j k l => tT (Φ [i, j, k, l]) := fun u s s' s'' s3 r r' r'' r3 => by
  refine (congrArg tT (funext fun t => a u t (s, r) [(s', r'), (s'', r''), (s3, r3)])).trans ?_
  exact tT_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => cd _ _) _ _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
    tT_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => cd _ _) _ _ _ _) _ _ _ _) (fun _ =>
      tT_ph (fun _ => cd_ph (fun _ => cd _ _) _ _ _ _) (fun _ => tT_ph (fun _ => cd _ _) (fun _ => rfl) _ _ _ _) _ _ _ _)
        _ _ _ _) _ _ _ _

end YMFlow.Lib.Ward.ActCv

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type}
variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}
variable [DecidableEq Ix]

/-- **The bundle `mkVD` is covariant.** -/
theorem mkVD_cv {wF : Ix × LieIdx N → ℝ} {wG : GLab N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ} (gc : GaugeC X dF dG v h)
    (g : GaugeV supp v h) (gt : GaugeT v h) (sF : SOk dF) (a : ActOk supp v Φ) (b : ActOk supp v W) (ca : ActCv X dF Φ)
    (cb : ActCv X dF W) : CvOk X dF dG (mkVD wF wG supp v h Φ W) where
  K := ca.c2 a.cd
  S := ca.c3 a.cd
  V4 := ca.c4 a.cd
  W1 := cb.c1 b.cd
  D := fun u s x r β => by
    refine (congrArg tT (funext fun t => gc.r0 u s x r β t)).trans ?_
    exact tT_ph (fun _ => cd_ph (fun _ => gt.c0 _ _) _ _ _ _) (fun _ => tT_ph (fun _ => gt.c0 _ _) (fun _ => rfl) _ _ _ _) _ _ _ _
  D1 := fun u s s' x r r' β => by
    refine (congrArg tT (funext fun t => gc.r1 g sF u s s' x r r' β t)).trans ?_
    exact tT_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => gt.c1 _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
      tT_ph (fun _ => cd_ph (fun _ => gt.c1 _ _ _) _ _ _ _) (fun _ => tT_ph (fun _ => gt.c1 _ _ _) (fun _ => rfl) _ _ _ _)
        _ _ _ _) _ _ _ _
  D2 := fun u s s' s'' x r r' r'' β => by
    refine (congrArg tT (funext fun t => gc.r2 g sF u s s' s'' x r r' r'' β t)).trans ?_
    exact tT_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => gt.c2 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
      tT_ph (fun _ => cd_ph (fun _ => cd_ph (fun _ => gt.c2 _ _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
        tT_ph (fun _ => cd_ph (fun _ => gt.c2 _ _ _ _) _ _ _ _) (fun _ => tT_ph (fun _ => gt.c2 _ _ _ _) (fun _ => rfl)
          _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _
  W2 := fun u s s' r r' => by
    refine (congrArg tT (funext fun t => ?_)).trans (tT_ph (F := fun a t => ∑ b, YMFlow.Lib.Taylor.phT X t u (dF.pos s') b r' *
      (W [(s, a), (s', b)] t + vH2 h (s, a) (s', b) t)) (fun _ => cd_ph (fun _ => (b.cd _ _).add (gt.ch _ _)) _ _ _ _) (fun _ =>
        tT_ph (fun _ => (b.cd _ _).add (gt.ch _ _)) (fun _ => rfl) _ _ _ _) _ _ _ _)
    have e := cb u t (s, r) [(s', r')]
    rw [show W [(dF.shift u s, r), (dF.shift u s', r')] t = _ from e, gc.rh g sF]
    simp only [ntw, mul_add, Finset.sum_add_distrib]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {Ix C0 : Type}

/-- The decay of the derivatives of an action for a fixed first label. -/
def ActDc (dF : SiteData Ix) (Φ : List (Ix × LieIdx N) → ℝ → ℝ) : Prop :=
  ∀ (i : Ix × LieIdx N) (m K : ℕ), ∃ E : ℝ, ∀ l : List (Ix × LieIdx N), l.length = m →
    n3 (tT (Φ (i :: l))) * ((l.map fun j => dd (dF.pos i.1) (dF.pos j.1)).prod) ^ K ≤ E

/-- Finitely many real numbers are bounded. -/
theorem abs_le_total {ι : Type} [Fintype ι] (F : ι → ℝ) (i : ι) : |F i| ≤ ∑ j, |F j| :=
  Finset.single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The structure constants as a function of the colours. -/
def sF0 (N : ℕ) (p : LieIdx N × LieIdx N × LieIdx N) : ℝ :=
  inner ℝ (lieBasis N p.1) (YMFlow.Lib.SUChart.br (lieBasis N p.2.1) (lieBasis N p.2.2))

theorem sC_bdd : ∃ E : ℝ, 0 ≤ E ∧ ∀ (φ : GLab N) (c : LieIdx N) (ψ : GLab N), |sC φ c ψ| ≤ E := by
  have h0 : (0 : ℝ) ≤ ∑ p, |sF0 N p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, h0, fun φ c ψ => ?_⟩
  by_cases e : φ.1 = ψ.1
  · rw [sC, if_pos e]
    exact abs_le_total (sF0 N) (c, φ.2, ψ.2)
  · rw [sC, if_neg e, abs_zero]; exact h0

theorem n3_smul_one (r : ℝ) : n3 (r • (1 : T3)) ≤ 3 * |r| := by
  rw [← tT_const]
  refine n3_le_of _ _ fun n => ?_
  have := tT_pow_mul 0 r n
  simp only [pow_zero, one_mul] at this
  rw [this]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {Ix C0 : Type}
variable [DecidableEq Ix] {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

theorem dd_self (x : Dir → ℝ) : dd x x = 1 := by unfold dd; rw [sub_self]; simp [enorm4, esq]

/-- **The structural bounds of `mkVD`.** -/
theorem mkVD_str [Finite C0] {c0 : C0 → Ix} (sF : SOk dF) (sG : SOk dG) (hcel : Cel dF c0) (g : GaugeV supp v h)
    (hfin : ∀ k : Ix, {x | k ∈ supp x}.Finite) (cv : CvOk X dF dG (mkVD (wS dF) (wS dG) supp v h Φ W))
    (b : ActOk supp v W) (da : ActDc dF Φ) (db : ActDc dF W) (gt : GaugeT v h) :
    Str (mkVD (wS dF) (wS dG) supp v h Φ W) (fun p => dF.pos p.1) (fun p => dG.pos p.1) where
  wF _ := rfl
  wG _ := rfl
  K := cv.K.dec sF hcel sF fun i K => by
    obtain ⟨E, hE⟩ := da i 1 K
    exact ⟨E, fun j => by
      have := hE [j] rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      exact this⟩
  S := cv.S.dec sF hcel sF sF fun i K => by
    obtain ⟨E, hE⟩ := da i 2 K
    exact ⟨E, fun j k => by
      have := hE [j, k] rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      exact this⟩
  V4 := cv.V4.dec sF hcel sF sF sF fun i K => by
    obtain ⟨E, hE⟩ := da i 3 K
    exact ⟨E, fun j k l => by
      have := hE [j, k, l] rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      rw [mul_assoc (dd _ _)]
      exact this⟩
  D := cv.D.dec sF hcel sG fun i K => by
    refine YMFlow.Lib.Taylor.bdd_of_fin _ (s := {φ : GLab N | i.1 ∈ supp φ.1}) ?_ fun φ hφ => ?_
    · exact ((hfin i.1).prod (Set.finite_univ (α := LieIdx N))).subset fun φ hφ => ⟨hφ, trivial⟩
    · have : (mkVD (wS dF) (wS dG) supp v h Φ W).D i φ = 0 := (congrArg tT (funext fun t => g.off0 hφ t)).trans tT_zero
      rw [this, n3_zero, zero_mul]
  D1 := cv.D1.dec sF hcel sF sG fun i K => by
    obtain ⟨E, hE⟩ := YMFlow.Lib.Taylor.bdd_of_fin (fun p : (Ix × LieIdx N) × GLab N => n3 ((mkVD (wS dF) (wS dG) supp v h Φ W).D1 i p.1 p.2) *
      (dd (dF.pos i.1) (dF.pos p.1.1) * dd (dF.pos i.1) (dG.pos p.2.1)) ^ K)
      (s := ({i.1} ×ˢ Set.univ) ×ˢ ({x | i.1 ∈ supp x} ×ˢ Set.univ))
      (((Set.finite_singleton _).prod Set.finite_univ).prod ((hfin i.1).prod Set.finite_univ)) fun p hp => by
        have : (mkVD (wS dF) (wS dG) supp v h Φ W).D1 i p.1 p.2 = 0 := by
          refine (congrArg tT (funext fun t => ?_)).trans tT_zero
          by_cases e : i.1 = p.1.1
          · exact g.off1 i (fun q => hp ⟨⟨e.symm, trivial⟩, ⟨e ▸ q, trivial⟩⟩) t
          · exact if_neg e
        simp only [this, n3_zero, zero_mul]
    exact ⟨E, fun j k => hE (j, k)⟩
  D2 := cv.D2.dec sF hcel sF sF sG fun i K => by
    obtain ⟨E, hE⟩ := YMFlow.Lib.Taylor.bdd_of_fin (fun p : (Ix × LieIdx N) × (Ix × LieIdx N) × GLab N =>
      n3 ((mkVD (wS dF) (wS dG) supp v h Φ W).D2 i p.1 p.2.1 p.2.2) *
      (dd (dF.pos i.1) (dF.pos p.1.1) * dd (dF.pos i.1) (dF.pos p.2.1.1) * dd (dF.pos i.1) (dG.pos p.2.2.1)) ^ K)
      (s := ({i.1} ×ˢ Set.univ) ×ˢ ({i.1} ×ˢ Set.univ) ×ˢ ({x | i.1 ∈ supp x} ×ˢ Set.univ))
      (((Set.finite_singleton _).prod Set.finite_univ).prod (((Set.finite_singleton _).prod Set.finite_univ).prod
        ((hfin i.1).prod Set.finite_univ))) fun p hp => by
        have : (mkVD (wS dF) (wS dG) supp v h Φ W).D2 i p.1 p.2.1 p.2.2 = 0 := by
          refine (congrArg tT (funext fun t => ?_)).trans tT_zero
          by_cases e : i.1 = p.2.1.1 ∧ p.1.1 = p.2.1.1
          · exact g.off2 i p.1 (fun q => hp ⟨⟨e.2.trans e.1.symm, trivial⟩, ⟨e.1.symm, trivial⟩, ⟨e.1 ▸ q, trivial⟩⟩) t
          · exact if_neg e
        simp only [this, n3_zero, zero_mul]
    exact ⟨E, fun j k l => hE (j, k, l)⟩
  W2 := cv.W2.dec sF hcel sF fun i K => by
    obtain ⟨E, hE⟩ := db i 1 K
    obtain ⟨E', hE'⟩ := YMFlow.Lib.Taylor.bdd_of_fin (fun j : Ix × LieIdx N => n3 (tT (vH2 h i j)) * dd (dF.pos i.1) (dF.pos j.1) ^ K)
      (s := {i.1} ×ˢ Set.univ) ((Set.finite_singleton _).prod Set.finite_univ) fun j hj => by
        have : tT (vH2 h i j) = 0 :=
          (congrArg tT (funext fun t => if_neg fun e => hj ⟨e.symm, trivial⟩)).trans tT_zero
        rw [this, n3_zero, zero_mul]
    refine ⟨E + E', fun j => ?_⟩
    have e : (mkVD (wS dF) (wS dG) supp v h Φ W).W2 i j = tT (W [i, j]) + tT (vH2 h i j) := tT_add (b.cd _ _) (gt.ch _ _)
    have h1 := hE [j] rfl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    rw [e]
    refine (mul_le_mul_of_nonneg_right (n3_add_le _ _) (pow_nonneg (by linarith [one_le_dd (dF.pos i.1) (dF.pos j.1)]) _)).trans ?_
    rw [add_mul]
    exact add_le_add h1 (hE' j)
  CC := by
    obtain ⟨E, h0, hE⟩ := sC_bdd (N := N)
    refine ⟨0, fun K => ⟨3 * E, by positivity, fun a => ?_⟩⟩
    obtain ⟨φ, ω, ψ⟩ := a
    rw [pow_zero, mul_one]
    show n3 (if ω.1 = φ.1 then sC φ ω.2 ψ • (1 : T3) else 0) * (dd (dG.pos φ.1) (dG.pos ω.1) * dd (dG.pos φ.1) (dG.pos ψ.1)) ^ K ≤ _
    split_ifs with e1
    · by_cases e2 : φ.1 = ψ.1
      · rw [e1, ← e2, dd_self, one_mul, one_pow, mul_one]
        exact (n3_smul_one _).trans (by linarith [hE φ ω.2 ψ])
      · rw [sC, if_neg e2, zero_smul, n3_zero, zero_mul]; positivity
    · rw [n3_zero, zero_mul]; positivity

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology Matrix.Norms.Frobenius
open Filter
open YMFlow
variable {N : ℕ}

/-- Conjugation of matrices. -/
def conjM (g : SU N) : YMFlow.Lib.SUChart.Mat N →L[ℝ] YMFlow.Lib.SUChart.Mat N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (g : YMFlow.Lib.SUChart.Mat N) * M * ((g⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N)
      map_add' := fun M M' => by noncomm_ring
      map_smul' := fun r M => by simp }

theorem conjM_apply (g : SU N) (M : YMFlow.Lib.SUChart.Mat N) : conjM g M = (g : YMFlow.Lib.SUChart.Mat N) * M * ((g⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N) := rfl

theorem EL_ad (g : SU N) (A : Lie N) : YMFlow.Lib.Taylor.EL (adSU g A) = conjM g (YMFlow.Lib.Taylor.EL A) := by
  rw [YMFlow.Lib.Taylor.EL_eq, YMFlow.Lib.Taylor.EL_eq, conjM_apply, YMFlow.Lib.SUChart.expSU_adSU]
  rfl

theorem rhoZ_ad (g : SU N) (Z : Lie N × Lie N) (M : YMFlow.Lib.SUChart.Mat N) :
    YMFlow.Lib.Taylor.rhoZ (adSU g Z.1, adSU g Z.2) (conjM g M) = conjM g (YMFlow.Lib.Taylor.rhoZ Z M) := by
  have h : star (g : YMFlow.Lib.SUChart.Mat N) * (g : YMFlow.Lib.SUChart.Mat N) = 1 := Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
  have h' : ((g⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N) = star (g : YMFlow.Lib.SUChart.Mat N) := rfl
  simp only [YMFlow.Lib.Taylor.rhoZ_apply, conjM_apply, YMFlow.Lib.SUChart.adSU_mat, h']
  calc -((g : YMFlow.Lib.SUChart.Mat N) * Z.1.mat * star (g : YMFlow.Lib.SUChart.Mat N)) * ((g : YMFlow.Lib.SUChart.Mat N) * M * star (g : YMFlow.Lib.SUChart.Mat N)) +
        (g : YMFlow.Lib.SUChart.Mat N) * M * star (g : YMFlow.Lib.SUChart.Mat N) * ((g : YMFlow.Lib.SUChart.Mat N) * Z.2.mat * star (g : YMFlow.Lib.SUChart.Mat N))
      = -((g : YMFlow.Lib.SUChart.Mat N) * Z.1.mat * (star (g : YMFlow.Lib.SUChart.Mat N) * (g : YMFlow.Lib.SUChart.Mat N)) * M * star (g : YMFlow.Lib.SUChart.Mat N)) +
        (g : YMFlow.Lib.SUChart.Mat N) * M * (star (g : YMFlow.Lib.SUChart.Mat N) * (g : YMFlow.Lib.SUChart.Mat N)) * Z.2.mat * star (g : YMFlow.Lib.SUChart.Mat N) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- **The vector fields are equivariant under conjugation.** -/
theorem ww_ad (g : SU N) (Z : Lie N × Lie N) : ∀ᶠ A in 𝓝 (0 : Lie N), YMFlow.Lib.Taylor.ww (adSU g Z.1, adSU g Z.2) (adSU g A) =
    adSU g (YMFlow.Lib.Taylor.ww Z A) := by
  have hg : Tendsto (adCLE g) (𝓝 0) (𝓝 0) := by have := (adCLE g).continuous.tendsto 0; rwa [map_zero] at this
  filter_upwards [YMFlow.Lib.Taylor.eventually_good, hg.eventually YMFlow.Lib.Taylor.eventually_good] with A h1 h2
  have hE : ∀ B : Lie N, HasFDerivAt YMFlow.Lib.Taylor.EL (fderiv ℝ YMFlow.Lib.Taylor.EL B) B := fun B =>
    ((YMFlow.Lib.Taylor.contDiff_EL (n := 1)).differentiable one_ne_zero B).hasFDerivAt
  have e : fderiv ℝ YMFlow.Lib.Taylor.EL (adSU g A) (adSU g (YMFlow.Lib.Taylor.ww Z A)) = conjM g (fderiv ℝ YMFlow.Lib.Taylor.EL A (YMFlow.Lib.Taylor.ww Z A)) := by
    have a1 : HasFDerivAt (fun B => YMFlow.Lib.Taylor.EL (adCLE g B)) ((fderiv ℝ YMFlow.Lib.Taylor.EL (adCLE g A)).comp (adCLE g : Lie N →L[ℝ] Lie N)) A :=
      (hE (adCLE g A)).comp A (adCLE g).hasFDerivAt
    have a2 : HasFDerivAt (fun B => conjM g (YMFlow.Lib.Taylor.EL B)) ((conjM g).comp (fderiv ℝ YMFlow.Lib.Taylor.EL A)) A := (conjM g).hasFDerivAt.comp A (hE A)
    have a3 := a1.unique (a2.congr_of_eventuallyEq (Eventually.of_forall fun B => EL_ad g B))
    exact congrArg (fun T : Lie N →L[ℝ] YMFlow.Lib.SUChart.Mat N => T (YMFlow.Lib.Taylor.ww Z A)) a3
  have k : YMFlow.Lib.Taylor.GoodA (adSU g A) := h2
  rw [h1.dE_ww, ← rhoZ_ad, ← EL_ad] at e
  unfold YMFlow.Lib.Taylor.ww at *
  rw [← e]
  exact k.inj _

theorem adSU_gU (X : Lie N) (t : ℝ) (u x : Pt ℤ) (Z : Lie N) : adSU (gU X t u x)⁻¹ Z = YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (ptR x)) Z := by
  have e : (gU X t u x)⁻¹ = expSU ((t * ((u 0 : ℝ) * ptR x 1)) • X) := by
    have h1 : gU X t u x = expSU ((-(t * (u 0 : ℝ)) * (x 1 : ℝ) + 0) • X) := rfl
    rw [h1, ← YMFlow.Lib.SUChart.expSU_neg, ← neg_smul]
    congr 2
    show _ = t * ((u 0 : ℝ) * (x 1 : ℝ))
    ring
  rw [e, YMFlow.Lib.SUChart.adSU_expSU_eq]
  rfl

theorem gZ_sum (X : Lie N) (t : ℝ) (k : Link ℤ) (x : Pt ℤ) (a : LieIdx N → ℝ) :
    ∑ d, a d • gZ X t k x (lieBasis N d) = gZ X t k x (∑ d, a d • lieBasis N d) := by
  unfold gZ
  simp only [Pi.single_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst]
    split_ifs <;> simp
  · simp only [Prod.snd_sum, Prod.smul_snd]
    split_ifs
    · rw [← adCLE_apply, map_sum]
      simp only [map_smul, adCLE_apply]
    · simp [YMFlow.Lib.SUChart.adSU_zero]

/-- The infinitesimal gauge transformation at the translated link. -/
theorem gZ_shift (X : Lie N) (t : ℝ) (u : Pt ℤ) (k : Link ℤ) (x : Pt ℤ) (β : LieIdx N) :
    gZ X t (YMFlow.Lib.Misc.tl u k) (x + u) (lieBasis N β) = (adSU (gU X t u k.1) (∑ d, YMFlow.Lib.Taylor.phT X t u (ptR x) d β • gZ X t k x (lieBasis N d)).1,
      adSU (gU X t u k.1) (∑ d, YMFlow.Lib.Taylor.phT X t u (ptR x) d β • gZ X t k x (lieBasis N d)).2) := by
  rw [gZ_sum, ← matActL_basis, ← adSU_gU]
  have hM : magField X t (YMFlow.Lib.Misc.tl u k) = gU X t u k.1 * magField X t k * (gU X t u k.tgt)⁻¹ := by
    have := congrFun (YMFlow.Lib.Misc.translate_magField X t u) k
    rw [← YMFlow.Lib.SUChart.gaugeAct_magField X t _ 0] at this
    simp only [translate, gaugeAct] at this
    exact this
  have h2 : (YMFlow.Lib.Misc.tl u k).tgt = k.tgt + u := by simp only [YMFlow.Lib.Misc.tl, Link.tgt]; abel
  have hs : ∀ y, (Pi.single (x + u) (lieBasis N β) : Pt ℤ → Lie N) (y + u) =
      adSU (gU X t u y) ((Pi.single x (adSU (gU X t u x)⁻¹ (lieBasis N β)) : Pt ℤ → Lie N) y) := fun y => by
    by_cases e : y = x
    · subst e; rw [Pi.single_eq_same, Pi.single_eq_same, ← YMFlow.Lib.SUChart.adSU_mul, mul_inv_cancel, YMFlow.Lib.SUChart.adSU_one]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne (fun q => e (add_right_cancel q)), YMFlow.Lib.SUChart.adSU_zero]
  unfold gZ
  refine Prod.ext (hs k.1) ?_
  show adSU (magField X t (YMFlow.Lib.Misc.tl u k)) ((Pi.single (x + u) (lieBasis N β) : Pt ℤ → Lie N) (YMFlow.Lib.Misc.tl u k).tgt) = _
  rw [h2, hs, hM, ← YMFlow.Lib.SUChart.adSU_mul, ← YMFlow.Lib.SUChart.adSU_mul, inv_mul_cancel_right]

theorem sok_link : SOk linkSites where
  neg u s := by simp [linkSites]
  pos u s := YMFlow.Lib.Taylor.midpt_shL_Ward u s

theorem sok_pt : SOk ptSites where
  neg u s := by simp [ptSites]
  pos u s := YMFlow.Lib.Misc.ptR_add s u

/-- **Covariance on one lattice.** -/
theorem gaugeC_one (H : HaarChart N) (X : Lie N) : GaugeC X linkSites ptSites (vL X) (hL H X) where
  cv u k x β t := by
    have T : Tendsto (fun Y => YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y)) (𝓝 0) (𝓝 0) :=
      (tendsto_matActL _).comp (tendsto_matActL _)
    filter_upwards [T.eventually (ww_ad (gU X t u k.1) (∑ d, YMFlow.Lib.Taylor.phT X t u (ptR x) d β • gZ X t k x (lieBasis N d)))] with Y hY
    show YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt (YMFlow.Lib.Misc.tl u k)) (ptR (YMFlow.Lib.Misc.tl u k).1)) (YMFlow.Lib.Taylor.ww (gZ X t (YMFlow.Lib.Misc.tl u k) (x + u) (lieBasis N β))
      (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR (YMFlow.Lib.Misc.tl u k).1) (midpt (YMFlow.Lib.Misc.tl u k))) Y)) = YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)).transpose
        (∑ d, YMFlow.Lib.Taylor.phT X t u (ptR x) d β • vL X k (x, d) t (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y))
    have e : YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR (YMFlow.Lib.Misc.tl u k).1) (midpt (YMFlow.Lib.Misc.tl u k))) Y = adSU (gU X t u k.1)
        (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y)) := by
      rw [← YMFlow.Lib.Taylor.Ex_conj_Upsilon]
      show matAct _ _ = adSU (expSU _) _
      rw [YMFlow.Lib.SUChart.adSU_expSU_eq, YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.SUChart.matAct_mul]; rfl
    rw [e, gZ_shift, hY, YMFlow.Lib.OneStep.ww_sum]
    have e2 : ∀ V, YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt (YMFlow.Lib.Misc.tl u k)) (ptR (YMFlow.Lib.Misc.tl u k).1)) (adSU (gU X t u k.1) V) =
        YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)).transpose (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1)) V) := fun V => by
      show matAct _ (adSU (expSU _) _) = matAct _ (matAct _ _)
      rw [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.matAct_mul, Upsilon_shift_Ex]
    rw [e2, map_sum]
    simp only [map_smul]
    rfl
  ch u k t := by
    have T : Tendsto (fun Y => YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y)) (𝓝 0) (𝓝 0) :=
      (tendsto_matActL _).comp (tendsto_matActL _)
    filter_upwards [T.eventually (Metric.ball_mem_nhds 0 H.r_pos)] with Y hY
    show logUpsilonNeg H (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR (YMFlow.Lib.Misc.tl u k).1) (midpt (YMFlow.Lib.Misc.tl u k))) Y) = logUpsilonNeg H _
    have e : YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR (YMFlow.Lib.Misc.tl u k).1) (midpt (YMFlow.Lib.Misc.tl u k))) Y = adSU (gU X t u k.1)
        (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt k)) Y)) := by
      rw [← YMFlow.Lib.Taylor.Ex_conj_Upsilon]
      show matAct _ _ = adSU (expSU _) _
      rw [YMFlow.Lib.SUChart.adSU_expSU_eq, YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.SUChart.matAct_mul]; rfl
    rw [e]
    exact logUps_ad H _ hY

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dD_congr {Ix : Type} [DecidableEq Ix] {F G : (Ix → Lie N) → ℝ} {B : Ix → Lie N} {S : Set (Ix → Lie N)}
    (hS : YMFlow.Lib.Taylor.SliceNhd S B) (h : ∀ B' ∈ S, F B' = G B') (l : List (Ix × Lie N)) : YMFlow.Lib.Taylor.dD F B l = YMFlow.Lib.Taylor.dD G B l := by
  unfold YMFlow.Lib.Taylor.dD
  have e : YMFlow.Lib.Taylor.sliceX F B (YMFlow.Lib.Taylor.fieldsL l) =ᶠ[𝓝 0] YMFlow.Lib.Taylor.sliceX G B (YMFlow.Lib.Taylor.fieldsL l) := (hS _ (YMFlow.Lib.Taylor.fieldsL l)).mono fun y hy => h _ hy
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e _).self_of_nhds]

/-- The neighbourhoods of `0` of one coordinate. -/
theorem sliceNhd_coord {Ix : Type} [DecidableEq Ix] (k : Ix) {p : Lie N → Prop} (hp : ∀ᶠ Y in 𝓝 (0 : Lie N), p Y) :
    YMFlow.Lib.Taylor.SliceNhd {A : Ix → Lie N | p (A k)} 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hp
  intro m X
  filter_upwards [YMFlow.Lib.Taylor.sliceNhd_small ({k} : Finset Ix) hδ m X] with y hy
  exact h (by rw [dist_zero_right]; exact hy k (Finset.mem_singleton_self k))

/-- The derivatives of `𝒟` from those of its one-link form. -/
theorem vDl_one (X : Lie N) (l : List (FLab N)) (k : FLab N) (φ : GLab N) (t : ℝ) :
    vDl (vL X) l k φ t = YMFlow.Lib.Taylor.dF X (l.map dL) k φ t := by
  refine (dD_congr (sliceNhd_coord k.1 (eventually_transDA X t k.1 φ)) (fun A hA => ?_) _).symm
  show inner ℝ _ (transDA X t A (Pi.single φ.1 (lieBasis N φ.2)) k.1) = _
  rw [hA A rfl]

/-- The derivatives of the action. -/
def PhL (W : LocalTerms N c Cj) (X : Lie N) (l : List (FLab N)) (t : ℝ) : ℝ := ∑' p, YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 (l.map dL)

theorem list_sum_tsum {ι P : Type*} (L : List ι) (f : ι → P → ℝ) (h : ∀ i ∈ L, Summable (f i)) :
    (L.map fun i => ∑' p, f i p).sum = ∑' p, (L.map fun i => f i p).sum ∧ Summable fun p => (L.map fun i => f i p).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by rw [h1, ← ha.tsum_add h2], ha.add h2⟩

theorem split_map {α β : Type} (f : α → β) (l : List α) :
    YMFlow.Lib.Graphs.split (l.map f) = (YMFlow.Lib.Graphs.split l).map fun pq => (pq.1.map f, pq.2.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [YMFlow.Lib.Graphs.split, ih, List.map_map, Function.comp_def]

/-- **The action on one lattice.** -/
theorem actOk_one (W : LocalTerms N c Cj) (X : Lie N) (hst : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (e : Link ℤ) (Y : Lie N),
    HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0) :
    ActOk YMFlow.Lib.Misc.sL (vL X) (PhL W X) where
  cd i l := (YMFlow.Lib.Taylor.contDiff_tsum_dD W X (dL i) (l.map dL) 2).contDiffAt
  perm {l l'} hp t := tsum_congr fun p => YMFlow.Lib.Taylor.dD_perm _ (hp.map dL) 0 (YMFlow.Lib.Taylor.term_SmL W X t p _ _)
  st k := hst.mono fun t ht => YMFlow.Lib.Taylor.tsum_dD_one W X t ht _ _
  hs l φ t := by
    have e := fun p => YMFlow.Lib.Taylor.term_split_sum W X t p φ.1 (lieBasis N φ.2) (l.map dL) fun k _ γ => YMFlow.Lib.Taylor.D_SmL X t φ.1 _ k γ _ _
    have s1 : ∀ (k : FLab N) (pq : List (FLab N) × List (FLab N)),
        Summable fun p => YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 ((pq.1 ++ [k]).map dL) * vDl (vL X) pq.2 k φ t := fun k pq =>
      (YMFlow.Lib.Taylor.summable_dD_tTerm W X t _ (by simp)).mul_right _
    have s2 := fun k : FLab N => list_sum_tsum (YMFlow.Lib.Graphs.split l)
      (fun pq p => YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 ((pq.1 ++ [k]).map dL) * vDl (vL X) pq.2 k φ t) fun pq _ => s1 k pq
    have s3 : ∀ k : FLab N, ((YMFlow.Lib.Graphs.split l).map fun pq => PhL W X (pq.1 ++ [k]) t * vDl (vL X) pq.2 k φ t).sum =
        ∑' p, ((YMFlow.Lib.Graphs.split l).map fun pq => YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 ((pq.1 ++ [k]).map dL) * vDl (vL X) pq.2 k φ t).sum := fun k => by
      rw [← (s2 k).1]
      exact congrArg List.sum (List.map_congr_left fun pq _ => (tsum_mul_right).symm)
    rw [Finset.sum_congr rfl fun k _ => s3 k, ← Summable.tsum_finsetSum fun k _ => (s2 k).2]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    rw [Finset.sum_product]
    refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => ?_).trans (e p)
    rw [split_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun pq _ => ?_)
    simp only [Function.comp, vDl_one, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem ntw_pi (X : Lie N) (t : ℝ) (u : Pt ℤ) {Ix : Type} (pos : Ix → Dir → ℝ) {m : ℕ} (is : Fin m → Ix × LieIdx N)
    (F : List (Ix × LieIdx N) → ℝ) : ntw X t u pos (List.ofFn is) F = ∑ r : Fin m → LieIdx N,
      (∏ i, YMFlow.Lib.Taylor.phT X t u (pos (is i).1) (r i) (is i).2) * F (List.ofFn fun i => ((is i).1, r i)) := by
  induction m generalizing F with
  | zero => simp [ntw]
  | succ m ih =>
    rw [List.ofFn_succ, ntw, ← (Fin.consEquiv fun _ : Fin (m + 1) => LieIdx N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]
    rfl

theorem PhL_ofFn (W : LocalTerms N c Cj) (X : Lie N) {m : ℕ} [NeZero m] (is : Fin m → FLab N) (t : ℝ) :
    PhL W X (List.ofFn is) t = transDerivW W X t (fun i => (is i).1) fun i => lieBasis N (is i).2 := by
  unfold PhL transDerivW
  refine tsum_congr fun p => ?_
  rw [List.map_ofFn]
  exact YMFlow.Lib.Taylor.dD_ofFn_dirDeriv _ _ _ _

theorem actCv_one (W : LocalTerms N c Cj) (X : Lie N) : ActCv X linkSites (PhL W X) := fun u t i l => by
  obtain ⟨is, h⟩ : ∃ is : Fin (l.length + 1) → FLab N, i :: l = List.ofFn is := ⟨(i :: l).get, (List.ofFn_get _).symm⟩
  rw [h, List.map_ofFn, PhL_ofFn, ntw_pi]
  simp only [PhL_ofFn]
  exact YMFlow.Lib.Taylor.transDerivW_shift_basis W X t u (fun m => (is m).1) fun m => (is m).2

end YMFlow.Lib.Ward
