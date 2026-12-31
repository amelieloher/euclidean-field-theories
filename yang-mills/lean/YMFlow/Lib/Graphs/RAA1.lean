module

public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Lib.Ward.RV7
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.M1.Defs.Derivs
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.SUChart.SUChart05
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecificLimits.Normed
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Torus.Torus10
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Torus.Torus15
public import YMFlow.Lib.Taylor.Taylor17
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.CategoryTheory.Preadditive.Basic
public import YMFlow.Lib.Ward.Ward03

/-!
# YMFlow.Lib.Graphs.RAA1

Library subject `Graphs`: shared declarations
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Graphs.Jet`
- `YMFlow.M3.Proofs.Graphs.LCat`
- `YMFlow.M3.Proofs.Graphs.Ops`
- `YMFlow.M3.Proofs.Graphs.PairAlg`
- `YMFlow.M3.Proofs.Graphs.Neu`
- `YMFlow.M3.Proofs.Graphs.RepAd`
- `YMFlow.M3.Proofs.Graphs.Target`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Graphs.Jet`
section

namespace YMFlow.Lib.Graphs

open scoped ContDiff

section Pow

variable {E 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem norm_iter_pow_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {T : E → 𝔸} (hT : ContDiff ℝ ω T) {x : E} {q a : ℝ}
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : ∀ i, ‖iteratedFDeriv ℝ i T x‖ ≤ q * a ^ i) (n i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => T y ^ n) x‖ ≤ q ^ n * ((n : ℝ) * a) ^ i := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using h1
    · rw [iteratedFDeriv_const_of_ne hi.ne']
      simp [hi.ne']
  | succ n ih =>
    have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (hT.pow n) hT x (n := i) le_top
    have e : (fun y => T y ^ (n + 1)) = fun y => T y ^ n * T y := by funext y; rw [pow_succ]
    rw [e]
    refine h.trans ?_
    have e2 : q ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * a) ^ i =
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (q ^ n * ((n : ℝ) * a) ^ j) * (q * a ^ (i - j)) := by
      rw [Nat.cast_succ, add_mul, one_mul, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [e2]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)) (hb _) (norm_nonneg _) (by positivity)

/-- The bounds of the derivatives of the resolvent. -/
noncomputable def rr (q a : ℝ) : ℕ → ℝ
  | 0 => (1 - q)⁻¹
  | l + 1 => (1 - q)⁻¹ * ∑ i : Fin (l + 1), ((l + 1).choose (i + 1) : ℝ) * (q * a ^ ((i : ℕ) + 1)) * rr q a (l - i)
termination_by l => l

theorem rr_nonneg {q a : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (l : ℕ) : 0 ≤ rr q a l := by
  have h1 : 0 < 1 - q := by linarith
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    cases l with
    | zero => rw [rr]; positivity
    | succ l =>
      rw [rr]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      have := ih (l - i) (by omega)
      positivity

theorem norm_iter_res_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {T R : E → 𝔸} (hT : ContDiff ℝ ω T) (hR : ContDiff ℝ ω R)
    (hTR : ∀ y, R y = 1 + T y * R y) {x : E} {q a : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : ∀ i, ‖iteratedFDeriv ℝ i T x‖ ≤ q * a ^ i) (l : ℕ) :
    ‖iteratedFDeriv ℝ l R x‖ ≤ rr q a l := by
  have hp : 0 < 1 - q := by linarith
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    have e : R = (fun _ => (1 : 𝔸)) + fun y => T y * R y := by funext y; exact hTR y
    have hs : iteratedFDeriv ℝ l R x =
        iteratedFDeriv ℝ l (fun _ : E => (1 : 𝔸)) x + iteratedFDeriv ℝ l (fun y => T y * R y) x := by
      conv_lhs => rw [e]
      exact iteratedFDeriv_add_apply contDiff_const.contDiffAt ((hT.mul hR).of_le le_top).contDiffAt
    have hm := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hT hR x (n := l) le_top
    cases l with
    | zero =>
      have h0 := hb 0
      simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0 ⊢
      rw [rr, inv_eq_one_div, le_div_iff₀ hp]
      have h2 : ‖R x‖ ≤ 1 + q * ‖R x‖ := by
        conv_lhs => rw [hTR x]
        refine (norm_add_le _ _).trans (add_le_add h1 ((norm_mul_le _ _).trans ?_))
        exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      nlinarith
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l)] at hs
      simp only [Pi.zero_apply, zero_add] at hs
      rw [← hs, Finset.sum_range_succ'] at hm
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hm
      have h0 : ‖iteratedFDeriv ℝ 0 T x‖ * ‖iteratedFDeriv ℝ (l + 1) R x‖ ≤ q * ‖iteratedFDeriv ℝ (l + 1) R x‖ :=
        mul_le_mul_of_nonneg_right (by simpa using hb 0) (norm_nonneg _)
      have h3 : ∑ k ∈ Finset.range (l + 1), ((l + 1).choose (k + 1) : ℝ) * ‖iteratedFDeriv ℝ (k + 1) T x‖ *
          ‖iteratedFDeriv ℝ (l + 1 - (k + 1)) R x‖ ≤
          ∑ i : Fin (l + 1), ((l + 1).choose (i + 1) : ℝ) * (q * a ^ ((i : ℕ) + 1)) * rr q a (l - i) := by
        rw [Finset.sum_range]
        refine Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)) ?_ (norm_nonneg _) (by positivity)
        rw [Nat.add_sub_add_right]
        exact ih _ (by omega)
      rw [rr, inv_mul_eq_div, le_div_iff₀ hp]
      nlinarith

/-- The constants of `norm_iter_tail_le`. -/
noncomputable def tailM (q a : ℝ) (l : ℕ) : ℝ := ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * a ^ i * rr q a (l - i)

theorem tailM_nonneg {q a : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (l : ℕ) : 0 ≤ tailM q a l :=
  Finset.sum_nonneg fun i _ => by have := rr_nonneg hq hq1 ha (l - i); positivity

theorem norm_iter_tail_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {T R : E → 𝔸} (hT : ContDiff ℝ ω T) (hR : ContDiff ℝ ω R)
    (hTR : ∀ y, R y = 1 + T y * R y) {x : E} {q a : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : ∀ i, ‖iteratedFDeriv ℝ i T x‖ ≤ q * a ^ i) (n l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun y => T y ^ n * R y) x‖ ≤ tailM q a l * (1 + (n : ℝ)) ^ l * q ^ n := by
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (hT.pow n) hR x (n := l) le_top).trans ?_
  rw [tailM, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hrr := rr_nonneg hq hq1 ha (l - i)
  have h2 := norm_iter_pow_le h1 hT hq ha hb n i
  have h3 := norm_iter_res_le h1 hT hR hTR hq hq1 ha hb (l - i)
  have h4 : ((n : ℝ) * a) ^ i ≤ a ^ i * (1 + (n : ℝ)) ^ l := by
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (n : ℝ) ^ i ≤ (1 + (n : ℝ)) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
      _ ≤ (1 + (n : ℝ)) ^ l := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hil
  calc (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => T y ^ n) x‖ * ‖iteratedFDeriv ℝ (l - i) R x‖
      ≤ (l.choose i : ℝ) * (q ^ n * (a ^ i * (1 + (n : ℝ)) ^ l)) * rr q a (l - i) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans ?_) (Nat.cast_nonneg _)) h3 (norm_nonneg _)
          (by positivity)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end Pow

/-! ## Convergence of all derivatives at `0` -/

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.LCat`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

/-- A type of labels with a weight (the two conditions of `IsWt`). -/
def WTy : Type 1 := Σ ι : Type, {w : ι → ℝ // (∀ i, 1 ≤ w i) ∧ Summable fun i => (w i ^ 6)⁻¹}

/-- The labels. -/
abbrev WTy.ι (A : WTy) : Type := A.1

/-- The weight. -/
abbrev WTy.w (A : WTy) : A.ι → ℝ := A.2.1

/-- The weight is summable. -/
theorem WTy.h (A : WTy) : IsWt A.w := ⟨A.2.2.1, A.2.2.2⟩

/-- The local matrices. -/
abbrev LMat (A B : WTy) : Type := {m : A.ι → B.ι → T3 // LL A.w B.w m}

/-- The entries. -/
abbrev LMat.m {A B : WTy} (f : LMat A B) : A.ι → B.ι → T3 := f.1

/-- Locality. -/
theorem LMat.ll {A B : WTy} (f : LMat A B) : LL A.w B.w f.m := f.2

theorem gd_zero {α β : Type} {w : α → ℝ} {v : β → ℝ} : GD w v fun _ _ => (0 : T3) :=
  fun _ => ⟨0, 0, le_rfl, fun a b => by simp [n3_zero]⟩

theorem gd_I3 {α : Type} {w : α → ℝ} (hw : IsWt w) : GD w w (I3 : α → α → T3) := fun K => by
  refine ⟨K, n3 1, n3_nonneg _, fun a b => ?_⟩
  by_cases h : a = b
  · subst h; rw [I3, if_pos rfl]
  · rw [I3, if_neg h, n3_zero, zero_mul]
    exact mul_nonneg (n3_nonneg _) (hw.pow_pos a K).le

theorem tp_I3 {α : Type} : tp (I3 : α → α → T3) = I3 := by
  funext a b; unfold tp I3; simp only [eq_comm]

/-- The terms of a product of local matrices are summable. -/
theorem sm_ll {A B C : WTy} (f : LMat A B) (g : LMat B C) (a : A.ι) (c : C.ι) : Sm fun b => f.m a b * g.m b c :=
  sm_vd_vg B.h (f.ll.row A.h a) (g.ll.col C.h c).vg

instance : Category WTy where
  Hom := LMat
  id A := ⟨I3, gd_I3 A.h, by have := gd_I3 A.h; rwa [← tp_I3] at this⟩
  comp {A B C} f g := ⟨mm f.m g.m, f.ll.mm_ll A.h B.h C.h g.ll⟩
  id_comp f := Subtype.ext (mm_one_left _)
  comp_id f := Subtype.ext (mm_one_right _)
  assoc {A B C E} f g h := Subtype.ext (assoc_dlg A.h B.h C.h E.h f.ll g.ll (h.ll.gg C.h E.h))

theorem hom_ext {A B : WTy} {f g : A ⟶ B} (h : f.m = g.m) : f = g := Subtype.ext h

theorem comp_m {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).m = mm f.m g.m := rfl

instance (A B : WTy) : Add (A ⟶ B) := ⟨fun f g => ⟨fun a b => f.m a b + g.m a b, f.ll.add A.h B.h g.ll⟩⟩
instance (A B : WTy) : Zero (A ⟶ B) := ⟨⟨fun _ _ => 0, gd_zero, gd_zero⟩⟩
instance (A B : WTy) : SMul ℝ (A ⟶ B) := ⟨fun r f => ⟨fun a b => r • f.m a b, f.ll.smul r⟩⟩
instance (A B : WTy) : Neg (A ⟶ B) := ⟨fun f => (-1 : ℝ) • f⟩

theorem add_m {A B : WTy} (f g : A ⟶ B) : (f + g).m = fun a b => f.m a b + g.m a b := rfl

theorem neg_m {A B : WTy} (f : A ⟶ B) : (-f).m = fun a b => -f.m a b := by
  funext a b
  show (-1 : ℝ) • f.m a b = _
  exact T3.ext fun n => by simp

instance (A B : WTy) : AddCommGroup (A ⟶ B) where
  add_assoc f g h := hom_ext (funext fun a => funext fun b => add_assoc _ _ _)
  zero_add f := hom_ext (funext fun a => funext fun b => zero_add _)
  add_zero f := hom_ext (funext fun a => funext fun b => add_zero _)
  add_comm f g := hom_ext (funext fun a => funext fun b => add_comm _ _)
  neg_add_cancel f := hom_ext (by
    rw [add_m, neg_m]; funext a b; exact neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sub_m {A B : WTy} (f g : A ⟶ B) : (f - g).m = fun a b => f.m a b - g.m a b := by
  rw [sub_eq_add_neg, add_m, neg_m]; funext a b; exact (sub_eq_add_neg _ _).symm

instance : Preadditive WTy where
  add_comp A B C f f' g := hom_ext (mm_add_left (fun a c => sm_ll f g a c) fun a c => sm_ll f' g a c)
  comp_add A B C f g g' := hom_ext (mm_add_right (fun a c => sm_ll f g a c) fun a c => sm_ll f g' a c)

/-- The transpose. -/
def tr' {A B : WTy} (f : A ⟶ B) : B ⟶ A := ⟨tp f.m, f.ll.tp⟩

theorem tr'_tr' {A B : WTy} (f : A ⟶ B) : tr' (tr' f) = f := rfl

theorem tr'_comp {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) : tr' (f ≫ g) = tr' g ≫ tr' f := hom_ext (tp_mm _ _)

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Ops`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped ContDiff ENNReal

variable {N : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A norm-nonincreasing representation of `SU(N)` with its derivative. -/
structure Rep (N : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The derivative. -/
  ad : Lie N →L[ℝ] (V →L[ℝ] V)
  /-- The representation. -/
  Ad : SU N → V →L[ℝ] V
  mul : ∀ g h, Ad (g * h) = Ad g * Ad h
  one : Ad 1 = 1
  norm_le : ∀ g, ‖Ad g‖ ≤ 1
  exp_ad : ∀ X, NormedSpace.exp (ad X) = Ad (expSU X)
  cont : Continuous Ad

/-! ## The spaces -/

/-- Bounded functions of the points. -/
abbrev XF (R V : Type) [NormedAddCommGroup V] : Type := lp (fun _ : Pt R => V) ∞

/-- Bounded fields. -/
abbrev AF (R : Type) (N : ℕ) : Type := lp (fun _ : Link R => Lie N) ∞

theorem memInf {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] {f : ∀ i, E i} (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C) :
    Memℓp f ∞ :=
  memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact h i⟩

theorem le_infNorm {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] (f : lp E ∞) (i : ι) : ‖f i‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f i

variable {R : Type} [Nontrivial V]

/-- Bounded fields of endomorphisms; a type of its own, with one structure of a normed algebra. -/
def EF (R V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type := lp (fun _ : Link R => V →L[ℝ] V) ∞

noncomputable instance : NormedRing (EF R V) := inferInstanceAs (NormedRing (lp (fun _ : Link R => V →L[ℝ] V) ∞))

noncomputable instance : NormedAlgebra ℝ (EF R V) :=
  inferInstanceAs (NormedAlgebra ℝ (lp (fun _ : Link R => V →L[ℝ] V) ∞))

instance [CompleteSpace V] : CompleteSpace (EF R V) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : Link R => V →L[ℝ] V) ∞))

/-- The value at a link. -/
noncomputable def EF.at (E : EF R V) (e : Link R) : V →L[ℝ] V := (show lp (fun _ : Link R => V →L[ℝ] V) ∞ from E) e

/-- The bounded field with given values. -/
noncomputable def EF.of (f : Link R → V →L[ℝ] V) (hf : Memℓp f ∞) : EF R V := (⟨f, hf⟩ : lp (fun _ : Link R => V →L[ℝ] V) ∞)

omit [Nontrivial V] in
@[simp] theorem EF.at_of (f : Link R → V →L[ℝ] V) (hf : Memℓp f ∞) (e : Link R) : (EF.of f hf).at e = f e := by rfl

omit [Nontrivial V] in
theorem EF.ext {E E' : EF R V} (h : ∀ e, E.at e = E'.at e) : E = E' :=
  lp.ext (E := fun _ : Link R => V →L[ℝ] V) (p := ∞) (funext h)

@[simp] theorem EF.at_add (E E' : EF R V) (e : Link R) : (E + E').at e = E.at e + E'.at e := by rfl

@[simp] theorem EF.at_smul (r : ℝ) (E : EF R V) (e : Link R) : (r • E).at e = r • E.at e := by rfl

@[simp] theorem EF.at_neg (E : EF R V) (e : Link R) : (-E).at e = -E.at e := by rfl

@[simp] theorem EF.at_mul (E E' : EF R V) (e : Link R) : (E * E').at e = E.at e * E'.at e := by rfl

@[simp] theorem EF.at_one (e : Link R) : (1 : EF R V).at e = 1 := by rfl

@[simp] theorem EF.at_zero (e : Link R) : (0 : EF R V).at e = 0 := by rfl

theorem EF.norm_at_le (E : EF R V) (e : Link R) : ‖E.at e‖ ≤ ‖E‖ :=
  le_infNorm (show lp (fun _ : Link R => V →L[ℝ] V) ∞ from E) e

theorem EF.norm_le {E : EF R V} {C : ℝ} (hC : 0 ≤ C) (h : ∀ e, ‖E.at e‖ ≤ C) : ‖E‖ ≤ C :=
  lp.norm_le_of_forall_le (f := (show lp (fun _ : Link R => V →L[ℝ] V) ∞ from E)) hC h

instance [Nonempty (Link R)] : NormOneClass (EF R V) :=
  inferInstanceAs (NormOneClass (lp (fun _ : Link R => V →L[ℝ] V) ∞))

/-- `A ↦ (ad A_e)_e`. -/
noncomputable def adF (ρ : Rep N V) : AF R N →L[ℝ] EF R V :=
  LinearMap.mkContinuous
    { toFun := fun A => EF.of (fun e => ρ.ad (A e)) (memInf (‖ρ.ad‖ * ‖A‖) fun e =>
        (ρ.ad.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_infNorm A e) (norm_nonneg _)))
      map_add' := fun A B => by apply EF.ext; intro e; simp
      map_smul' := fun r A => by apply EF.ext; intro e; simp }
    ‖ρ.ad‖
    fun A => EF.norm_le (by positivity) fun e =>
        (ρ.ad.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_infNorm A e) (norm_nonneg _))

theorem adF_apply (ρ : Rep N V) (A : AF R N) (e : Link R) : (adF ρ A).at e = ρ.ad (A e) := by rfl

theorem norm_adF_le (ρ : Rep N V) : ‖(adF ρ : AF R N →L[ℝ] EF R V)‖ ≤ ‖ρ.ad‖ :=
  LinearMap.mkContinuous_norm_le _ ρ.ad.opNorm_nonneg _

/-- The data of a one-term operator `(Bφ)(x) = w(x) P(x) E(e(x)) Q(x) φ(s(x))`. -/
structure Brick (R V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  w : Pt R → ℝ
  P : Pt R → V →L[ℝ] V
  Q : Pt R → V →L[ℝ] V
  e : Pt R → Link R
  s : Pt R → Pt R
  hw : ∀ x, |w x| ≤ 1
  hP : ∀ x, ‖P x‖ ≤ 1
  hQ : ∀ x, ‖Q x‖ ≤ 1

theorem Brick.bound (B : Brick R V) (E : EF R V) (φ : XF R V) (x : Pt R) :
    ‖B.w x • B.P x ((E.at (B.e x)) (B.Q x (φ (B.s x))))‖ ≤ 1 * ‖E‖ * ‖φ‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖B.Q x (φ (B.s x))‖ ≤ ‖φ‖ :=
    ((B.Q x).le_of_opNorm_le (B.hQ x) _).trans ((one_mul _).le.trans (le_infNorm φ _))
  have h2 : ‖(E.at (B.e x)) (B.Q x (φ (B.s x)))‖ ≤ ‖E‖ * ‖φ‖ :=
    ((E.at (B.e x)).le_opNorm _).trans (mul_le_mul (E.norm_at_le _) h1 (norm_nonneg _) (norm_nonneg _))
  have h3 : ‖B.P x ((E.at (B.e x)) (B.Q x (φ (B.s x))))‖ ≤ ‖E‖ * ‖φ‖ :=
    ((B.P x).le_of_opNorm_le (B.hP x) _).trans ((one_mul _).le.trans h2)
  calc _ ≤ 1 * (‖E‖ * ‖φ‖) := mul_le_mul (B.hw x) h3 (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- The one-term operator as a continuous bilinear map. -/
noncomputable def Brick.op (B : Brick R V) : EF R V →L[ℝ] XF R V →L[ℝ] XF R V :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun E φ => (⟨fun x => B.w x • B.P x ((E.at (B.e x)) (B.Q x (φ (B.s x)))),
        memInf _ (B.bound E φ)⟩ : XF R V))
      (fun E E' φ => by apply lp.ext; funext x; simp)
      (fun r E φ => by apply lp.ext; funext x; simp [smul_comm r])
      (fun E φ φ' => by apply lp.ext; funext x; simp)
      (fun r E φ => by apply lp.ext; funext x; simp [smul_comm r]))
    1 fun E φ => lp.norm_le_of_forall_le (by positivity) (B.bound E φ)

theorem Brick.op_apply (B : Brick R V) (E : EF R V) (φ : XF R V) (x : Pt R) :
    B.op E φ x = B.w x • B.P x ((E.at (B.e x)) (B.Q x (φ (B.s x)))) := by rfl

theorem Brick.norm_op_le (B : Brick R V) : ‖B.op‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-! ## The derivatives of the exponential at `0` -/

theorem norm_iter_exp_le {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] (i : ℕ) :
    ‖iteratedFDeriv ℝ i (NormedSpace.exp : 𝔸 → 𝔸) 0‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [(NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := 𝔸)).iteratedFDeriv_eq_sum_of_completeSpace v]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin i))),
      ‖NormedSpace.expSeries ℝ 𝔸 i (fun k => v (σ k))‖ ≤ (i.factorial : ℝ)⁻¹ * ∏ k, ‖v k‖ := by
    intro σ _
    have e1 : NormedSpace.expSeries ℝ 𝔸 i (fun k => v (σ k)) =
        (i.factorial : ℝ)⁻¹ • (List.ofFn fun k => v (σ k)).prod := by
      simp [NormedSpace.expSeries]
    rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (List.norm_prod_le _).trans (le_of_eq ?_)
    rw [List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp σ fun k => ‖v k‖
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity)]

theorem contDiff_expA {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContDiff ℝ ω (NormedSpace.exp : 𝔸 → 𝔸) := by
  rw [contDiff_omega_iff_analyticOnNhd]
  exact fun x _ => NormedSpace.exp_analytic x

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.PairAlg`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {F P : WTy}

/-- The data on the internal functions: `D` vanishes off them and `S` is the symmetric inverse of `D*D`. -/
structure LapInv (D : F ⟶ P) (J S : P ⟶ P) : Prop where
  DJ : D ≫ J = D
  SJ : S ≫ J = S
  sym : tr' S = S
  inv : S ≫ tr' D ≫ D = J
  Jsym : tr' J = J

/-- The pair in the gauge of the tree: `GT ≫ K = 1 - DL`. -/
theorem tree_pair {K pf GT : F ⟶ F} {D : F ⟶ P} {L : P ⟶ F} (hKD : K ≫ D = 0)
    (hL : (𝟙 F - pf) ≫ D ≫ L = 𝟙 F - pf) (hi : GT ≫ K ≫ pf = pf) :
    GT ≫ K = 𝟙 F - D ≫ L := by
  have h1 : pf ≫ (𝟙 F - D ≫ L) = 𝟙 F - D ≫ L := by
    have : (𝟙 F - pf) ≫ (𝟙 F - D ≫ L) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, hL, sub_self]
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at this
    exact this.symm
  have h2 : K ≫ (𝟙 F - D ≫ L) = K := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hKD, Limits.zero_comp, sub_zero]
  calc GT ≫ K = GT ≫ K ≫ (𝟙 F - D ≫ L) := by rw [h2]
    _ = (GT ≫ K ≫ pf) ≫ (𝟙 F - D ≫ L) := by rw [Category.assoc, Category.assoc, h1]
    _ = 𝟙 F - D ≫ L := by rw [hi, h1]

/-- The coefficient of `t⁰` vanishes. -/
def Ord1 {A B : WTy} (f : A ⟶ B) : Prop := ∀ a b, f.m a b 0 = 0

theorem ord_cube {A : WTy} {E : A ⟶ A} (h : Ord1 E) : E ≫ E ≫ E = 0 := by
  have h2 : ∀ a b, (E ≫ E).m a b 0 = 0 ∧ (E ≫ E).m a b 1 = 0 := fun a b => by
    rw [comp_m]
    have hs := (sm_ll E E a b)
    refine ⟨?_, ?_⟩
    · show (∑' c, E.m a c * E.m c b) 0 = 0
      rw [T3.tsum_apply hs.summable 0]
      exact (tsum_congr fun c => by rw [T3.mul_apply0, h a c, zero_mul]).trans tsum_zero
    · show (∑' c, E.m a c * E.m c b) 1 = 0
      rw [T3.tsum_apply hs.summable 1]
      exact (tsum_congr fun c => by rw [T3.mul_apply1, h a c, h c b, zero_mul, mul_zero, add_zero]).trans tsum_zero
  refine hom_ext (funext fun a => funext fun b => ?_)
  rw [comp_m]
  show ∑' c, E.m a c * (E ≫ E).m c b = 0
  refine (tsum_congr fun c => ?_).trans tsum_zero
  exact T3.ext3 (by rw [T3.mul_apply0, h a c, zero_mul]; rfl)
    (by rw [T3.mul_apply1, h a c, (h2 c b).1, zero_mul, mul_zero, add_zero]; rfl)
    (by rw [T3.mul_apply2, h a c, (h2 c b).1, (h2 c b).2, zero_mul, mul_zero, mul_zero, add_zero, add_zero]; rfl)

/-- **The Neumann series**: if `pQ = e - E` with `E` of order `t` and `eE = E`, then `pQ(1 + E + E²) = e`. -/
theorem neumann {A B : WTy} {p : A ⟶ B} {Q : B ⟶ A} {e E : A ⟶ A} (h : p ≫ Q = e - E) (h1 : Ord1 E) (he : e ≫ E = E) :
    p ≫ Q ≫ (𝟙 A + E + E ≫ E) = e := by
  have hc := ord_cube h1
  rw [← Category.assoc, h, Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
    Preadditive.comp_add, hc, Category.comp_id, Category.comp_id, he, ← Category.assoc e, he]
  abel

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Neu`
section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

/-- The defect `E = e - pQ`. -/
def defE {A B : WTy} (p : A ⟶ B) (Q : B ⟶ A) (e : A ⟶ A) : A ⟶ A := e - p ≫ Q

/-- The right inverse `Q(1 + E + E²)`. -/
def rinv {A B : WTy} (p : A ⟶ B) (Q : B ⟶ A) (e : A ⟶ A) : B ⟶ A :=
  Q ≫ (𝟙 A + defE p Q e + defE p Q e ≫ defE p Q e)

section
variable {A B : WTy} {p : A ⟶ B} {Q : B ⟶ A} {e : A ⟶ A}

theorem defE_proj (he : e ≫ e = e) (hp : e ≫ p = p) : e ≫ defE p Q e = defE p Q e := by
  unfold defE
  rw [Preadditive.comp_sub, he, ← Category.assoc, hp]

theorem rinv_right (h1 : Ord1 (defE p Q e)) (he : e ≫ e = e) (hp : e ≫ p = p) : p ≫ rinv p Q e = e :=
  neumann (by unfold defE; abel) h1 (defE_proj he hp)

/-- The values stay in the range of a projection `f` which fixes `Q`. -/
theorem rinv_left {f : B ⟶ B} (hf : f ≫ Q = Q) : f ≫ rinv p Q e = rinv p Q e := by
  unfold rinv; rw [← Category.assoc, hf]

end

/-- A right inverse of a symmetric `p` on the range of the symmetric projection `e` is symmetric. -/
theorem rinv_sym {A : WTy} {p Q e : A ⟶ A} (h1 : Ord1 (defE p Q e)) (he : e ≫ e = e) (hp : e ≫ p = p)
    (sp : tr' p = p) (se : tr' e = e) (hQ : e ≫ Q = Q) : tr' (rinv p Q e) = rinv p Q e := by
  have r := rinv_right h1 he hp
  have l := congrArg tr' r
  rw [tr'_comp, sp, se] at l
  have k := rinv_left (p := p) (e := e) hQ
  have k' := congrArg tr' k
  rw [tr'_comp, se] at k'
  calc tr' (rinv p Q e) = tr' (rinv p Q e) ≫ e := k'.symm
    _ = (tr' (rinv p Q e) ≫ p) ≫ rinv p Q e := by rw [Category.assoc, r]
    _ = rinv p Q e := by rw [l, k]

/-- **The inverse of `D*D` on the internal functions.** -/
theorem lapInv_of {F P : WTy} {D : F ⟶ P} {J S0 : P ⟶ P} (DJ : D ≫ J = D) (JJ : J ≫ J = J) (Jsym : tr' J = J)
    (JS : J ≫ S0 = S0) (h1 : Ord1 (defE (tr' D ≫ D) S0 J)) : LapInv D J (rinv (tr' D ≫ D) S0 J) := by
  have JD : J ≫ tr' D = tr' D := by have := congrArg tr' DJ; rwa [tr'_comp, Jsym] at this
  have hp : J ≫ tr' D ≫ D = tr' D ≫ D := by rw [← Category.assoc, JD]
  have sp : tr' (tr' D ≫ D) = tr' D ≫ D := by rw [tr'_comp, tr'_tr']
  have sy := rinv_sym h1 JJ hp sp Jsym JS
  have k := rinv_left (p := tr' D ≫ D) (e := J) JS
  have r := congrArg tr' (rinv_right h1 JJ hp)
  rw [tr'_comp, sy, sp, Jsym] at r
  have k' := congrArg tr' k
  rw [tr'_comp, sy, Jsym] at k'
  exact ⟨DJ, k', sy, r, Jsym⟩

/-- The inverse on the free links, symmetric and two-sided: `GT K pf = pf`. -/
theorem free_inv {F : WTy} {K pf Q : F ⟶ F} (hK : tr' K = K) (spf : tr' pf = pf) (pp : pf ≫ pf = pf) (hQ : pf ≫ Q = Q)
    (h1 : Ord1 (defE (pf ≫ K ≫ pf) Q pf)) :
    tr' (rinv (pf ≫ K ≫ pf) Q pf) = rinv (pf ≫ K ≫ pf) Q pf ∧ rinv (pf ≫ K ≫ pf) Q pf ≫ K ≫ pf = pf := by
  have hp : pf ≫ pf ≫ K ≫ pf = pf ≫ K ≫ pf := by rw [← Category.assoc, pp]
  have sp : tr' (pf ≫ K ≫ pf) = pf ≫ K ≫ pf := by rw [tr'_comp, tr'_comp, hK, spf, Category.assoc]
  have sy := rinv_sym h1 pp hp sp spf hQ
  refine ⟨sy, ?_⟩
  have r := congrArg tr' (rinv_right h1 pp hp)
  rw [tr'_comp, sy, sp, spf] at r
  have k' := congrArg tr' (rinv_left (p := pf ≫ K ≫ pf) (e := pf) hQ)
  rw [tr'_comp, sy, spf] at k'
  rw [← Category.assoc, k'] at r
  exact r

/-- The inverse of `D` on the tree: `qD L = q`. -/
theorem tree_inv {F P : WTy} {D : F ⟶ P} {q : F ⟶ F} {L0 : P ⟶ F} (qq : q ≫ q = q) (h1 : Ord1 (defE (q ≫ D) L0 q)) :
    q ≫ D ≫ rinv (q ≫ D) L0 q = q := by
  rw [← Category.assoc]
  exact rinv_right h1 qq (by rw [← Category.assoc, qq])

/-- The coefficient of `t⁰` of a product. -/
theorem comp_m0 {A B C : WTy} (f : A ⟶ B) (g : B ⟶ C) (a : A.ι) (c : C.ι) :
    (f ≫ g).m a c 0 = ∑' b, f.m a b 0 * g.m b c 0 := by
  rw [comp_m]
  show (∑' b, f.m a b * g.m b c) 0 = _
  rw [T3.tsum_apply (sm_ll f g a c).summable 0]
  exact tsum_congr fun b => T3.mul_apply0 _ _

theorem ord1_defE {A B : WTy} {p : A ⟶ B} {Q : B ⟶ A} {e : A ⟶ A}
    (h : ∀ a c, ∑' b, p.m a b 0 * Q.m b c 0 = e.m a c 0) : Ord1 (defE p Q e) := fun a c => by
  unfold defE
  rw [sub_m]
  show e.m a c 0 - (p ≫ Q).m a c 0 = 0
  rw [comp_m0, h, sub_self]

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.RepAd`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Matrix Matrix.Norms.Frobenius

variable {N : ℕ}

/-- The coordinate space of the Lie algebra. -/
abbrev CV (N : ℕ) : Type := EuclideanSpace ℝ (LieIdx N)

theorem adLie_addC (X Y Z : Lie N) : adLie (X + Y) Z = adLie X Z + adLie Y Z := by
  rw [YMFlow.Lib.Taylor.adLie_eq, YMFlow.Lib.Taylor.adLie_eq, YMFlow.Lib.Taylor.adLie_eq]
  apply YMFlow.Lib.SUChart.mat_injective
  change (X.mat + Y.mat) * Z.mat - Z.mat * (X.mat + Y.mat) =
    (X.mat * Z.mat - Z.mat * X.mat) + (Y.mat * Z.mat - Z.mat * Y.mat)
  rw [add_mul, mul_add]
  abel

/-- `X ↦ ad X` in coordinates. -/
noncomputable def adLinC (N : ℕ) : Lie N →ₗ[ℝ] (CV N →L[ℝ] CV N) where
  toFun X := Matrix.toEuclideanCLM (𝕜 := ℝ) (adMat X)
  map_add' X Y := by
    rw [← map_add]
    congr 1
    funext α β
    rw [Matrix.add_apply, YMFlow.Lib.Taylor.adMat_apply, YMFlow.Lib.Taylor.adMat_apply, YMFlow.Lib.Taylor.adMat_apply,
      ← inner_add_right]
    congr 1
    rw [← YMFlow.Lib.Taylor.adLie_eq, ← YMFlow.Lib.Taylor.adLie_eq, ← YMFlow.Lib.Taylor.adLie_eq]
    exact adLie_addC X Y _
  map_smul' r X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact YMFlow.Lib.SUChart.adMat_smul r X

theorem toCLM_continuous : Continuous fun M : LieEnd N => (Matrix.toEuclideanCLM (𝕜 := ℝ) M : CV N →L[ℝ] CV N) :=
  ((Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap).continuous_of_finiteDimensional

theorem norm_toCLM_adSUMat_le (g : SU N) : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (adSUMat g) : CV N →L[ℝ] CV N)‖ ≤ 1 := by
  set T : CV N →L[ℝ] CV N := Matrix.toEuclideanCLM (𝕜 := ℝ) (adSUMat g) with hT
  have h1 : star T * T = 1 := by
    rw [hT, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      YMFlow.Lib.SUChart.adSUMat_transpose, ← YMFlow.Lib.SUChart.adSUMat_mul, inv_mul_cancel,
      YMFlow.Lib.SUChart.adSUMat_one, map_one]
  have h2 : ‖T‖ * ‖T‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [T.opNorm_nonneg]

theorem continuous_adSUMat : Continuous (adSUMat : SU N → LieEnd N) := by
  refine continuous_matrix fun α β => ?_
  have e : (fun g : SU N => adSUMat g α β) = fun g : SU N => -(((lieBasis N α).mat *
      ((g : Matrix (Fin N) (Fin N) ℂ) * (lieBasis N β).mat * star (g : Matrix (Fin N) (Fin N) ℂ))).trace).re / N := rfl
  rw [e]
  have hc : Continuous fun g : SU N => (g : Matrix (Fin N) (Fin N) ℂ) := continuous_subtype_val
  have h1 := (continuous_const (y := (lieBasis N α).mat)).matrix_mul
    ((hc.matrix_mul (continuous_const (y := (lieBasis N β).mat))).matrix_mul hc.star)
  exact (Complex.continuous_re.comp h1.matrix_trace).neg.div_const _

/-- The adjoint representation in coordinates. -/
noncomputable def repC (N : ℕ) : Rep N (CV N) where
  ad := (adLinC N).toContinuousLinearMap
  Ad g := Matrix.toEuclideanCLM (𝕜 := ℝ) (adSUMat g)
  mul g h := by rw [YMFlow.Lib.SUChart.adSUMat_mul, map_mul]
  one := by rw [YMFlow.Lib.SUChart.adSUMat_one, map_one]
  norm_le := norm_toCLM_adSUMat_le
  exp_ad X := by
    have h := YMFlow.Lib.SUChart.adSUMat_expSU X 1
    rw [one_smul, YMFlow.Lib.SUChart.Ex, one_smul] at h
    rw [h]
    letI : NormedAlgebra ℚ (LieEnd N) := NormedAlgebra.restrictScalars ℚ ℝ (LieEnd N)
    letI : NormedAlgebra ℚ (CV N →L[ℝ] CV N) := NormedAlgebra.restrictScalars ℚ ℝ (CV N →L[ℝ] CV N)
    exact (NormedSpace.map_exp (Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ)) toCLM_continuous (adMat X)).symm
  cont := toCLM_continuous.comp continuous_adSUMat

theorem repC_apply (g : SU N) (v : CV N) (α : LieIdx N) : (repC N).Ad g v α = ∑ β, adSUMat g α β * v β := by
  rfl

/-- The coordinate functional. -/
noncomputable def coC (α : LieIdx N) : CV N →L[ℝ] ℝ := EuclideanSpace.proj α

theorem norm_coC_le (α : LieIdx N) : ‖(coC α : CV N →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le v α

/-! ## The kernel of `𝒟_U(0)` -/

theorem gaugeDerivD_zeroR {R : Type} [CommRing R] (V : Field R (SU N)) (φ : Pt R → Lie N) (e : Link R) :
    gaugeDerivD V 0 φ e = adSU (V e) (φ e.tgt) - φ e.1 := by
  rw [← (YMFlow.Lib.Taylor.hasDerivAt_logSU_curve (φ e.1) (adSU (V e) (φ e.tgt))).deriv]
  unfold gaugeDerivD
  congr 1
  funext s
  congr 1
  have h1 : (expSU ((-s) • φ e.tgt))⁻¹ = expSU (s • φ e.tgt) := by
    rw [← YMFlow.Lib.SUChart.expSU_neg, neg_smul, neg_neg]
  have h0 : expSU ((0 : Field R (Lie N)) e) = 1 := YMFlow.Lib.SUChart.expSU_zero'
  simp only [gaugeAct, expMul, h0, one_mul, h1]
  rw [mul_assoc (expSU ((-s) • φ e.1)), YMFlow.Lib.SUChart.mul_expSU, ← YMFlow.Lib.SUChart.adSU_smul]
  group

open scoped Classical in
theorem gaugeDKer_zero {R : Type} [CommRing R] (U : Field R (SU N)) (i : Link R × LieIdx N) (φ : Pt R × LieIdx N) :
    gaugeDKer U 0 i φ = (if i.1.tgt = φ.1 then adSUMat (U i.1) i.2 φ.2 else 0) -
      if i.1.1 = φ.1 ∧ i.2 = φ.2 then 1 else 0 := by
  unfold gaugeDKer
  rw [gaugeDerivD_zeroR, inner_sub_right]
  congr 1
  · by_cases h : i.1.tgt = φ.1
    · rw [if_pos h, ← h, Pi.single_eq_same]; rfl
    · rw [if_neg h, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.adSU_zero, inner_zero_right]
  · by_cases h : i.1.1 = φ.1
    · rw [← h, Pi.single_eq_same, YMFlow.Lib.SUChart.Colour.inner_basis]
      simp
    · rw [Pi.single_eq_of_ne h, inner_zero_right, if_neg fun h' => h h'.1]

end YMFlow.Lib.Graphs

end

-- from `YMFlow.M3.Proofs.Graphs.Target`
section

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Classical

variable {N : ℕ}

/-! ## Targets with the adjoint action at one point -/

/-! ## Coarse points and residues -/

/-! ## The tree: every internal point is the target of one link of the tree -/

theorem tree_tgt_not_coarse {b : ℕ} {x : Pt ℤ} {i : Dir} (h : inTree b (x, i)) : ¬ InCoarseZ b (x + unit i) := by
  intro hc
  have h1 := hc i
  have h2 : x i % (b : ℤ) + 1 < b := h.1
  simp only [Pi.add_apply, unit, Pi.single_eq_same] at h1
  have hb : (0 : ℤ) < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, Int.emod_zero, zero_dvd_iff] at h1 h2
      omega
    · exact_mod_cast h0
  have h3 := Int.emod_nonneg (x i) hb.ne'
  have h4 : (x i + 1) % (b : ℤ) = x i % b + 1 := by
    rw [Int.add_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
    exact Int.emod_eq_of_lt (by omega) h2
  rw [Int.dvd_iff_emod_eq_zero, h4] at h1
  omega

theorem tree_parent_aux {b : ℕ} (hb : 0 < b) (y : Pt ℤ) (i : Dir) :
    inTree b (y - unit i, i) ↔ ¬ (b : ℤ) ∣ y i ∧ ∀ l, i < l → (b : ℤ) ∣ y l := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  unfold inTree
  refine and_congr ?_ (forall_congr' fun l => imp_congr_right fun hl => ?_)
  · simp only [Pi.sub_apply, unit, Pi.single_eq_same]
    rw [Int.dvd_iff_emod_eq_zero]
    have h0 := Int.emod_nonneg (y i) hb'.ne'
    have h1 := Int.emod_lt_of_pos (y i) hb'
    by_cases h : y i % b = 0
    · simp only [h, not_true, iff_false, not_lt]
      have : (y i - 1) % (b : ℤ) = b - 1 := by
        obtain ⟨c, hc⟩ := Int.dvd_iff_emod_eq_zero.2 h
        rw [hc, show (b : ℤ) * c - 1 = (b - 1) + b * (c - 1) by ring, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · simp only [h, not_false_iff, iff_true]
      have : (y i - 1) % (b : ℤ) = y i % b - 1 := by
        have e := Int.emod_add_mul_ediv (y i) b
        rw [show y i - 1 = (y i % b - 1) + b * (y i / b) by omega, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
  · simp only [Pi.sub_apply, unit, Pi.single_eq_of_ne (ne_of_gt hl), sub_zero]
    exact (Int.dvd_iff_emod_eq_zero).symm

theorem tree_parent {b : ℕ} (hb : 0 < b) {y : Pt ℤ} (hy : ¬ InCoarseZ b y) : ∃! i, inTree b (y - unit i, i) := by
  simp only [tree_parent_aux hb]
  have hne : (Finset.univ.filter fun i => ¬ (b : ℤ) ∣ y i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hy fun i => not_not.1 (h (Finset.mem_univ i))
  refine ⟨(Finset.univ.filter fun i => ¬ (b : ℤ) ∣ y i).max' hne, ⟨?_, ?_⟩, ?_⟩
  · exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  · intro l hl
    by_contra h
    exact absurd (Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hl)
  · rintro i ⟨h1, h2⟩
    refine le_antisymm (Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)) ?_
    by_contra h
    exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2 (h2 _ (not_le.1 h))

end YMFlow.Lib.Graphs

end
