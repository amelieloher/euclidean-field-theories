module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Defs.Lattice
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppB

/-!
# YMFlow.Lib.Torus.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Slope.Ord`: `MF`, `mN_le_of_entry`, `mN_zero`, `mN_add`, `mN_smul`, `mN_mul`, `norm_trace_le`, `Sm`, `hasDerivAt`, `momDeriv_eq_fderiv`, `hd`, `deriv`, …
- `YMFlow.M2.Proofs.Slope.Cmp`: `moyal1_add_left`, `moyal1_add_right`, `moyal2_add_left`, `moyal2_add_right`, `moyal1_const_left`, `momDeriv_inv`, `inv`, `sm_smul_one`, `momDeriv_smul_one`
- `YMFlow.M2.Proofs.Slope.Int`: `qr`, `qr_pos`, `qr_rel`, `hasDerivAt_qr`, `tendsto_qr`, `radial_aux`, `radial5`, `kEuc_eq_norm`, `volume_ball4`, `integrable_radial`, `integral_radial`, `jq`, …
- `YMFlow.M2.Proofs.Slope.Res`: `entry_inv_le`, `hSq_nonneg`, `normSq_exp_sub_one`, `hSq_ge`, `cz`, `cov_cz`, `cov_one`, `tSymbol_cz`, `tSymbol_add`, `sm_tSymbol`, `posDef_shift`
-/

@[expose] public section

section

noncomputable section

open scoped ContDiff

namespace YMFlow.Lib.Torus

open YMFlow

variable {ι κ κ' : Type}

/-! ## Norm and smoothness -/

/-- A matrix valued function of the momentum. -/
abbrev MF (ι κ : Type) : Type := (Dir → ℝ) → Matrix ι κ ℂ

section mN
variable [Fintype ι] [Fintype κ] [Fintype κ']

theorem mN_le_of_entry (M : Matrix ι κ ℂ) {B : ℝ} (h : ∀ i j, ‖M i j‖ ≤ B) :
    YMFlow.Lib.Misc.mb M ≤ Fintype.card ι * (Fintype.card κ * B) := by
  unfold YMFlow.Lib.Misc.mb
  calc ∑ i, ∑ j, ‖M i j‖ ≤ ∑ _i : ι, ∑ _j : κ, B :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp

theorem mN_zero : YMFlow.Lib.Misc.mb (0 : Matrix ι κ ℂ) = 0 := by simp [YMFlow.Lib.Misc.mb]

theorem mN_add (M M' : Matrix ι κ ℂ) : YMFlow.Lib.Misc.mb (M + M') ≤ YMFlow.Lib.Misc.mb M + YMFlow.Lib.Misc.mb M' := by
  unfold YMFlow.Lib.Misc.mb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_add_le _ _

theorem mN_smul (c : ℂ) (M : Matrix ι κ ℂ) : YMFlow.Lib.Misc.mb (c • M) = ‖c‖ * YMFlow.Lib.Misc.mb M := by
  simp only [YMFlow.Lib.Misc.mb, Matrix.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

theorem mN_mul (M : Matrix ι κ ℂ) (M' : Matrix κ κ' ℂ) : YMFlow.Lib.Misc.mb (M * M') ≤ YMFlow.Lib.Misc.mb M * YMFlow.Lib.Misc.mb M' := by
  unfold YMFlow.Lib.Misc.mb
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ j, ‖(M * M') i j‖ ≤ ∑ j, ∑ l, ‖M i l‖ * ‖M' l j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (norm_mul _ _).le)
    _ = ∑ l, ‖M i l‖ * ∑ j, ‖M' l j‖ := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ l, ‖M i l‖ * ∑ l', ∑ j, ‖M' l' j‖ := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun l => ∑ j, ‖M' l j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    _ = _ := by rw [Finset.sum_mul]

theorem norm_trace_le (M : Matrix ι ι ℂ) : ‖M.trace‖ ≤ YMFlow.Lib.Misc.mb M :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

end mN

/-- Smooth entries. -/
def Sm (f : MF ι κ) : Prop := ∀ i j, ContDiff ℝ ∞ fun k => f k i j

theorem Sm.hasDerivAt {f : MF ι κ} (hf : Sm f) (j : Dir) (k : Dir → ℝ) (a : ι) (b : κ) :
    HasDerivAt (fun s : ℝ => f (k + s • Pi.single j 1) a b)
      (fderiv ℝ (fun k => f k a b) k (Pi.single j 1)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => k + s • (Pi.single j 1 : Dir → ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Dir → ℝ)).const_add k
  have h2 : HasFDerivAt (fun k => f k a b) (fderiv ℝ (fun k => f k a b) k)
      (k + (0 : ℝ) • (Pi.single j 1 : Dir → ℝ)) := by
    rw [zero_smul, add_zero]
    exact ((hf a b).differentiable (by simp) k).hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

theorem momDeriv_eq_fderiv {f : MF ι κ} (hf : Sm f) (j : Dir) (k : Dir → ℝ) (a : ι) (b : κ) :
    momDeriv f j k a b = fderiv ℝ (fun k => f k a b) k (Pi.single j 1) :=
  (hf.hasDerivAt j k a b).deriv

theorem Sm.hd {f : MF ι κ} (hf : Sm f) (j : Dir) (k : Dir → ℝ) (a : ι) (b : κ) :
    HasDerivAt (fun s : ℝ => f (k + s • Pi.single j 1) a b) (momDeriv f j k a b) 0 := by
  rw [momDeriv_eq_fderiv hf]; exact hf.hasDerivAt j k a b

theorem Sm.deriv {f : MF ι κ} (hf : Sm f) (j : Dir) : Sm (momDeriv f j) := by
  intro a b
  have e : (fun k => momDeriv f j k a b) = fun k => fderiv ℝ (fun k => f k a b) k (Pi.single j 1) :=
    funext fun k => momDeriv_eq_fderiv hf j k a b
  rw [e]
  exact ((hf a b).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem sm_const (M : Matrix ι κ ℂ) : Sm fun _ => M := fun _ _ => contDiff_const

theorem Sm.add {f g : MF ι κ} (hf : Sm f) (hg : Sm g) : Sm fun k => f k + g k :=
  fun a b => (hf a b).add (hg a b)

theorem Sm.smul {f : MF ι κ} (c : ℂ) (hf : Sm f) : Sm fun k => c • f k :=
  fun a b => contDiff_const.mul (hf a b)

theorem Sm.mul [Fintype κ] {f : MF ι κ} {g : MF κ κ'} (hf : Sm f) (hg : Sm g) : Sm fun k => f k * g k := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (hf a l).mul (hg l b)

theorem momDeriv_const (M : Matrix ι κ ℂ) (j : Dir) : momDeriv (fun _ => M) j = fun _ => 0 := by
  funext k; ext a b; simp [momDeriv]

theorem momDeriv_add {f g : MF ι κ} (hf : Sm f) (hg : Sm g) (j : Dir) :
    momDeriv (fun k => f k + g k) j = fun k => momDeriv f j k + momDeriv g j k := by
  funext k; ext a b
  exact ((hf.hd j k a b).add (hg.hd j k a b)).deriv

theorem momDeriv_smul {f : MF ι κ} (c : ℂ) (hf : Sm f) (j : Dir) :
    momDeriv (fun k => c • f k) j = fun k => c • momDeriv f j k := by
  funext k; ext a b
  exact ((hf.hd j k a b).const_mul c).deriv

theorem momDeriv_mul [Fintype κ] {f : MF ι κ} {g : MF κ κ'} (hf : Sm f) (hg : Sm g) (j : Dir) :
    momDeriv (fun k => f k * g k) j = fun k => momDeriv f j k * g k + f k * momDeriv g j k := by
  funext k; ext a b
  have h : HasDerivAt (fun s : ℝ => (f (k + s • Pi.single j 1) * g (k + s • Pi.single j 1)) a b)
      (∑ l, (momDeriv f j k a l * g (k + (0 : ℝ) • Pi.single j 1) l b +
        f (k + (0 : ℝ) • Pi.single j 1) a l * momDeriv g j k l b)) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun l _ => (hf.hd j k a l).mul (hg.hd j k l b)
  rw [momDeriv, h.deriv]
  simp only [zero_smul, add_zero, Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply]

/-! ## The weight -/

/-- `⟨k⟩ = (|k|² + η²)^{1/2}`. -/
def jw (η : ℝ) (k : Dir → ℝ) : ℝ := Real.sqrt (∑ i, k i ^ 2 + η ^ 2)

theorem jw_sq (η : ℝ) (k : Dir → ℝ) : jw η k ^ 2 = ∑ i, k i ^ 2 + η ^ 2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem jw_pos {η : ℝ} (h : 0 < η) (k : Dir → ℝ) : 0 < jw η k :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem kEuc_le_jw (η : ℝ) (k : Dir → ℝ) : kEuc k ≤ jw η k :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem jw_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {k : Dir → ℝ} (hk : k ∈ kbox) : jw η k ≤ 9 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have hp := Real.pi_le_four
  have h : ∀ i, k i ^ 2 ≤ 4 ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((kbox_abs hk i).trans hp) 2
  have hs : ∑ i, k i ^ 2 ≤ ∑ _i : Dir, (4 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => h i
  have : ∑ _i : Dir, (4 : ℝ) ^ 2 = 64 := by simp; norm_num
  nlinarith

theorem jw_zpow_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {k : Dir → ℝ} (hk : k ∈ kbox) {p q : ℤ} (h : q ≤ p) :
    jw η k ^ p ≤ 9 ^ (p - q) * jw η k ^ q := by
  have hj := jw_pos h0 k
  have e : jw η k ^ p = jw η k ^ (p - q) * jw η k ^ q := by rw [← zpow_add₀ hj.ne']; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_left₀ (by omega) hj.le (jw_le h0 h1 hk)) (zpow_pos hj _).le

/-! ## Orders -/

/-- The parameters: `η ∈ (0,1]`. -/
def EOk {Λ : Type} (e : Λ → ℝ) : Prop := ∀ l, 0 < e l ∧ e l ≤ 1

variable {Λ : Type} {e : Λ → ℝ}

/-- `|F_l(k)| ≤ C⟨k⟩^p` on the box. -/
def Ord0 [Fintype ι] [Fintype κ] (e : Λ → ℝ) (p : ℤ) (F : Λ → MF ι κ) : Prop :=
  ∃ C : ℝ, ∀ l, ∀ k ∈ kbox, YMFlow.Lib.Misc.mb (F l k) ≤ C * jw (e l) k ^ p

/-- Order `p` with `n` derivatives. -/
def Ord [Fintype ι] [Fintype κ] (e : Λ → ℝ) : ℕ → ℤ → (Λ → MF ι κ) → Prop
  | 0, p, F => Ord0 e p F
  | n + 1, p, F => Ord0 e p F ∧ ∀ j : Dir, Ord e n (p - 1) fun l => momDeriv (F l) j

/-- Smooth, of order `p` with `n` derivatives. -/
def OS [Fintype ι] [Fintype κ] (e : Λ → ℝ) (n : ℕ) (p : ℤ) (F : Λ → MF ι κ) : Prop :=
  (∀ l, Sm (F l)) ∧ Ord e n p F

section Ord
variable [Fintype ι] [Fintype κ] [Fintype κ']

theorem Ord0.nonneg {p : ℤ} {F : Λ → MF ι κ} (he : EOk e) (h : Ord0 e p F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ∀ k ∈ kbox, YMFlow.Lib.Misc.mb (F l k) ≤ C * jw (e l) k ^ p := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun l k hk => (hC l k hk).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_pos (jw_pos (he l).1 k) _).le)⟩

theorem Ord0.mono {p q : ℤ} {F : Λ → MF ι κ} (he : EOk e) (h : Ord0 e p F) (hq : q ≤ p) : Ord0 e q F := by
  obtain ⟨C, h0, hC⟩ := h.nonneg he
  refine ⟨C * 9 ^ (p - q), fun l k hk => (hC l k hk).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (jw_zpow_le (he l).1 (he l).2 hk hq) h0

theorem Ord0.add {p : ℤ} {F G : Λ → MF ι κ} (hF : Ord0 e p F) (hG : Ord0 e p G) :
    Ord0 e p fun l k => F l k + G l k := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨C', hC'⟩ := hG
  refine ⟨C + C', fun l k hk => (mN_add _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC l k hk) (hC' l k hk)

theorem Ord0.smul {p : ℤ} {F : Λ → MF ι κ} (c : ℂ) (hF : Ord0 e p F) : Ord0 e p fun l k => c • F l k := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨‖c‖ * C, fun l k hk => ?_⟩
  rw [mN_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC l k hk) (norm_nonneg _)

theorem Ord0.mul {p q : ℤ} {F : Λ → MF ι κ} {G : Λ → MF κ κ'} (he : EOk e) (hF : Ord0 e p F) (hG : Ord0 e q G) :
    Ord0 e (p + q) fun l k => F l k * G l k := by
  obtain ⟨C, h0, hC⟩ := hF.nonneg he
  obtain ⟨C', h0', hC'⟩ := hG.nonneg he
  refine ⟨C * C', fun l k hk => (mN_mul _ _).trans ?_⟩
  have hj := jw_pos (he l).1 k
  rw [zpow_add₀ hj.ne']
  calc YMFlow.Lib.Misc.mb (F l k) * YMFlow.Lib.Misc.mb (G l k) ≤ (C * jw (e l) k ^ p) * (C' * jw (e l) k ^ q) :=
        mul_le_mul (hC l k hk) (hC' l k hk) (YMFlow.Lib.Misc.mb_nonneg _) (mul_nonneg h0 (zpow_pos hj _).le)
    _ = _ := by ring

theorem Ord.zero {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : Ord e n p F) : Ord0 e p F := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem OS.zero {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e n p F) : Ord0 e p F := h.2.zero

theorem OS.deriv {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e (n + 1) p F) (j : Dir) :
    OS e n (p - 1) fun l => momDeriv (F l) j :=
  ⟨fun l => (h.1 l).deriv j, h.2.2 j⟩

theorem OS.mk' {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e 0 p F)
    (hd : ∀ j, OS e n (p - 1) fun l => momDeriv (F l) j) : OS e (n + 1) p F :=
  ⟨h.1, h.2, fun j => (hd j).2⟩

theorem OS.toZero {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e n p F) : OS e 0 p F := ⟨h.1, h.zero⟩

theorem OS.pred {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e (n + 1) p F) : OS e n p F := by
  induction n generalizing p F with
  | zero => exact h.toZero
  | succ n ih => exact OS.mk' h.toZero fun j => ih (h.deriv j)

theorem OS.mono (he : EOk e) {n : ℕ} {p q : ℤ} {F : Λ → MF ι κ} (h : OS e n p F) (hq : q ≤ p) : OS e n q F := by
  induction n generalizing p q F with
  | zero => exact ⟨h.1, h.zero.mono he hq⟩
  | succ n ih => exact OS.mk' ⟨h.1, h.zero.mono he hq⟩ fun j => ih (h.deriv j) (by omega)

theorem OS.add {n : ℕ} {p : ℤ} {F G : Λ → MF ι κ} (hF : OS e n p F) (hG : OS e n p G) :
    OS e n p fun l k => F l k + G l k := by
  induction n generalizing p F G with
  | zero => exact ⟨fun l => (hF.1 l).add (hG.1 l), hF.zero.add hG.zero⟩
  | succ n ih =>
    refine OS.mk' ⟨fun l => (hF.1 l).add (hG.1 l), hF.zero.add hG.zero⟩ fun j => ?_
    have h := ih (hF.deriv j) (hG.deriv j)
    simpa only [momDeriv_add (hF.1 _) (hG.1 _)] using h

theorem OS.smul {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (c : ℂ) (hF : OS e n p F) :
    OS e n p fun l k => c • F l k := by
  induction n generalizing p F with
  | zero => exact ⟨fun l => (hF.1 l).smul c, hF.zero.smul c⟩
  | succ n ih =>
    refine OS.mk' ⟨fun l => (hF.1 l).smul c, hF.zero.smul c⟩ fun j => ?_
    have h := ih (hF.deriv j)
    simpa only [momDeriv_smul c (hF.1 _)] using h

theorem OS.sub {n : ℕ} {p : ℤ} {F G : Λ → MF ι κ} (hF : OS e n p F) (hG : OS e n p G) :
    OS e n p fun l k => F l k - G l k := by
  have h := hF.add (hG.smul (-1))
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

theorem OS.neg {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (hF : OS e n p F) : OS e n p fun l k => -F l k := by
  simpa only [neg_one_smul] using hF.smul (-1)

theorem OS.mul (he : EOk e) {n : ℕ} {p q : ℤ} {F : Λ → MF ι κ} {G : Λ → MF κ κ'} (hF : OS e n p F)
    (hG : OS e n q G) : OS e n (p + q) fun l k => F l k * G l k := by
  induction n generalizing p q F G with
  | zero => exact ⟨fun l => (hF.1 l).mul (hG.1 l), hF.zero.mul he hG.zero⟩
  | succ n ih =>
    refine OS.mk' ⟨fun l => (hF.1 l).mul (hG.1 l), hF.zero.mul he hG.zero⟩ fun j => ?_
    have h1 := ih (hF.deriv j) hG.pred
    have h2 := ih hF.pred (hG.deriv j)
    rw [show p - 1 + q = p + q - 1 by ring] at h1
    rw [show p + (q - 1) = p + q - 1 by ring] at h2
    simpa only [momDeriv_mul (hF.1 _) (hG.1 _)] using h1.add h2

/-- A bounded family of constants has order `0`. -/
theorem OS.const (M : Λ → Matrix ι κ ℂ) {B : ℝ} (hB : ∀ l, YMFlow.Lib.Misc.mb (M l) ≤ B) (n : ℕ) :
    OS e n 0 fun l _ => M l := by
  have h0 : OS e 0 0 fun l (_ : Dir → ℝ) => M l :=
    ⟨fun l => sm_const _, B, fun l k _ => by rw [zpow_zero, mul_one]; exact hB l⟩
  have hz : ∀ (n : ℕ) (p : ℤ), OS e n p fun (_ : Λ) (_ : Dir → ℝ) => (0 : Matrix ι κ ℂ) := by
    intro n
    induction n with
    | zero => exact fun p => ⟨fun _ => sm_const _, 0, fun l k _ => by rw [mN_zero, zero_mul]⟩
    | succ n ih =>
      refine fun p => OS.mk' ⟨fun _ => sm_const _, 0, fun l k _ => by rw [mN_zero, zero_mul]⟩ fun j => ?_
      simpa only [momDeriv_const] using ih (p - 1)
  cases n with
  | zero => exact h0
  | succ n => exact OS.mk' h0 fun j => by simpa only [momDeriv_const] using hz n (0 - 1)

theorem OS.congr {n : ℕ} {p : ℤ} {F G : Λ → MF ι κ} (hF : OS e n p F) (h : ∀ l k, G l k = F l k) : OS e n p G := by
  have : G = F := funext fun l => funext fun k => h l k
  rw [this]; exact hF

end Ord

/-! ## The brackets -/

section Moyal
variable [Fintype ι] [Fintype κ] [Fintype κ']

/-- `{·,·}_1` lowers the order by two (11:435). -/
theorem OS.moyal1 (he : EOk e) {A : Λ → Matrix ι ι ℝ} {B : ℝ} (hA : ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B)
    {n : ℕ} {p q : ℤ} {F : Λ → MF ι κ} {G : Λ → MF κ κ'} (hF : OS e (n + 1) p F) (hG : OS e (n + 1) q G) :
    OS e n (p + q - 2) fun l => moyal1 (A l) (F l) (G l) := by
  have h1 := (hF.deriv 0).mul he (hG.deriv 1)
  have h2 := (hF.deriv 1).mul he (hG.deriv 0)
  have h := ((OS.const (e := e) _ hA n).mul he (h1.sub h2)).smul (-(1 / 2 : ℂ))
  rw [show (0 : ℤ) + (p - 1 + (q - 1)) = p + q - 2 by ring] at h
  exact h

/-- `{·,·}_2` lowers the order by four (11:435). -/
theorem OS.moyal2 (he : EOk e) {A : Λ → Matrix ι ι ℝ} {B : ℝ} (hA : ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B)
    {n : ℕ} {p q : ℤ} {F : Λ → MF ι κ} {G : Λ → MF κ κ'} (hF : OS e (n + 2) p F) (hG : OS e (n + 2) q G) :
    OS e n (p + q - 4) fun l => moyal2 (A l) (F l) (G l) := by
  have h1 := ((hF.deriv 0).deriv 0).mul he ((hG.deriv 1).deriv 1)
  have h2 := ((hF.deriv 1).deriv 1).mul he ((hG.deriv 0).deriv 0)
  have h3 := ((hF.deriv 0).deriv 1).mul he ((hG.deriv 0).deriv 1)
  have hc := OS.const (e := e) _ hA n
  have h := (hc.mul he (hc.mul he ((h1.add h2).sub (h3.smul 2)))).smul (1 / 8 : ℂ)
  rw [show (0 : ℤ) + (0 + (p - 1 - 1 + (q - 1 - 1))) = p + q - 4 by ring] at h
  refine h.congr fun l k => ?_
  simp only [YMFlow.moyal2, adLeftC, two_smul]

end Moyal

end YMFlow.Lib.Torus
end
end

section

noncomputable section

open scoped ContDiff

namespace YMFlow.Lib.Torus

open YMFlow

variable {ι κ κ' : Type}

/-! ## Bilinearity of the brackets -/

section Bilin
variable [Fintype ι] [Fintype κ]

theorem moyal1_add_left (A : Matrix ι ι ℝ) {f f' : MF ι κ} (hf : Sm f) (hf' : Sm f') (g : MF κ κ') (k : Dir → ℝ) :
    moyal1 A (fun k => f k + f' k) g k = moyal1 A f g k + moyal1 A f' g k := by
  simp only [moyal1, adLeftC, momDeriv_add hf hf', Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub]
  module

theorem moyal1_add_right (A : Matrix ι ι ℝ) (f : MF ι κ) {g g' : MF κ κ'} (hg : Sm g) (hg' : Sm g') (k : Dir → ℝ) :
    moyal1 A f (fun k => g k + g' k) k = moyal1 A f g k + moyal1 A f g' k := by
  simp only [moyal1, adLeftC, momDeriv_add hg hg', Matrix.mul_add, Matrix.mul_sub]
  module

theorem moyal2_add_left (A : Matrix ι ι ℝ) {f f' : MF ι κ} (hf : Sm f) (hf' : Sm f') (g : MF κ κ') (k : Dir → ℝ) :
    moyal2 A (fun k => f k + f' k) g k = moyal2 A f g k + moyal2 A f' g k := by
  simp only [moyal2, adLeftC, momDeriv_add hf hf', momDeriv_add (hf.deriv _) (hf'.deriv _), Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_sub, two_smul]
  module

theorem moyal2_add_right (A : Matrix ι ι ℝ) (f : MF ι κ) {g g' : MF κ κ'} (hg : Sm g) (hg' : Sm g') (k : Dir → ℝ) :
    moyal2 A f (fun k => g k + g' k) k = moyal2 A f g k + moyal2 A f g' k := by
  simp only [moyal2, adLeftC, momDeriv_add hg hg', momDeriv_add (hg.deriv _) (hg'.deriv _),
    Matrix.mul_add, Matrix.mul_sub, two_smul]
  module

theorem moyal1_const_left (A : Matrix ι ι ℝ) (M : Matrix ι κ ℂ) (g : MF κ κ') (k : Dir → ℝ) :
    moyal1 A (fun _ => M) g k = 0 := by
  simp [moyal1, adLeftC, momDeriv_const]

end Bilin

/-! ## Inverses -/

variable {Λ : Type} {e : Λ → ℝ}

theorem momDeriv_inv [Fintype ι] [DecidableEq ι] {F G : MF ι ι} (hF : Sm F) (hG : Sm G) (h : ∀ k, F k * G k = 1)
    (j : Dir) : momDeriv G j = fun k => -(G k * (momDeriv F j k * G k)) := by
  funext k
  have h' : ∀ k, G k * F k = 1 := fun k => mul_eq_one_comm.1 (h k)
  have e1 := congrFun (momDeriv_mul hF hG j) k
  have e0 : (fun k => F k * G k) = fun _ => 1 := funext h
  rw [e0, momDeriv_const] at e1
  have e2 : F k * momDeriv G j k = -(momDeriv F j k * G k) := (neg_eq_of_add_eq_zero_right e1.symm).symm
  calc momDeriv G j k = G k * F k * momDeriv G j k := by rw [h', Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, e2, Matrix.mul_neg]

/-- The inverse of a symbol of order `p` which is `O(⟨k⟩^{-p})` has order `-p` (11:439). -/
theorem OS.inv [Fintype ι] [DecidableEq ι] (he : EOk e) {n : ℕ} {p : ℤ} {F G : Λ → MF ι ι} (hF : OS e n p F)
    (hG : ∀ l, Sm (G l)) (h0 : Ord0 e (-p) G) (h : ∀ l k, F l k * G l k = 1) : OS e n (-p) G := by
  induction n with
  | zero => exact ⟨hG, h0⟩
  | succ n ih =>
    refine OS.mk' ⟨hG, h0⟩ fun j => ?_
    have hi := ih hF.pred
    have h1 := (hi.mul he ((hF.deriv j).mul he hi)).neg
    rw [show -p + (p - 1 + -p) = -p - 1 by ring] at h1
    simpa only [momDeriv_inv (hF.1 _) (hG _) (h _)] using h1

/-! ## The model symbols -/

section Model
variable [DecidableEq ι]

theorem sm_smul_one {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Sm fun k => ((f k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := fun a b => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const

theorem momDeriv_smul_one {f : (Dir → ℝ) → ℝ} {f' : ℝ} {j : Dir} {k : Dir → ℝ}
    (hf : HasDerivAt (fun s : ℝ => f (k + s • Pi.single j 1)) f' 0) :
    momDeriv (fun k => ((f k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) j k = ((f' : ℝ) : ℂ) • 1 := by
  ext a b
  simp only [momDeriv, Matrix.smul_apply, smul_eq_mul]
  exact (hf.ofReal_comp.mul_const _).deriv

end Model

/-! ## The recursion -/

namespace RecData
variable [Fintype ι] [DecidableEq ι] {A : Λ → Matrix ι ι ℝ} {Po : Λ → Matrix ι ι ℂ}
  {D P1 P2 R0 R1 R2 : Λ → MF ι ι}

end RecData

end YMFlow.Lib.Torus
end
end

section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YMFlow.Lib.Torus

open YMFlow

/-! ## Radial integrals -/

/-- `q(r) = (r² + η²)^{-1/2}`. -/
def qr (η r : ℝ) : ℝ := (Real.sqrt (r ^ 2 + η ^ 2))⁻¹

variable {η : ℝ}

theorem qr_pos (h : 0 < η) (r : ℝ) : 0 < qr η r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem qr_rel (h : 0 < η) (r : ℝ) : (r ^ 2 + η ^ 2) * qr η r ^ 2 = 1 := by
  have h1 : 0 < r ^ 2 + η ^ 2 := by positivity
  rw [qr, inv_pow, Real.sq_sqrt h1.le, mul_inv_cancel₀ h1.ne']

theorem hasDerivAt_qr (h : 0 < η) (r : ℝ) : HasDerivAt (qr η) (-(r * qr η r ^ 3)) r := by
  have h1 : 0 < r ^ 2 + η ^ 2 := by positivity
  have h2 := ((((hasDerivAt_id r).pow 2).add_const (η ^ 2)).sqrt h1.ne').fun_inv (Real.sqrt_pos.2 h1).ne'
  refine h2.congr_deriv ?_
  have h3 := (Real.sqrt_pos.2 h1).ne'
  simp only [qr, id, Pi.pow_apply]
  field_simp
  norm_num

theorem tendsto_qr : Tendsto (qr η) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)

/-- A primitive which is a polynomial `P(q)` gives the integral over `(0,∞)`. -/
theorem radial_aux (h : 0 < η) (P P' : ℝ → ℝ) (n : ℕ) (hP : ∀ q, HasDerivAt P (P' q) q)
    (hr : ∀ r, P' (qr η r) * -(r * qr η r ^ 3) = r ^ 3 * qr η r ^ n) :
    IntegrableOn (fun r => r ^ 3 * qr η r ^ n) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ 3 * qr η r ^ n = P 0 - P η⁻¹ := by
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => P (qr η r)) (r ^ 3 * qr η r ^ n) r := fun r _ =>
    ((hP _).comp r (hasDerivAt_qr h r)).congr_deriv (hr r)
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ 3 * qr η r ^ n := fun r hr => by
    have := qr_pos h r
    have h0 : 0 < r := hr
    positivity
  have hl : Tendsto (fun r => P (qr η r)) atTop (𝓝 (P 0)) := ((hP 0).continuousAt.tendsto).comp tendsto_qr
  have h0 : qr η 0 = η⁻¹ := by simp [qr, Real.sqrt_sq h.le]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hl, h0]

theorem radial5 (h : 0 < η) : IntegrableOn (fun r => r ^ 3 * qr η r ^ 5) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ 3 * qr η r ^ 5 = 2 / (3 * η) := by
  have := radial_aux h (fun q => -q + η ^ 2 / 3 * q ^ 3) (fun q => -(1 - η ^ 2 * q ^ 2)) 5
    (fun q => by
      have h1 := (hasDerivAt_id q).neg.add (((hasDerivAt_id q).pow 3).const_mul (η ^ 2 / 3))
      refine h1.congr_deriv ?_
      simp only [id]
      norm_num
      ring)
    (fun r => by
      have e := qr_rel h r
      have e' : 1 - η ^ 2 * qr η r ^ 2 = r ^ 2 * qr η r ^ 2 := by linear_combination -e
      rw [e']; ring)
  refine ⟨this.1, this.2.trans ?_⟩
  have := h.ne'
  field_simp
  ring

/-! ## Polar coordinates (copied from M3 `Proofs/TableIntegral.lean`) -/

theorem kEuc_eq_norm (x : Dir → ℝ) : kEuc x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, kEuc]
  simp

theorem volume_ball4 : (volume : Measure (EuclideanSpace ℝ Dir)).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)]

theorem integrable_radial {g : ℝ → ℝ} (hg : IntegrableOn (fun r => r ^ 3 * g r) (Ioi 0)) :
    Integrable fun x : Dir → ℝ => g (kEuc x) := by
  have h : Integrable fun x : EuclideanSpace ℝ Dir => g ‖x‖ := by
    rw [integrable_fun_norm_addHaar]
    simpa using hg
  have h' := (PiLp.volume_preserving_toLp Dir).integrable_comp_of_integrable h
  simpa only [Function.comp_def, ← kEuc_eq_norm] using h'

theorem integral_radial (g : ℝ → ℝ) :
    ∫ x : Dir → ℝ, g (kEuc x) = 2 * Real.pi ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * g r := by
  have h := (PiLp.volume_preserving_toLp Dir).integral_comp
    (MeasurableEquiv.toLp 2 (Dir → ℝ)).measurableEmbedding (fun x : EuclideanSpace ℝ Dir => g ‖x‖)
  simp only [← kEuc_eq_norm] at h
  rw [h, integral_fun_norm_addHaar, volume_ball4]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-- `⟨k⟩⁻¹`. -/
def jq (η : ℝ) (k : Dir → ℝ) : ℝ := (jw η k)⁻¹

theorem jq_eq (k : Dir → ℝ) : jq η k = qr η (kEuc k) := by
  rw [jq, jw, qr, kEuc, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem jq_pos (h : 0 < η) (k : Dir → ℝ) : 0 < jq η k := inv_pos.2 (jw_pos h k)

theorem jq_rel (h : 0 < η) (k : Dir → ℝ) : (∑ i, k i ^ 2 + η ^ 2) * jq η k ^ 2 = 1 := by
  rw [jq, inv_pow, jw_sq, mul_inv_cancel₀]
  rw [← jw_sq]; exact (pow_pos (jw_pos h k) 2).ne'

theorem int5 (h : 0 < η) : Integrable (fun k => jq η k ^ 5) ∧ ∫ k, jq η k ^ 5 = 4 * Real.pi ^ 2 / 3 * η⁻¹ := by
  simp only [jq_eq]
  refine ⟨integrable_radial (g := fun r => qr η r ^ 5) (radial5 h).1, ?_⟩
  rw [integral_radial fun r => qr η r ^ 5, (radial5 h).2]
  have := h.ne'
  field_simp
  norm_num

/-! ## The symmetry `k₁₂² ↦ |k|²/2` -/

/-! ## The model -/

theorem one_le_jw_of_notMem {k : Dir → ℝ} (hk : k ∉ kbox) : 1 ≤ jw η k := by
  by_contra hj
  push Not at hj
  apply hk
  have h : ∀ i, |k i| ≤ Real.pi := fun i =>
    (((YMFlow.Lib.Misc.abs_le_kEuc k i).trans (kEuc_le_jw η k)).trans hj.le).trans (by linarith [Real.pi_gt_three])
  exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩

end YMFlow.Lib.Torus
end
end

section

noncomputable section

open scoped ContDiff ComplexOrder

namespace YMFlow.Lib.Torus

open YMFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## A quadratic lower bound and the inverse -/

/-- `M ≥ a > 0` and `MR = 1` give `|R_{ij}| ≤ a⁻¹`. -/
theorem entry_inv_le {M R : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a)
    (h : (M - (a : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) (hR : M * R = 1) (i j : ι) : ‖R i j‖ ≤ a⁻¹ := by
  set v : ι → ℂ := fun i => R i j
  have h1 : Matrix.mulVec M v = Pi.single j 1 := by
    funext i
    have := congrFun (congrFun hR i) j
    rw [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, v]
    rw [this, Matrix.one_apply, Pi.single_apply]
  have h2 := h.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_single, mul_one, smul_eq_mul, Pi.star_apply] at h2
  have e : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul']
    rfl
  rw [e] at h2
  have h3 := (Complex.le_def.1 h2).1
  rw [Complex.zero_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  have h4 : (star (v j)).re ≤ ‖v j‖ := (Complex.re_le_norm _).trans (norm_star _).le
  have h5 : ∀ i, a * ‖v i‖ ^ 2 ≤ ‖v j‖ := fun i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)) ha.le).trans (by linarith)
  have h6 : a * ‖v j‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have h0 : 0 < ‖v j‖ := by
      by_contra h0
      have : ‖v j‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this] at hc; norm_num at hc
    nlinarith [h5 j]
  have h7 : (a * ‖v i‖) ^ 2 ≤ 1 := by
    calc (a * ‖v i‖) ^ 2 = a * (a * ‖v i‖ ^ 2) := by ring
      _ ≤ a * ‖v j‖ := mul_le_mul_of_nonneg_left (h5 i) ha.le
      _ ≤ 1 := h6
  have h8 : a * ‖v i‖ ≤ 1 := by nlinarith [mul_nonneg ha.le (norm_nonneg (v i))]
  rw [← one_div, le_div_iff₀ ha, mul_comm]
  exact h8

theorem hSq_nonneg (k : Dir → ℝ) : 0 ≤ M2.hSq k := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem normSq_exp_sub_one (x : ℝ) : Complex.normSq (Complex.exp ((x : ℂ) * Complex.I) - 1) = 2 - 2 * Real.cos x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem hSq_ge {k : Dir → ℝ} (hk : k ∈ kbox) : 1 / 4 * ∑ i, k i ^ 2 ≤ M2.hSq k := by
  rw [M2.hSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [normSq_exp_sub_one]
  have h1 := Real.cos_le_one_sub_mul_cos_sq (kbox_abs hk i)
  have h2 : 1 / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (k i))]

/-! ## The coefficients of constants -/

/-- The coefficients of `a · 1`. -/
def cz (ι : Type) [DecidableEq ι] (a : ℝ) : Pt ℤ → Fin 3 → Matrix ι ι ℝ :=
  fun z n => if z = 0 ∧ n = 0 then a • 1 else 0

theorem cov_cz (A : Matrix ι ι ℝ) (a : ℝ) :
    (a • (TKernel.one : TKernel ι ι)).IsCovariantWith A A (cz ι a) :=
  YMFlow.Lib.Taylor.isCovariantWith_const (a • 1) (by simp) fun n y y' => by
    simp only [Pi.smul_apply, TKernel.one]
    split_ifs <;> simp

theorem cov_one (A : Matrix ι ι ℝ) : (TKernel.one : TKernel ι ι).IsCovariantWith A A (cz ι 1) := by
  simpa using cov_cz A 1

omit [Fintype ι] in
theorem tSymbol_cz (a : ℝ) (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (cz ι a) n k = if n = 0 then (a : ℂ) • 1 else 0 := by
  ext i j
  simp only [tSymbol, cz]
  rw [tsum_eq_single 0 fun z hz => by simp [hz]]
  have : ewave k 0 = 1 := by simp [ewave, kdot]
  rw [this, mul_one]
  split_ifs with h1 h2 h2
  · by_cases h : i = j <;> simp [h]
  · exact absurd h1.2 h2
  · exact absurd ⟨rfl, h2⟩ h1
  · simp

theorem tSymbol_add (hC : M2.Covariant.Stmt) {κ κ' : Type} [Fintype κ] [Fintype κ'] {A : Matrix κ κ ℝ}
    {A' : Matrix κ' κ' ℝ} {O O' : TKernel κ κ'} {Oz Oz' : Pt ℤ → Fin 3 → Matrix κ κ' ℝ}
    (h : O.IsCovariantWith A A' Oz) (h' : O'.IsCovariantWith A A' Oz') (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (Oz + Oz') n k = tSymbol Oz n k + tSymbol Oz' n k := by
  have hs := hC.2.2.2.2.2.2.2.2.2.1
  ext i j
  simp only [tSymbol, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul]
  exact ((hs _ _ A A' O Oz h n i j).1 k).1.of_norm.tsum_add ((hs _ _ A A' O' Oz' h' n i j).1 k).1.of_norm

theorem sm_tSymbol (hC : M2.Covariant.Stmt) {κ κ' : Type} [Fintype κ] [Fintype κ'] {A : Matrix κ κ ℝ}
    {A' : Matrix κ' κ' ℝ} {O : TKernel κ κ'} {Oz : Pt ℤ → Fin 3 → Matrix κ κ' ℝ}
    (h : O.IsCovariantWith A A' Oz) (n : Fin 3) : Sm (tSymbol Oz n) := fun i j =>
  contDiff_infty.2 fun m => ((hC.1.2 _ _ A A' O Oz h).2 n).1 i j m

/-! ## The resolvent -/

variable {Λ : Type} {e : Λ → ℝ}

omit [Fintype ι] in
/-- Positivity of `□̂_0 + s²`, with the size of the lower bound. -/
theorem posDef_shift {M : Matrix ι ι ℂ} {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (h : (M - (a : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) : (M + (s : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have h1 : ((((a + s : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast add_pos_of_nonneg_of_pos ha hs)
  convert h1.add_posSemidef h using 1
  push_cast
  module

namespace SqData

variable {A : Λ → Matrix ι ι ℝ} {Po : Λ → Matrix ι ι ℂ} {B : Λ → TKernel ι ι}
  {Bz : Λ → Pt ℤ → Fin 3 → Matrix ι ι ℝ} {D : Λ → MF ι ι}

end SqData

end YMFlow.Lib.Torus
end
end
