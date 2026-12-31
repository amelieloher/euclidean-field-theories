module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.Resolvent.Resolvent10
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus08

/-!
# YMFlow.Lib.Resolvent.Resolvent08

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.PertConv.Comp`
- `YMFlow.M2.Proofs.ThirdStep.Kern`
- `YMFlow.M2.Proofs.GraphsTorus.Basic`
- `YMFlow.M2.Proofs.GraphsTorus.Norms`
- `YMFlow.M2.Proofs.GraphsTorus.Induct`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Log`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Obs`
- `YMFlow.M2.Proofs.LaplaceRadius.ClassIn`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem pull_add {J : Kern} {l : ℕ} {F G : Form N l} (hF : M2.ScalingAll.AbsConv J F)
    (hG : M2.ScalingAll.AbsConv J G) : YMFlow.M2.formPullK J (F + G) = YMFlow.M2.formPullK J F + YMFlow.M2.formPullK J G := by
  funext fs
  show ∑' es, (∏ s, J (es s) (fs s)) • (F es + G es) = ∑' es, (∏ s, J (es s) (fs s)) • F es +
    ∑' es, (∏ s, J (es s) (fs s)) • G es
  rw [← (YMFlow.Lib.Series.summable_pull hF fs).tsum_add (YMFlow.Lib.Series.summable_pull hG fs)]
  exact tsum_congr fun es => smul_add _ _ _

theorem pull_sum {J : Kern} {l : ℕ} {ι : Type} (s : Finset ι) (F : ι → Form N l)
    (hF : ∀ i ∈ s, M2.ScalingAll.AbsConv J (F i)) :
    M2.ScalingAll.AbsConv J (∑ i ∈ s, F i) ∧ YMFlow.M2.formPullK J (∑ i ∈ s, F i) = ∑ i ∈ s, YMFlow.M2.formPullK J (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨absConv_zero, pull_zero⟩
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hj' := hF j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨absConv_add hj' h1, by rw [pull_add hj' h1, h2]⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {J : Kern} {b : ℕ} {c CJ : ℝ}

theorem row_sum_le (hJ : KDecay J b c CJ) (hb : 1 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ) (f : Link ℤ) :
    ∑' g, ENNReal.ofReal |J f g| ≤ YMFlow.Lib.Series.bigB c CJ 0 := by
  refine le_trans (le_of_eq (tsum_congr fun g => ?_)) (YMFlow.Lib.Series.row_le (D := 0) hb hc hCJ hJ f)
  rw [Real.rpow_zero, mul_one]

/-- `|(JB)_f| ≤ S_J M` if `|B| ≤ M`, `S_J = YMFlow.Lib.Series.bigB c C 0`. -/
theorem norm_act_le (hJ : KDecay J b c CJ) (hb : 1 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ)
    {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ g, ‖B g‖ ≤ M) (f : Link ℤ) :
    ‖J.act B f‖ ≤ (YMFlow.Lib.Series.bigB c CJ 0).toReal * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hB f)
  have h1 : ‖J.act B f‖ₑ ≤ YMFlow.Lib.Series.bigB c CJ 0 * ENNReal.ofReal M := by
    refine (enorm_act_le J B f).trans ?_
    calc ∑' g, ENNReal.ofReal |J f g| * ‖B g‖ₑ ≤ ∑' g, ENNReal.ofReal |J f g| * ENNReal.ofReal M :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul_right (show ‖B g‖ₑ ≤ ENNReal.ofReal M by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB g)) _
      _ = (∑' g, ENNReal.ofReal |J f g|) * ENNReal.ofReal M := ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_mul_left (row_sum_le hJ hb hc hCJ f) _
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (YMFlow.Lib.Series.bigB_ne_top hc _ _) ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, toReal_enorm] at h2

/-- Rows of `J` against a field of polynomial growth. -/
theorem tsum_row_poly_le (hJ : KDecay J b c CJ) (hb : 1 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ)
    {B : Field ℤ (Lie N)} {e0 : Link ℤ} {M D0 : ℝ} (hM : 0 ≤ M) (hD0 : 0 ≤ D0)
    (hB : ∀ g, ‖B g‖ ≤ M * (1 + (ldist e0 g : ℝ)) ^ D0) (f : Link ℤ) :
    ∑' g, ENNReal.ofReal |J f g| * ‖B g‖ₑ ≤
      ENNReal.ofReal (M * (1 + (pdist f.1 (coarseZ b e0.1) : ℝ)) ^ D0) * YMFlow.Lib.Series.bigB c CJ D0 := by
  have key : ∀ g, ENNReal.ofReal |J f g| * ‖B g‖ₑ ≤
      ENNReal.ofReal (M * (1 + (pdist f.1 (coarseZ b e0.1) : ℝ)) ^ D0) *
        ENNReal.ofReal (|J f g| * (1 + 2 * (pdist f.1 (coarseZ b g.1) : ℝ)) ^ D0) := by
    intro g
    have ha : (0 : ℝ) ≤ (pdist f.1 (coarseZ b e0.1) : ℝ) := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ (pdist f.1 (coarseZ b g.1) : ℝ) := Nat.cast_nonneg _
    have hdist : (ldist e0 g : ℝ) ≤
        (pdist f.1 (coarseZ b e0.1) : ℝ) + (pdist f.1 (coarseZ b g.1) : ℝ) := by
      have h1 := YMFlow.Lib.LatticeSym.pdist_le_coarse hb e0.1 g.1
      have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (coarseZ b e0.1) f.1 (coarseZ b g.1)
      have h3 := YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b e0.1) f.1
      have : ldist e0 g ≤ pdist f.1 (coarseZ b e0.1) + pdist f.1 (coarseZ b g.1) := by
        simp only [ldist]; omega
      exact_mod_cast this
    have hw : (1 + (ldist e0 g : ℝ)) ^ D0 ≤ (1 + (pdist f.1 (coarseZ b e0.1) : ℝ)) ^ D0 *
        (1 + 2 * (pdist f.1 (coarseZ b g.1) : ℝ)) ^ D0 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hD0
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |J f g| * ‖B g‖ ≤ |J f g| * (M * ((1 + (pdist f.1 (coarseZ b e0.1) : ℝ)) ^ D0 *
          (1 + 2 * (pdist f.1 (coarseZ b g.1) : ℝ)) ^ D0)) :=
          mul_le_mul_of_nonneg_left ((hB g).trans (mul_le_mul_of_nonneg_left hw hM)) (abs_nonneg _)
      _ = _ := by ring
  calc ∑' g, ENNReal.ofReal |J f g| * ‖B g‖ₑ ≤ ∑' g,
        ENNReal.ofReal (M * (1 + (pdist f.1 (coarseZ b e0.1) : ℝ)) ^ D0) *
          ENNReal.ofReal (|J f g| * (1 + 2 * (pdist f.1 (coarseZ b g.1) : ℝ)) ^ D0) :=
        ENNReal.tsum_le_tsum key
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (YMFlow.Lib.Series.row_le (D := D0) hb hc hCJ hJ f) _

theorem summable_row_poly (hJ : KDecay J b c CJ) (hb : 1 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ)
    {B : Field ℤ (Lie N)} {e0 : Link ℤ} {M D0 : ℝ} (hM : 0 ≤ M) (hD0 : 0 ≤ D0)
    (hB : ∀ g, ‖B g‖ ≤ M * (1 + (ldist e0 g : ℝ)) ^ D0) (f : Link ℤ) :
    Summable fun g => J f g • B g := by
  refine Summable.of_enorm (ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum fun g => ?_).trans
    (tsum_row_poly_le hJ hb hc hCJ hM hD0 hB f)))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (YMFlow.Lib.Series.bigB_ne_top hc _ _)
  · rw [enorm_smul, Real.enorm_eq_ofReal_abs]

theorem summable_norm_row_poly (hJ : KDecay J b c CJ) (hb : 1 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ)
    {B : Field ℤ (Lie N)} {e0 : Link ℤ} {M D0 : ℝ} (hM : 0 ≤ M) (hD0 : 0 ≤ D0)
    (hB : ∀ g, ‖B g‖ ≤ M * (1 + (ldist e0 g : ℝ)) ^ D0) (f : Link ℤ) :
    Summable fun g => ‖J f g • B g‖ := by
  refine Summable.of_enorm (ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum fun g => ?_).trans
    (tsum_row_poly_le hJ hb hc hCJ hM hD0 hB f)))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (YMFlow.Lib.Series.bigB_ne_top hc _ _)
  · rw [enorm_norm, enorm_smul, Real.enorm_eq_ofReal_abs]

/-- The tail of a row: `Σ_{g : |f - bg| > R} |J(f,g)|(1 + 2|f - bg|)^D ≤ e^{-cR/2} B`. -/
theorem row_tail (hJ : KDecay J b c CJ) (hb : 1 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ) (D R : ℝ)
    (f : Link ℤ) :
    ∑' g : Link ℤ, (if R < (pdist f.1 (coarseZ b g.1) : ℝ) then
        ENNReal.ofReal (|J f g| * (1 + 2 * (pdist f.1 (coarseZ b g.1) : ℝ)) ^ D) else 0) ≤
      ENNReal.ofReal (Real.exp (-(c / 2 * R))) * YMFlow.Lib.Series.bigB (c / 2) CJ D := by
  refine (ENNReal.tsum_le_tsum fun g => tail_term hc (J f g) _ (Nat.cast_nonneg _)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (YMFlow.Lib.Series.row_le hb (by positivity) hCJ (kdecay_half hJ) f) _

/-- Step 3 (10:177): if `B''` vanishes at the links `h` with `|h - e| ≤ L⁵` and `|B''_h| ≤ L^D(1+|h-e|)^D`,
then `|(JB'')_g| ≤ L^D e^{-cL⁵/2} B` for `|g - be| ≤ 2L⁴` (`|g - bh| ≥ |h - e|` there, `b ≥ 3`). -/
theorem far_act_le (hJ : KDecay J b c CJ) (hb : 3 ≤ b) (hc : 0 < c) (hCJ : 0 ≤ CJ) {L D : ℝ}
    (hL : 1 ≤ L) (hD : 0 ≤ D) {e g : Link ℤ} (hg : (pdist g.1 (coarseZ b e.1) : ℝ) ≤ 2 * L ^ 4)
    {B : Field ℤ (Lie N)} (h0 : ∀ h, B h ≠ 0 → L ^ 5 < (ldist e h : ℝ))
    (hB : ∀ h, ‖B h‖ ≤ L ^ D * (1 + (ldist e h : ℝ)) ^ D) :
    ‖J.act B g‖ₑ ≤ ENNReal.ofReal (L ^ D) *
      (ENNReal.ofReal (Real.exp (-(c / 2 * L ^ 5))) * YMFlow.Lib.Series.bigB (c / 2) CJ D) := by
  refine (enorm_act_le J B g).trans (le_trans ?_ (mul_le_mul_right
    (row_tail hJ (by omega) hc hCJ D (L ^ 5) g) _))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun h => ?_
  by_cases hBh : B h = 0
  · simp [hBh]
  have hfar := h0 h hBh
  have hd0 : (0 : ℝ) ≤ (ldist e h : ℝ) := Nat.cast_nonneg _
  have hP : (ldist e h : ℝ) ≤ (pdist g.1 (coarseZ b h.1) : ℝ) := by
    have h1 := YMFlow.Lib.OneStep.pdist_coarse_ge b e.1 h.1
    have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (coarseZ b e.1) g.1 (coarseZ b h.1)
    have h3 := YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b e.1) g.1
    have h4 : (b : ℝ) * (ldist e h : ℝ) ≤
        (pdist g.1 (coarseZ b e.1) : ℝ) + (pdist g.1 (coarseZ b h.1) : ℝ) := by
      have : b * ldist e h ≤ pdist g.1 (coarseZ b e.1) + pdist g.1 (coarseZ b h.1) := by
        simp only [ldist] at h1 ⊢; omega
      exact_mod_cast this
    have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have hL45 : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    nlinarith
  have hcond : L ^ 5 < (pdist g.1 (coarseZ b h.1) : ℝ) := lt_of_lt_of_le hfar hP
  rw [if_pos hcond, ← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw : (1 + (ldist e h : ℝ)) ^ D ≤ (1 + 2 * (pdist g.1 (coarseZ b h.1) : ℝ)) ^ D :=
    Real.rpow_le_rpow (by positivity) (by linarith) hD
  calc |J g h| * ‖B h‖ ≤ |J g h| * (L ^ D * (1 + 2 * (pdist g.1 (coarseZ b h.1) : ℝ)) ^ D) :=
        mul_le_mul_of_nonneg_left ((hB h).trans (mul_le_mul_of_nonneg_left hw
          (Real.rpow_nonneg (by linarith) _))) (abs_nonneg _)
    _ = L ^ D * (|J g h| * (1 + 2 * (pdist g.1 (coarseZ b h.1) : ℝ)) ^ D) := by ring

theorem col_sum_le (hJ : KDecay J b c CJ) (hc : 0 < c) (hCJ : 0 ≤ CJ) (e : Link ℤ) :
    ∑' f, ENNReal.ofReal |J f e| ≤ YMFlow.Lib.Series.bigB c CJ 0 := by
  refine le_trans (le_of_eq (tsum_congr fun f => ?_)) (YMFlow.Lib.Series.col_le (D := 0) hc hCJ hJ e)
  rw [Real.rpow_zero, mul_one]

/-- The tail of a column: `Σ_{f : |f - be| > R} |J(f,e)|(1 + 2|f - be|)^D ≤ e^{-cR/2} B`. -/
theorem col_tail (hJ : KDecay J b c CJ) (hc : 0 < c) (hCJ : 0 ≤ CJ) (D R : ℝ) (e : Link ℤ) :
    ∑' f : Link ℤ, (if R < (pdist f.1 (coarseZ b e.1) : ℝ) then
        ENNReal.ofReal (|J f e| * (1 + 2 * (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D) else 0) ≤
      ENNReal.ofReal (Real.exp (-(c / 2 * R))) * YMFlow.Lib.Series.bigB (c / 2) CJ D := by
  refine (ENNReal.tsum_le_tsum fun f => tail_term hc (J f e) _ (Nat.cast_nonneg _)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (YMFlow.Lib.Series.col_le (by positivity) hCJ (kdecay_half hJ) e) _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem kernANorm_sum_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ} {ι : Type}
    (S : Finset ι) (G : ι → (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r (fun s => ∑ t ∈ S, G t s) ≤ ∑ t ∈ S, YMFlow.M2.kernANorm pos r (G t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [YMFlow.Lib.Series.kernANorm_eq]
    refine le_of_eq (ENNReal.iSup_eq_zero.2 fun x => ENNReal.iSup_eq_zero.2 fun i => ?_)
    simp [YMFlow.Lib.Series.anch]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (YMFlow.Lib.Taylor.kernANorm_add_le pos r (G a) _).trans (add_le_add le_rfl ih)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}

theorem kernANorm_sum_card_le [CommRing R] [CoordAbs R] {X : Type} (pos : X → Pt R) (r : ℝ) {d : ℕ}
    {ι : Type} (S : Finset ι) (G : ι → (Fin d → X × LieIdx N) → ℝ) {β : ℝ}
    (h : ∀ t ∈ S, YMFlow.M2.kernANorm pos r (G t) ≤ ENNReal.ofReal β) :
    YMFlow.M2.kernANorm pos r (fun s => ∑ t ∈ S, G t s) ≤ ENNReal.ofReal (S.card * β) := by
  refine (kernANorm_sum_le pos r S G).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}
variable [CommRing R] [CoordAbs R]
variable [YMFlow.M2.CoordAbsLaws R]

theorem quad_le (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {ρ m : ℝ} (hρ : 0 ≤ ρ) (Γ : Fi → Fi → ℝ)
    (hm : YMFlow.M2.lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ ≤ ENNReal.ofReal m) (hm0 : 0 ≤ m)
    (Y : ℕ → (d : ℕ) → MKern Fi Co N d) {n k j d : ℕ} (hjn : j ≤ n) (hd : d ≤ n + 2) {B : ℝ} (hB0 : 0 ≤ B)
    (ih : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', YMFlow.M2.kernANorm pos ρ (heatU Γ Y i a d') ≤ ENNReal.ofReal B) :
    YMFlow.M2.kernANorm pos ρ (heatQuad Γ j (fun i _ => heatU Γ Y i) k d) ≤
      ENNReal.ofReal ((n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * B ^ 2)) := by
  have hβ : 0 ≤ ((n : ℝ) + 3) ^ 2 * m * B ^ 2 := by positivity
  have h3 : ∀ (i : Fin j) (a : Fin (k + 1)) (p : Fin (d + 1)), YMFlow.M2.kernANorm pos ρ (fun s =>
      if hi : 1 ≤ (i : ℕ) then MKern.bilin Γ (p := p) (p' := d - p) (d := d) (by omega)
        (heatU Γ Y i a (p + 1)) (heatU Γ Y (j - i) (k - a) (d - p + 1)) s else 0) ≤
      ENNReal.ofReal (((n : ℝ) + 3) ^ 2 * m * B ^ 2) := by
    intro i a p
    by_cases hi : 1 ≤ (i : ℕ)
    · simp only [hi, dif_pos]
      refine (bilin_le hO pos hρ Γ hm hm0 _ _ _ hB0 (ih a (by omega) i hi (by omega) _)
        (ih (k - a) (by omega) (j - i) (by omega) (by omega) _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hp : ((p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 3 := by
        have : (p : ℕ) ≤ n + 2 := by omega
        exact_mod_cast (by omega : (p : ℕ) + 1 ≤ n + 3)
      have hp' : ((d - p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 3 := by
        exact_mod_cast (by omega : d - (p : ℕ) + 1 ≤ n + 3)
      have hmB : 0 ≤ m * B ^ 2 := by positivity
      calc (((p : ℕ) : ℝ) + 1) * (((d - p : ℕ) : ℝ) + 1) * (m * B ^ 2)
          ≤ ((n : ℝ) + 3) * ((n : ℝ) + 3) * (m * B ^ 2) := by gcongr
        _ = ((n : ℝ) + 3) ^ 2 * m * B ^ 2 := by ring
    · simp only [hi, dif_neg, not_false_eq_true]
      exact (le_of_eq (kernANorm_zero pos ρ)).trans zero_le
  have h2 : ∀ (i : Fin j) (a : Fin (k + 1)), YMFlow.M2.kernANorm pos ρ (fun s => ∑ p : Fin (d + 1),
      if hi : 1 ≤ (i : ℕ) then MKern.bilin Γ (p := p) (p' := d - p) (d := d) (by omega)
        (heatU Γ Y i a (p + 1)) (heatU Γ Y (j - i) (k - a) (d - p + 1)) s else 0) ≤
      ENNReal.ofReal (((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * B ^ 2)) := fun i a => by
    refine (kernANorm_sum_card_le pos ρ Finset.univ _ fun p _ => h3 i a p).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    have hd' : (d : ℝ) ≤ n + 2 := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hβ
  have h1 : ∀ (i : Fin j), YMFlow.M2.kernANorm pos ρ (fun s => ∑ a : Fin (k + 1), ∑ p : Fin (d + 1),
      if hi : 1 ≤ (i : ℕ) then MKern.bilin Γ (p := p) (p' := d - p) (d := d) (by omega)
        (heatU Γ Y i a (p + 1)) (heatU Γ Y (j - i) (k - a) (d - p + 1)) s else 0) ≤
      ENNReal.ofReal (((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * B ^ 2)) := fun i => by
    refine (kernANorm_sum_card_le pos ρ Finset.univ _ fun a _ => h2 i a).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]; push_cast; ring_nf
  refine (kernANorm_sum_card_le pos ρ Finset.univ _ fun i _ => h1 i).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_assoc]
  have : 0 ≤ ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * B ^ 2) := by positivity
  have hj : (j : ℝ) ≤ n := by exact_mod_cast hjn
  nlinarith

theorem step_le (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {ρ g m : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g)
    (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, |Γ x y| ≤ g)
    (hm : YMFlow.M2.lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ ≤ ENNReal.ofReal m) (hm0 : 0 ≤ m)
    {Y : ℕ → (d : ℕ) → MKern Fi Co N d} (hY : HeatSeedDeg Y) {n k : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (ih : ∀ a ≤ k, ∀ i, 1 ≤ i → i ≤ n → ∀ d', YMFlow.M2.kernANorm pos ρ (heatU Γ Y i a d') ≤ ENNReal.ofReal B)
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (d : ℕ) :
    YMFlow.M2.kernANorm pos ρ (heatU Γ Y j (k + 1) d) ≤ ENNReal.ofReal (B + (((n : ℝ) + 4) ^ 2 * g * B +
      (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * B ^ 2))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [heatU_deg_zero, kernANorm_zero]; exact zero_le
  by_cases hdj : j + 2 < d
  · rw [heatU_eq_zero_of hO Γ hY hj hdj, kernANorm_zero]; exact zero_le
  have hd : d ≤ n + 2 := by omega
  have he : heatU Γ Y j (k + 1) d = fun s => ((k : ℝ) + 1)⁻¹ * (MKern.lap Γ (heatU Γ Y j k (d + 2)) s -
      2⁻¹ * heatQuad Γ j (fun i _ => heatU Γ Y i) k d s) := by
    funext s; rw [heatU_succ, if_neg (by omega)]
  rw [he]
  have h1 := lap_le hO pos hρ Γ hΓ (heatU Γ Y j k (d + 2)) (ih k le_rfl j hj hjn (d + 2))
  have h2 := quad_le hO pos hρ Γ hm hm0 Y hjn hd hB0 ih
  have h2' : YMFlow.M2.kernANorm pos ρ (fun s => 2⁻¹ * heatQuad Γ j (fun i _ => heatU Γ Y i) k d s) ≤
      ENNReal.ofReal ((n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * B ^ 2)) := by
    refine (kernANorm_smul_le pos ρ _ _).trans ?_
    refine (mul_le_mul' (enorm_inv_le_one (by norm_num : (1 : ℝ) ≤ 2)) h2).trans (le_of_eq (one_mul _))
  refine (kernANorm_smul_le pos ρ _ _).trans ((mul_le_mul' (enorm_inv_le_one (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)) ((kernANorm_sub_le pos ρ _ _).trans
    (add_le_add h1 h2'))).trans ?_)
  rw [one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd' : (d : ℝ) ≤ n + 2 := by exact_mod_cast hd
  have hcoef : ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
  have hgB : 0 ≤ g * B := mul_nonneg hg hB0
  have : ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 * (g * B) ≤ ((n : ℝ) + 4) ^ 2 * g * B := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef hgB
  linarith

/-- **The uniform bound of the heat recursion** up to the weight `n`. -/
theorem norm_heatU (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {ρ g m M₀ : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g)
    (hm0 : 0 ≤ m) (hM0 : 0 ≤ M₀) (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, |Γ x y| ≤ g)
    (hm : YMFlow.M2.lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ ≤ ENNReal.ofReal m)
    {Y : ℕ → (d : ℕ) → MKern Fi Co N d} (hY : HeatSeedDeg Y) (n : ℕ)
    (hYn : ∀ j, 1 ≤ j → j ≤ n → ∀ d, YMFlow.M2.kernANorm pos ρ (Y j d) ≤ ENNReal.ofReal M₀) :
    ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d,
      YMFlow.M2.kernANorm pos ρ (heatU Γ Y j a d) ≤ ENNReal.ofReal (bnd n g m M₀ k) := by
  intro k
  induction k with
  | zero =>
    intro a ha j hj hjn d
    obtain rfl : a = 0 := by omega
    rw [heatU_zero]
    split_ifs
    · rw [kernANorm_zero]; exact zero_le
    · exact (hO.2.2.2.1 Fi Co R pos ρ d _).trans (hYn j hj hjn d)
  | succ k ih =>
    intro a ha j hj hjn d
    rcases Nat.lt_or_ge a (k + 1) with h | h
    · exact (ih a (by omega) j hj hjn d).trans
        (ENNReal.ofReal_le_ofReal (bnd_mono hg hm0 hM0 (Nat.le_succ k)))
    · obtain rfl : a = k + 1 := by omega
      exact step_le hO pos hρ hg Γ hΓ hm hm0 hY (bnd_nonneg hg hm0 hM0 k) ih j hj hjn d

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {c₀ C₀ r g gE m : ℝ} {Γ J : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}

theorem kernANorm_triple_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d j k D n : ℕ}
    (hj : j ≤ n) (hD : D ≤ n + 2) (T : Fin j → Fin (k + 1) → Fin (D + 1) → (Fin d → X × LieIdx N) → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (h : ∀ i a p, YMFlow.M2.kernANorm pos r (T i a p) ≤ ENNReal.ofReal β) :
    YMFlow.M2.kernANorm pos r (fun u => ∑ i, ∑ a, ∑ p, T i a p u) ≤
      ENNReal.ofReal ((n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * β) := by
  have h2 : ∀ i a, YMFlow.M2.kernANorm pos r (fun u => ∑ p, T i a p u) ≤ ENNReal.ofReal (((n : ℝ) + 3) * β) :=
    fun i a => by
      refine (kernANorm_sum_card_le pos r Finset.univ _ fun p _ => h i a p).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      have hD' : (D : ℝ) ≤ n + 2 := by exact_mod_cast hD
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hβ
  have h1 : ∀ i, YMFlow.M2.kernANorm pos r (fun u => ∑ a, ∑ p, T i a p u) ≤
      ENNReal.ofReal (((k : ℝ) + 1) * (((n : ℝ) + 3) * β)) := fun i => by
    refine (kernANorm_sum_card_le pos r Finset.univ _ fun a _ => h2 i a).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]; push_cast; ring_nf
  refine (kernANorm_sum_card_le pos r Finset.univ _ fun i _ => h1 i).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  have : 0 ≤ ((k : ℝ) + 1) * (((n : ℝ) + 3) * β) := by positivity
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  nlinarith

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter
variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄]

/-- A circle may be replaced by a larger one around it. -/
theorem circle_grow (e : 𝔄 →L[ℂ] ℂ) {A : 𝔄} {c r c' r' : ℝ} (hr : 0 < r) (hrc : r < c) (hrc' : r' < c')
    (hcc : |c' - c| ≤ r' - r) (hA : ∀ z : ℂ, r ≤ ‖z - c‖ → z ∈ resolventSet ℂ A) :
    (∮ z in C((c : ℂ), r), Complex.log z * e (resolvent A z)) =
      ∮ z in C((c' : ℂ), r'), Complex.log z * e (resolvent A z) := by
  refine YMFlow.Lib.Taylor.circleIntegral_homotopy (open_dom A) (diff_integrand e A) fun s hs θ => ?_
  have hrr : 0 ≤ r' - r := (abs_nonneg _).trans hcc
  set ρ := r + s * (r' - r)
  have hρ : 0 < ρ := by have := mul_nonneg hs.1 hrr; simp only [ρ]; linarith
  set m : ℝ := c + s * (c' - c)
  have hm : ((c : ℂ) + (s : ℂ) * ((c' : ℂ) - c)) = (m : ℂ) := by simp only [m]; push_cast; ring
  set w := YMFlow.Lib.Taylor.circ (c : ℂ) (c' : ℂ) r r' s θ
  have hw : ‖w - m‖ = ρ := by
    have : w ∈ Metric.sphere (m : ℂ) ρ := by
      simp only [w, YMFlow.Lib.Taylor.circ]; rw [hm]; exact circleMap_mem_sphere _ hρ.le θ
    rwa [mem_sphere_iff_norm] at this
  have hρm : ρ < m := by
    simp only [ρ, m]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hrc.le), mul_nonneg hs.1 (sub_nonneg.2 hrc'.le), hs.1, hs.2]
  refine ⟨hA w ?_, ?_⟩
  · have h1 : ‖((m : ℂ) - c)‖ = s * |c' - c| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simp only [m]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
    have h2 : ‖w - m‖ ≤ ‖w - c‖ + ‖(m : ℂ) - c‖ := by
      have : w - m = (w - c) - (m - c) := by ring
      rw [this]; exact norm_sub_le _ _
    rw [hw, h1] at h2
    have := mul_le_mul_of_nonneg_left hcc hs.1
    simp only [ρ] at h2; linarith
  · exact re_pos_of_sphere hρm (by rw [mem_sphere_iff_norm]; exact hw)

/-- **The contour integral does not depend on the circle.** -/
theorem logI_indep (e : 𝔄 →L[ℂ] ℂ) {A : 𝔄} {c r c' r' : ℝ} (hr : 0 < r) (hrc : r < c) (hr' : 0 < r') (hrc' : r' < c')
    (hA : ∀ z : ℂ, r ≤ ‖z - c‖ → z ∈ resolventSet ℂ A) (hA' : ∀ z : ℂ, r' ≤ ‖z - c'‖ → z ∈ resolventSet ℂ A) :
    logI e A c r = logI e A c' r' := by
  set η := min (c - r) (c' - r')
  have h0 : 0 < η := lt_min (by linarith) (by linarith)
  have h1 : η ≤ c - r := min_le_left _ _
  have h2 : η ≤ c' - r' := min_le_right _ _
  unfold logI
  rw [circle_grow e (c' := max c c') (r' := max c c' - η) hr hrc (by linarith)
    (by rw [abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]; linarith) hA,
    circle_grow e (c' := max c c') (r' := max c c' - η) hr' hrc' (by linarith)
    (by rw [abs_of_nonneg (sub_nonneg.2 (le_max_right _ _))]; linarith) hA']

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.HData

open scoped ENNReal Topology
open Filter
variable {ι : Type}
variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ} {H H' : ι → ι → ℝ} {M ν cH c₁ : ℝ}

/-- **Every admissible circle gives the same logarithm.** -/
theorem log_circle (h : HData d Sd H M ν cH c₁) {c r : ℝ} (hr : 0 < r) (hrc : r < c) {Res : ℂ → ι → ι → ℂ}
    (hRes : ∀ z : ℂ, r ≤ ‖z - c‖ → IsRes H z (Res z)) (p q : ι) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C((c : ℂ), r), Complex.log z * Res z p q) = logE H cH c₁ p q := by
  have e : (∮ z in C((c : ℂ), r), Complex.log z * Res z p q) =
      ∮ z in C((c : ℂ), r), Complex.log z * entL p q (resolvent (opR H) z) :=
    circleIntegral.integral_congr hr.le fun z hz => by
      have hz' : r ≤ ‖z - c‖ := by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hz).ge
      simp only [entL_apply]
      rw [(hRes z hz').entC_eq h.rs]
  rw [e]
  exact logI_indep (entL p q) hr hrc h.radius.1 h.radius.2 (fun z hz => ((hRes z hz).eq h.rs).1)
    fun z hz => (h.res hz).1

end YMFlow.Lib.Resolvent.HData

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

/-- `Σ_e Σ_g |A(e,g)||B(g,f)| ≤ a'b'`. -/
theorem mcol_le {A B : Kern} {a' b' : ℝ} (hA' : YMFlow.Lib.Torus.ColB A a') (hB' : YMFlow.Lib.Torus.ColB B b') (f : Link ℤ) :
    ∑' e, ∑' g, ENNReal.ofReal (|A e g| * |B g f|) ≤ ENNReal.ofReal (a' * b') := by
  have ha := YMFlow.Lib.Torus.RowB.nonneg hA'
  rw [ENNReal.tsum_comm]
  calc ∑' g, ∑' e, ENNReal.ofReal (|A e g| * |B g f|)
      = ∑' g, (∑' e, ENNReal.ofReal (|A e g|)) * ENNReal.ofReal (|B g f|) := tsum_congr fun g => by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun e => ENNReal.ofReal_mul (abs_nonneg _)
    _ ≤ ∑' g, ENNReal.ofReal a' * ENNReal.ofReal (|B g f|) := ENNReal.tsum_le_tsum fun g => by
        gcongr
        exact ofReal_tsum_le_of _ (fun _ => abs_nonneg _) (hA' g).1 a' (hA' g).2
    _ = ENNReal.ofReal a' * ∑' g, ENNReal.ofReal (|B g f|) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal a' * ENNReal.ofReal b' := by
        gcongr
        exact ofReal_tsum_le_of _ (fun _ => abs_nonneg _) (hB' f).1 b' (hB' f).2
    _ = ENNReal.ofReal (a' * b') := (ENNReal.ofReal_mul ha).symm

/-- `Σ_g |A(e,g)||B(g,f)| ≤ ab`. -/
theorem mrow_le {A B : Kern} {a b : ℝ} (hA : YMFlow.Lib.Torus.RowB A a) (hB : YMFlow.Lib.Torus.RowB B b) (e f : Link ℤ) :
    ∑' g, ENNReal.ofReal (|A e g| * |B g f|) ≤ ENNReal.ofReal (a * b) := by
  have hb := hB.nonneg
  calc ∑' g, ENNReal.ofReal (|A e g| * |B g f|) ≤ ∑' g, ENNReal.ofReal (|A e g|) * ENNReal.ofReal b :=
        ENNReal.tsum_le_tsum fun g => by
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((YMFlow.Lib.Torus.row_bound hB) g f) (abs_nonneg _))
    _ = (∑' g, ENNReal.ofReal (|A e g|)) * ENNReal.ofReal b := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal b := by
        gcongr
        exact ofReal_tsum_le_of _ (fun _ => abs_nonneg _) (hA e).1 a (hA e).2
    _ = ENNReal.ofReal (a * b) := (ENNReal.ofReal_mul hA.nonneg).symm

/-- The weighted double sum of the composition. -/
theorem double_le {l : ℕ} (hl : 0 < l) {A B : Kern} {a a' b b' : ℝ} (hA : YMFlow.Lib.Torus.RowB A a) (hA' : YMFlow.Lib.Torus.ColB A a')
    (hB : YMFlow.Lib.Torus.RowB B b) (hB' : YMFlow.Lib.Torus.ColB B b') (F : Form N l) (fs : Fin l → Link ℤ) :
    ∑' es : Fin l → Link ℤ, (∏ s, ∑' g, ENNReal.ofReal (|A (es s) g| * |B g (fs s)|)) *
        (‖F es‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (a * b) ^ (l - 1) * (ENNReal.ofReal (a' * b') * F.wnorm 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  set M : Link ℤ → Link ℤ → ℝ≥0∞ := fun e f => ∑' g, ENNReal.ofReal (|A e g| * |B g f|)
  have hprod : ∀ es : Fin (k + 1) → Link ℤ, ∏ s, M (es s) (fs s) ≤
      ENNReal.ofReal (a * b) ^ k * M (es 0) (fs 0) := fun es => by
    rw [Fin.prod_univ_succ, mul_comm]
    gcongr
    calc ∏ s : Fin k, M (es s.succ) (fs s.succ) ≤ ∏ _s : Fin k, ENNReal.ofReal (a * b) :=
          Finset.prod_le_prod' fun s _ => mrow_le hA hB _ _
      _ = _ := by simp
  calc ∑' es : Fin (k + 1) → Link ℤ, (∏ s, M (es s) (fs s)) * (‖F es‖₊ : ℝ≥0∞)
      ≤ ∑' es : Fin (k + 1) → Link ℤ, ENNReal.ofReal (a * b) ^ k * (M (es 0) (fs 0) * ‖F es‖₊) :=
        ENNReal.tsum_le_tsum fun es => by rw [← mul_assoc]; gcongr; exact hprod es
    _ = ENNReal.ofReal (a * b) ^ k * ∑' es : Fin (k + 1) → Link ℤ, M (es 0) (fs 0) * ‖F es‖₊ :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (a * b) ^ (k + 1 - 1) * (ENNReal.ofReal (a' * b') * F.wnorm 0) := by
        rw [Nat.add_sub_cancel]
        gcongr
        rw [← (Equiv.sigmaFiberEquiv fun es : Fin (k + 1) → Link ℤ => es 0).tsum_eq, ENNReal.tsum_sigma']
        calc ∑' e : Link ℤ, ∑' es : {es : Fin (k + 1) → Link ℤ // es 0 = e},
              M ((Equiv.sigmaFiberEquiv fun es : Fin (k + 1) → Link ℤ => es 0) ⟨e, es⟩ 0) (fs 0) *
                (‖F ((Equiv.sigmaFiberEquiv fun es : Fin (k + 1) → Link ℤ => es 0) ⟨e, es⟩)‖₊ : ℝ≥0∞)
            = ∑' e : Link ℤ, M e (fs 0) *
                ∑' es : {es : Fin (k + 1) → Link ℤ // es ⟨0, hl⟩ = e}, (‖F es.1‖₊ : ℝ≥0∞) := by
              refine tsum_congr fun e => ?_
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun es => ?_
              simp only [Equiv.sigmaFiberEquiv_apply]
              rw [show es.1 0 = e from es.2]
          _ ≤ ∑' e : Link ℤ, M e (fs 0) * F.wnorm 0 :=
              ENNReal.tsum_le_tsum fun e => by gcongr; exact fiber_le_wnorm hl F e
          _ = (∑' e : Link ℤ, M e (fs 0)) * F.wnorm 0 := ENNReal.tsum_mul_right
          _ ≤ ENNReal.ofReal (a' * b') * F.wnorm 0 := by gcongr; exact mcol_le hA' hB' (fs 0)

theorem summable_row_prod {A B : Kern} {a b : ℝ} (hA : YMFlow.Lib.Torus.RowB A a) (hB : YMFlow.Lib.Torus.RowB B b) (e f : Link ℤ) :
    Summable fun g => ‖A e g * B g f‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((YMFlow.Lib.Torus.row_bound hB) g f) (abs_nonneg _))
    ((hA e).1.mul_right b)

theorem tcomp_bound {l : ℕ} (hl : 0 < l) {A B : Kern} {a a' b b' : ℝ} (hA : YMFlow.Lib.Torus.RowB A a) (hA' : YMFlow.Lib.Torus.ColB A a')
    (hB : YMFlow.Lib.Torus.RowB B b) (hB' : YMFlow.Lib.Torus.ColB B b') (F : Form N l) (fs : Fin l → Link ℤ) :
    ∑' p : (Fin l → Link ℤ) × (Fin l → Link ℤ), ENNReal.ofReal ‖tcomp A B F fs p.1 p.2‖ ≤
      ENNReal.ofReal (a * b) ^ (l - 1) * (ENNReal.ofReal (a' * b') * F.wnorm 0) := by
  rw [ENNReal.tsum_prod (f := fun es gs => ENNReal.ofReal ‖tcomp A B F fs es gs‖)]
  simp_rw [tcomp_norm, ENNReal.tsum_mul_right]
  refine le_trans (le_of_eq ?_) (double_le hl hA hA' hB hB' F fs)
  refine tsum_congr fun es => ?_
  rw [YMFlow.Lib.Series.tsum_pi_prod l (fun s g => ENNReal.ofReal (|A (es s) g| * |B g (fs s)|))]

theorem tcomp_summable {l : ℕ} (hl : 0 < l) {A B : Kern} {a a' b b' : ℝ} (hA : YMFlow.Lib.Torus.RowB A a)
    (hA' : YMFlow.Lib.Torus.ColB A a') (hB : YMFlow.Lib.Torus.RowB B b) (hB' : YMFlow.Lib.Torus.ColB B b') {F : Form N l} (hF : F.wnorm 0 ≠ ⊤)
    (fs : Fin l → Link ℤ) : Summable (Function.uncurry (tcomp A B F fs)) := by
  have hne : ENNReal.ofReal (a * b) ^ (l - 1) * (ENNReal.ofReal (a' * b') * F.wnorm 0) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)
  have hsn : Summable fun p : (Fin l → Link ℤ) × (Fin l → Link ℤ) => ‖tcomp A B F fs p.1 p.2‖ :=
    (real_sum_le (fun p : (Fin l → Link ℤ) × (Fin l → Link ℤ) => ‖tcomp A B F fs p.1 p.2‖)
      (fun p => cnorm_nonneg _) hne (tcomp_bound hl hA hA' hB hB' F fs)).1
  exact Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) hsn

theorem tcomp_inner {l : ℕ} {A B : Kern} {a b : ℝ} (hA : YMFlow.Lib.Torus.RowB A a) (hB : YMFlow.Lib.Torus.RowB B b) (F : Form N l)
    (fs es : Fin l → Link ℤ) :
    ∑' gs, tcomp A B F fs es gs = (∏ s, (A.comp B) (es s) (fs s)) • F es := by
  obtain ⟨h1, h2⟩ := YMFlow.Lib.Gaussian.tsum_pi_prod_real l (fun s g => A (es s) g * B g (fs s))
    (fun s => summable_row_prod hA hB (es s) (fs s))
  unfold tcomp
  rw [Summable.tsum_smul_const h1.of_norm, h2]
  rfl

/-- **`B^*(A^*F) = (AB)^*F`.** -/
theorem pull_comp {l : ℕ} (hl : 0 < l) {A B : Kern} {a a' b b' : ℝ} (hA : YMFlow.Lib.Torus.RowB A a) (hA' : YMFlow.Lib.Torus.ColB A a')
    (hB : YMFlow.Lib.Torus.RowB B b) (hB' : YMFlow.Lib.Torus.ColB B b') {F : Form N l} (hF : F.wnorm 0 ≠ ⊤) :
    YMFlow.M2.formPullK B (YMFlow.M2.formPullK A F) = YMFlow.M2.formPullK (A.comp B) F := by
  funext fs
  rw [tcomp_outer, (tcomp_summable hl hA hA' hB hB' hF fs).tsum_comm]
  exact tsum_congr (tcomp_inner hA hB F fs)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
variable {N : ℕ} {c : ℝ}

/-- `‖K‖_{c/2} ≤ K₂ C_2`, uniformly in the family. -/
theorem exists_wnorm (hc : 0 < c) : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (Cj : ℕ → ℝ) (W : LocalTerms N c Cj),
    W.kernel.wnorm (c / 2) ≤ ENNReal.ofReal (K₂ * max (Cj 2) 0) := by
  obtain ⟨K₂, hK₂, hb⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp (half_pos hc) 2
  refine ⟨K₂, hK₂, fun Cj W => ?_⟩
  have hrow : ∀ e, ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (c / 2 * ldist e e')) *
      (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (K₂ * max (Cj 2) 0) := by
    intro e
    refine (row_le W e (by positivity)).trans ?_
    have hterm : ∀ X : Finset (Link ℤ), (X.card : ℝ≥0∞) * X.card *
        (ENNReal.ofReal (Real.exp (c / 2 * dOrigin X)) * cNorm (W.a X) X 2) ≤
        ENNReal.ofReal K₂ * (ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X 2) := by
      intro X
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      have e1 : (X.card : ℝ≥0∞) * X.card * ENNReal.ofReal (Real.exp (c / 2 * dOrigin X)) =
          ENNReal.ofReal ((X.card : ℝ) ^ 2 * Real.exp (c / 2 * dOrigin X)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast, sq]
      rw [e1, ← ENNReal.ofReal_mul hK₂.le]
      apply ENNReal.ofReal_le_ofReal
      have h2 : (X.card : ℝ) ^ 2 ≤ K₂ * Real.exp (c / 2 * dOrigin X) :=
        le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin X) 2)
          (hb _)
      calc (X.card : ℝ) ^ 2 * Real.exp (c / 2 * dOrigin X)
          ≤ K₂ * Real.exp (c / 2 * dOrigin X) * Real.exp (c / 2 * dOrigin X) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = K₂ * Real.exp (c * dOrigin X) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hK₂.le]
    exact mul_le_mul_right ((W.summable 2).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  unfold Kern.wnorm
  refine iSup_le fun e => max_le (hrow e) ?_
  have : ∀ e', ENNReal.ofReal (Real.exp (c / 2 * ldist e' e)) * (‖W.kernel e' e‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (c / 2 * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞) := by
    intro e'; rw [ldist_comm' e e', kernel_symm W e' e]
  rw [tsum_congr this]
  exact hrow e

/-- The kernels of local terms with the bounds `c`, `C_j`, `C₂` are in one class. -/
theorem exists_class (hc : 0 < c) (Cj : ℕ → ℝ) (C₂ : ℝ) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    ∀ W : LocalTerms N c Cj, SecondDerivBounds W C₂ → InClass η (c / 2) W.kernel := by
  obtain ⟨K₂, hK₂, hw⟩ := exists_wnorm (N := N) hc
  set m := K₂ * max (Cj 2) 0 + 1
  have hm : 0 < m := by positivity
  have hC : 0 < max C₂ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set η := min 1 (min c (min (max C₂ 1)⁻¹ m⁻¹))
  have hη : 0 < η := lt_min one_pos (lt_min hc (lt_min (inv_pos.2 hC) (inv_pos.2 hm)))
  have hηc : η ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hηC : max C₂ 1 ≤ η⁻¹ := by
    have := inv_anti₀ hη ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [inv_inv] at this
  have hηm : m ≤ η⁻¹ := by
    have := inv_anti₀ hη ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [inv_inv] at this
  refine ⟨η, hη, min_le_left _ _, fun W hW => ⟨kernel_symm W, kernel_transInv W,
    (hw Cj W).trans (ENNReal.ofReal_le_ofReal (by linarith)), fun A => ⟨?_, ?_⟩⟩⟩
  · exact (mul_le_mul_of_nonneg_right hηc (curlSq_nonneg A)).trans (hW.1 A).1
  · exact (hW.1 A).2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hηC)
      (curlSq_nonneg A))

/-- `⟨D, M^Λ D⟩ ≥ c_M Σ |D_e|²` on the free links, uniformly in the family and the torus. -/
theorem exists_stepMat_lower {ε : ℝ} (K : Construction N ε) (hFl : Fluctuation.Stmt N ε K)
    (hc : 0 < c) (Cj : ℕ → ℝ) (C₂ : ℝ) : ∃ cM : ℝ, 0 < cM ∧
    ∀ W : LocalTerms N c Cj, SecondDerivBounds W C₂ → ∀ (Lc : ℕ+)
      (D : FreeT K.params.b (K.fineSide Lc) → Lie N),
      cM * ∑ e, ‖D e‖ ^ 2 ≤
        ∑ e, ∑ e', stepMatT K.params Lc (K.fineSide Lc) W.kernel e e' * inner ℝ (D e) (D e') := by
  obtain ⟨η, hη, hη1, hcl⟩ := exists_class (N := N) hc Cj C₂
  obtain ⟨cF, CF, -, hB⟩ := hFl η (c / 2) hη hη1 (half_pos hc)
  have hC : 0 < max CF 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(max CF 1)⁻¹, inv_pos.2 hC, fun W hW Lc D => ?_⟩
  have h6 := (hB W.kernel (hcl W hW)).2.2.2.2.2 Lc (K.fineSide Lc) rfl
  refine YMFlow.Lib.Misc.posDef_lower_inner h6.1 hC (fun x => ((h6.2.1 x).2).trans ?_) D
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

end YMFlow.Lib.Resolvent
