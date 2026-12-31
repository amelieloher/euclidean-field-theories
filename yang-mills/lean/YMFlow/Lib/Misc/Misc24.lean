module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Misc.Misc23
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series05

/-!
# YMFlow.Lib.Misc.Misc24

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Part0`
- `YMFlow.M2.Proofs.Covariant.CovInv`
- `YMFlow.M2.Proofs.Covariant.RAlg`
- `YMFlow.M2.Proofs.Covariant.Dom`
- `YMFlow.M2.Proofs.ThirdStep.Pull`
- `YMFlow.M2.Proofs.Covariant.Symbol`
- `YMFlow.M2.Proofs.Covariant.Moyal`
- `YMFlow.M2.Proofs.Covariant.Part2`
- `YMFlow.M2.Proofs.Covariant.InvK`
- `YMFlow.M2.Proofs.Covariant.Calc`
- `YMFlow.M2.Proofs.Covariant.TrI`
- `YMFlow.M2.Proofs.Covariant.Part1`
- `YMFlow.M2.Proofs.Covariant.Hol`
- `YMFlow.M2.Proofs.Covariant.TInv`
- `YMFlow.M2.Proofs.Covariant.RInv`
- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.ResolvU`
- `YMFlow.M2.Proofs.Covariant.One`
- `YMFlow.M2.Proofs.Covariant.SpecO`
- `YMFlow.M2.Proofs.Covariant.TrE`
- `YMFlow.M2.Proofs.Covariant.TrS`
- `YMFlow.M2.Proofs.Covariant.TrR`
- `YMFlow.M2.Proofs.Covariant.P4a`
- `YMFlow.M2.Proofs.Covariant.Conj`
- `YMFlow.M2.Proofs.Covariant.Holo`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem mul_assoc_real [Fintype ι'] [Fintype ι''] {O : TKernel ι ι'} {O' : TKernel ι' ι''}
    {O'' : TKernel ι'' κ} (hO : ∀ n, (O n).IsKernel) (hO' : ∀ n, (O' n).IsKernel)
    (hO'' : ∀ n, (O'' n).IsKernel) : (O.mul O').mul O'' = O.mul (O'.mul O'') ∧
      ∀ n, ((O.mul O') n).IsKernel := by
  have h1 : KBt O.toC := fun n => (KB_toC_iff _).1 (hO n)
  have h2 : KBt O'.toC := fun n => (KB_toC_iff _).1 (hO' n)
  have h3 : KBt O''.toC := fun n => (KB_toC_iff _).1 (hO'' n)
  have h12 : KBt (O.mul O').toC := by rw [toC_mul h1 h2]; exact KBt_cmul h1 h2
  have h23 : KBt (O'.mul O'').toC := by rw [toC_mul h2 h3]; exact KBt_cmul h2 h3
  refine ⟨toC_injective ?_, fun n => (KB_toC_iff _).2 (h12 n)⟩
  rw [toC_mul h12 h3, toC_mul h1 h23, toC_mul h1 h2, toC_mul h2 h3, cmul_assoc h1 h2 h3]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

theorem rmul_assoc {κ κ' κ'' κ''' : Type} [Fintype κ'] [Fintype κ''] {O : TKernel κ κ'}
    {O' : TKernel κ' κ''} {O'' : TKernel κ'' κ'''} (h1 : KBt O.toC) (h2 : KBt O'.toC) (h3 : KBt O''.toC) :
    (O.mul O').mul O'' = O.mul (O'.mul O'') :=
  (mul_assoc_real (fun n => (KB_toC_iff _).2 (h1 n)) (fun n => (KB_toC_iff _).2 (h2 n))
    (fun n => (KB_toC_iff _).2 (h3 n))).1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}

theorem rinv_unique [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {O : TKernel ι ι'}
    {B B' : TKernel ι' ι} (hO : KBt O.toC) (hB : KBt B.toC) (hB' : KBt B'.toC)
    (h1 : B.mul O = TKernel.one) (h2 : O.mul B' = TKernel.one) : B = B' :=
  calc B = B.mul TKernel.one := (rmul_one hB).symm
    _ = B.mul (O.mul B') := by rw [h2]
    _ = (B.mul O).mul B' := (rmul_assoc hB hO hB').symm
    _ = TKernel.one.mul B' := by rw [h1]
    _ = B' := rone_mul hB'

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory

/-- Kernels act on functions of polynomial growth (11:104). -/
theorem dom1 : ∀ (ι ι' : Type) (O : KernelM ι ι'), O.IsKernel → ∀ f : Pt ℤ → ι' → ℝ,
    (∃ (C : ℝ) (k : ℕ), ∀ y j, |f y j| ≤ C * (1 + pdist y 0 : ℝ) ^ k) →
      ∀ y i j, Summable fun y' => |O y y' i j * f y' j| := by
  intro ι ι' O hO f ⟨Cf, q, hf⟩ y i j
  obtain ⟨c, C, p, hc, hC, hb⟩ := (KB_toC_iff O).1 hO
  have hCf : 0 ≤ Cf := by
    by_contra hneg
    push Not at hneg
    have h1 := (abs_nonneg _).trans (hf y j)
    have h2 : Cf * (1 + (pdist y 0 : ℝ)) ^ q < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  have hs := (YMFlow.Lib.Series.summable_row hc q y).mul_left
    (C * (1 + (pdist y 0 : ℝ)) ^ p * (Cf * (1 + (pdist y 0 : ℝ)) ^ q))
  refine Summable.of_nonneg_of_le (fun u => abs_nonneg _) (fun u => ?_) hs
  have h1 := hb y u i j
  rw [norm_toC] at h1
  have hpow : (1 + (pdist u 0 : ℝ)) ^ q ≤ ((1 + (pdist y 0 : ℝ)) * (1 + pdist y u)) ^ q :=
    pow_le_pow_left₀ (by positivity) (YMFlow.Lib.Series.one_add_le_mul y u) q
  calc |O y u i j * f u j| = |O y u i j| * |f u j| := abs_mul _ _
    _ ≤ (C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y u))) *
        (Cf * ((1 + (pdist y 0 : ℝ)) * (1 + pdist y u)) ^ q) :=
      mul_le_mul h1 ((hf u j).trans (mul_le_mul_of_nonneg_left hpow hCf)) (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Real compositions converge absolutely (11:106). -/
theorem dom2 : ∀ (ι ι' ι'' : Type) (O : KernelM ι ι') (O' : KernelM ι' ι''), O.IsKernel → O'.IsKernel →
    ∀ y y'' i j k, Summable fun y' => |O y y' i j * O' y' y'' j k| := by
  intro ι ι' ι'' O O' hO hO' y y'' i j k
  refine (comp_summable_norm ((KB_toC_iff O).1 hO) ((KB_toC_iff O').1 hO') y y'' i j k).congr
    fun u => ?_
  rw [norm_mul, norm_toC, norm_toC, abs_mul]

/-- Complex compositions converge absolutely and are kernels (11:106). -/
theorem dom3 : ∀ (ι ι' ι'' : Type) [Fintype ι'] (O : KernelC ι ι') (O' : KernelC ι' ι''), M2.IsKernelC O →
    M2.IsKernelC O' → (∀ y y'' i j k, Summable fun y' => ‖O y y' i j * O' y' y'' j k‖) ∧
      M2.IsKernelC (O.comp O') := by
  intro ι ι' ι'' _ O O' hO hO'
  exact ⟨fun y y'' i j k => comp_summable_norm (KB_of_isKernelC hO) (KB_of_isKernelC hO') y y'' i j k,
    isKernelC_of_KB (KB_comp (KB_of_isKernelC hO) (KB_of_isKernelC hO'))⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- `Σ_fs Π_s|J(f_s,E_s)| |d(fs)| ≤ C_J^{l'} Σ_f |J(f,e)|(1+|f-be|)^D ‖d‖_{f,D}` (copied from x.pullback,
`abs_le`). -/
theorem abs_le {J : Kern} {CJ : ℝ} (hJ0 : ∀ f e, |J f e| ≤ CJ) (b : ℕ) {D : ℝ} (hD : 0 ≤ D)
    {l' : ℕ} (d : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ) (e : Link ℤ)
    (es : Fin l' → Link ℤ) :
    ∑' fs : Fin (l' + 1) → Link ℤ,
        ENNReal.ofReal (∏ s, |J (fs s) ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)|) *
          coordDerivMax (N := N) (d fs) ≤
      ENNReal.ofReal CJ ^ l' * ∑' f0 : Link ℤ,
        ENNReal.ofReal (|J f0 e| * (1 + (pdist f0.1 (coarseZ b e.1) : ℝ)) ^ D) * YMFlow.M2.coefRowNorm d f0 D := by
  rw [YMFlow.Lib.Series.tsum_cons, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f0 => ?_
  unfold YMFlow.M2.coefRowNorm
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun fs => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun s _ => abs_nonneg _)]
  have h1 : ∏ s, ENNReal.ofReal |J (fs s) (es s)| ≤ ENNReal.ofReal CJ ^ l' := by
    calc ∏ s, ENNReal.ofReal |J (fs s) (es s)| ≤ ∏ _s : Fin l', ENNReal.ofReal CJ :=
          Finset.prod_le_prod' fun s _ => ENNReal.ofReal_le_ofReal (hJ0 _ _)
      _ = _ := by simp
  have h2 : ENNReal.ofReal |J f0 e| ≤
      ENNReal.ofReal (|J f0 e| * (1 + (pdist f0.1 (coarseZ b e.1) : ℝ)) ^ D) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
        (pdist f0.1 (coarseZ b e.1) : ℝ))]) hD))
  have h3 : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ))]) hD)
  set T := coordDerivMax (N := N) (d (Fin.cons f0 fs))
  calc (ENNReal.ofReal |J f0 e| * ∏ s, ENNReal.ofReal |J (fs s) (es s)|) * T
      ≤ ENNReal.ofReal (|J f0 e| * (1 + (pdist f0.1 (coarseZ b e.1) : ℝ)) ^ D) *
          ENNReal.ofReal CJ ^ l' * (ENNReal.ofReal
            ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) * T) :=
        mul_le_mul' (mul_le_mul' h2 h1) (le_mul_of_one_le_left' h3)
    _ = _ := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε}

/-- (e.pullback) for coefficient functions of degree 3. -/
theorem pull_le (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K) {D : ℝ} (hD : 0 ≤ D) {CJ : ℝ}
    (hJ0 : ∀ m f e, |Jseq K.params m f e| ≤ CJ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (e : Link ℤ),
      YMFlow.M2.coefRowNorm (l' := 2) (YMFlow.Lib.OneStep.pullC (Jseq K.params m) d) e D ≤
        ENNReal.ofReal C * ∑' f : Link ℤ,
          ENNReal.ofReal (|Jseq K.params m f e| * (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) *
            YMFlow.M2.coefRowNorm (l' := 2) d f D := by
  obtain ⟨C, hC, h⟩ := hP D hD 2 (by norm_num)
  refine ⟨C, hC, fun m d e => ?_⟩
  obtain ⟨h1, -, -⟩ := h m (YMFlow.Lib.OneStep.formOf d) e
  have hrw : ∀ f, (YMFlow.Lib.OneStep.formOf d).rowNorm f D = YMFlow.M2.coefRowNorm (l' := 2) d f D := fun f => YMFlow.Lib.OneStep.rowNorm_formOf d f D
  simp only [hrw] at h1
  by_cases hS : (∑' f : Link ℤ,
      ENNReal.ofReal (|Jseq K.params m f e| * (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) *
        YMFlow.M2.coefRowNorm (l' := 2) d f D) = ⊤
  · rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hs : ∀ es : Fin 2 → Link ℤ, Summable fun fs : Fin 3 → Link ℤ =>
      (∏ s, Jseq K.params m (fs s) ((Fin.cons e es : Fin 3 → Link ℤ) s)) • YMFlow.Lib.OneStep.formOf d fs := fun es =>
    YMFlow.Lib.OneStep.summable_pull_family _ d _ (YMFlow.Lib.Gaussian.summable_coef d _ (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hS)
      (abs_le (hJ0 m) K.b hD d e es)))
  have heq : ∀ es : Fin 2 → Link ℤ,
      coordDerivMax (YMFlow.Lib.OneStep.pullC (Jseq K.params m) d (Fin.cons e es : Fin 3 → Link ℤ)) =
        coordDerivMax (fun Xs => YMFlow.M2.formPullK (Jseq K.params m) (YMFlow.Lib.OneStep.formOf d)
          (Fin.cons e es : Fin 3 → Link ℤ) Xs) := fun es =>
    YMFlow.Lib.Gaussian.coordDerivMax_congr fun β => (YMFlow.Lib.OneStep.formPullK_bas _ d _ (hs es) β).symm
  have h2 : YMFlow.M2.coefRowNorm (l' := 2) (YMFlow.Lib.OneStep.pullC (Jseq K.params m) d) e D =
      (YMFlow.M2.formPullK (Jseq K.params m) (YMFlow.Lib.OneStep.formOf d)).rowNorm e D := by
    unfold YMFlow.M2.coefRowNorm Form.rowNorm
    exact tsum_congr fun es => by rw [heq es]
  exact h2.trans_le h1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem conv_bound {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ u z i l k, ‖a u i l * b (z - u) l k‖ ≤
      C * Real.exp (-(m / 2 * pdist z 0)) * Real.exp (-(m / 2 * pdist u 0)) := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := ha
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := hb
  set m := min c1 c2
  have hm : 0 < m := lt_min hc1 hc2
  refine ⟨m, C1 * C2, hm, by positivity, fun u z i l k => ?_⟩
  rw [norm_mul]
  have e1 := (h1 u i l).trans (mul_le_mul_of_nonneg_left (exp_mono (min_le_left c1 c2)
    (YMFlow.Lib.Series.pdist_nonneg' u 0)) hC1)
  have e2 := (h2 (z - u) l k).trans (mul_le_mul_of_nonneg_left (exp_mono (min_le_right c1 c2)
    (YMFlow.Lib.Series.pdist_nonneg' (z - u) 0)) hC2)
  have e3 := YMFlow.Lib.Series.conv_le hm 0 u z
  rw [YMFlow.Lib.LatticeSym.pdist_comm' 0 u, YMFlow.Lib.Series.pdist_eq_sub u z, YMFlow.Lib.LatticeSym.pdist_comm' 0 z] at e3
  calc ‖a u i l‖ * ‖b (z - u) l k‖ ≤ (C1 * Real.exp (-(m * pdist u 0))) *
        (C2 * Real.exp (-(m * pdist (z - u) 0))) := mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = C1 * C2 * (Real.exp (-(m * pdist u 0)) * Real.exp (-(m * pdist (z - u) 0))) := by ring
    _ ≤ C1 * C2 * (Real.exp (-(m / 2 * pdist z 0)) * Real.exp (-(m / 2 * pdist u 0))) := by
        gcongr
    _ = _ := by ring

theorem conv_summable_norm {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a)
    (hb : YMFlow.Lib.Series.ED b) (z : Pt ℤ) (i : ι) (l : ι') (k : ι'') :
    Summable fun u => ‖a u i l * b (z - u) l k‖ := by
  obtain ⟨m, C, hm, hC, hb1⟩ := conv_bound ha hb
  exact Summable.of_nonneg_of_le (fun u => norm_nonneg _) (fun u => hb1 u z i l k)
    ((YMFlow.Lib.Series.summable_exp_pt (a := m / 2) (by positivity)).mul_left _)

theorem conv_summable [Fintype ι'] {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a)
    (hb : YMFlow.Lib.Series.ED b) (z : Pt ℤ) : Summable fun u => a u * b (z - u) :=
  Pi.summable.2 fun i => Pi.summable.2 fun k => by
    simp only [Matrix.mul_apply]
    exact summable_sum fun l _ => (conv_summable_norm ha hb z i l k).of_norm

theorem conv_apply [Fintype ι'] {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a)
    (hb : YMFlow.Lib.Series.ED b) (z : Pt ℤ) (i : ι) (k : ι'') :
    conv a b z i k = ∑ l, ∑' u, a u i l * b (z - u) l k := by
  simp only [YMFlow.Lib.Misc.conv]
  rw [mat_tsum_apply (conv_summable ha hb z)]
  simp only [Matrix.mul_apply]
  exact Summable.tsum_finsetSum fun l _ => (conv_summable_norm ha hb z i l k).of_norm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem tsum_cons {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b)
    (c : ℂ) (z : Pt ℤ) {F : Pt ℤ → Matrix ι ι'' ℂ} (hF : Summable F) :
    ∑' u, (c • (a u * b (z - u)) + F u) = c • conv a b z + ∑' u, F u := by
  rw [((conv_summable ha hb z).const_smul c).tsum_add hF, Summable.tsum_const_smul c
    (conv_summable ha hb z)]
  rfl

theorem tsum_one {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b)
    (c : ℂ) (z : Pt ℤ) : ∑' u, c • (a u * b (z - u)) = c • conv a b z :=
  Summable.tsum_const_smul c (conv_summable ha hb z)

theorem summable_cons {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b)
    (c : ℂ) (z : Pt ℤ) {F : Pt ℤ → Matrix ι ι'' ℂ} (hF : Summable F) :
    Summable fun u => c • (a u * b (z - u)) + F u :=
  ((conv_summable ha hb z).const_smul c).add hF

theorem summable_one {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b)
    (c : ℂ) (z : Pt ℤ) : Summable fun u => c • (a u * b (z - u)) :=
  (conv_summable ha hb z).const_smul c

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ} {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
  {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ}

omit [Fintype ι''] in
theorem ed (h : IsCovC A A' K Kz) (n : Fin 3) : YMFlow.Lib.Series.ED fun z => Kz z n := by
  obtain ⟨c, C, hc, hC, hb⟩ := h.2.1
  exact ⟨c, C, hc, hC, fun z i j => hb z n i j⟩

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ} {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
  {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ}

theorem coef0 (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) :
    (fun z => kz0 A (M2.cmul K L) z 0) =
      fun z => (1 : ℂ) • conv (fun u => Kz u 0) (fun u => Lz u 0) z := by
  funext z
  rw [kz0_cmul hK hL, tsum_congr fun u => expand0 (A := A) (Kz u) (Lz (z - u)) u (z - u)]
  exact tsum_one (hK.ed 0) (hL.ed 0) 1 z

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

/-- The diagonal of a product as the coefficient at `0` of convolutions. -/
theorem trace_mul_eq {O : TKernel ι ι'} {O' : TKernel ι' ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Oz' : Pt ℤ → Fin 3 → Matrix ι' ι ℝ} (h : O.IsCovariantWith adE adE' Oz)
    (h' : O'.IsCovariantWith adE' adE Oz') (n : Fin 3) :
    (((O.mul O').Tr n : ℝ) : ℂ) = ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then
      (conv (fun u => cC (Oz u a)) (fun u => cC (Oz' u b)) 0).trace else 0 := by
  have hK := cov_toC h
  have hL := cov_toC h'
  rw [TKernel.Tr, trace_cC]
  have e1 : cC ((O.mul O') n 0 0) = M2.cmul O.toC O'.toC n 0 0 := by
    rw [← toC_mul (kbt_of_cov h) (kbt_of_cov h')]; rfl
  rw [e1, cmul_diag hK hL]
  simp only [← tprod_eq]
  rw [tsum_ite3 (fun a b => (a : ℕ) + b = n) (fun a b u => cC (Oz u a) * cC (Oz' (-u) b))
    fun a b => by simpa using conv_summable (hK.ed a) (hL.ed b) 0]
  simp only [Matrix.trace_sum, apply_ite Matrix.trace, Matrix.trace_zero, conv, zero_sub]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

theorem KB_of_TI {O : KernelC ι ι'} (h : TI O) (ha : YMFlow.Lib.Series.ED fun z => O 0 z) : KB O := by
  obtain ⟨c, C, hc, hC, hb⟩ := ha
  refine ⟨c, C, 0, hc, hC, fun y y' i j => ?_⟩
  rw [h.apply, pow_zero, mul_one, YMFlow.Lib.Series.pdist_eq_sub y y']
  exact hb _ i j

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov in
omit [DecidableEq ι] in
theorem ed_row : YMFlow.Lib.Series.ED fun w => O.toC 0 0 w := by
  rw [(cov_toC hcov).row0]; exact (cov_toC hcov).ed 0

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]

/-- **Cyclicity** of the trace of products of covariant complex `t`-kernels. -/
theorem trace_cmul_comm {ι' : Type} [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
    {X : TKernelC ι ι'} {Y : TKernelC ι' ι} {Xz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ}
    {Yz : Pt ℤ → Fin 3 → Matrix ι' ι ℂ} (hX : IsCovC A A' X Xz) (hY : IsCovC A' A Y Yz) (n : Fin 3) :
    (M2.cmul X Y n 0 0).trace = (M2.cmul Y X n 0 0).trace := by
  rw [cmul_diag hX hY, cmul_diag hY hX]
  simp only [← tprod_eq]
  rw [tsum_ite3 (fun a b => (a : ℕ) + b = n) (fun a b u => Xz u a * Yz (-u) b)
    fun a b => by simpa using conv_summable (hX.ed a) (hY.ed b) 0,
    tsum_ite3 (fun a b => (a : ℕ) + b = n) (fun a b u => Yz u a * Xz (-u) b)
    fun a b => by simpa using conv_summable (hY.ed a) (hX.ed b) 0]
  simp only [Matrix.trace_sum, apply_ite Matrix.trace, Matrix.trace_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm (b : ℕ)]
  split_ifs
  · have h1 : Summable fun u => Xz u b * Yz (-u) a := by simpa using conv_summable (hX.ed b) (hY.ed a) 0
    have h2 : Summable fun u => Yz u a * Xz (-u) b := by simpa using conv_summable (hY.ed a) (hX.ed b) 0
    rw [trace_tsum h1, trace_tsum h2, ← (Equiv.neg (Pt ℤ)).tsum_eq]
    refine tsum_congr fun u => ?_
    simp only [Equiv.neg_apply, neg_neg]
    exact Matrix.trace_mul_comm _ _
  · rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem sym_smul (c : ℂ) (a : Pt ℤ → Matrix ι ι' ℂ) (k : Dir → ℝ) : YMFlow.Lib.Series.sym (c • a) k = c • YMFlow.Lib.Series.sym a k := by
  ext i j
  simp only [YMFlow.Lib.Series.sym, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem tSymbol_eq (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (n : Fin 3) :
    tSymbol Oz n = YMFlow.Lib.Series.sym (fun z => cC (Oz z n)) := rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

theorem hol_realK (a : Pt ℤ → Matrix ι ι' ℂ) (k : Dir → ℝ) : hol a (realK k) = YMFlow.Lib.Series.sym a k := by
  ext i j; simp only [hol, realK_ewave]; rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι]

theorem invTI_apply (O : KernelC ι ι) (y y' : Pt ℤ) :
    KernelC.invTI O y y' = icoef (YMFlow.Lib.Series.sym fun z => O 0 z) (y' - y) := rfl

theorem TI_invTI (O : KernelC ι ι) : TI (KernelC.invTI O) := by
  intro y z; simp [invTI_apply]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The hypotheses on `𝒪` for the Neumann series. -/
structure InvHyp (O : TKernelC ι ι) : Prop where
  ti : TI (O 0)
  ed : YMFlow.Lib.Series.ED fun z => O 0 0 z
  unit : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => O 0 0 z) k)
  kb : KBt O

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.IsCovC

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι]

theorem invHyp {A : Matrix ι ι ℂ} {K : TKernelC ι ι} {Kz : Pt ℤ → Fin 3 → Matrix ι ι ℂ}
    (h : IsCovC A A K Kz) (hu : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => Kz z 0) k)) : InvHyp K := by
  have e : (fun z => K 0 0 z) = fun z => Kz z 0 := by
    funext z; have := h.k0 0 z; rwa [zero_add] at this
  refine ⟨fun y z => ?_, ?_, ?_, h.kbt⟩
  · rw [h.k0, ← h.k0 0 z, zero_add]
  · rw [e]; exact h.ed 0
  · rw [e]; exact hu

end YMFlow.Lib.Misc.IsCovC

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}

omit [Fintype ι] [Fintype ι'] in
theorem sym_oneZ [DecidableEq ι] (k : Dir → ℝ) : YMFlow.Lib.Series.sym (fun w => (oneZ (ι := ι)) w 0) k = 1 := by
  ext i j
  simp only [YMFlow.Lib.Series.sym, oneZ, and_true]
  rw [tsum_eq_single 0 fun w hw => by simp [hw]]
  simp [YMFlow.Lib.OneStep.ewave_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- `z - Q̂_0(k)` is invertible for every `k`. -/
def Good (Q : TKernelC ι ι) (z : ℂ) : Prop :=
  ∀ k, IsUnit (z • (1 : Matrix ι ι ℂ) - YMFlow.Lib.Series.sym (fun w => Q 0 0 w) k)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem sym_neg_fun {ι' : Type} (a : Pt ℤ → Matrix ι ι' ℂ) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun w => -a w) k = -YMFlow.Lib.Series.sym a k := by
  have : (fun w => -a w) = (-1 : ℂ) • a := by funext w; simp
  rw [this, sym_smul]; simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem sym_delta (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun z : Pt ℤ => if z = 0 then (1 : Matrix ι ι ℂ) else 0) k = 1 := by
  ext i j
  simp only [YMFlow.Lib.Series.sym]
  rw [tsum_eq_single 0 fun w hw => by simp [hw]]
  simp [YMFlow.Lib.OneStep.ewave_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℂ} {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

theorem res_row (Q : TKernelC ι ι) (z : ℂ) (w : Pt ℤ) :
    res Q z 0 0 w = icoef (YMFlow.Lib.Series.sym fun w => (z • TKernelC.one - Q : TKernelC ι ι) 0 0 w) w := by
  simp only [res, inv_0, invTI_apply, sub_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The symbol is `2π`-periodic: every value is taken on `kbox`. -/
theorem sym_period_box {ι' : Type} (a : Pt ℤ → Matrix ι ι' ℂ) (k : Dir → ℝ) :
    ∃ k' ∈ kbox, YMFlow.Lib.Series.sym a k' = YMFlow.Lib.Series.sym a k := by
  obtain ⟨m, hm⟩ := exists_period (realK k)
  refine ⟨fun α => k α + 2 * Real.pi * m α, ⟨fun α => ?_, fun α => ?_⟩, ?_⟩
  · have := (hm α).1; simpa [realK] using this
  · have := (hm α).2; simpa [realK] using this
  · rw [← hol_realK, ← hol_realK]
    have e : realK (fun α => k α + 2 * Real.pi * m α) = fun α => realK k α + 2 * Real.pi * (m α : ℂ) := by
      funext α; simp [realK]
    rw [e, hol_period]

/-- The symbol `𝒪̂_0(k)` of a real `t`-kernel, read on the row `y = 0`. -/
abbrev msym (O : TKernel ι ι) (k : Dir → ℝ) : Matrix ι ι ℂ := YMFlow.Lib.Series.sym (fun w => O.toC 0 0 w) k

omit [Fintype ι] [DecidableEq ι] in
theorem symbol0_eq (O : TKernel ι ι) (k : Dir → ℝ) : (O.toC 0).symbol0 k = msym O k := rfl

omit [DecidableEq ι] in
theorem msym_eq {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) (k : Dir → ℝ) : msym O k = tSymbol Oz 0 k := by
  rw [tSymbol_eq, msym, (cov_toC h).row0]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
omit [DecidableEq ι] in
theorem pd_msym : ∀ k, (msym O k).PosDef := fun k => by rw [msym_eq hcov]; exact hpd' k

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {J : Set ℝ} {θ0 : ℝ}
  {Q : ℝ → TKernelC ι ι} {Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ} {Q' : TKernelC ι ι} {V : Set ℂ}
  {c0 C0 : ℝ} {p0 : ℕ}

/-- The hypotheses on a family on a compact set `J`, at `θ₀ ∈ J`. -/
structure Fam (A : Matrix ι ι ℂ) (J : Set ℝ) (θ0 : ℝ) (Q : ℝ → TKernelC ι ι)
    (Qz : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℂ) (Q' : TKernelC ι ι) (V : Set ℂ) (c0 C0 : ℝ) (p0 : ℕ) : Prop where
  cpt : IsCompact J
  mem : θ0 ∈ J
  cov : ∀ s ∈ J, IsCovC A A (Q s) (Qz s)
  c0pos : 0 < c0
  C0nn : 0 ≤ C0
  bd : ∀ s ∈ J, KBqt c0 C0 p0 (Q s)
  bdD : ∀ s ∈ J, s ≠ θ0 → KBqt c0 C0 p0 (dq Q θ0 s)
  bd' : KBqt c0 C0 p0 Q'
  der : ∀ n y y' i j, Tendsto (fun s => dq Q θ0 s n y y' i j) (𝓝[J \ {θ0}] θ0) (𝓝 (Q' n y y' i j))
  cont : ∀ w i j, ContinuousOn (fun s => Q s 0 0 w i j) J
  opn : IsOpen V
  good : ∀ s ∈ J, ∀ z ∈ V, Good (Q s) z

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
theorem invHyp_toC : InvHyp O.toC :=
  (cov_toC hcov).invHyp fun k => (hpd' k).isUnit

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem sym_contOn {s : Set ℝ} {a : ℝ → Pt ℤ → Matrix ι ι ℂ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ p ∈ s, ∀ w i j, ‖a p w i j‖ ≤ C * Real.exp (-(c * pdist w 0)))
    (hca : ∀ w i j, ContinuousOn (fun p => a p w i j) s) (i j : ι) :
    ContinuousOn (fun q : ℝ × (Dir → ℝ) => YMFlow.Lib.Series.sym (a q.1) q.2 i j) (s ×ˢ univ) := by
  simp only [YMFlow.Lib.Series.sym]
  refine continuousOn_tsum (u := fun w => C * Real.exp (-(c * pdist w 0))) (fun w => ?_)
    ((YMFlow.Lib.Series.summable_exp_pt (a := c) hc).mul_left C) fun w q hq => ?_
  · exact ((hca w i j).comp continuous_fst.continuousOn fun q hq => hq.1).mul
      ((YMFlow.Lib.Misc.continuous_wave w).comp continuous_snd).continuousOn
  · rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one]; exact hb q.1 hq.1 w i j

omit [DecidableEq ι] in
/-- A bound on `J × kbox` of a continuous periodic function of the symbol bounds it everywhere. -/
theorem frob_unif {J : Set ℝ} (hJ : IsCompact J) {a : ℝ → Pt ℤ → Matrix ι ι ℂ} {g : Matrix ι ι ℂ → Matrix ι ι ℂ}
    (hg : ∀ i j, ContinuousOn (fun q : ℝ × (Dir → ℝ) => g (YMFlow.Lib.Series.sym (a q.1) q.2) i j) (J ×ˢ univ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ J, ∀ k, frobC (g (YMFlow.Lib.Series.sym (a s) k)) ≤ B := by
  obtain ⟨B, hB⟩ := (hJ.prod (isCompact_Icc (a := fun _ : Dir => -Real.pi) (b := fun _ => Real.pi))).exists_bound_of_continuousOn
    ((frobC_contOn hg).mono fun q hq => ⟨hq.1, mem_univ _⟩)
  refine ⟨max B 1, by positivity, fun s hs k => ?_⟩
  obtain ⟨k', hk', e⟩ := sym_period_box (a s) k
  rw [← e]
  exact (Real.le_norm_self _).trans ((hB (s, k') ⟨hs, hk'⟩).trans (le_max_left _ _))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O O' : ℝ → TKernel ι ι} {Oz Oz' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  {a b θ0 c C : ℝ}

/-- The hypotheses of the slope engine for a real family on `[a,b]`. -/
theorem fam_of {L H : ℝ} (hθ : θ0 ∈ Icc a b) (hc : 0 < c) (hC : 0 ≤ C)
    (hcov : ∀ s ∈ Icc a b, (O s).IsCovariantWith adE adE (Oz s) ∧ (O' s).IsCovariantWith adE adE (Oz' s))
    (hb : ∀ s ∈ Icc a b, ∀ z n i j, |Oz s z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧
      |Oz' s z n i j| ≤ C * Real.exp (-(c * pdist z 0)))
    (hd : ∀ s ∈ Icc a b, ∀ n y y' i j,
      HasDerivWithinAt (fun s => O s n y y' i j) (O' s n y y' i j) (Icc a b) s)
    (hgood : ∀ s ∈ Icc a b, ∀ z ∈ goodR L H, Good (O s).toC z) :
    Fam (cC adE) (Icc a b) θ0 (fun s => (O s).toC) (fun s z n => cC (Oz s z n)) (O' θ0).toC (goodR L H)
      (c / 2) (cst adE c C) 2 where
  cpt := isCompact_Icc
  mem := hθ
  cov s hs := cov_toC (hcov s hs).1
  c0pos := half_pos hc
  C0nn := cst_nonneg adE hc hC
  bd s hs := kbqt_real (hcov s hs).1 hc hC fun z n i j => (hb s hs z n i j).1
  bdD _ hs hne := dq_bound hθ hc hC (fun s hs => (hcov s hs).2) (fun s hs z n i j => (hb s hs z n i j).2) hd
    hs hne
  bd' := kbqt_real (hcov θ0 hθ).2 hc hC fun z n i j => (hb θ0 hθ z n i j).2
  der := dq_tendsto hθ hd
  cont w i j := continuous_ofReal.comp_continuousOn fun s hs => (hd s hs 0 0 w i j).continuousWithinAt
  opn := isOpen_goodR L H
  good := hgood

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}

theorem tSymbol_oneZr [DecidableEq ι] (k : Dir → ℝ) : tSymbol (oneZr (ι := ι)) 0 k = 1 := by
  rw [tSymbol_eq]
  simp only [cC_oneZr]
  exact sym_oneZ k

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem one_pos_cov : M2.IsPosCov (0 : Matrix ι ι ℝ) (TKernel.one : TKernel ι ι) :=
  ⟨oneZr, cov_one 0, adj_one, fun k => by rw [tSymbol_oneZr]; exact Matrix.PosDef.one⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem sym_add {a b : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (a + b) k = YMFlow.Lib.Series.sym a k + YMFlow.Lib.Series.sym b k := by
  ext i j
  simp only [YMFlow.Lib.Series.sym, Pi.add_apply, Matrix.add_apply, add_mul]
  exact (ha.summable k i j).of_norm.tsum_add (hb.summable k i j).of_norm

theorem sym_mul_left [Fintype ι] {a : Pt ℤ → Matrix ι ι' ℂ} (A : Matrix ι ι ℂ) (ha : YMFlow.Lib.Series.ED a)
    (k : Dir → ℝ) : YMFlow.Lib.Series.sym (fun z => A * a z) k = A * YMFlow.Lib.Series.sym a k := by
  ext i j
  simp only [YMFlow.Lib.Series.sym, Matrix.mul_apply, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun l _ => ?_]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← tsum_mul_left]; congr 1; funext z; ring
  · exact ((ha.summable k l j).of_norm.mul_left (A i l)).congr fun z => by ring

/-- Convolutions go to products. -/
theorem sym_conv [Fintype ι'] {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a)
    (hb : YMFlow.Lib.Series.ED b) (k : Dir → ℝ) : YMFlow.Lib.Series.sym (conv a b) k = YMFlow.Lib.Series.sym a k * YMFlow.Lib.Series.sym b k := by
  ext i j
  simp only [YMFlow.Lib.Series.sym, Matrix.mul_apply]
  let G : ι' → Pt ℤ × Pt ℤ → ℂ := fun l p => a p.1 i l * ewave k p.1 * (b p.2 l j * ewave k p.2)
  have hG : ∀ l, Summable (G l) := fun l =>
    summable_mul_of_summable_norm (f := fun u => a u i l * ewave k u) (g := fun v => b v l j * ewave k v)
      (ha.summable k i l) (hb.summable k l j)
  have hH : ∀ l, Summable (G l ∘ eShear) := fun l => eShear.summable_iff.2 (hG l)
  have eH : ∀ l z u, (G l ∘ eShear) (z, u) = a u i l * b (z - u) l j * ewave k z := by
    intro l z u
    simp only [Function.comp, eShear_apply, G]
    rw [show z = u + (z - u) by abel, YMFlow.Lib.Misc.ewave_add']
    simp only [add_sub_cancel_left]
    ring
  have hR : ∀ l, (∑' u, a u i l * ewave k u) * (∑' v, b v l j * ewave k v) =
      ∑' z, ∑' u, (G l ∘ eShear) (z, u) := by
    intro l
    rw [tsum_mul_tsum_of_summable_norm (ha.summable k i l) (hb.summable k l j)]
    change ∑' p, G l p = _
    rw [← eShear.tsum_eq (G l)]
    change ∑' c, (G l ∘ eShear) c = _
    rw [(hH l).tsum_prod]
  simp_rw [hR, eH]
  have hL : ∀ z, conv a b z i j * ewave k z = ∑ l, ∑' u, a u i l * b (z - u) l j * ewave k z := by
    intro z
    rw [conv_apply ha hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tsum_mul_right]
  simp_rw [hL]
  refine Summable.tsum_finsetSum fun l _ => ?_
  exact (hH l).prod.congr fun z => tsum_congr fun u => eH l z u

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem sym_one {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b)
    (c : ℂ) (k : Dir → ℝ) : YMFlow.Lib.Series.sym (fun z => c • conv a b z) k = c • (YMFlow.Lib.Series.sym a k * YMFlow.Lib.Series.sym b k) := by
  rw [show (fun z => c • conv a b z) = c • conv a b from rfl, sym_smul, sym_conv ha hb]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ} {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
  {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ}

theorem sym_coef0 (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun z => kz0 A (M2.cmul K L) z 0) k =
      YMFlow.Lib.Series.sym (fun u => Kz u 0) k * YMFlow.Lib.Series.sym (fun u => Lz u 0) k := by
  rw [coef0 hK hL, sym_one (hK.ed 0) (hL.ed 0), one_smul]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

omit [Fintype ι] in
theorem tSymbol_lin {Xz Yz : Pt ℤ → Fin 3 → Matrix ι' ι' ℝ} {X Y : TKernel ι' ι'}
    (hX : X.IsCovariantWith adE' adE' Xz) (hY : Y.IsCovariantWith adE' adE' Yz) (r : ℝ) (n : Fin 3)
    (k : Dir → ℝ) :
    tSymbol (fun z n => Xz z n + r • Yz z n) n k = tSymbol Xz n k + (r : ℂ) • tSymbol Yz n k := by
  ext i j
  have s1 : Summable fun z => ((Xz z n i j : ℝ) : ℂ) * ewave k z := (((cov_toC hX).ed n).summable k i j).of_norm
  have s2 : Summable fun z => ((Yz z n i j : ℝ) : ℂ) * ewave k z := (((cov_toC hY).ed n).summable k i j).of_norm
  simp only [tSymbol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left, ← s1.tsum_add (s2.mul_left (r : ℂ))]
  refine tsum_congr fun z => ?_
  push_cast; ring

omit [Fintype ι] in
theorem tSymbol_sub {Xz Yz : Pt ℤ → Fin 3 → Matrix ι' ι' ℝ} {X Y : TKernel ι' ι'}
    (hX : X.IsCovariantWith adE' adE' Xz) (hY : Y.IsCovariantWith adE' adE' Yz) (n : Fin 3)
    (k : Dir → ℝ) :
    tSymbol (fun z n => Xz z n - Yz z n) n k = tSymbol Xz n k - tSymbol Yz n k := by
  ext i j
  have s1 : Summable fun z => ((Xz z n i j : ℝ) : ℂ) * ewave k z := (((cov_toC hX).ed n).summable k i j).of_norm
  have s2 : Summable fun z => ((Yz z n i j : ℝ) : ℂ) * ewave k z := (((cov_toC hY).ed n).summable k i j).of_norm
  simp only [tSymbol, Matrix.sub_apply]
  rw [← s1.tsum_sub s2]
  refine tsum_congr fun z => ?_
  push_cast; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
variable [DecidableEq ι']

omit [Fintype ι] in
theorem pos_path {Z : TKernel ι' ι'} (hZ : M2.IsPosCov adE' Z) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (TKernel.one + θ • (Z - TKernel.one)).adj = TKernel.one + θ • (Z - TKernel.one) ∧
      ∀ Oz, (TKernel.one + θ • (Z - TKernel.one)).IsCovariantWith adE' adE' Oz →
        ∀ k, (tSymbol Oz 0 k).PosDef := by
  obtain ⟨Zz, hZc, hZa, hZp⟩ := hZ
  refine ⟨by rw [YMFlow.Lib.SUChart.adj_add, adj_smul, adj_sub, adj_one, hZa], fun Oz hO k => ?_⟩
  have hW := cov_sub hZc (cov_one adE')
  have hE := coef_unique hO (cov_add (cov_one adE') (cov_smul θ hW))
  rw [hE, tSymbol_lin (cov_one adE') hW θ 0 k, tSymbol_sub hZc (cov_one adE') 0 k]
  simp only [tSymbol_oneZr]
  rcases eq_or_lt_of_le hθ.2 with h1 | h1
  · subst h1; simpa using hZp k
  · have e : (1 : Matrix ι' ι' ℂ) + (θ : ℂ) • (tSymbol Zz 0 k - 1) =
        ((1 - θ : ℝ) : ℂ) • 1 + (θ : ℂ) • tSymbol Zz 0 k := by
      push_cast; module
    rw [e]
    exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.2 (by linarith))).add_posSemidef
      ((hZp k).posSemidef.smul (Complex.zero_le_real.2 hθ.1))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type}

/-- The holomorphic extension (11:110). -/
theorem holo_ext {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) : ∃ s : ℝ, 0 < s ∧ ∀ i l,
    DifferentiableOn ℂ (fun k => ∑' z, a z i l * Complex.exp (nz z k)) (stripS s) := by
  obtain ⟨c, C, hc, hC, hb⟩ := ha
  refine ⟨c / 8, by positivity, fun i l k hk => ?_⟩
  have hu := (YMFlow.Lib.Series.summable_pow_exp (c := c / 2) (by positivity) 1).mul_left (4 * C)
  have hD := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_stripS _) (YMFlow.Lib.Misc.convex_strip _).isPreconnected
    (f := fun z k => a z i l * Complex.exp (nz z k))
    (f' := fun z k => a z i l • (Complex.exp (nz z k) • nz z))
    (fun z k _ => ((nz z).hasFDerivAt.cexp).const_mul (a z i l))
    (fun z k hk => ?_) (zero_mem_stripS (by positivity)) ?_ hk
  · exact hD.differentiableAt.differentiableWithinAt
  · have hd : (0 : ℝ) ≤ pdist z 0 := by positivity
    rw [norm_smul, norm_smul, Complex.norm_exp]
    have e1 := re_nz_le z k (s := c / 8) (by positivity) fun j => (hk j).le
    have e2 := norm_nz_le z
    calc ‖a z i l‖ * (Real.exp (nz z k).re * ‖nz z‖)
        ≤ (C * Real.exp (-(c * pdist z 0))) * (Real.exp (4 * (c / 8) * pdist z 0) * (4 * pdist z 0)) := by
          gcongr
          exact hb z i l
      _ = 4 * C * (pdist z 0 * Real.exp (-(c / 2 * pdist z 0))) := by
          rw [show 4 * C * (pdist z 0 * Real.exp (-(c / 2 * pdist z 0))) =
            4 * C * pdist z 0 * Real.exp (-(c * pdist z 0) + 4 * (c / 8) * pdist z 0) by ring_nf,
            Real.exp_add]
          ring
      _ ≤ 4 * C * ((1 + (pdist z 0 : ℝ)) ^ 1 * Real.exp (-(c / 2 * pdist z 0))) := by
          gcongr; linarith
  · simp only [map_zero, Complex.exp_zero, mul_one]
    exact (YMFlow.Lib.Series.ED.summable' ⟨c, C, hc, hC, hb⟩ i l).of_norm

end YMFlow.Lib.Misc
