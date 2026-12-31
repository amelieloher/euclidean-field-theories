module

public import SigmaModel.Statements.Lift.Square
public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Statements.Lift.FlatParts
public import SigmaModel.Statements.Loc.Prefix
public import SigmaModel.Statements.Bg.Lp.LpTools
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Assemblies for Section 10

l.lift.square/pred, L4184–L4194, from the signed matrices and the
background Schur estimate. The numerical backward iteration at L4261–L4264
and L4287–L4289 takes the recurrence as its hypothesis.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal
namespace SigmaModel

/-- Finite composition, for the same kernels and arrays as the prediction estimate. -/
theorem liftKernelAct_mul {Ω E X Y Z : Type} [Fintype Y] [Fintype Z]
    [AddCommGroup E] [Module ℝ E] (M : Matrix X Y ℝ) (N : Matrix Y Z ℝ) (f : Z → Ω → E) :
    liftKernelAct (M * N) f = liftKernelAct M (liftKernelAct N f) := by
  funext x ω
  simp only [liftKernelAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Forward differences, including loops on a one-site period. -/
theorem liftKernelAct_gradKer {Ω E G : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup E] [Module ℝ E] (step : Fin 2 → G) (f : G → Ω → E) :
    liftKernelAct (Matrix.of (gradKer step)) f = liftSpatialGrad step f := by
  classical
  funext e ω
  simp [liftKernelAct, gradKer, liftSpatialGrad, sub_smul, Finset.sum_sub_distrib, ite_smul]

/-- Apply the background Schur statement to the absolute values of a signed kernel. -/
theorem liftKernelAct_schur (hSchur : Bg.MixedNorm.Schur)
    {Ω E X Y : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (p a b : ℝ)
    (K : X → Y → ℝ) (f : Y → Ω → E)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ y, MemLp (f y) (ENNReal.ofReal p) μ)
    (hK : KernelLe (fun _ _ => 0) 0 K a b) :
    (∀ x, MemLp (liftKernelAct K f x) (ENNReal.ofReal p) μ) ∧
    Bg.MixedNorm.squareNorm μ p (liftKernelAct K f) ≤
      Real.sqrt (a * b) * Bg.MixedNorm.squareNorm μ p f := by
  let J : X → Y → ℝ≥0 := fun x y => (‖K x y‖).toNNReal
  have hJ (x y) : (J x y : ℝ) = ‖K x y‖ := Real.coe_toNNReal _ (norm_nonneg _)
  refine hSchur Ω Y X E E μ p J f (liftKernelAct K f) a b hp ha hb hf ?_ ?_ ?_ ?_
  · intro x
    exact Finset.univ.aestronglyMeasurable_fun_sum fun y _ =>
      (hf y).aestronglyMeasurable.fun_const_smul (K x y)
  · intro x
    filter_upwards [] with ω
    simpa [liftKernelAct, hJ, norm_smul] using
      (norm_sum_le (Finset.univ : Finset Y) (fun y => K x y • f y ω))
  · intro x
    simpa [hJ, tsum_fintype] using (hK.1 x).2
  · intro y
    simpa [hJ, tsum_fintype] using (hK.2 y).2

/-- Schur completes the single-chain part of the square function. -/
theorem liftSquarePred_of_matrices (hMat : LiftPredMatrices.Stmt)
    (hSchur : Bg.MixedNorm.Schur) : LiftSquarePred.Stmt := by
  intro A F
  obtain ⟨B, L₀, hB, hMat⟩ := hMat A F
  refine ⟨B, L₀, hB, ?_⟩
  intro φ L hφ hL hL₀ g hg κ C hForm hTower i m X hX Ω E _ _ _ μ p f hp hf
  obtain ⟨hP, R, hR, hRows⟩ := hMat φ L hφ hL hL₀ hg κ C hForm hTower i m X hX
  let s : ℝ := (L : ℝ) ^ m
  have hs : 0 < s := pow_pos (by exact_mod_cast (show 0 < L by omega)) _
  let u := liftKernelAct (X.liftPred g C i m) f
  let df := liftSpatialGrad (X.per (i + m)).step f
  have hdf (e : EdgeOf (X.Grp (i + m))) : MemLp (df e) (ENNReal.ofReal p) μ :=
    (hf (e.1 + (X.per (i + m)).step e.2)).sub (hf e.1)
  have hu := liftKernelAct_schur hSchur μ p B (B * s ^ 2) (X.liftPred g C i m) f
    (by linarith) hB.le (by positivity) hf hP
  have hdu := liftKernelAct_schur hSchur μ p (B / s) (B * s) R df
    (by linarith) (by positivity) (by positivity) hdf hRows
  have hEq : liftSpatialGrad (X.per i).step u = liftKernelAct R df := by
    change liftSpatialGrad (X.per i).step (liftKernelAct (X.liftPred g C i m) f) =
      liftKernelAct R (liftSpatialGrad (X.per (i + m)).step f)
    calc
      _ = liftKernelAct (X.liftGradPred g C i m) f := by
        rw [← liftKernelAct_gradKer, ← liftKernelAct_mul]
        rfl
      _ = _ := by rw [hR, liftKernelAct_mul, liftKernelAct_gradKer]
  have hSqrt : Real.sqrt (B * (B * s ^ 2)) = B * s := by
    rw [show B * (B * s ^ 2) = (B * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hSqrt' : Real.sqrt (B / s * (B * s)) = B := by
    rw [show B / s * (B * s) = B ^ 2 by field_simp, Real.sqrt_sq hB.le]
  change (∀ x, MemLp (u x) (ENNReal.ofReal p) μ) ∧
      (∀ e, MemLp (liftSpatialGrad (X.per i).step u e) (ENNReal.ofReal p) μ) ∧ _
  rw [hEq]
  rw [hSqrt] at hu
  rw [hSqrt'] at hdu
  exact ⟨hu.1, hdu.1, hu.2, hdu.2⟩

/-- Backwards discrete Gronwall in the interval form used for the gradient. -/
theorem liftBackwardGronwall (G w : ℕ → ℝ) (A : ℝ) (i k : ℕ) (hik : i ≤ k)
    (hG : ∀ j, 0 ≤ G j) (hw : ∀ j, 0 ≤ w j)
    (hRec : ∀ j ≤ k, G j ≤ A + ∑ l ∈ Finset.Ico j k, w l * G (l + 1)) :
    G i ≤ A * Real.exp (∑ j ∈ Finset.Ico i k, w j) := by
  let H := fun j => A + ∑ l ∈ Finset.Ico j k, w l * G (l + 1)
  have hH : ∀ j ≤ k, 0 ≤ H j := fun j hj => (hG j).trans (hRec j hj)
  refine (hRec i hik).trans ?_
  refine Nat.decreasingInduction' (P := fun j =>
    H j ≤ A * Real.exp (∑ l ∈ Finset.Ico j k, w l)) ?_ hik ?_
  · intro j hj _ ih
    have hj' : j + 1 ≤ k := hj
    have hExp : 1 + w j ≤ Real.exp (w j) := by linarith [Real.add_one_le_exp (w j)]
    calc
      H j = H (j + 1) + w j * G (j + 1) := by
        dsimp [H]
        rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        ring
      _ ≤ H (j + 1) + w j * H (j + 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hRec (j + 1) hj') (hw j)) _
      _ = (1 + w j) * H (j + 1) := by ring
      _ ≤ Real.exp (w j) * H (j + 1) := mul_le_mul_of_nonneg_right hExp (hH _ hj')
      _ ≤ Real.exp (w j) * (A * Real.exp (∑ l ∈ Finset.Ico (j + 1) k, w l)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = A * Real.exp (∑ l ∈ Finset.Ico j k, w l) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hj, Real.exp_add]
        ring
  · simp [H]


/-- Numerical last step of p.lift.product/gradient, L4287–L4289.
The reciprocal budget is the consequence of `DriftReciprocalSums` on the same interval. -/
theorem liftProductPower_of_recurrence
    (G w : ℕ → ℝ) (A K r : ℝ) (i k : ℕ) (hik : i ≤ k)
    (hA : 0 ≤ A) (hr : 0 < r) (hw : ∀ j, 0 ≤ w j)
    (hRec : ∀ j ≤ k, G j ^ 2 ≤ A + ∑ l ∈ Finset.Ico j k, w l * G (l + 1) ^ 2)
    (hBudget : (∑ j ∈ Finset.Ico i k, w j) ≤ K * Real.log r) :
    G i ^ 2 ≤ A * r ^ K := by
  have h := liftBackwardGronwall (fun j => G j ^ 2) w A i k hik (fun _ => sq_nonneg _) hw hRec
  refine h.trans ?_
  rw [Real.rpow_def_of_pos hr, mul_comm (Real.log r) K]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBudget) hA

/-- Centering in p.lift.one/error, L4069. Conditional Jensen supplies the norm of d
from that of z - d since the conditional mean of z is zero. -/
theorem liftError_after_centering {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) (z d : Ω → ℝ) (hp : 1 ≤ p)
    (hr : MemLp (z - d) p μ) (hd : MemLp d p μ)
    (hJensen : eLpNorm d p μ ≤ eLpNorm (z - d) p μ) :
    MemLp z p μ ∧ eLpNorm z p μ ≤ 2 * eLpNorm (z - d) p μ := by
  have heq : (z - d) + d = z := by
    funext q
    exact sub_add_cancel (z q) (d q)
  constructor
  · rw [← heq]
    exact hr.add hd
  · calc
      eLpNorm z p μ = eLpNorm ((z - d) + d) p μ := congrArg (fun u => eLpNorm u p μ) heq.symm
      _ ≤ eLpNorm (z - d) p μ + eLpNorm d p μ := eLpNorm_add_le hp
      _ ≤ 2 * eLpNorm (z - d) p μ := by
        rw [two_mul]
        exact add_le_add_right hJensen _


/-- Both product conclusions with one supplied local formula.
Take maxima of the admissibility cutoffs. The proof leaves the moment, order and
accuracy dependencies in the two statements in their prescribed order. -/
theorem liftProductTogether_of_parts (hGrad : LiftProductGradient.Stmt)
    (hError : LiftProductError.Stmt) : LiftProductTogether.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨Lg, hg⟩ := hGrad n hn φ A F hφ
  obtain ⟨Le, he⟩ := hError n hn φ A F hφ
  refine ⟨max Lg Le, ?_⟩
  intro L _ hL hLmax hdy K CL σ d c C hK hσ hc hC P Dlog H M₀ hP hH hM₀ p hp
  have hLg : Lg ≤ L := (le_max_left Lg Le).trans hLmax
  have hLe : Le ≤ L := (le_max_right Lg Le).trans hLmax
  obtain ⟨Cg, hCg, hg⟩ := hg L hL hLg hdy K CL σ d c C hK hσ hc hC P Dlog H M₀ hP hH hM₀ p hp
    (by intro h; cases h)
  refine ⟨Cg, hCg, ?_⟩
  intro a ha
  obtain ⟨M, J₀, q, hM, hq, he⟩ := he L hL hLe hdy K CL σ d c C hK hσ hc hC
    P Dlog H M₀ hP hH hM₀ p a hp ha
  refine ⟨M, J₀, q, hM, hq, ?_⟩
  intro Jorder hJorder Cjet Cscore hCscore
  obtain ⟨Pg, hPg, hg⟩ := hg Jorder Cjet
  obtain ⟨Ce, Pe, hCe, hPe, he⟩ := he Jorder hJorder Cjet Cscore hCscore
  refine ⟨Ce, max Pg Pe, hCe, hPg.trans_le (le_max_left Pg Pe), ?_⟩
  intro Pper hPper
  obtain ⟨Bg, hBg, hg⟩ := hg Pper ((le_max_left Pg Pe).trans hPper)
  obtain ⟨Be, _, he⟩ := he Pper ((le_max_right Pg Pe).trans hPper)
  refine ⟨max Bg Be, hBg.trans_le (le_max_left Bg Be), ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hκ hκ₀ hfree hHist hB D hFamily
  exact ⟨hg s β b B Y κ Cfree J m₀ t w hκ hκ₀ hfree hHist
      ((le_max_left Bg Be).trans hB) D hFamily,
    he s β b B Y κ Cfree J m₀ t w hκ hκ₀ hfree hHist
      ((le_max_right Bg Be).trans hB) D hFamily⟩

/-- The remaining stiffness decreases with the level. -/
private theorem remaining_anti {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) {β : ℝ} {B : ℕ → ℝ}
    {i j : ℕ} (hij : i ≤ j) (hi : IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hj : IsRemaining n β ((L : ℝ) ^ j) (B j)) : B j ≤ B i := by
  refine ((logLength_strictMonoOn hn).le_iff_le hj.2.2.1 hi.2.2.1).1 ?_
  rw [hi.2.2.2, hj.2.2.2]
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have := Real.log_le_log (by positivity) (pow_le_pow_right₀ h1 hij)
  linarith

/-- The regular setup supplies exactly the Spin hypotheses of the lift constructor. -/
theorem RegularSetup.liftSpinActionInput {n : ℕ} {φ : ℝ → ℝ} {K : StepRules}
    {s : StepScales n} {Ag : ℕ → ℝ} {F : FormClass} {cg cs Cst A β M₀ : ℝ}
    {σ : ℕ → ℕ → ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ}
    {Cf : ℕ → Lattice → Lattice → ℝ} {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef}
    (setup : RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ Cf O ε) :
    SpinActionInput K s F κ σ A β b Y :=
  ⟨setup.prefix, setup.base, setup.strength_zero, setup.poly_zero, setup.lawful,
    fun i hi => ⟨setup.form i, setup.coeff i, (setup.strength i hi).1, setup.root i⟩⟩

open scoped ContDiff in
/-- Assemble the common family from Spin smoothing and chart coercivity (L3989–L3995). -/
theorem liftFamilyExists (hS : SpinActionSmoothing.Stmt) (hE : LocPrefixExtension.Stmt)
    (hC : LiftChart.Stmt) : LiftFamilyExists.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨L₀, -, hS⟩ := hS n hn φ hφ A F
  refine ⟨L₀, ?_⟩
  intro L _ hL2 hL hd K C_L σp hCL hK
  obtain ⟨c, C, _, _, b₁, hc, hcC, _, _, _, hC⟩ := hC n hn φ A F L hL2
  refine ⟨c, C, hc, hcC, ?_⟩
  intro P Dlog H M₀ hP hH hM₀
  obtain ⟨d, hS⟩ := hS L hL hd K C_L σp hCL hK P Dlog H M₀ hP hH hM₀
  refine ⟨d, fun M hM => ?_⟩
  obtain ⟨Cj, Cs, P₀, -, hCs, hP₀, hS⟩ := hS M hM
  refine ⟨Cj, Cs, 2 * P₀ + 4, hCs, by linarith, fun Pper hPper => ?_⟩
  obtain ⟨b₀, hb₀, hS⟩ := hS P₀ le_rfl
  obtain ⟨B₁, _, hE⟩ := hE n L hn hL2 (max C_L 3) (le_max_right _ _) P Dlog M₀ H hM₀.le hH
    (2 * P₀) 1 (by linarith) one_pos Pper (by linarith)
  refine ⟨max (max b₀ B₁) (max (b₁ + M₀) (2 * M₀ + 4)), hb₀.trans_le ((le_max_left _ _).trans
    (le_max_left _ _)), ?_⟩
  intro s β b B Y κ Cf m₀ hF hfree hin hsc hmN hB
  have hsc' := hsc
  obtain ⟨hs, hβ, _, hst⟩ := hsc
  subst hs
  change m₀ ≤ gridTop n L H β at hmN
  replace hst : ∀ k ≤ gridTop n L H β,
      (⟨L, H, P, Dlog, gridTop n L H β⟩ : StepScales n).InRange k (b k) ∧
      IsRemaining n β ((L : ℝ) ^ k) (B k) ∧ |b k - B k| ≤ M₀ := hst
  have hB0 : b₀ ≤ B m₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hB1 : B₁ ≤ B m₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hB2 : b₁ + M₀ ≤ B m₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB3 : 2 * M₀ + 4 ≤ B m₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hmono : ∀ i ≤ m₀, B m₀ ≤ B i := fun i hi =>
    remaining_anti hn (by omega) hi (hst i (by omega)).2.1 (hst m₀ (by omega)).2.1
  have key : ∀ i, ∃ R : (spinActionPatch (1 + Real.log (b i)) 0 → Amb n) → ℝ, i < m₀ →
      ContDiff ℝ ∞ R ∧
      (∀ q : Config (spinActionPatch (1 + Real.log (b i)) 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
        R (Bg.ambientConfig (rotConfig g q)) = R (Bg.ambientConfig q)) ∧
      (∀ (v : LocWord (spinActionPatch (1 + Real.log (b i)) 0) n)
        (q : Config (spinActionPatch (1 + Real.log (b i)) 0) n), v.IsUnit →
        |Bg.rotWord v R (Bg.ambientConfig q)| ≤ Cj v.length * (b i) ^ d v.length) ∧
      (∀ (v : LocWord (spinActionPatch (1 + Real.log (b i)) 0) n)
        (q : Config (spinActionPatch (1 + Real.log (b i)) 0) n), v.IsUnit → v.length ≤ 6 →
        spinNoise (b i) ^ v.length * |Bg.rotWord v R (Bg.ambientConfig q)| ≤
          Cj 6 * spinNoise (b i) ^ 6 * (1 + Real.log (b i)) ^ d 6) ∧
      ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
      (rectChain t w).IsAdmitted K.grid (⟨L, H, P, Dlog, gridTop n L H β⟩ : StepScales n) C_L i →
      LocMargin L (gridTop n L H β) i (t 0) (w 0) (B i) P₀ →
      ∀ p ≥ 1, SpinScoreLe K (rectChain t w) β b i (fun x q =>
        spinActionMain K i (1 + Real.log (b i)) (b i) (κ i) x q + spinActionTranslate R x q) p
          (Cs p * (b i) ^ (-M)) := by
    intro i
    by_cases hi : i < m₀
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
    have hiN : i ≤ gridTop n L H β := by omega
    have hBi := hmono i hi.le
    obtain ⟨n1, n2⟩ := abs_le.1 (hst i hiN).2.2
    have hbi : 2 ≤ b i := by linarith
    have hlog : 0 ≤ Real.log (b i) := Real.log_nonneg (by linarith)
    obtain ⟨R, r1, -, r2, r3, r4, r5⟩ := hS β _ b B Y κ hin hsc' i hiN (hB0.trans hBi)
      (1 + Real.log (b i)) (by linarith) (by linarith)
    exact ⟨R, fun _ => ⟨r1, r2, r3, r4, r5⟩⟩
  choose R hR using key
  refine ⟨R, fun Jorder => ?_⟩
  constructor
  · intro i hi
    have hBi := hmono i hi.le
    obtain ⟨n1, n2⟩ := abs_le.1 (hst i (by omega)).2.2
    obtain ⟨r1, r2, r3, r4, -⟩ := hR i hi
    have hg : K.grid i = ordinaryGrid φ L := by rw [hK.2.1]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
    · refine ⟨hg, ?_, hF i, hfree.cov i, hK.2.2.2.2.2 i, hK.2.2.1,
        r1, r2, fun q v hv => ⟨r3 v q hv, r4 v q hv⟩⟩
      show (K.grid i).IsRegular A
      rw [hg]; exact hK.1
    · intro V
      refine ((hC _ ?_ hg ?_ (hF i) (hfree.cov i)).2.2 V).1
      · show b₁ ≤ b i
        linarith
      · show (K.grid i).IsRegular A
        rw [hg]; exact hK.1
  · intro J t w _ _ hh p hp i hi
    obtain ⟨_, hadm, ht3, hw3, hmJ, ⟨j, hJj, hmarg⟩, -⟩ := hh
    obtain ⟨J', _, hlag, hk⟩ :=
      hE β hβ B b (fun k hk => (hst k hk).2) m₀ j (t 0) (w 0) ht3 hw3 hB1 hmarg
    have hiN : i ≤ gridTop n L H β := by omega
    have hBi := hmono i hi.le
    obtain ⟨n1, n2⟩ := abs_le.1 (hst i hiN).2.2
    have hbi : 2 ≤ b i := by linarith
    have hiJ' : i ≤ J' := by have := hlag m₀ le_rfl; omega
    refine (hR i hi).2.2.2.2 t w
      ⟨hiN, fun k hk => hadm.compatible k (by omega), fun k hk => hadm.long k (by omega)⟩
      ⟨j, by omega, hmarg.2.1, hmarg.2.2.1, hmarg.2.2.2.1, ?_⟩ p hp
    refine le_trans ?_ (hk i hiJ').2.2.1
    have hBsq : B i ≤ b i ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    calc B i ^ P₀ ≤ (b i ^ (2 : ℝ)) ^ P₀ :=
          Real.rpow_le_rpow (by linarith) hBsq hP₀.le
      _ = _ := by rw [← Real.rpow_mul (by linarith)]

/-- The spins at level `j` of a history, with a constant after the last level. -/
def liftHistoryAt {X : TorusChain} {n J : ℕ} (c : Sph n) (h : X.LocHistory J n)
    (j : ℕ) : Config (X.Grp j) n :=
  if hj : j < J + 1 then h ⟨j, hj⟩ else fun _ => c

theorem liftHistoryAt_measurable {X : TorusChain} {n J : ℕ} (c : Sph n) (j : ℕ) :
    Measurable (fun h : X.LocHistory J n => liftHistoryAt c h j) := by
  unfold liftHistoryAt
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Identify a history product with the ordinary product of its fixed history matrices. -/
theorem liftHistoryProduct_eq {X : TorusChain} {n J L : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (c : Sph n) (i : ℕ) (h : X.LocHistory J n) :
    ∀ m, i + m ≤ J →
    X.liftHistoryProduct D i m h =
      X.liftProduct (fun j =>
        (D j).kernel X j (liftHistoryAt c h j) (liftHistoryAt c h (j + 1))) i m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have h1 : i + m < J := by omega
    have e : X.liftHistoryStep D h (i + m) =
        (D (i + m)).kernel X (i + m)
          (liftHistoryAt c h (i + m)) (liftHistoryAt c h (i + m + 1)) := by
      unfold TorusChain.liftHistoryStep liftHistoryAt
      rw [dite_eq_left h1, dite_eq_left (by omega : i + m < J + 1),
        dite_eq_left (by omega : i + m + 1 < J + 1)]
      rfl
    have ih' := ih (by omega)
    unfold TorusChain.liftHistoryProduct at ih' ⊢
    simp only [TorusChain.liftProduct]
    rw [ih', e]

/-- A coordinate sup norm controls the sitewise Euclidean chart norm at L4052. -/
theorem liftSiteNorm_le {X : Type} [Fintype X] {n : ℕ} (z : X × Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hz : ‖z‖ ≤ r) (x : X) :
    ‖(WithLp.toLp 2 (fun j : Fin n => z (x, j)) : Amb n)‖ ≤ Real.sqrt n * r := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ j : Fin n, ‖z (x, j)‖ ^ 2 ≤ ∑ _j : Fin n, r ^ 2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z (x, j)).trans hz) 2
    _ = n * r ^ 2 := by simp

/-- Lower the weight rate when applying `LiftRowCancellation` to a row from `LiftGradRows`. -/
theorem StarLe.mono {c c' : ℝ} (h : c' ≤ c) {z : Lattice} {f : Lattice → ℝ} {t : ℝ}
    (hf : StarLe c z f t) : StarLe c' z f t := fun S => (Finset.sum_le_sum fun y _ => by
  have h0 : 0 ≤ euclNorm (y - z) := Real.sqrt_nonneg _
  have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h h0)
  gcongr).trans (hf S)

private theorem polyNorm_add {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f g : MvPolynomial I ℝ) :
    liftPolyNorm w (f + g) ≤ liftPolyNorm w f + liftPolyNorm w g := by
  classical
  let S := f.support ∪ g.support
  have hs (v : MvPolynomial I ℝ) (h : v.support ⊆ S) :
      liftPolyNorm w v = ∑ a ∈ S, |v.coeff a| * a.prod (fun i e => w i ^ e) := by
    unfold liftPolyNorm
    refine Finset.sum_subset h fun a _ ha => ?_
    rw [MvPolynomial.notMem_support_iff.mp ha, abs_zero, zero_mul]
  rw [hs _ MvPolynomial.support_add, hs f Finset.subset_union_left,
    hs g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (f + g).coeff a = f.coeff a + g.coeff a from rfl, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Finset.prod_nonneg fun i _ =>
      pow_nonneg (hw i) _)

private theorem polyNorm_mono {I : Type*} {w v : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i ≤ v i) (f : MvPolynomial I ℝ) :
    liftPolyNorm w f ≤ liftPolyNorm v f := by
  unfold liftPolyNorm
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hw i) _) fun i _ =>
    pow_le_pow_left₀ (hw i) (h i) _

private theorem flatJet_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c d : ℝ} {f g : E → ℝ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 5 f x) (hg : ∀ x ∈ S, ContDiffAt ℝ 5 g x)
    (hfb : LiftJetLe 5 S c f) (hgb : LiftJetLe 5 S d g) :
    LiftJetLe 5 S (c + d) (f + g) := by
  refine ⟨hfb.1.add hgb.1, fun j hj x hx => ?_⟩
  rw [iteratedFDeriv_add_apply ((hf x hx).of_le (by exact_mod_cast hj))
    ((hg x hx).of_le (by exact_mod_cast hj))]
  exact (norm_add_le _ _).trans (add_le_add (hfb.2 j hj x hx) (hgb.2 j hj x hx))


/-- Four flat expansions give the whole-action estimate of L3894. -/
theorem liftFlatAction_of_parts (hK : LiftFlatKinetic.Stmt) (hC : LiftFlatCost.Stmt)
    (hP : LiftFlatPoly.Stmt) (hR : LiftFlatRemainder.Stmt) : LiftFlatAction.Stmt := by
  classical
  change LiftFlatPart .kinetic at hK
  change LiftFlatPart .cost at hC
  change LiftFlatPart .poly at hP
  change LiftFlatPart .remainder at hR
  intro n hn φ A F L _ hL σ B d hσ hB
  obtain ⟨aK, CK, haK, hCK, eK, hK⟩ := hK n hn φ A F L hL σ B d hσ hB
  obtain ⟨aC, CC, haC, hCC, eC, hC⟩ := hC n hn φ A F L hL σ B d hσ hB
  obtain ⟨aP, CP, haP, hCP, eP, hP⟩ := hP n hn φ A F L hL σ B d hσ hB
  obtain ⟨aR, CR, haR, hCR, eR, hR⟩ := hR n hn φ A F L hL σ B d hσ hB
  let a := min (min aK aC) (min aP aR)
  let e := max (max eK eC) (max eP eR)
  refine ⟨a, CK + CC + CP + CR, by dsimp [a]; positivity, by positivity, e, ?_⟩
  intro Cjet
  obtain ⟨kK, bK, hkK, hbK, hK⟩ := hK Cjet
  obtain ⟨kC, bC, hkC, hbC, hC⟩ := hC Cjet
  obtain ⟨kP, bP, hkP, hbP, hP⟩ := hP Cjet
  obtain ⟨kR, bR, hkR, hbR, hR⟩ := hR Cjet
  let b₀ := max (max bK bC) (max bP bR)
  have hb : Real.exp 1 < b₀ := hbK.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨kK + kC + kP + kR, b₀, by positivity, hb, ?_⟩
  intro D hD hlocal E
  obtain ⟨UK, hUK, hsK, hjK⟩ := hK D (((le_max_left _ _).trans (le_max_left _ _)).trans hD) hlocal E
  obtain ⟨UC, hUC, hsC, hjC⟩ := hC D (((le_max_right _ _).trans (le_max_left _ _)).trans hD)
    hlocal E
  obtain ⟨UP, hUP, hsP, hjP⟩ := hP D (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
    hlocal E
  obtain ⟨UR, hUR, hsR, hjR⟩ := hR D (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
    hlocal E
  let X := liftAux L D.strength
  let s := Real.log D.strength
  let U := fun x => UK x + UC x + UP x + UR x
  have hpos : 0 < D.strength := (Real.exp_pos 1).trans (hb.trans_le hD)
  have hs : 1 ≤ s := (Real.le_log_iff_exp_le hpos).mpr (hb.le.trans hD)
  refine ⟨U, ?_, ?_⟩
  · intro x
    let Y := D.chart.parent x
    have hweight (a' : ℝ) (ha' : a ≤ a') (i) :
        D.polyWeight a Y i ≤ D.polyWeight a' Y i := by
      cases i with
      | inl y =>
        let T := X.per 1
        let : Nonempty {z : Lattice // T.proj z = Y} := ⟨⟨T.lift Y, T.proj_lift Y⟩⟩
        have hd : 0 ≤ X.liftParentDist D.grid 0 y.1 Y := le_ciInf fun _ => Real.sqrt_nonneg _
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha' hd)
      | inr y =>
        let T := X.per 1
        let : Nonempty {z : Lattice // T.proj z = Y - y.1} :=
          ⟨⟨T.lift (Y - y.1), T.proj_lift (Y - y.1)⟩⟩
        have hd : 0 ≤ T.dist y.1 Y := le_ciInf fun _ => Real.sqrt_nonneg _
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _)) hd)
    have hnonneg (i) : 0 ≤ D.polyWeight a Y i := by
      cases i <;> exact (Real.exp_pos _).le
    have H (f : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) {a'} (ha' : a ≤ a') :=
      polyNorm_mono hnonneg (hweight a' ha') f
    constructor
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans
          (max_le ((MvPolynomial.totalDegree_add _ _).trans
            (max_le (hUK x).1 (hUC x).1)) (hUP x).1)) (hUR x).1)
    · dsimp only [U]
      apply (polyNorm_add _ hnonneg _ _).trans
      apply add_le_add
      · apply (polyNorm_add _ hnonneg _ _).trans
        apply add_le_add
        · apply (polyNorm_add _ hnonneg _ _).trans
          exact add_le_add ((H (UK x) ((min_le_left _ _).trans (min_le_left _ _))).trans (hUK x).2)
            ((H (UC x) ((min_le_left _ _).trans (min_le_right _ _))).trans (hUC x).2)
        · exact (H (UP x) ((min_le_right _ _).trans (min_le_left _ _))).trans (hUP x).2
      · exact (H (UR x) ((min_le_right _ _).trans (min_le_right _ _))).trans (hUR x).2
  · let Δ (part : LiftActionPart) (V : X.Grp 0 → MvPolynomial
          (D.InputCoord ⊕ D.OutputCoord) ℝ) (p : D.CommonCoords) :=
      let v := D.commonRead E p
      let ξ := D.chart.flatCoords E p.1 p.2
      part.value D v.1 v.2 - part.quadratic D p.1 ξ -
        D.strength⁻¹ * ∑ x, D.evalCommon (V x) (p.1, ξ)
    let r := fun part V (p : D.CommonCoords) => Δ part V p - Δ part V (p.1, 0)
    change LiftJetLe 5 (D.commonBox 58) (kK * D.strength⁻¹ ^ 2 * s ^ eK) (r .kinetic UK) at hjK
    change LiftJetLe 5 (D.commonBox 58) (kC * D.strength⁻¹ ^ 2 * s ^ eC) (r .cost UC) at hjC
    change LiftJetLe 5 (D.commonBox 58) (kP * D.strength⁻¹ ^ 2 * s ^ eP) (r .poly UP) at hjP
    change LiftJetLe 5 (D.commonBox 58) (kR * D.strength⁻¹ ^ 2 * s ^ eR) (r .remainder UR) at hjR
    have enlarge {f : D.CommonCoords → ℝ} {k : ℝ} {j : ℕ} (hk : 0 < k) (hj : j ≤ e)
        (h : LiftJetLe 5 (D.commonBox 58) (k * D.strength⁻¹ ^ 2 * s ^ j) f) :
        LiftJetLe 5 (D.commonBox 58) (k * D.strength⁻¹ ^ 2 * s ^ e) f := by
      refine ⟨h.1, fun i hi x hx => (h.2 i hi x hx).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hj) (by positivity)
    have hKC := flatJet_add hsK hsC (enlarge hkK (by dsimp [e]; omega) hjK)
      (enlarge hkC (by dsimp [e]; omega) hjC)
    have hKC_smooth p hp : ContDiffAt ℝ 5 (r .kinetic UK + r .cost UC) p :=
      (hsK p hp).add (hsC p hp)
    have hKCP := flatJet_add hKC_smooth hsP hKC (enlarge hkP (by dsimp [e]; omega) hjP)
    have hKCP_smooth p hp : ContDiffAt ℝ 5 (r .kinetic UK + r .cost UC + r .poly UP) p :=
      (hKC_smooth p hp).add (hsP p hp)
    have h := flatJet_add hKCP_smooth hsR hKCP (enlarge hkR (by dsimp [e]; omega) hjR)
    convert h using 1
    · ring
    · funext p
      simp only [r, Δ, Pi.add_apply, LiftActionPart.quadratic, U,
        LiftStepData.evalCommon, map_add, Finset.sum_add_distrib]
      rw [← LiftActionPart.sum_value D (D.commonRead E p).1 (D.commonRead E p).2,
        ← LiftActionPart.sum_value D (D.commonRead E (p.1, 0)).1 (D.commonRead E (p.1, 0)).2]
      ring

end SigmaModel
