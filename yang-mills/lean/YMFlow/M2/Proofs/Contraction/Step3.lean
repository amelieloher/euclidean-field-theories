module

public import YMFlow.M2.Proofs.Contraction.Step2b
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.Laplace.Laplace07
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.Torus.Torus01

/-!
# t.contraction, Step 3 (10:384-396): the coefficients of `F_m`

With `G_i = F_{i+1} − J_i^*F_i`, `F_m = Σ_{i<m} J_{i+1,m-1-i}^*G_i` (`tele`), since `F_0 = 0` and
`J_m^*J_{i,j}^* = J_{i,j+1}^*`. By l.scaling (ii) the symbol of each term is at most
`Cb^{-2(m-1-i)}|k|⁴‖G_i‖_(4)`, so by Step 2 and `β_i ≥ β_m` the coefficients of `F_m` are of order `u + 1/2`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## Rows and columns of `J_{m,j}` -/

theorem rowB_idK : ∃ a a' : ℝ, Lib.Torus.RowB Kern.idK a ∧ Lib.Torus.ColB Kern.idK a' := by
  have h1 : ∀ x : Pt ℤ, coarseZ 1 x = x := fun x => by funext i; simp [coarseZ]
  have h := Lib.Resolvent.rowB_colB_of_decay (J := Kern.idK) (b := 1) le_rfl one_pos zero_le_one fun e f => by
    rw [h1, one_mul]
    by_cases hef : e = f
    · subst hef
      have : pdist e.1 e.1 = 0 := Lib.Misc.ldist_self' e
      simp [Kern.idK, this]
    · simp only [Kern.idK, hef, if_false, abs_zero]
      exact (Real.exp_pos _).le
  exact ⟨_, _, h.1, h.2⟩

theorem rowB_jmulti (hU : _root_.YMFlow.Uniform.Stmt N ε K) (m : ℕ) :
    ∀ j : ℕ, ∃ a a' : ℝ, Lib.Torus.RowB (Jmulti K.params m j) a ∧ Lib.Torus.ColB (Jmulti K.params m j) a'
  | 0 => rowB_idK
  | j + 1 => by
    obtain ⟨a, a', h1, h2⟩ := rowB_jmulti hU m j
    obtain ⟨c, CU, hc, hCU, hJ, -⟩ := Lib.Resolvent.unif hU
    have hb : 1 ≤ K.b := by have := K.three_le_b; omega
    have h := Lib.Resolvent.rowB_colB_of_decay hb hc hCU.le (hJ (m + j))
    exact ⟨_, _, h1.comp h.1, Lib.Torus.ColB.comp h2 h.2⟩

/-! ## The telescoping sum -/

variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- `G_i = F_{i+1} − J_i^*F_i`. -/
@[expose] def gform (Dt : ContractionData K u cdec Cdec C2 C3) (i : ℕ) : Form N 2 :=
  hessF (Dt.R (i + 1)) - formPullK (Jseq K.params i) (hessF (Dt.R i))

theorem hess_zero (Dt : ContractionData K u cdec Cdec C2 C3) : hessF (Dt.R 0) = 0 := by
  funext es
  ext Xs
  rw [hessF_apply _ (Dt.hyp.decay 0 (Nat.zero_le _)), Dt.hyp.zero 1 0 es Xs (by norm_num)]
  rfl

theorem formKern_sub (F G : Form N 2) :
    QuadForm.formKern (F - G) = QuadForm.formKern F + (-1 : ℝ) • QuadForm.formKern G := by
  funext e e'
  simp only [QuadForm.formKern, scalarPart, Pi.sub_apply, sub_apply, Finset.sum_sub_distrib, mul_sub,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem formKern_sum {ι : Type} (s : Finset ι) (F : ι → Form N 2) (e e' : Link ℤ) :
    QuadForm.formKern (∑ i ∈ s, F i) e e' = ∑ i ∈ s, QuadForm.formKern (F i) e e' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, QuadForm.formKern, scalarPart, Pi.zero_apply]
    have : ∀ X, (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) X = 0 := fun _ => rfl
    simp [this]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    simp only [QuadForm.formKern, scalarPart, Pi.add_apply, add_apply, Finset.sum_add_distrib, mul_add]

/-- The properties of `G_i`. -/
theorem gform_ok (hS : ScalingAll.PartII4 N K.params) (hO : _root_.YMFlow.M2.Orbit.Stmt N)
    (Dt : ContractionData K u cdec Cdec C2 C3) {i : ℕ} (hi : i < Dt.M) {S : ℝ}
    (hrow : ∀ e, (gform Dt i).rowNorm e 4 ≤ ENNReal.ofReal S) :
    Q2 (gform Dt i) ∧ QuadForm.formNorm4 (gform Dt i) ≤ ENNReal.ofReal (dim2 N * S) ∧
      (QuadForm.formKern (gform Dt i)).HasMaxwell 0 := by
  obtain ⟨CS, -, hpull⟩ := pull_ok hS
  obtain ⟨hQ, hfin, hM0⟩ := hess_ok hO Dt hi.le
  obtain ⟨hQ1, -, hM1⟩ := hess_ok hO Dt (Nat.succ_le_of_lt hi)
  obtain ⟨-, hQp, -, hMp⟩ := hpull 1 _ (Lib.Misc.jseq_mem K.params i) _ hQ hfin
  refine ⟨hQ1.sub hQp, ?_, ?_⟩
  · rw [ENNReal.ofReal_mul dim2_nonneg]
    exact formNorm4_le _ hrow
  · unfold gform
    rw [formKern_sub]
    have := Lib.Laplace.hasMaxwell_add hM1 (Lib.Laplace.hasMaxwell_smul (-1) (hMp hM0).1)
    simpa using this

/-- **The telescoping sum** (10:384-386). -/
theorem tele (hS : ScalingAll.PartII4 N K.params) (hU : _root_.YMFlow.Uniform.Stmt N ε K)
    (Dt : ContractionData K u cdec Cdec C2 C3)
    (hG : ∀ i < Dt.M, Q2 (gform Dt i) ∧ QuadForm.formNorm4 (gform Dt i) ≠ ⊤) :
    ∀ m ≤ Dt.M, hessF (Dt.R m) =
      ∑ i ∈ Finset.range m, formPullK (Jmulti K.params (i + 1) (m - 1 - i)) (gform Dt i)
  | 0, _ => by rw [Finset.sum_range_zero]; exact hess_zero Dt
  | m + 1, hm => by
    obtain ⟨CS, -, hpull⟩ := pull_ok hS
    have ih := tele hS hU Dt hG m (Nat.le_of_succ_le hm)
    have hp : ∀ i ∈ Finset.range m, ScalingAll.AbsConv (Jseq K.params m)
        (formPullK (Jmulti K.params (i + 1) (m - 1 - i)) (gform Dt i)) := fun i hi => by
      obtain ⟨hQ, hfin⟩ := hG i (by have := Finset.mem_range.1 hi; omega)
      obtain ⟨-, hQp, hfinp, -⟩ := hpull _ _ (Lib.Misc.jmulti_mem K.params (i + 1) (m - 1 - i)) _ hQ hfin
      exact (hpull 1 _ (Lib.Misc.jseq_mem K.params m) _ hQp hfinp).1
    have h1 : hessF (Dt.R (m + 1)) = formPullK (Jseq K.params m) (hessF (Dt.R m)) + gform Dt m := by
      unfold gform; rw [add_sub_cancel]
    rw [h1, ih, (Lib.Resolvent.pull_sum _ _ hp).2, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have him := Finset.mem_range.1 hi
      obtain ⟨hQ, hfin⟩ := hG i (by omega)
      obtain ⟨a, a', ha, ha'⟩ := rowB_jmulti hU (i + 1) (m - 1 - i)
      obtain ⟨c, CU, hc, hCU, hJ, -⟩ := Lib.Resolvent.unif hU
      have hb : 1 ≤ K.b := by have := K.three_le_b; omega
      have h := Lib.Resolvent.rowB_colB_of_decay hb hc hCU.le (hJ m)
      rw [Lib.Resolvent.pull_comp (by norm_num) ha ha' h.1 h.2 (wnorm_zero_ne_top hQ.1 hfin)]
      have e1 : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
      have e2 : m = i + 1 + (m - 1 - i) := by omega
      rw [e1, Jmulti, ← e2]
    · have : m + 1 - 1 - m = 0 := by omega
      rw [this, Jmulti, Lib.Misc.pull_idK]

/-! ## The bound of the coefficients -/

theorem kEuc_box {k : Dir → ℝ} (hk : k ∈ kbox) : kEuc k ^ 4 ≤ (2 * Real.pi) ^ 4 := by
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 4
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, k i ^ 2 ≤ Real.pi ^ 2 := fun i => by
    have h1 := hk.1 i
    have h2 := hk.2 i
    simp only at h1 h2
    exact sq_le_sq' h1 h2
  calc ∑ i, k i ^ 2 ≤ ∑ _i : Dir, Real.pi ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = (2 * Real.pi) ^ 2 := by simp; ring

theorem geom_le (hb : 3 ≤ K.b) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((K.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) ≤ 2 := by
  rw [Finset.sum_range_reflect (fun j => ((K.b : ℝ)⁻¹) ^ (2 * j)) m]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_geometric_two_le m)
  have hb' : (3 : ℝ) ≤ K.b := by exact_mod_cast hb
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  have h1 : (K.b : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hb'
  have h2 : 0 ≤ (K.b : ℝ)⁻¹ := by positivity
  nlinarith

/-- **Step 3**: the coefficients of `F_m` are of order `u + 1/2`. -/
theorem step3 (h3 : _root_.YMFlow.M2.ThirdOrder.Stmt N ε K)
    (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) (hS : ScalingAll.PartII4 N K.params)
    (hKm : _root_.YMFlow.M2.KmAll.Stmt N ε K) (hPb : _root_.YMFlow.M2.Pullback.Stmt N ε K)
    (hO : _root_.YMFlow.M2.Orbit.Stmt N) (hC : _root_.YMFlow.Covariance.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {ε₁ : ℝ} (hε : 0 < ε₁) (hε2 : ε₁ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ e e' : Link ℤ,
      |QuadForm.formKern (hessF (Dt.R m)) e e'| ≤ C * Dt.βs m ^ (-(u + 1 / 2) + ε₁) := by
  obtain ⟨C, hC0, hstep⟩ := step2 h3 hloc hS hKm hPb hO hC hU u cdec Cdec C2 C3 hε
  obtain ⟨CS, hCS, hpull⟩ := pull_ok hS
  have hd2 : 0 ≤ dim2 N := dim2_nonneg
  refine ⟨CS * (2 * Real.pi) ^ 4 * (dim2 N * C) * 2, by positivity, fun Dt m hm e e' => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm
  have hu := Dt.hyp.u_nonneg
  set q := Dt.βs m ^ (-(u + 1 / 2) + ε₁)
  have hq : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hG := fun i (hi : i < Dt.M) => gform_ok hS hO Dt hi (hstep Dt i hi).2
  have hGne : ∀ i < Dt.M, QuadForm.formNorm4 (gform Dt i) ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hG i hi).2.1
  rw [tele hS hU Dt (fun i hi => ⟨(hG i hi).1, hGne i hi⟩) m hm, formKern_sum]
  have hterm : ∀ i ∈ Finset.range m, |QuadForm.formKern (formPullK
      (Jmulti K.params (i + 1) (m - 1 - i)) (gform Dt i)) e e'| ≤
      ((K.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * (CS * (2 * Real.pi) ^ 4 * (dim2 N * C) * q) := by
    intro i hi
    have him := Finset.mem_range.1 hi
    have hiM : i < Dt.M := by omega
    obtain ⟨-, hQp, -, hMs⟩ := hpull _ _ (Lib.Misc.jmulti_mem K.params (i + 1) (m - 1 - i)) _ (hG i hiM).1
      (hGne i hiM)
    obtain ⟨hMx, hsym⟩ := hMs (hG i hiM).2.2
    have hn : (QuadForm.formNorm4 (gform Dt i)).toReal ≤ dim2 N * C * q := by
      have hβi := Dt.hyp.three_le i hiM.le
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hG i hiM).2.1).trans ?_
      rw [ENNReal.toReal_ofReal (by
        have := Real.rpow_nonneg (by linarith : 0 ≤ Dt.βs i) (-(u + 1 / 2) + ε₁); positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (Lib.Laplace.beta_anti Dt him.le hm) (by linarith)
    refine Lib.Resolvent.kern_le_of_symbol (Lib.Resolvent.formKern_transInv hQp.2.1) hMx.1 (fun k hk a a' => ?_) e e'
    refine (Lib.Misc.norm_entry_le_mnorm _ a a').trans ((hsym k).trans ?_)
    have hb0 : 0 ≤ ((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) := by positivity
    calc CS * ((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * kEuc k ^ 4 *
          (QuadForm.formNorm4 (gform Dt i)).toReal
        ≤ CS * ((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * (2 * Real.pi) ^ 4 * (dim2 N * C * q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (kEuc_box hk) (by positivity)) hn
            ENNReal.toReal_nonneg (by positivity)
      _ = ((K.params.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * (CS * (2 * Real.pi) ^ 4 * (dim2 N * C) * q) := by ring
      _ = _ := rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  calc _ ≤ 2 * (CS * (2 * Real.pi) ^ 4 * (dim2 N * C) * q) :=
        mul_le_mul_of_nonneg_right (geom_le K.three_le_b m) (by positivity)
    _ = _ := by ring

end YMFlow.M2.Proofs.Contraction
