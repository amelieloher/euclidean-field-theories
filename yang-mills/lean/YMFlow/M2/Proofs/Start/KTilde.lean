module

public import YMFlow.M2.Proofs.Start.KStep
public import YMFlow.M2.Proofs.Start.KDiff
import YMFlow.Lib.Taylor.Taylor27

/-!
# l.start, Step 1: (e.ktilde)

`‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C β_m^{-1/2+δ}` whenever `U_{m+1}` is defined (09:430-434), from p.comparison and
l.gaussaverage (PartAvg) at `B = 0`, given the data of order one (`hData`) and the bound of the second
derivatives at `0` of the `E`-terms of `S̄_{m+1}` (`hE`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `|β_{m+1}/β_m - 1| ≤ 2κ log b β_m^{-1/2+δ}`. -/
theorem ratio_bound (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) {δ : ℝ} (hδ : 0 ≤ δ) :
    |1 - F.βs (m + 1) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2| ≤
      2 * kappa N * Real.log K.b * F.βs m ^ (-(1 : ℝ) / 2 + δ) := by
  have hβ3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hβ0 : 0 < F.βs m := by linarith
  have hs : (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 = (F.βs m)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    norm_num
    exact Real.rpow_neg_one _
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have hl : 0 ≤ Real.log K.b :=
    Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b))
  have hr := abs_le.1 (F.rough m hm1)
  have hε := K.ε_le
  have hd : |F.βs m - F.βs (m + 1)| ≤ 2 * kappa N * Real.log K.b := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hk hl]
  have e1 : 1 - F.βs (m + 1) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 = (F.βs m - F.βs (m + 1)) * (F.βs m)⁻¹ := by
    rw [hs]; field_simp
  have hinv : (F.βs m)⁻¹ ≤ F.βs m ^ (-(1 : ℝ) / 2 + δ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hβ0)]
  exact mul_le_mul hd hinv (by positivity) (by positivity)

/-- The weighted rows of a kernel of the class: `Σ_{e'} (1 + |e-e'|)⁴ |K(e,e')| ≤ A(ν, 4) η⁻¹`. -/
theorem row4_le {η ν : ℝ} (hν : 0 < ν) {Kr : Kern} (hK : InClass η ν Kr) (e : Link ℤ) :
    ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * ENNReal.ofReal |Kr e e'| ≤
      ENNReal.ofReal (YMFlow.Lib.Series.polyA ν 4 * η⁻¹) := by
  have h1 : ∀ e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * ENNReal.ofReal |Kr e e'| ≤
      ENNReal.ofReal (YMFlow.Lib.Series.polyA ν 4) *
        (ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞)) := by
    intro e'
    have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    have hp := YMFlow.Lib.Series.polyexp (D := 4) hν hd
    have h4 : (1 + (ldist e e' : ℝ)) ^ 4 ≤ YMFlow.Lib.Series.polyA ν 4 * Real.exp (ν * ldist e e') := by
      have ha : (1 + (ldist e e' : ℝ)) ^ (4 : ℕ) ≤ (1 + 2 * (ldist e e' : ℝ)) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        gcongr; linarith
      have hb : (1 + 2 * (ldist e e' : ℝ)) ^ (4 : ℝ) ≤
          YMFlow.Lib.Series.polyA ν 4 * Real.exp (-((ν / 2) * ldist e e')) * Real.exp (ν * ldist e e') := by
        have := mul_le_mul_of_nonneg_right hp (Real.exp_pos (ν * ldist e e')).le
        rwa [mul_assoc, ← Real.exp_add, show -(ν * (ldist e e' : ℝ)) + ν * ldist e e' = 0 by ring,
          Real.exp_zero, mul_one] at this
      refine ha.trans (hb.trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (YMFlow.Lib.Series.polyA_pos ν 4).le
      calc Real.exp (-((ν / 2) * ldist e e')) * Real.exp (ν * ldist e e') ≤ 1 * Real.exp (ν * ldist e e') :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by nlinarith)) (Real.exp_pos _).le
        _ = _ := one_mul _
    have hk : (‖Kr e e'‖₊ : ℝ≥0∞) = ENNReal.ofReal |Kr e e'| := by
      rw [← YMFlow.Lib.OneStep.ofReal_norm_eq_coe, Real.norm_eq_abs]
    rw [hk, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (YMFlow.Lib.Series.polyA_pos ν 4).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  calc _ ≤ ∑' e' : Link ℤ, ENNReal.ofReal (YMFlow.Lib.Series.polyA ν 4) *
        (ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞)) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal (YMFlow.Lib.Series.polyA ν 4) *
        ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (YMFlow.Lib.Series.polyA ν 4) * ENNReal.ofReal η⁻¹ := by
        refine mul_le_mul' le_rfl (le_trans ?_ hK.wnorm_le)
        unfold Kern.wnorm
        exact (le_max_left _ _).trans (le_iSup (fun e : Link ℤ => max
          (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞))
          (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖Kr e' e‖₊ : ℝ≥0∞))) e)
    _ = _ := (ENNReal.ofReal_mul (YMFlow.Lib.Series.polyA_pos ν 4).le).symm

/-- The pointwise inequality behind (e.ktilde). -/
theorem point_real {kt kp psi g ein r : ℝ} (h : psi = r * kt + ein - kp - g) :
    ENNReal.ofReal |kt - kp| ≤ ENNReal.ofReal |psi| + ENNReal.ofReal |g| + ENNReal.ofReal |ein| +
      ENNReal.ofReal |1 - r| * ENNReal.ofReal |kt| := by
  have e1 : kt - kp = psi + g - ein + (1 - r) * kt := by rw [h]; ring
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e1, ← abs_mul]
  calc |psi + g - ein + (1 - r) * kt| ≤ |psi + g - ein| + |(1 - r) * kt| := abs_add_le _ _
    _ ≤ |psi + g| + |ein| + |(1 - r) * kt| := by gcongr; exact abs_sub _ _
    _ ≤ |psi| + |g| + |ein| + |(1 - r) * kt| := by gcongr; exact abs_add_le _ _

/-- `Σ'_{e'} g e' = Σ'_{fs : Fin 1 → Link} g (fs 0)`. -/
theorem tsum_fin_one (g : Link ℤ → ℝ≥0∞) : ∑' e' : Link ℤ, g e' = ∑' fs : Fin 1 → Link ℤ, g (fs 0) :=
  ((Equiv.funUnique (Fin 1) (Link ℤ)).tsum_eq g).symm

/-- The pointwise bound at `(e, fs 0)`: `|K̃_{m+1} - K̃_m'| ≤ |Ψ''| + |E[𝓡'']| + |E''| + |1 - r| |K̃_{m+1}|`. -/
theorem ktilde_point (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (H : HaarChart N) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : MeasureTheory.Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) (e : Link ℤ) (fs : Fin 1 → Link ℤ) (a : LieIdx N)
    (hsym : ((wtData hNo F m hm1.prev 0).kernel.prime K.params).IsSymm)
    (hs : Summable fun i => |dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) 0
      (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)|) :
    ENNReal.ofReal |(F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e (fs 0)| ≤
      ENNReal.ofReal |PsiDerivZ F m hm1 (wtData hNo F m hm1.prev) H 0 P Z (0 : Field ℤ (Lie N))
        (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| +
      ENNReal.ofReal |∑' p : F.RemIdx m 0 × (Fin 2 → Link ℤ),
        remGaussTerm F m hm1.prev (wtData hNo F m hm1.prev) P Z
          ((wtData hNo F m hm1.prev 0).kernel.jmap K.params) 0 (Fin.cons e fs : Fin 2 → Link ℤ)
          (fun _ => lieBasis N a) p.1 p.2| +
      ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
          (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| +
      ENNReal.ofReal |1 - F.βs (m + 1) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2| *
        ENNReal.ofReal |F.Kt (m + 1) hm1 e (fs 0)| := by
  have hs' := Summable.of_abs hs
  have hsplit := Summable.tsum_sum (hs'.comp_injective Sum.inl_injective)
    (hs'.comp_injective Sum.inr_injective)
  have hpsi := psi_zero_eq F m hm1 (wtData hNo F m hm1.prev) H P Z e fs (lieBasis N a) hsym
  rw [hsplit, sbar_inl_zero hNo F hm1, Lib.Taylor.inner_basis_self] at hpsi
  refine point_real ?_
  rw [hpsi]
  simp only [mul_one]
  rw [wtData_kernel hNo F m hm1.prev 0]

/-- A basis index (the Lie algebra is not zero for `N ≥ 2`). -/
def idx0 (hN : 2 ≤ N) : LieIdx N :=
  ⟨0, Nat.pos_of_ne_zero fun h => YMFlow.Lib.Resolvent.finrank_Lie_ne_zero hN (by exact_mod_cast h)⟩

theorem w_eq (e : Link ℤ) (fs : Fin 1 → Link ℤ) :
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) : ℝ)) ^ (4 : ℝ)) =
      ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) := by
  rw [tupleDiam_cons_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **(e.ktilde)** (09:430-434) for the data `W̃_m` of order one and the second derivatives `E''` at `0`
of the `E`-terms of `S̄_{m+1}` bounded as in `hE`. -/
theorem ktilde (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hCmp : M2.Comparison.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K) (H : HaarChart N)
    {CR : ℝ → ℝ → ℝ} (hData : M2.OneStepDataWith K 0 (wtData hNo) 1 K.C CR) {δ CE : ℝ} (hδ : 0 < δ)
    (hE : ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : Link ℤ) (a : LieIdx N),
      ∑' fs : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) : ℝ)) ^ (4 : ℝ)) *
          ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
            (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤
        ENNReal.ofReal (CE * F.βs m ^ (-(1 : ℝ) / 2 + δ))) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
        ENNReal.ofReal (Ck * F.βs m ^ (-(1 : ℝ) / 2 + δ)) := by
  obtain ⟨C1, hC1⟩ := hCmp K.c (nC hNo) 0 1 K.C CR H 0 4 (by norm_num) δ hδ
  obtain ⟨C2, hC2⟩ := hGA.2.2 K.c (nC hNo) 0 1 K.C CR 4 (by norm_num) δ hδ
  obtain ⟨η, ν, hη, hη1, hν, hk⟩ := kclass hNo
  obtain ⟨c₁, C₁', hc₁, hbody⟩ := hFl η ν hη hη1 hν
  have hkap : 0 ≤ kappa N := by unfold kappa; positivity
  have hlb : 0 ≤ Real.log K.b :=
    Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b))
  set Cr : ℝ := 2 * kappa N * Real.log K.b with hCr
  have hCr0 : 0 ≤ Cr := by positivity
  set CK : ℝ := YMFlow.Lib.Series.polyA ν 4 * η⁻¹ with hCK
  have hCK0 : 0 ≤ CK := mul_nonneg (YMFlow.Lib.Series.polyA_pos ν 4).le (inv_pos.2 hη).le
  refine ⟨|C1| + |C2| + |CE| + Cr * CK, by positivity, ?_⟩
  intro F m hm1
  have hβ3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hβ1 : 1 ≤ F.βs m := by linarith
  set z : ℝ := -(1 : ℝ) / 2 + δ with hz
  have hbz : 0 ≤ F.βs m ^ z := by positivity
  obtain ⟨Ω, hMS, P, Z, hZ⟩ := (hC2 (wtData hNo) hData F m hm1).1
  letI := hMS
  obtain ⟨hcB, hpsi⟩ := hC1 (wtData hNo) hData F m hm1 Ω P Z hZ
  obtain ⟨-, hga⟩ := (hC2 (wtData hNo) hData F m hm1).2 Ω P Z hZ
  have hsym : ((wtData hNo F m hm1.prev 0).kernel.prime K.params).IsSymm := by
    rw [wtData_kernel]; exact (hbody _ (hk F m hm1.prev).1).2.1.2.1.1
  set a := idx0 K.two_le_N
  have h0 : ∀ e' : Link ℤ, ‖(0 : Field ℤ (Lie N)) e'‖ ≤ Real.log (F.βs m) ^ (4 : ℝ) := fun _ => by
    rw [Pi.zero_apply, norm_zero]; exact Real.rpow_nonneg (Real.log_nonneg hβ1) _
  unfold Kern.norm4
  refine iSup_le fun e => ?_
  rw [tsum_fin_one (fun e' => ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
    (‖(F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e e'‖₊ : ℝ≥0∞))]
  have hpt := fun fs : Fin 1 → Link ℤ => ktilde_point hNo F m hm1 H P Z e fs a hsym
    ((hcB 0 h0).2.2 1 (by simp) (Fin.cons e fs) (fun _ => lieBasis N a)).1.1
  -- the four sums
  have hS1 : ∑' fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
      ENNReal.ofReal |PsiDerivZ F m hm1 (wtData hNo F m hm1.prev) H 0 P Z (0 : Field ℤ (Lie N))
        (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤ ENNReal.ofReal (|C1| * F.βs m ^ z) := by
    refine le_trans (ENNReal.tsum_le_tsum fun fs => ?_) ((le_normDOf_one hβ1 e).trans (hpsi.trans ?_))
    · rw [← w_eq, ← Real.enorm_eq_ofReal_abs]
      exact mul_le_mul' le_rfl (YMFlow.Lib.Gaussian.le_coordDerivMax _ fun _ => a)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) (le_of_eq ?_) (by positivity)
        (abs_nonneg _))
      congr 1; rw [hz]; norm_num
  have hS2 : ∑' fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
      ENNReal.ofReal |∑' p : F.RemIdx m 0 × (Fin 2 → Link ℤ),
        remGaussTerm F m hm1.prev (wtData hNo F m hm1.prev) P Z
          ((wtData hNo F m hm1.prev 0).kernel.jmap K.params) 0 (Fin.cons e fs : Fin 2 → Link ℤ)
          (fun _ => lieBasis N a) p.1 p.2| ≤ ENNReal.ofReal (|C2| * F.βs m ^ z) := by
    refine le_trans (ENNReal.tsum_le_tsum fun fs => ?_) ((le_normDOf_one hβ1 e).trans (hga.trans ?_))
    · rw [← w_eq, ← Real.enorm_eq_ofReal_abs]
      exact mul_le_mul' le_rfl (YMFlow.Lib.Gaussian.le_coordDerivMax _ fun _ => a)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by rw [hz]; linarith)
  have hS3 : ∑' fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
      ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
          (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤ ENNReal.ofReal (|CE| * F.βs m ^ z) := by
    simp_rw [← w_eq]
    exact (hE F m hm1 e a).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hbz))
  have hS4 : ∑' fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
      (ENNReal.ofReal |1 - F.βs (m + 1) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2| *
        ENNReal.ofReal |F.Kt (m + 1) hm1 e (fs 0)|) ≤ ENNReal.ofReal (Cr * F.βs m ^ z) * ENNReal.ofReal CK := by
    have e1 : ∀ fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
        (ENNReal.ofReal |1 - F.βs (m + 1) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2| *
          ENNReal.ofReal |F.Kt (m + 1) hm1 e (fs 0)|) =
        ENNReal.ofReal |1 - F.βs (m + 1) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2| *
          (ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) * ENNReal.ofReal |F.Kt (m + 1) hm1 e (fs 0)|) :=
      fun fs => by ring
    simp_rw [e1]
    rw [ENNReal.tsum_mul_left, ← tsum_fin_one (fun e' => ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
      ENNReal.ofReal |F.Kt (m + 1) hm1 e e'|)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (ratio_bound F hm1 hδ.le)) (row4_le hν (hk F (m + 1) hm1).1 e)
  have hnn : ∀ fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
      (‖(F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e (fs 0)‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ((1 + (ldist e (fs 0) : ℝ)) ^ 4) *
      ENNReal.ofReal |(F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e (fs 0)| := fun fs => by
    rw [← YMFlow.Lib.OneStep.ofReal_norm_eq_coe, Real.norm_eq_abs]
  rw [tsum_congr hnn]
  refine (ENNReal.tsum_le_tsum fun fs => mul_le_mul' le_rfl (hpt fs)).trans ?_
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
  refine (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end YMFlow.M2.Proofs.Start
