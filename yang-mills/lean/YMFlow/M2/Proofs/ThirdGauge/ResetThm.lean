module

public import YMFlow.M2.Proofs.ThirdGauge.Reset
public import YMFlow.M2.Proofs.ThirdGauge.Indep
import YMFlow.Lib.Graphs.Graphs04
public import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Poly.Poly04
import YMFlow.Lib.Taylor.Taylor16

/-!
# x.thirdgauge: the clause `Reset` (e.reset, 10:291-306)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- The constant of (e.reset): the good events, the bad events, small `β_m`. -/
@[expose] def resetC (K : Construction N ε) (CB CL Ccov Ke Cgr Ctl Clc Cg x : ℝ) : ℝ :=
  ((max Clc 0 + max Cg 0) * Lib.Laplace.Cbeta K ^ |x| + max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 *
    (648 * (Fintype.card (LieIdx N) : ℝ) * Ke + max Cgr 0 + max Ctl 0)) +
  max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Real.exp (max (max 2 Ccov)
    (2 * (Fintype.card (LieIdx N) : ℝ) * CL * 324) * |max CB 1 - x|)

/-- (e.reset) for one instance. -/
theorem reset_inst (Dt : ContractionData K u cdec Cdec C2 C3) {m j : ℕ} (hm : m ≤ Dt.M)
    (hj : IsHalvingDepth K.b (Dt.βs m) j) (hjm : j ≤ m) (e₁ : Link ℤ) (B : Field ℤ (Lie N))
    {D D' CB c CL Ccov Ke Cgr Ctl Clc Cg ε₁ w x : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) (hBs : ∀ f, f ∉ nearLinks (Dt.βs m) e₁ → B f = 0)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : ℕ → Ω₀ → Field ℤ (Lie N)}
    (hZ : IsLevelFamily K.params (m - j) j P Z) (f : Link ℤ)
    (hD : 3 ≤ D) (hDD : D + 2 ≤ D') (hCL : 0 ≤ CL)
    (hε₁ : 0 < ε₁) (hKe0 : 0 ≤ Ke) (hw : w = max CB 1 + |u| + 1) (hx : x = -(u + 1 / 2) + ε₁)
    (hCB : ∀ A, wlRowNorm (Dt.R (m - j)) 2 A f 1 ≤ ENNReal.ofReal (CB * Dt.βs (m - j) ^ CB))
    (hLj : _root_.YMFlow.M2.LiftAll.BodyOf K.params c CL (Kseq K.params (m - j))
      (Kseq K.params (m - j + j)) (Jmulti K.params (m - j) j) j)
    (hCov : ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
      _root_.YMFlow.Covariance.Realization K.params (m - j) j P Z →
        _root_.YMFlow.Covariance.Body K.params Ccov (m - j) j P Z)
    (hGr : P {ω | ENNReal.ofReal (Real.log (Dt.βs (m - j)) ^ D') <
      weightedSup (telescopeField K.params (m - j) j B Z 0 ω) f D'} ≤
        ENNReal.ofReal (Cgr * Dt.βs m ^ (-w)))
    (hTl : ∀ A : Field ℤ (Lie N), weightedSup A f D ≤ ENNReal.ofReal (Real.log (Dt.βs (m - j)) ^ D) →
      ∀ (Zt : Ω₀ → Field ℤ (Lie N)) (Γt : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ),
        IsCentredGaussianField P Zt Γt →
        (∀ g a, Γt (g, a) (g, a) ≤ Real.log (Dt.βs (m - j)) ^ (2 * D)) →
        P {ω | ENNReal.ofReal (Real.log (Dt.βs (m - j)) ^ (D + 2)) < weightedSup (A + Zt ω) f (D + 2)} ≤
          ENNReal.ofReal (Ctl * Dt.βs (m - j) ^ (-w)))
    (hLc : ∀ Y Y' : Field ℤ (Lie N), (∀ g ∈ nearLinks (Dt.βs (m - j)) f, Y g = Y' g) →
      coefRowNorm (l' := 2) (fun es Xs => (Dt.R (m - j)).deriv Y es Xs - (Dt.R (m - j)).deriv Y' es Xs)
        f 1 ≤ ENNReal.ofReal (Clc * Dt.βs (m - j) ^ (-w)))
    (hGg : ∀ ψ : Pt ℤ → Lie N, (∀ y, ‖ψ y‖ ≤ Real.log (Dt.βs (m - j)) ^ (D' + 3) *
        (1 + (pdist f.1 y : ℝ)) ^ (D' + 3)) →
      ∀ Y : Field ℤ (Lie N), weightedSup Y f (D' + 3) ≤
        ENNReal.ofReal (Real.log (Dt.βs (m - j)) ^ (D' + 3)) →
      coefRowNorm (l' := 2) (fun es Xs => (Dt.R (m - j)).deriv (Y + grad ψ) es Xs -
        (Dt.R (m - j)).deriv Y es Xs) f (D' + 3) ≤ ENNReal.ofReal (Cg * Dt.βs (m - j) ^ x))
    (hKe : ∀ L : ℝ, 1 ≤ L → L ^ 16 * Real.exp (-(1 / (((Fintype.card (LieIdx N) : ℝ) + 1) ^ 2 *
      (2 * max Ccov 1)) * L ^ 4)) ≤ Ke * Real.exp (-(w * L))) :
    AEMeasurable (fun ω => wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0)
        P ∧
      ∫⁻ ω, wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0 ∂P ≤
        starNorm (Dt.R (m - j)) D +
          ENNReal.ofReal (resetC K CB CL Ccov Ke Cgr Ctl Clc Cg x * Dt.βs m ^ x) := by
  have hZP : IsProbabilityMeasure P := hZ.1
  have hmj : m - j + j = m := Nat.sub_add_cancel hjm
  have hβ3 : 3 ≤ Dt.βs m := Dt.hyp.three_le m hm
  obtain ⟨hb1, hb2⟩ : Dt.βs m ≤ Dt.βs (m - j) ∧ Dt.βs (m - j) ≤ Lib.Laplace.Cbeta K * Dt.βs m := by
    have h := Lib.Laplace.levels_between Dt (m' := m - j) (n := j) (j := j) (by rw [hmj]; exact hm)
      (by rw [hmj]; exact hj) le_rfl (k := 0) (Nat.zero_le _)
    rw [hmj] at h; simpa using h
  have hCb := Lib.Laplace.one_le_Cbeta K
  have hβ1 : 1 ≤ Dt.βs m := by linarith
  refine ⟨((Lib.Taylor.measurable_wlRowNorm (Dt.R (m - j)) (by norm_num : 2 < 3) f 0).comp
    (measurable_X hZ B 0)).aemeasurable, ?_⟩
  have hKB : 0 ≤ max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 :=
    mul_nonneg (by have := le_max_right CB 1; linarith) (Real.rpow_nonneg (by linarith) _)
  have hBnd : ∀ ω, wlRowNorm (Dt.R (m - j)) 2 (telescopeField K.params (m - j) j B Z 0 ω) f 0 ≤
      ENNReal.ofReal (max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Dt.βs m ^ max CB 1) := fun ω => by
    refine (Lib.Misc.coefRowNorm_mono _ f zero_le_one).trans ((hCB _).trans (ENNReal.ofReal_le_ofReal ?_))
    have := Lib.Misc.bound_pow (C := CB) (by linarith : 1 ≤ Dt.βs (m - j)) hb2
    rwa [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc] at this
  have hx0 : 0 ≤ Dt.βs m ^ x := Real.rpow_nonneg (by linarith) _
  have hd0 : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
  by_cases hs : Real.log (Dt.βs m) < max (max 2 Ccov) (2 * (Fintype.card (LieIdx N) : ℝ) * CL * 324)
  · refine (lintegral_mono hBnd).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine le_trans (ENNReal.ofReal_le_ofReal ((small_arith hβ1 hs hKB).trans
      (mul_le_mul_of_nonneg_right ?_ hx0))) le_add_self
    unfold resetC
    have := le_max_right Clc 0; have := le_max_right Cg 0; have := le_max_right Cgr 0
    have := le_max_right Ctl 0
    have : 0 ≤ Lib.Laplace.Cbeta K ^ |x| := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 *
      (648 * (Fintype.card (LieIdx N) : ℝ) * Ke + max Cgr 0 + max Ctl 0) := by positivity
    nlinarith
  · push Not at hs
    have hL2 : 2 ≤ Real.log (Dt.βs m) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
    have hLC : Ccov ≤ Real.log (Dt.βs m) :=
      le_trans (le_trans (le_max_right 2 Ccov) (le_max_left _ _)) hs
    have hLA := le_trans (le_max_right _ _) hs
    have hLL : Real.log (Dt.βs m) ≤ Real.log (Dt.βs (m - j)) := Real.log_le_log (by linarith) hb1
    have hS : ∀ g, g ∉ Lib.Graphs.nearFin ⌊Real.log (Dt.βs m) ^ 4⌋₊ e₁ → B g = 0 :=
      fun g hg => hBs g fun h => hg (Lib.Graphs.mem_nearFin h)
    obtain ⟨A, Zt, Γt, hA, hZt, hΓ, hae⟩ := decomp hCL hLj hCov B _ hS hB hZ
    have hA' : ∀ g, ‖A g‖ ≤ Real.log (Dt.βs (m - j)) ^ D / 2 := fun g =>
      a_bound hj (by linarith) hb1 (by linarith) (by linarith) hLA hd0 hCL (Nat.cast_nonneg _)
        (Lib.Graphs.card_nearFin_le (one_le_pow₀ (by linarith)) e₁) (hA g)
    refine (reset_large (Dt.R (m - j)) f (fun ω => telescopeField K.params (m - j) j B Z 0 ω)
      (hL2.trans hLL) (hLC.trans hLL) hD hDD A Zt hA' hZt hΓ hae hBnd
      (e1_bound hZt hΓ hKe (by linarith) (by linarith) f) hGr
      (fun h1 h2 h3 => hTl A h1 Zt Γt h2 h3) hLc hGg).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((large_arith hβ1 hb1 hb2 hCb (le_max_right _ _) hε₁ hw hx hKB
      (p1 := 648 * (Fintype.card (LieIdx N) : ℝ) * Ke) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hx0)))
    unfold resetC
    have : 0 ≤ max CB 1 * Lib.Laplace.Cbeta K ^ max CB 1 * Real.exp (max (max 2 Ccov)
      (2 * (Fintype.card (LieIdx N) : ℝ) * CL * 324) * |max CB 1 - x|) := by positivity
    linarith

/-- **`Reset`** (e.reset). -/
theorem reset (hL : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hG : _root_.YMFlow.M2.GaugeStep.Stmt N ε K) (hLift : _root_.YMFlow.M2.LiftAll.Stmt N ε K)
    (hC : _root_.YMFlow.Covariance.Stmt N ε K) (hU : _root_.YMFlow.Uniform.Stmt N ε K) :
    ThirdGauge.Reset N ε K := by
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  have hGrowth := growth hL hU hC
  obtain ⟨hBd, -, hLoc, -, -, hTail, -⟩ := hL
  obtain ⟨c, CL, -, hCL, hLiftj⟩ := hLift
  obtain ⟨Ccov, -, hCov⟩ := hC
  obtain ⟨CB, hCB⟩ := hBd u cdec Cdec C2 C3 1 le_rfl
  have hw0 : 0 ≤ max CB 1 + |u| + 1 := by
    have := le_max_right CB 1; have := abs_nonneg u; linarith
  obtain ⟨D₀, hD₀⟩ := hGrowth u cdec Cdec C2 C3 D (by linarith)
  have hDD : D + 2 ≤ max D₀ (D + 2) := le_max_right _ _
  obtain ⟨Cgr, hGr⟩ := hD₀ (max D₀ (D + 2)) (le_max_left _ _) _ hw0
  obtain ⟨Ctl, hTl⟩ := hTail u cdec Cdec C2 C3 D (by linarith) _ hw0
  obtain ⟨Clc, hLc⟩ := hLoc u cdec Cdec C2 C3 1 le_rfl _ hw0
  obtain ⟨Cg, hGg⟩ := hG u cdec Cdec C2 C3 (max D₀ (D + 2) + 3) (by linarith) ε₁ hε₁
  obtain ⟨Ke, hKe0, hKe⟩ := Lib.Poly.poly_exp_le
    (c := 1 / (((Fintype.card (LieIdx N) : ℝ) + 1) ^ 2 * (2 * max Ccov 1)))
    (by have := le_max_right Ccov 1; positivity) hw0
  refine ⟨resetC K CB CL Ccov Ke Cgr Ctl Clc Cg (-(u + 1 / 2) + ε₁),
    fun Dt m hm j hj hjm e₁ B hB hBs Ω₀ _ P Z hZ f => ?_⟩
  have hm' : m - j ≤ Dt.M := (Nat.sub_le m j).trans hm
  have hmm : m - (m - j) = j := by omega
  have hGr' := hGr Dt m hm j hj (m - j) rfl B hB Ω₀ P Z (by rw [hmm]; exact hZ) 0 (Nat.zero_le _) f
  rw [hmm] at hGr'
  have h0 : ∀ D'' : ℝ, weightedSup (0 : Field ℤ (Lie N)) f D'' ≤
      ENNReal.ofReal (Real.log (Dt.βs (m - j)) ^ D'') := fun D'' => by simp [weightedSup]
  exact reset_inst Dt hm hj hjm e₁ B hB hBs hZ f hD hDD hCL.le hε₁ hKe0 rfl rfl
    (fun A => (hCB Dt (m - j) hm' 2 (by norm_num) A f).1) ((hLiftj j).1 (m - j)) ((hCov (m - j) j).2)
    hGr' (fun A hA Zt Γt hZt hΓ => hTl Dt (m - j) hm' f A hA Ω₀ P Zt Γt hZ.1 hZt hΓ)
    (fun Y Y' h => hLc Dt (m - j) hm' 2 (by norm_num) Y Y' f h)
    (fun ψ hψ Y hY => (hGg Dt (m - j) hm' f ψ hψ Y 0 hY (h0 _) 0 (by simp)).2) hKe

end YMFlow.M2.Proofs.ThirdGauge
