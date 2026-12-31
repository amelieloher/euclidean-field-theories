module

public import YMFlow.M1.Proofs.Backstep.Core
public import YMFlow.M1.Proofs.Backstep.T3
public import YMFlow.M1.Proofs.Backstep.BridgeApp
public import YMFlow.M1.Proofs.Backstep.InstS
public import YMFlow.M1.Proofs.Backstep.Inst
public import YMFlow.M1.Proofs.Backstep.AsymEv
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.PJ1
import YMFlow.Lib.OneStep.OneStep01

/-!
# Backstep, helper: Statement 8.7 for `N ≥ 2`

The constants are taken from the other statements, the threshold from the asymptotics; for an
instance the setting of Definition 6.6 is built from Statement 8.4 and `core` bounds the left side.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem stmt_ge2 (hN : 2 ≤ N) (hW : Weak.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hGC : GaussCompare.Stmt N) (hTG : TreeGauge.Stmt N) (hKF : KForm.Stmt N ε K)
    (hData : Data.Stmt N ε K) (hCL : CondLaw.Stmt N ε K) (hJen : Jensen.Stmt N ε K)
    (hPZ : PolyZero.Stmt N ε K) (hFo : Forms.Stmt N ε K) (hPL : PolyLocal.Stmt N ε K)
    (hTP : TreePoly.Stmt N) (hBm : Bmoments.Stmt N ε K) (hMS : ManySteps.Stmt N ε K) :
    _root_.YMFlow.Backstep.Stmt N ε K := by
  intro c₁ hc ν ε₁ hν hε₁ hε₁8
  obtain ⟨χ₀, hχ⟩ := exists_cutoffSpec
  obtain ⟨-, hT, hTr, -, -⟩ := hTG
  obtain ⟨cB, A₀B, C₀, Cp, hcB, hA₀B, hBall⟩ := hBm c₁ hc
  obtain ⟨cW, hcW, -, hTPc⟩ := hTP hN c₁ hc
  obtain ⟨Ctp, hTPC⟩ := hTPc ν hν 4
  obtain ⟨cM, hcM, ⟨ν', CQ, hν', hMSC⟩, -⟩ := hMS ν hν 4
  obtain ⟨A₀J, hA₀J, hJ⟩ := hJen.2.1 c₁ hc χ₀ 10 (by norm_num)
  obtain ⟨A₀P, hA₀P, hPz⟩ := T3_bound hPZ.1 hPL hc hχ hν hε₁
  obtain ⟨CG, cF, CFl, CF, hCG, hcF, hCFl, hbrA⟩ :=
    bridge_app hGC hFl hKF hFo hε₁ (by linarith)
  obtain ⟨-, cD, A₀D, hcD, hA₀D, hD⟩ := hData.1
  have hκ : 0 ≤ kappa N * Real.log K.b := Lib.Laplace.kappa_b_nonneg
  obtain ⟨X, hX10, hX⟩ := asym_ev (2 * (A₀J + A₀P + A₀D + A₀B)) cW cB ν cF cD K.b
    (Ktot (max C₀ 0) Ctp CG CFl (Lib.Misc.Sp cF) (2 * max CF 0) (kappa N * Real.log K.b) (2 * max CQ 0)
      (((N : ℝ) ^ 2 - 1) ^ 4)) ε₁ hcW hcB hν hε₁
  refine ⟨max (Real.exp X) 1, by positivity, ?_⟩
  intro cstar hcstar βbar1 hLH X₀ hX₀ β hβ L hLd F hF hCβ m' hm'1 hm'2 hm1 P hP hgrad
  set M := K.levelM β with hM
  set B := F.βs M with hBdef
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hCβ)
  set x := Real.log B with hxdef
  have hBx : Real.exp x = B := Real.exp_log hBpos
  have hxX : X ≤ x := by
    rw [hxdef, Real.le_log_iff_exp_le hBpos]; exact (le_max_left _ _).trans hCβ
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hX x hxX
  have hx10 : 10 ≤ x := hX10.trans hxX
  have hx1 : 1 ≤ x := by linarith
  -- the levels (Statement 3.1(ii))
  have hhalf := ((hLH.2 β hβ).2.2.2.2.2.2.2 L hLd F hF).2.2.1
  obtain ⟨hα1', hα2'⟩ := hhalf (m' - M) (by omega)
  obtain ⟨hβ1', hβ2'⟩ := hhalf (m' + 1 - M) (by omega)
  rw [show M + (m' - M) = m' by omega] at hα1' hα2'
  rw [show M + (m' + 1 - M) = m' + 1 by omega] at hβ1' hβ2'
  set α := F.βs m' with hαdef
  set β' := F.βs (m' + 1) with hβ'def
  have hα1 : Real.exp x / 2 ≤ α := by rw [hBx]; exact hα1'
  have hα2 : α ≤ Real.exp x := by rw [hBx]; exact hα2'
  have hβ1 : Real.exp x / 2 ≤ β' := by rw [hBx]; exact hβ1'
  have hβ2 : β' ≤ Real.exp x := by rw [hBx]; exact hβ2'
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hα1
  have hβ'pos : 0 < β' := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hℓ1, hℓ2⟩ := log_bounds hx10 hα1 hα2
  set ℓ := Real.log α with hℓdef
  have hℓpos : 0 < ℓ := by linarith
  have hαJ : A₀J ≤ α := by linarith
  have hαP : A₀P ≤ α := by linarith
  have hαD : A₀D ≤ α := by linarith
  have hBB : A₀B ≤ B := by linarith
  -- the radius
  set R := _root_.YMFlow.Backstep.radiusY F β with hRdef
  have hR1 : x ^ 6 ≤ (R : ℝ) := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ x ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hRpos : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_pow₀ hx1) hR1
    exact_mod_cast this
  -- Statement 8.4 at `m'` and `m'+1`
  have hcs := hcstar.mem_Ioc
  obtain ⟨hBmeas, hBbd, h4m, -, -, -, -, -⟩ := hBall cstar hcs.1 hcs.2 βbar1 hLH X₀ hX₀ β hβ L hLd F
    hF m' hm'1 (by omega) hm1.prev hBB
  obtain ⟨hB'meas, hB'bd, h4m', -, -, hmeasU, hprobU, hB'U⟩ := hBall cstar hcs.1 hcs.2 βbar1 hLH
    X₀ hX₀ β hβ L hLd F hF (m' + 1) (by omega) (by omega) hm1 hBB
  have hb1 : 1 ≤ K.b := K.b_pos
  have h4b : 4 * R ≤ 4 * K.b * R := Nat.mul_le_mul_right R (by omega)
  have h4R : 4 * R < (F.side m' : ℕ) := lt_of_le_of_lt h4b h4m
  have h4R' : 4 * R < (F.side (m' + 1) : ℕ) := lt_of_le_of_lt h4b h4m'
  obtain ⟨hWlt, hWle⟩ := hW F m' hm1
  obtain ⟨-, hLc, -⟩ := hD F m' hm1 hαD
  obtain ⟨hp1, hp2, hp3⟩ := poly_ten hx10 hℓ1
  have hsq_e : Real.sqrt (Real.exp x / 2) ≤ Real.sqrt β' := Real.sqrt_le_sqrt hβ1
  have hsq_eα : Real.sqrt (Real.exp x / 2) ≤ Real.sqrt α := Real.sqrt_le_sqrt hα1
  have hx27 : x ^ 9 ≤ 2 * x ^ 27 := by
    have : x ^ 9 ≤ x ^ 27 := pow_le_pow_right₀ hx1 (by norm_num)
    have : 0 ≤ x ^ 27 := by positivity
    linarith
  have hx9 : x ^ 9 < Real.sqrt β' := by linarith
  have hℓ10 : ℓ ^ (10 : ℝ) = ℓ ^ (10 : ℕ) := rpow_ten
  -- the event `𝒰` of Statement 8.4 at `m' + 1`
  set U𝒰 := {V : F.Coarse m' | SmallPlaqT R (β' ^ (-(1 / 2 : ℝ)) * Real.log β' ^ 2) V}
    with hU𝒰
  haveI := Lib.Misc.isProbabilityMeasure_law F (m' + 1) hm1
  have hprobS : Real.exp (-(ℓ ^ (10 : ℝ))) ≤ (F.law (m' + 1) hm1 U𝒰).toReal := by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hprobU
    have h2 : Real.exp (-(cB * x ^ 4)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(ℓ ^ (10 : ℝ))) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by rw [hℓ10]; linarith)
    have h4 := Real.exp_neg_one_lt_d9
    linarith
  have hsqα : Real.sqrt α ≤ Real.sqrt 2 * Real.sqrt β' := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsβ'pos : 0 < Real.sqrt β' := Real.sqrt_pos.2 hβ'pos
  have hsαpos : 0 < Real.sqrt α := Real.sqrt_pos.2 hαpos
  have hαs : α ^ (-(1 / 2 : ℝ)) = (Real.sqrt α)⁻¹ := by
    rw [← Lib.Misc.sinv_eq_sqrt hαpos, inv_inv]
  have hMα : x ^ 9 / Real.sqrt β' ≤ α ^ (-(1 / 2 : ℝ)) * ℓ ^ (10 : ℝ) := by
    rw [hαs, hℓ10, div_le_iff₀ hsβ'pos]
    have : Real.sqrt 2 * x ^ 9 * Real.sqrt β' ≤ ℓ ^ 10 * Real.sqrt β' :=
      mul_le_mul_of_nonneg_right hp2 hsβ'pos.le
    calc x ^ 9 = (Real.sqrt α)⁻¹ * (Real.sqrt α * x ^ 9) := by field_simp
      _ ≤ (Real.sqrt α)⁻¹ * (Real.sqrt 2 * Real.sqrt β' * x ^ 9) := by gcongr
      _ = (Real.sqrt α)⁻¹ * (Real.sqrt 2 * x ^ 9 * Real.sqrt β') := by ring
      _ ≤ (Real.sqrt α)⁻¹ * (ℓ ^ 10 * Real.sqrt β') := by gcongr
      _ = (Real.sqrt α)⁻¹ * ℓ ^ 10 * Real.sqrt β' := by ring
  have hlo : ℓ ^ 6 ≤ 2 * (R : ℝ) + 1 := by
    have : ℓ ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by linarith) hℓ2 6
    linarith
  have hhi : 2 * (R : ℝ) + 1 ≤ ℓ ^ (10 : ℝ) := by rw [hℓ10]; linarith
  let S := Lib.Misc.mkS F m' hm1 c₁ χ₀ R U𝒰 X₀ hX₀ hRpos hlo hhi (by omega) hmeasU hprobS
    (fun V hV e he => ⟨(Lib.Misc.event_of hT hRpos h4R' hX₀ hx9 V (hB'U V hV) e he).1,
      (Lib.Misc.event_of hT hRpos h4R' hX₀ hx9 V (hB'U V hV) e he).2.trans hMα⟩)
  have hSs : S.s = α ^ (-(1 / 2 : ℝ)) := rfl
  have hsinv : S.s⁻¹ = Real.sqrt α := Lib.Misc.sinv_eq_sqrt hαpos
  -- the polynomial `Q` of Statement 8.5 for one step
  obtain ⟨Q, -, hJQ, hQc, hQnc', -⟩ := hMSC m' 1 P hP hgrad
  have hCQ : |Q.const| ≤ max CQ 0 := hQc.trans (le_max_left _ _)
  have hQle : Q.wnormNC 0 ≤ ENNReal.ofReal (max CQ 0) := by
    refine (Lib.OneStep.wnormNC_mono Q hν'.le).trans (hQnc'.trans (ENNReal.ofReal_le_ofReal ?_))
    have : Real.exp (-(cM * ((1 : ℕ) : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
    calc CQ * Real.exp (-(cM * ((1 : ℕ) : ℝ))) ≤ max CQ 0 * Real.exp (-(cM * ((1 : ℕ) : ℝ))) := by
          gcongr; exact le_max_left _ _
      _ ≤ max CQ 0 * 1 := by gcongr
      _ = max CQ 0 := mul_one _
  have hQnc : Q.wnormNC 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQle
  have hQNC : (Q.wnormNC 0).toReal ≤ max CQ 0 :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) hQle
  have hQw : (Q.wnorm 0).toReal ≤ 2 * max CQ 0 := by
    have := toReal_wnorm_zero_le Q hQnc; linarith
  -- the remaining inputs of `core`
  have h27 : ℓ ^ (2 * (10 : ℝ) + 7) ≤ x ^ 27 := by
    rw [rpow_27]; exact pow_le_pow_left₀ (by linarith) hℓ2 27
  have hbig : 2 * ℓ ^ (2 * (10 : ℝ) + 7) < S.s⁻¹ := by
    rw [hsinv]; linarith
  have hrA : 1 ≤ 2 * ℓ ^ (2 * (10 : ℝ) + 7) := by
    have : 1 ≤ ℓ ^ (2 * (10 : ℝ) + 7) := by
      rw [rpow_27]; exact one_le_pow₀ (by linarith)
    linarith
  have hsW : S.s ≤ cW / (S.RY * (2 * ℓ ^ (2 * (10 : ℝ) + 7))) := by
    have hRr : (S.RY : ℝ) * (2 * ℓ ^ (2 * (10 : ℝ) + 7)) ≤ 4 * x ^ 33 := by
      have hR' : (S.RY : ℝ) ≤ 2 * x ^ 6 := by
        have : 1 ≤ x ^ 6 := one_le_pow₀ hx1
        show (R : ℝ) ≤ _; linarith
      calc (S.RY : ℝ) * (2 * ℓ ^ (2 * (10 : ℝ) + 7)) ≤ (2 * x ^ 6) * (2 * x ^ 27) := by
            gcongr
          _ = 4 * x ^ 33 := by ring
    have hpos : 0 < (S.RY : ℝ) * (2 * ℓ ^ (2 * (10 : ℝ) + 7)) := by
      have : (1 : ℝ) ≤ S.RY := by exact_mod_cast hRpos
      positivity
    rw [le_div_iff₀ hpos, hSs, hαs, inv_mul_le_iff₀ hsαpos]
    calc (S.RY : ℝ) * (2 * ℓ ^ (2 * (10 : ℝ) + 7)) ≤ cW * Real.sqrt (Real.exp x / 2) :=
          hRr.trans e3
      _ ≤ cW * Real.sqrt α := by gcongr
      _ = Real.sqrt α * cW := mul_comm _ _
  have hϱ : 1 ≤ (Real.sqrt β')⁻¹ * S.s⁻¹ := by
    rw [hsinv, inv_mul_eq_div, one_le_div hsβ'pos]
    exact Real.sqrt_le_sqrt hWlt.le
  have hbr0 := fun V => hbrA F m' hm1 S rfl hν P hP V (Real.rpow_nonneg hℓpos.le (10 : ℝ))
    (norm_Bfld_le S hαpos hℓpos.le V)
  have hK₄ := (abs_nonneg _).trans (hbr0 (fun _ => 1))
  have hJS := hJ F m' hm1 S hαJ
  have hside : (K.b : ℤ) * (2 * S.RY + 1) ≤ ((F.side m' : ℕ) : ℤ) := by
    have : K.b * (2 * R + 1) ≤ 4 * K.b * R := by
      calc K.b * (2 * R + 1) ≤ K.b * (4 * R) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * K.b * R := by ring
    exact_mod_cast (this.trans h4m.le)
  have hPzS := hPz F m' hm1 S rfl hside hαP P hP
  have hcompl : F.law (m' + 1) hm1 S.𝒰ᶜ ≤ ENNReal.ofReal (Real.exp (-(cB * x ^ 4))) :=
    Lib.Misc.compl_le_of_prob hmeasU hprobU
  have hBbd' : ∀ (U : F.Fine m') e, ‖Bfield α c₁ X₀ S.RY U e‖ ≤ max C₀ 0 * Real.sqrt α :=
    fun U e => (hBbd U e).trans (by gcongr; exact le_max_left _ _)
  have hB'bd' : ∀ (V : F.Coarse m') e, ‖Bfield β' c₁ X₀ S.RY V e‖ ≤ max C₀ 0 * Real.sqrt β' :=
    fun V e => (hB'bd V e).trans (by gcongr; exact le_max_left _ _)
  have hcore := core hCL.1 S hT hTr hc hχ hN rfl (fun V => rfl) h4R h4R' hαpos hℓpos hbig hTPC
    le_rfl hrA hsW P hν.le hP hgrad hX₀ hBmeas hBbd' hx9 (by positivity) hB'meas hB'bd'
    (fun V hV => hB'U V hV) Q hJQ hQnc hϱ hK₄ (fun V _ => hbr0 V) (by positivity)
    (Real.rpow_nonneg hαpos.le _) (by positivity) hJS hPzS hcompl
  have hN1 : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 :=
    sub_nonneg.2 (one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega)))
  have hLcx := Lc_bound hx1 (by positivity) hcD hcF hα1 hLc hR2 e6
  have hreal := inst_real (R := (R : ℝ)) (Lc := ((F.side (m' + 1) : ℕ) : ℝ)) hx10 hε₁ hε₁8 hα1 hα2
    hβ1 hβ2 hWlt.le hWle hκ hℓ1 hℓ2 hR1 hR2 hSs hsinv hLcx e5 e4 (le_max_right _ _)
    hCG.le hCFl (Lib.Misc.Sp_nonneg cF) (pow_nonneg hN1 _) ENNReal.toReal_nonneg
    (hQNC.trans (by linarith only [le_max_right CQ 0])) ENNReal.toReal_nonneg hQw e7
  have hfin : Real.exp ((-(1 / 2 : ℝ) + 2 * ε₁) * x) ≤
      max (Real.exp X) 1 * B ^ (-(1 / 2 : ℝ) + 2 * ε₁) := by
    rw [Real.rpow_def_of_pos hBpos, mul_comm (Real.log B)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _)
  exact hcore.trans (ENNReal.ofReal_le_ofReal (hreal.trans hfin))

end YMFlow.M1.Backstep
