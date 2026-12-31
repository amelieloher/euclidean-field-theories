module

public import KPZ.Statements.Sec06.Futures
public import KPZ.Statements.Sec06.TrialOperators
public import KPZ.Statements.Sec05.Interval
public import KPZ.Statements.Foundations.WeakCoordinate
public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Sec06.Futures.Scalars
import KPZ.Proofs.Sec06.Futures.Free
import KPZ.Proofs.Sec06.Futures.Remainder
import KPZ.Proofs.Sec06.Futures.Constants
import KPZ.Proofs.Closed.HeightChange
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec05.Kernel.Coupling
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Lemma 6.7, the two future blocks of an observation. -/

open MeasureTheory Set KPZ.Foundations KPZ.Futures KPZ.Trial
open scoped ENNReal

namespace KPZ

private theorem weak_shrink {η : Mollifier} {u U d v : ℝ} (h : WeakCoupling η u d v)
    (hu : u ≤ U) : WeakCoupling η U d v :=
  { h with coupling_le := h.coupling_le.trans hu }

private theorem integrateSigned_of_free_input {n : ℕ} {l : ℝ≥0∞}
    (B : PositionMeasures n) (p : Measure (Fin n → Plane))
    (hB : ∀ f ∈ unitTests l n, integrateSigned B f = ∫ X, f X ∂p)
    {g : (Fin n → Plane) → ℝ} (hm : Measurable g) (hp : IsPeriodicTest l g)
    {M : ℝ} (hM : 0 < M) (hb : ∀ X, |g X| ≤ M) :
    integrateSigned B g = ∫ X, g X ∂p := by
  let f (X : Fin n → Plane) := M⁻¹ * g X
  have hf : f ∈ unitTests l n := ⟨measurable_const.mul hm,
    fun β hβ X => congrArg (M⁻¹ * ·) (hp β hβ X), fun X => by
      change |M⁻¹ * g X| ≤ 1
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le), ← div_eq_inv_mul]
      exact (div_le_one₀ hM).mpr (hb X)⟩
  have he : g = fun X => M * f X := by
    funext X
    dsimp only [f]
    rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  rw [he, integral_const_mul]
  change B.integral (fun X => M • f X) (ContinuousLinearMap.mul ℝ ℝ) = _
  rw [VectorMeasure.integral_fun_smul]
  exact congrArg (M * ·) (hB f hf)

private theorem operator_variation_bound {n a : ℕ} {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤)
    (O : PositionMeasures (n+2*a) →ₗ[ℝ] PositionMeasures n)
    (R : ((Fin n → Plane) → ℝ) → (Fin (n+2*a) → Plane) → ℝ)
    (hO : ∀ ν, IsProjectedMeasure l (O ν) ∧ ∀ f ∈ unitTests l n,
      integrateSigned (O ν) f = integrateSigned ν (R f))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ f ∈ unitTests l n, ∀ X, |R f X| ≤ M)
    (ν : PositionMeasures (n+2*a)) :
    weightedVariation 1 (O ν) ≤ ENNReal.ofReal M * weightedVariation 1 ν := by
  apply projected_variation_bound (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hl)) hlt.ne).ne'
    _ (hO ν).1
  intro f hf
  rw [(hO ν).2 f hf, variation_one, ← ENNReal.ofReal_toReal (measure_ne_top ν.totalVariation univ),
    ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (signedIntegral_abs_bound ν (h f hf))

/-- The two-future expansion with the fixed hypotheses of Lemma 6.7. -/
public theorem observationFuturesExpansion_of (h1 : KPZ.OneInterval.Stmt)
    (h3 : KPZ.Foundations.TrialStrengthProductTaylor.Stmt)
    (h4 : KPZ.Foundations.ReferenceCouplingChangeUnits.Stmt)
    (h5 : KPZ.Foundations.WeightedPositionKernelIntegral.Stmt)
    (h6 : KPZ.Foundations.FreePositionTransfer.Stmt) : KPZ.ObservationFuturesExpansion.Stmt := by
  classical
  intro η K n
  choose α U J hα hmono hU hI using fun m r =>
    h1 η (K+1) m r (by omega) 2 (by norm_num)
  choose P₀ hP₀ hP using fun m r => profileTrial_bounds η K m (α m r) (hα m r) (hmono m r)
  let p := max 1 (2*(n:ℝ))
  obtain ⟨UH, CH, hUH, hH⟩ := heightChange η p (le_max_left _ _)
  let H := max CH 1 ^ n
  have hH₁ : 1 ≤ H := one_le_pow₀ (le_max_right _ _)
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  obtain ⟨UU,hUU,hUnits⟩ := h4 η
  let Q := Finset.range (n+1) ×ˢ Finset.range (n+1)
  have hQ (m r : ℕ) (hm : m ≤ n) (hr : r ≤ n) : (m,r) ∈ Q :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  let U₀ := Q.inf' ⟨(0,0),hQ 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩ (fun z => U z.1 z.2)
  have hU₀ : 0 < U₀ := by
    dsimp only [U₀]
    obtain ⟨z,_,he⟩ := Finset.exists_mem_eq_inf'
      (show Q.Nonempty from ⟨(0,0),hQ 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩)
      (fun z => U z.1 z.2)
    rw [he]
    exact hU z.1 z.2
  have hUb (m r : ℕ) (hm : m ≤ n) (hr : r ≤ n) : U₀ ≤ U m r :=
    Finset.inf'_le _ (hQ m r hm hr)
  let L := 1 + ∑ z ∈ Q, (|J z.1 z.2| + P₀ z.1 z.2 + |α z.1 z.2 K|)
  have hpos (z : ℕ × ℕ) : 0 ≤ |J z.1 z.2| + P₀ z.1 z.2 + |α z.1 z.2 K| :=
    add_nonneg (add_nonneg (abs_nonneg _) (zero_le_one.trans (hP₀ _ _))) (abs_nonneg _)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => hpos z)
  have hLb (m r : ℕ) (hm : m ≤ n) (hr : r ≤ n) :
      J m r ≤ L ∧ P₀ m r ≤ L ∧ α m r K ≤ L := by
    have h := (Finset.single_le_sum (fun z _ => hpos z) (hQ m r hm hr)).trans
      (show (∑ z ∈ Q, _) ≤ L from le_add_of_nonneg_left zero_le_one)
    have hJ := le_abs_self (J m r)
    have hα := le_abs_self (α m r K)
    have hP := hP₀ m r
    have h₀ := abs_nonneg (J m r)
    have h₁ := abs_nonneg (α m r K)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hαL (m r : ℕ) (hm : m ≤ n) (hr : r ≤ n) (j : ℕ) (hj : j < K) :
      0 ≤ α m r j ∧ α m r j ≤ L :=
    ⟨(by norm_num : (0 : ℝ) ≤ 3).trans ((hα m r).trans ((hmono m r).monotone (Nat.zero_le j))),
      ((hmono m r).monotone hj.le).trans (hLb m r hm hr).2.2⟩
  obtain ⟨c₀,UT,W₀,hc₀,hUT,hW₀,hTaylor⟩ := twoFutureCoefficients h3 η K (zero_le_one.trans hL)
  let W := max W₀ 1
  have hW : 1 ≤ W := le_max_right _ _
  obtain ⟨C,hC,hGrowth⟩ := future_growth_constant K n hL hW hH₀
  let u₀ := min 1 (min U₀ (min UH (min UU UT)))
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  have hu₁ : u₀ ≤ 1 := min_le_left _ _
  have huI : u₀ ≤ U₀ := (min_le_right _ _).trans (min_le_left _ _)
  have huH : u₀ ≤ UH := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have huU : u₀ ≤ UU := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huT : u₀ ≤ UT := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨c₀,u₀,C,hc₀,hu₀,hC,α,fun m r => ⟨hα m r,hmono m r⟩, ?_⟩
  intro d hd hd₁ l hl hlt T hT N hN n₀ n₁ n₂ r₁ r₂ shape hsize
  dsimp only
  have hn : n₀+n₁+n₂+r₁+r₂ ≤ n := hsize
  have hn₁ : n₁ ≤ n := by omega
  have hn₂ : n₂ ≤ n := by omega
  have hr₁ : r₁ ≤ n := by omega
  have hr₂ : r₂ ≤ n := by omega
  let m := n₀+n₁+n₂
  let D₁ := trialCutoff (α n₁ r₁) N
  let D₂ := trialCutoff (α n₂ r₂) N
  have hD₁ (j : ℕ) := trialCutoff_mem_Ioc (hα n₁ r₁) (hmono n₁ r₁) N j
  have hD₂ (j : ℕ) := trialCutoff_mem_Ioc (hα n₂ r₂) (hmono n₂ r₂) N j
  let x := 1+(N:ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg N)
  let P' := L * x^K
  let S := W * x^(K+1)
  have hP' : 0 < P' := mul_pos (zero_lt_one.trans_le hL) (pow_pos (zero_lt_one.trans_le hx) _)
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ hx)
  obtain ⟨hsGrow, hopGrow, hremGrow⟩ := hGrowth x hx
  have hpBound (m r : ℕ) (hm : m ≤ n) (hr : r ≤ n) (q : ℕ) (hq : q ≤ K)
      (g : (Fin m → Plane) → ℝ) (hg : g ∈ unitTests l m) :
      IsPeriodicTest l (profileTrialTest η d l 1 (trialCutoff (α m r) N) g q T r) ∧
        ∀ Z, |profileTrialTest η d l 1 (trialCutoff (α m r) N) g q T r Z| ≤ P' := by
    obtain ⟨hp,hb⟩ := (hP m r hd hd₁ hl hlt hN g hg q r hq).2 T hT
    refine ⟨hp, fun Z => (hb Z).trans ?_⟩
    exact mul_le_mul (hLb m r hm hr).2.1 (pow_le_pow_right₀ hx hq)
      (pow_nonneg (zero_le_one.trans hx) _) (zero_le_one.trans hL)
  have hp₁ := hpBound n₁ r₁ hn₁ hr₁
  have hp₂ := hpBound n₂ r₂ hn₂ hr₂
  obtain ⟨b₀,hb₀,ht₀⟩ := hTaylor d hd hd₁ N hN (α n₁ r₁) (α n₂ r₂)
    (hαL _ _ hn₁ hr₁) (hαL _ _ hn₂ hr₂)
  let b (q r a : ℕ) := if q+r ≤ K then b₀ q r a else 0
  have hbs (q r a : ℕ) (ha : a ≤ K) (hqr : q+r ≤ K) :
      |b q r a| ≤ S ∧ (a < q+r → b q r a = 0) ∧
        ((∀ h < q, 2*d ≤ D₁ h) → (∀ h < r, 2*d ≤ D₂ h) →
          b q r a = ∑ j ∈ Finset.range (a+1),
            annularTrialCoefficient 1 D₁ q j * annularTrialCoefficient 1 D₂ r (a-j)) := by
    simp only [b, ite_eq_left hqr]
    obtain ⟨hb,hzero,hann⟩ := hb₀ q r a ha hqr
    exact ⟨hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hx) _)),hzero,hann⟩
  have hbzero (q r a : ℕ) (ha : a ≤ K) (h : a < q+r) : b q r a = 0 := by
    by_cases hqr : q+r ≤ K
    · exact (hbs q r a ha hqr).2.1 h
    · exact ite_eq_right hqr
  have harr {v : ℝ} (hw : WeakCoupling η u₀ d v)
      (hwin : referenceCoupling η d v * x ≤ c₀) (q r : ℕ) (hqr : q+r ≤ K) :
      |(∏ j ∈ Finset.range q, trialStrength η d v (D₁ j)) *
        (∏ j ∈ Finset.range r, trialStrength η d v (D₂ j)) -
        ∑ a ∈ Finset.range (K+1), referenceCoupling η d v ^ a * b q r a| ≤
          S * referenceCoupling η d v ^ (K+1) := by
    simp only [b, ite_eq_left hqr]
    refine (ht₀ v (weak_shrink hw huT) hwin q r hqr).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hx) _)) (pow_nonneg hw.coupling_pos.le _)
  choose O hO using fun a => futureCoefficientOperator η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT.1
    n₀ n₁ n₂ r₁ r₂ a b
  have hfacts : (r₁.factorial : ℝ) * r₂.factorial ≤ (n.factorial : ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hr₁) (by exact_mod_cast Nat.factorial_le hr₂)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrow (a : ℕ) (ha : a ≤ K) (f : (Fin m → Plane) → ℝ) (hf : f ∈ unitTests l m) :=
    futureCoefficientRow_bound η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ D₂ hD₁ hD₂ hT.1
      (a := a) (n₀ := n₀) (n₁ := n₁) (n₂ := n₂) (r₁ := r₁) (r₂ := r₂) b hP'.le hP'
      (zero_le_one.trans hS) (fun q r h => (hbs q r a ha (h.trans ha)).1)
      (fun q hq => hp₁ _ (hq.trans ha)) (fun q hq => hp₂ _ (hq.trans ha)) f hf
  have hTV (a : ℕ) (ha : a ≤ K) (ν : PositionMeasures (m+2*a)) :
      weightedVariation 1 (O a ν) ≤ ENNReal.ofReal (C*x^C) * weightedVariation 1 ν := by
    apply operator_variation_bound hl hlt (O a) _ (hO a) (by positivity)
    intro f hf Z
    refine ((hrow a ha f hf).2.2 Z).trans ?_
    refine le_trans ?_ hopGrow
    have ha' : (a:ℝ) ≤ K := by exact_mod_cast ha
    have hh : ((a:ℝ)+1)^2 ≤ (1+(K:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul hfacts (mul_le_mul_of_nonneg_right hh (by positivity))
      (by positivity) (by positivity)
  refine ⟨b,O,fun q r a ha hqr => ?_, fun v hw hwin q r hqr => ?_,
    fun a ha ν _ => ?_, ?_, ?_⟩
  · obtain ⟨hb,hz,he⟩ := hbs q r a ha hqr
    exact ⟨hb.trans hsGrow,hz,he⟩
  · exact (harr hw hwin q r hqr).trans
      (mul_le_mul_of_nonneg_right hsGrow (pow_nonneg hw.coupling_pos.le _))
  · refine ⟨(hO a ν).1,hTV a ha ν,fun f₀ f₁ f₂ h₀m h₀p h₀b h₁m h₁p h₁b h₂m h₂p h₂b => ?_⟩
    have h₀ : f₀ ∈ unitTests l n₀ := ⟨h₀m,h₀p,h₀b⟩
    have h₁ : f₁ ∈ unitTests l n₁ := ⟨h₁m,h₁p,h₁b⟩
    have h₂ : f₂ ∈ unitTests l n₂ := ⟨h₂m,h₂p,h₂b⟩
    have hzero {m' : ℕ} (hm' : 0+n₀ ≤ m') (Z : Fin m' → Plane) :
        block (o := 0) (n := n₀) hm' Z = fun j : Fin n₀ => Z ⟨j, by omega⟩ := by
      funext j
      change Z ⟨0+(j:ℕ), by omega⟩ = _
      simp only [zero_add]
    have hprod : blockTest f₀ f₁ f₂ = fun Z : Fin m → Plane =>
        f₀ (fun j => Z ⟨j, by dsimp [m]; omega⟩) *
          f₁ (fun j => Z ⟨n₀+j, by dsimp [m]; omega⟩) *
          f₂ (fun j => Z ⟨n₀+n₁+j, by dsimp [m]; omega⟩) := by
      funext Z
      rw [blockTest, hzero]
      rfl
    have he := ((hO a ν).2 _ (blockTest_unit h₀ h₁ h₂)).trans
      (integrate_futureCoefficientRow_blockTest η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ D₂
        hD₁ hD₂ hT.1 b ν h₀ h₁ h₂)
    simp_rw [hprod, hzero] at he
    exact he
  · intro B _ hB f hfm hfp hfb
    have hf : f ∈ unitTests l m := ⟨hfm,hfp,hfb⟩
    have hb000 : b 0 0 0 = 1 := by
      have hh := (hbs 0 0 0 (Nat.zero_le K) (by omega)).2.2 (by omega) (by omega)
      simpa [annularTrialCoefficient] using hh
    have hbound := hrow 0 (Nat.zero_le K) f hf
    let R := futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ 0 b f
    have hB' : ∀ g ∈ unitTests l m, integrateSigned B g =
        ∫ X, g X ∂Measure.pi (fun _ : Fin m => observationFreeLaw T 0) :=
      fun g hg => hB g hg.1 hg.2.1 hg.2.2
    have hbR : ∀ Z, |R Z| ≤ (r₁.factorial : ℝ) * r₂.factorial * (S * (P'*P')) :=
      fun Z => (hbound.2.2 Z).trans_eq (by norm_num)
    exact ((hO 0 B).2 f hf).trans
      ((integrateSigned_of_free_input B _ hB' hbound.1 hbound.2.1
        (show 0 < (r₁.factorial : ℝ) * r₂.factorial * (S * (P'*P')) by positivity) hbR).trans
        (futureCoefficientRow_zero h6 η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT.1 b hb000 hf))
  · intro Ω inst P hP ξ hξ v hw hwin μ hμ B hB
    let _ := inst
    let _ := hP
    let _ : IsProbabilityMeasure μ := hμ.1
    let u := referenceCoupling η d v
    have hu := hw.coupling_pos
    have hu' := hw.coupling_le.trans hu₁
    let e := u^(K+1) + u * Real.exp (-(N:ℝ))
    have he : 0 < e := by dsimp [e]; positivity
    let δ := L * x^L * e
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hStrength (D : ℝ) (hD : D ∈ Ioc (0 : ℝ) 1) :
        0 ≤ trialStrength η d v D ∧ trialStrength η d v D ≤ u :=
      by
        by_cases h : 2*d ≤ D
        · have hs : Real.log D / (2 * Real.pi) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hD.1.le hD.2) (by positivity)
          have hh : u * (Real.log D / (2 * Real.pi)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hu.le hs
          obtain ⟨hweak, _, he⟩ := hUnits d v (weak_shrink hw huU) D
            (by linarith) (hh.trans_lt zero_lt_one)
          rw [trialStrength, ite_eq_left h]
          exact ⟨hweak.coupling_pos.le, he.symm ▸ div_le_self hu.le (by linarith only [hh])⟩
        · rw [trialStrength, ite_eq_right h]
          exact ⟨hw.v_pos.le, Kernel.strength_le hw⟩
    have hInt (i r : ℕ) (hi : i ≤ n) (hr : r ≤ n) :
        eLpNorm (futureIntervalError η d v ξ P (trialCutoff (α i r) N) T i r K) 2 μ ≤ ENNReal.ofReal δ := by
      have hh := hI i r d v (weak_shrink hw (huI.trans (hUb i r hi hr))) l hl hlt
        μ hμ Ω P ξ hξ N hN 1 T hT.1 hT.2 (Or.inl rfl) K (by omega)
      rw [ENNReal.ofReal_ofNat] at hh
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      change J i r * x ^ J i r * e ≤ L * x^L * e
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hLb i r hi hr).1
        (Real.rpow_le_rpow_of_exponent_le hx (hLb i r hi hr).1) (Real.rpow_nonneg (by positivity) _)
        (zero_le_one.trans hL)) he.le
    let Y (z : Height × Ω) := valueAlong η d v ξ (1+T) T z.1 0 z.2
    have hY : Measurable Y := measurable_valueAlong_obs
      ((flowBasic η d v l hd hw.v_pos.le ((ENNReal.ofReal_le_one.mpr hd₁).trans hl) hlt
        Ω P ξ hξ 0 T hT.1).1)
    have hS₀ : IsAdmissibleTime l (1+T-T) := by
      rw [show 1+T-T = (1:ℝ) by ring]
      exact ⟨le_rfl,Or.inl (by norm_num)⟩
    have hS₁ : IsAdmissibleTime l (1+T) := ⟨by linarith [hT.1],Or.inl (by linarith [hT.2])⟩
    have hNorm : eLpNorm Y (ENNReal.ofReal p) (μ.prod P) ≤ ENNReal.ofReal (max CH 1) := by
      refine (hH d v (weak_shrink hw huH) l hl hlt μ hμ Ω P ξ hξ
        (1+T) T hT.1 hT.2 hS₀ hS₁ 0 T ⟨hT.1,le_rfl⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      have ht : Real.sqrt (u*T) ≤ 1 := by
        apply Real.sqrt_le_one.mpr
        exact (mul_le_mul hu' hT.2 hT.1 zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul_of_nonneg_right (le_max_left CH 1) (Real.sqrt_nonneg _)).trans
        (mul_le_of_le_one_right (zero_le_one.trans (le_max_right _ _)) ht)
    have hMoment (r : ℕ) (hr : r ≤ n) :
        (∫⁻ z, ENNReal.ofReal |Y z ^ r| ^ (2 : ℕ) ∂μ.prod P) ≤ ENNReal.ofReal H ^ (2 : ℕ) := by
      have hp' : max 1 (2*(r:ℝ)) ≤ p := max_le_max le_rfl (by gcongr)
      have hh := (eLpNorm_le_eLpNorm_of_exponent_le (f := Y) (μ := μ.prod P)
        (ENNReal.ofReal_le_ofReal hp')).trans hNorm
      exact (realPower_secondMoment hY (le_max_right _ _) r hh).trans
        (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (le_max_right _ _) hr)) _)
    obtain ⟨ν,hν,hrem⟩ := future_remainder h5 hl hlt hd hd₁ hw.v_pos.le hT.1 hξ hμ
      D₁ D₂ hD₁ hD₂ n₀ n₁ n₂ r₁ r₂ K hu.le hu' hS hH₀ hP' hP' hδ
      (fun j _ => hStrength _ (hD₁ j)) (fun j _ => hStrength _ (hD₂ j)) hp₁ hp₂
      (hInt _ _ hn₁ hr₁) (hInt _ _ hn₂ hr₂) (hMoment _ hr₁) (hMoment _ hr₂)
      b hbzero (harr hw hwin) O hO B hB
    refine ⟨ν,hν,hrem.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine (mul_le_mul_of_nonneg_right hfacts (by positivity)).trans ?_
    exact hremGrow e (u^(K+1)) he.le (pow_nonneg hu.le _) (le_add_of_nonneg_right (by positivity))

end KPZ
