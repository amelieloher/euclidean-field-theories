module

public import KPZ.Statements.Sec06.TrialOperators
public import KPZ.Statements.Sec05.Interval
public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Sec06.OneStep.Schedule
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.OneStep.Scalar
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec06.OneStep.Weights
import KPZ.Proofs.Sec06.OneStep.WeightedProfile
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Sec06.OneStep.Stationary
import KPZ.Proofs.Sec06.OneStep.Sampling
import KPZ.Proofs.Sec06.OneStep.Operators
import KPZ.Proofs.Sec06.OneStep.OperatorBounds
import KPZ.Proofs.Sec06.OneStep.Polynomial
import KPZ.Proofs.Sec06.OneStep.Profile
import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.WeakCoordinate.TrialProduct
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits
import Mathlib.Analysis.Real.Pi.Bounds

/-! Lemma 6.6, the stationary one-step expansion. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open OneStep

private theorem restrictThreshold {η : Mollifier} {d v a b : ℝ} (h : WeakCoupling η a d v)
    (hab : a ≤ b) : WeakCoupling η b d v :=
  ⟨h.d_pos, h.d_le_one, h.v_pos, h.below_pole, h.coupling_pos, h.coupling_le.trans hab⟩

private theorem interval_side {l : ℝ≥0∞} (hlt : l < ⊤) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (l.toReal / a) = l / ENNReal.ofReal a := by
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_toReal hlt.ne]

private theorem budget_promotion {B L x : ℝ} (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (hx : 1 ≤ x) {p : ℕ} (h : B ≤ L) (hp : (p : ℝ) ≤ L) :
    B * x^p ≤ L * x^L := by
  rw [← Real.rpow_natCast]
  exact mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hx hp) (by positivity) hL

public theorem stationarySampleOneStep_of (h1 : KPZ.OneInterval.Stmt)
    (h4 : KPZ.Foundations.StationarySampleMarginals.Stmt)
    (h5 : KPZ.Foundations.ProjectedPositionVariation.Stmt) :
    KPZ.StationarySampleOneStep.Stmt := by
  classical
  intro η K n
  choose α θ Cint hα₀ hα hθ hinterval using
    fun m : ℕ => h1 η (K+1) m 0 (by omega) 1 le_rfl
  choose CT hCT hTV using fun m => profile_sup η K m (α m) (hα₀ m) (hα m)
  choose CW hCW hW using fun m q => profile_weighted_sup η m (α m) (hα₀ m) (hα m) q
  obtain ⟨cT, θT, CTay, hcT, hθT, hCTay, hTaylor⟩ := Foundations.trialStrengthProductTaylor η K
  obtain ⟨θU,hθU,hUnits⟩ := Foundations.referenceCouplingChangeUnits η
  obtain ⟨θI,hθI,hθIm⟩ := finite_positive_minorant n θ hθ
  choose Cm hCm hCmb using fun m => finite_majorant K (CW m)
  obtain ⟨P,hP,hPm⟩ := finite_majorant n
    (fun m => max (max (α m K+2) (Cint m)) (max (max (CT m) (Cm m)) CTay))
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  let c₀ := min (1/2) (cT/P)
  let u₀ := min (θI/2) (min θT θU)
  let p := 2*K+3
  let R : ℝ := 2*((K:ℝ)+1)*P^p
  let R' := P*(2:ℝ)^(K+1) + R
  let C := max R' (max P (p:ℝ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : 0 < R' := add_pos_of_pos_of_nonneg (by positivity) hR
  have hC : 0 < C := hR'.trans_le (le_max_left _ _)
  have hRC : R ≤ C := (le_add_of_nonneg_left (by positivity : 0 ≤ P*(2:ℝ)^(K+1))).trans (le_max_left _ _)
  have hpC : (p : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hPC : P ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨c₀, u₀, C, lt_min (by norm_num) (div_pos hcT hP₀),
    lt_min (half_pos hθI) (lt_min hθT hθU), hC, α, fun m => ⟨hα₀ m,hα m⟩, ?_⟩
  intro d hd hd₁ l hl hlt T hT N hN i m hi hm s S δ scale D l'
  let XN := 1+(N:ℝ)
  let H := P * XN
  have hXN : 1 ≤ XN := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hP hXN
  have hXN₀ : 0 < XN := zero_lt_one.trans_le hXN
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hPm' := hPm m hm
  have hαP : α m K+2 ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hPm')
  have hCiP : Cint m ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hPm')
  have hCTP : CT m ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hPm'))
  have hCWP (q : ℕ) (hq : q ≤ K) : CW m q ≤ P :=
    (hCmb m q hq).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hPm')))
  have hTayP : CTay ≤ P := (le_max_right _ _).trans ((le_max_right _ _).trans hPm')
  obtain ⟨ha, haL, haN, hl', hlt', hs⟩ := schedule_units hl hlt hT hi
  have ha₀ : 0 < scale := zero_lt_one.trans_le ha
  have hdl' : 0 < d/scale := div_pos hd ha₀
  have hd₁' : d/scale ≤ 1 := (div_le_one₀ ha₀).2 (hd₁.trans ha)
  have hlEq : l' = l / ENNReal.ofReal scale := interval_side hlt ha₀
  have hδ₀ : 0 < δ := Real.sqrt_pos.mp ha₀
  have hδa : scale^2 = δ := Real.sq_sqrt hδ₀.le
  have hδmin : δ = min s (l.toReal^2) := by
    change smoothingSchedule l T (i+1) - s = _
    rw [smoothingSchedule]
    exact add_sub_cancel_left s _
  have hs₁ : 1 ≤ s/δ := hs.elim (fun h => h ▸ le_rfl) And.right
  have hS : S/δ = s/δ+1 := by
    have h : S = s+δ := by dsimp [δ]; ring
    rw [h, add_div, div_self hδ₀.ne']
  have hs₀ : 0 < s := by
    simpa only [zero_mul] using (lt_div_iff₀ hδ₀).1 (zero_lt_one.trans_le hs₁)
  have hSS : 0 < S := by
    have h : S = s+δ := by dsimp [δ]; ring
    rw [h]; positivity
  have hD (q : ℕ) : 0 < D q := Real.exp_pos _
  have hD₁ (q : ℕ) : D q ≤ 1/8 :=
    oneStep_cutoff_le ((hα₀ m).trans ((hα m).monotone (Nat.zero_le q))) hN
  obtain ⟨BM,hBM,hprofiles⟩ := profile_multiplier_bounds η
  have hprofM (j : ℕ) : Measurable (periodize l' (trialProfile η (d/scale) (D j))) :=
    (hprofiles hdl' hd₁' (hD j) (hD₁ j) hl' hlt').1
  have hprofB (j : ℕ) : ∃ B, ∀ x, |periodize l' (trialProfile η (d/scale) (D j)) x| ≤ B := by
    refine ⟨BM/(D j)^2, ?_⟩
    intro x
    have hh := (hprofiles hdl' hd₁' (hD j) (hD₁ j) hl' hlt').2.1 x
    exact (abs_of_nonneg hh.1).trans_le hh.2
  let B := (α m K+1)*XN
  obtain ⟨hB,hcut,haLog,hbare⟩ := trialStrength_slopes (hα₀ m) (hα m) (d := d) ha haN
  have hBH : 1+B ≤ H := by
    have hh := mul_le_mul_of_nonneg_right hαP hXN₀.le
    dsimp only [B, H]
    nlinarith only [hh, hXN]
  obtain ⟨b,hb,hbrem⟩ := hTaylor d scale B D hd hd₁ ha₀ hB hcut haLog hbare
  obtain ⟨F,hF,hact⟩ := coefficient_adjoint h5 hl hlt (zero_lt_one.trans_le hl') hlt'
    η (d/scale) (s/δ) scale (zero_lt_one.trans_le hs₁) D hprofM hprofB m b
  have hcoef (q a : ℕ) (hq : q ≤ K) (ha : a ≤ K) : |b q a| ≤ H^(K+1) := by
    calc
      _ ≤ CTay*(1+B)^a := (hb q a hq ha).1
      _ ≤ H * H^K := mul_le_mul
        (hTayP.trans (le_mul_of_one_le_right hP₀.le hXN))
        ((pow_le_pow_left₀ (by linarith only [hB]) hBH _).trans (pow_le_pow_right₀ hH ha))
        (by positivity) hH₀.le
      _ = _ := by rw [pow_succ, mul_comm]
  have hcoef₀ (a : ℕ) (ha : a ≤ K) : b 0 a = if a = 0 then 1 else 0 := by
    rw [(hb 0 a (Nat.zero_le _) ha).2.2 (fun h hh => False.elim (Nat.not_lt_zero _ hh)),
      coefficient_zero_row]
  have hG (q : ℕ) (f : (Fin m → Plane) → ℝ) :
      Measurable f → IsPeriodicTest l f →
      Measurable (profileTrialTest η (d/scale) l' (s/δ) D
        (fun Z => f (fun j => scale • Z j)) q 1 0) ∧
      IsPeriodicTest l' (profileTrialTest η (d/scale) l' (s/δ) D
        (fun Z => f (fun j => scale • Z j)) q 1 0) := by
    intro hf hp
    have hfm : Measurable (fun Z : Fin m → Plane => f (fun j => scale • Z j)) :=
      hf.comp (by fun_prop)
    have hfp := periodic_test_rescale ha₀ hp
    rw [← hlEq] at hfp
    have hh := profile_measurable_periodic η hdl' hd₁' (zero_lt_one.trans_le hl') hlt'
      (s/δ) D hD hfm hfp q 0
    exact ⟨Measurable.of_uncurry_left hh.1, hh.2 1⟩
  have hTr (q : ℕ) (hq : q ≤ K) (f : (Fin m → Plane) → ℝ) (hf : Measurable f)
      (hp : IsPeriodicTest l f) (hfb : ∀ X, |f X| ≤ 1) (Y : Fin (m+2*q) → Plane) :
      |profileTrialTest η (d/scale) l' (s/δ) D (fun Z => f (fun j => scale • Z j))
        q 1 0 Y| ≤ P * XN^K := by
    have hfm : Measurable (fun Z : Fin m → Plane => f (fun j => scale • Z j)) :=
      hf.comp (by fun_prop)
    have hfp := periodic_test_rescale ha₀ hp
    rw [← hlEq] at hfp
    exact (hTV m hdl' hd₁' hl' hlt' hN hs ⟨hfm,hfp,fun X => hfb _⟩ q hq 0 1
      ⟨zero_le_one,le_rfl⟩ Y).trans (mul_le_mul hCTP (pow_le_pow_right₀ hXN hq)
        (pow_nonneg hXN₀.le _) hP₀.le)
  have hTW (q : ℕ) (hq : q ≤ K) (f : (Fin m → Plane) → ℝ) (hf : Measurable f)
      (hp : IsPeriodicTest l f) (hfb : ∀ X, |f X| ≤ scheduleWeight l T i X)
      (Y : Fin (m+2*q) → Plane) :
      |profileTrialTest η (d/scale) l' (s/δ) D (fun Z => f (fun j => scale • Z j))
        q 1 0 Y| ≤ P * XN^K * positionWeight l' Y := by
    have hfm : Measurable (fun Z : Fin m → Plane => f (fun j => scale • Z j)) :=
      hf.comp (by fun_prop)
    have hfp := periodic_test_rescale ha₀ hp
    rw [← hlEq] at hfp
    have hw (Z : Fin m → Plane) : |f (fun j => scale • Z j)| ≤ positionWeight l' Z := by
      rw [hlEq, ← scheduleWeight_rescale l T i scale ha₀ (by rw [← hδmin])]
      exact hfb _
    exact (hW m q hdl' hd₁' hl' hlt' hN hs₁ hfm hfp hw 0 1 ⟨zero_le_one,le_rfl⟩ Y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hCWP q hq)
        (pow_le_pow_right₀ hXN hq) (pow_nonneg hXN₀.le _) hP₀.le)
        (positionWeight_nonneg _ _))
  have hnorm (a : ℕ) (haK : a ≤ K) :
      ((a:ℝ)+1) * H^(K+1) * (2*(P*XN^K)) ≤ C * XN^C := by
    apply le_trans _ (budget_promotion hR hC.le hXN hRC hpC)
    have hle : (a:ℝ)+1 ≤ K+1 := by exact_mod_cast Nat.succ_le_succ haK
    have hb : 0 ≤ H^(K+1) * (2*(P*XN^K)) := by positivity
    calc
      _ ≤ ((K:ℝ)+1)*H^(K+1)*(2*(P*XN^K)) := by gcongr
      _ ≤ R * XN^p := by
        dsimp only [R, H, p]
        rw [mul_pow]
        have hPpow : P^(K+1)*P ≤ P^(2*K+3) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hP (by omega)
        have hXpow : XN^(K+1)*XN^K ≤ XN^(2*K+3) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ hXN (by omega)
        have hh := mul_le_mul hPpow hXpow
          (by positivity : 0 ≤ XN^(K+1)*XN^K) (by positivity : 0 ≤ P^(2*K+3))
        have hh' := mul_le_mul_of_nonneg_left hh
          (show (0 : ℝ) ≤ 2*((K:ℝ)+1) by positivity)
        convert hh' using 1 <;> ring
  have hfactor : 1 ≤ 2*((K:ℝ)+1) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨b,F, ?_, ?_, ?_, ?_, ?_⟩
  · intro q a ha hq
    have hh : H^(K+1) ≤ C * XN^C := by
      rw [show H^(K+1) = P^(K+1)*XN^(K+1) by dsimp [H]; rw [mul_pow]]
      exact budget_promotion (by positivity) hC.le hXN
        ((pow_le_pow_right₀ hP (by dsimp [p]; omega)).trans
          ((le_mul_of_one_le_left (pow_nonneg hP₀.le _) hfactor).trans hRC))
        (le_trans (by exact_mod_cast (show K+1 ≤ p by dsimp [p]; omega)) hpC)
    exact ⟨(hcoef q a hq ha).trans hh, (hb q a hq ha).2⟩
  · intro v hw hu q J hq hJ
    have hsmall : referenceCoupling η d v * (1+B) ≤ cT := by
      have hh := mul_le_mul_of_nonneg_left hBH hw.coupling_pos.le
      have h' := mul_le_mul_of_nonneg_left (hu.trans (min_le_right _ _)) hP₀.le
      have hcancel : P * (cT/P) = cT := by field_simp
      linarith only [hh, h', hcancel, show referenceCoupling η d v * H = P * (referenceCoupling η d v * XN) by
        dsimp [H]; ring]
    have hrem := hbrem v (restrictThreshold hw ((min_le_right _ _).trans (min_le_left _ _))) hsmall q J hq hJ
    apply hrem.trans
    have hh : CTay * (1+B)^(J+1) ≤ H^(K+2) := by
      calc
        _ ≤ H*H^(K+1) := mul_le_mul
          (hTayP.trans (le_mul_of_one_le_right hP₀.le hXN))
          ((pow_le_pow_left₀ (by linarith only [hB]) hBH _).trans (pow_le_pow_right₀ hH (by omega)))
          (by positivity) hH₀.le
        _ = _ := by rw [show K+2 = (K+1)+1 by omega, pow_succ H (K+1), mul_comm H]
    apply mul_le_mul_of_nonneg_right (hh.trans ?_) (pow_nonneg hw.coupling_pos.le _)
    rw [show H^(K+2) = P^(K+2)*XN^(K+2) by dsimp [H]; rw [mul_pow]]
    exact budget_promotion (by positivity) hC.le hXN
      ((pow_le_pow_right₀ hP (by dsimp [p]; omega)).trans
        ((le_mul_of_one_le_left (pow_nonneg hP₀.le _) hfactor).trans hRC))
      (le_trans (by exact_mod_cast (show K+2 ≤ p by dsimp [p]; omega)) hpC)
  · intro a haK ν hν
    let G (q : Fin (a+1)) (f : (Fin m → Plane) → ℝ) (X : Fin (m+2*a) → Plane) :=
      profileTrialTest η (d/scale) l' (s/δ) D (fun Z => f (fun j => scale • Z j))
        q 1 0 (fun j => scale⁻¹ • X (Fin.castLE (by omega) j))
    have haB (q : Fin (a+1)) : (q : ℕ) ≤ K := (Nat.le_of_lt_succ q.isLt).trans haK
    have hcoef' (q : Fin (a+1)) := hcoef q a (haB q) haK
    refine ⟨hF a ν, ?_, ?_, ?_, ?_⟩
    · apply (coefficient_variation_le h5 hl hlt (hF a ν) (fun q => b q a) G 1 1
        measurable_const (fun _ _ _ => rfl) (fun _ => zero_le_one) ⟨1,fun _ => le_rfl⟩
        (pow_nonneg hH₀.le _) (show 0 ≤ 2*(P*XN^K) by positivity) hcoef'
        (fun f hf hp hb => hact a ν f hf hp ⟨1,hb⟩)
        (fun q f hf hp hb X => (hTr q (haB q) f hf hp hb _).trans
          (by simpa only [Pi.one_apply, mul_one] using
            (le_mul_of_one_le_left (by positivity : 0 ≤ P*XN^K) (by norm_num : (1:ℝ) ≤ 2))))).trans
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hnorm a haK)) _
    · obtain ⟨hmW,hpW,hposW,hbW⟩ := scheduleWeight_data hl hlt T i m
      apply (coefficient_variation_le h5 hl hlt (hF a ν) (fun q => b q a) G
        (scheduleWeight l T i) (scheduleWeight l T (i+1)) hmW hpW hposW hbW
        (pow_nonneg hH₀.le _) (show 0 ≤ 2*(P*XN^K) by positivity) hcoef'
        (fun f hf hp hb => hact a ν f hf hp
          (let ⟨R,hR⟩ := hbW; ⟨R, fun X => (hb X).trans (hR X)⟩))
        (fun q f hf hp hb X => ?_)).trans
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hnorm a haK)) _
      · let e : Fin (m+2*q) ↪ Fin (m+2*a) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
        have hh := positionWeight_marginal (l := l') e (fun j => scale⁻¹ • X j)
        have hh' := scheduleWeight_next_compare l T i ha₀ (by rw [← hδmin]) X
        rw [← hlEq] at hh'
        exact (hTW q (haB q) f hf hp hb _).trans
          ((mul_le_mul_of_nonneg_left (hh.trans hh') (by positivity : 0 ≤ P*XN^K)).trans_eq (by ring))
    · intro ha _
      exact coefficient_positive_cancel h5 hl hlt (zero_lt_one.trans_le hl') hlt'
        (zero_lt_one.trans_le hs₁) (hF a ν) (fun q => b q a)
        (by rw [hcoef₀ a haK, ite_eq_right ha.ne']) (fun f hf hp hb => hact a ν f hf hp ⟨1,hb⟩)
    · exact fun f hf hp hb => hact a ν f hf hp ⟨1,hb⟩
  · intro ν _
    have ht : S/scale^2 = s/scale^2+1 := by simpa only [hδa] using hS
    refine coefficient_free_transfer hlt hs₀ ha₀ (η := η) (d := d/scale) (D := D) (hF 0 ν) ht ?_
    intro f hf hp hb
    rw [hact 0 ν f hf hp ⟨1,hb⟩]
    change (∑ q : Fin 1, b q 0 * integrateSigned ν (fun X =>
      profileTrialTest η (d/scale) l' (s/δ) D (fun Z => f (fun j => scale • Z j)) q 1 0
        (fun j => scale⁻¹ • X (Fin.castLE (by omega) j)))) = _
    rw [Fin.sum_univ_one]
    change (b 0 0 * integrateSigned ν (fun X =>
      profileTrialTest η (d/scale) l' (s/δ) D (fun Z => f (fun j => scale • Z j)) 0 1 0
        (fun j => scale⁻¹ • X j))) = _
    rw [hcoef₀ 0 (Nat.zero_le _), ite_eq_left (rfl : (0:ℕ) = 0), one_mul, hlEq, hδa]
  · intro v hw hu μ hμ A B' hA hB' J hJK
    let u := referenceCoupling η d v
    have hu₀' : 0 < u := hw.coupling_pos
    have hv := hw.v_pos
    have huθ : u ≤ θI/2 := hw.coupling_le.trans (min_le_left _ _)
    have hsmall : u * (1+B) ≤ cT := by
      have hh := mul_le_mul_of_nonneg_left hBH hu₀'.le
      have h' := mul_le_mul_of_nonneg_left (hu.trans (min_le_right _ _)) hP₀.le
      have hcancel : P * (cT/P) = cT := by field_simp
      linarith only [hh, h', hcancel, show u * H = P * (u * XN) by dsimp [H]; ring]
    have hlog₀ : 0 ≤ Real.log scale / (2*Real.pi) :=
      div_nonneg (Real.log_nonneg ha) (by positivity)
    have hlog : Real.log scale / (2*Real.pi) ≤ N := by
      apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2
      have hh := Real.log_le_log ha₀ haN
      rw [Real.log_pow] at hh
      have h₂ : Real.log 2 ≤ 1 := by
        simpa only [show (2:ℝ)-1 = 1 by norm_num] using
          Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      exact hh.trans (mul_le_mul_of_nonneg_left (h₂.trans (by linarith only [Real.pi_gt_three]))
        (Nat.cast_nonneg N))
    have huLog : u * (Real.log scale / (2*Real.pi)) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (hlog.trans (le_add_of_nonneg_left zero_le_one))
        hu₀'.le).trans (hu.trans (min_le_left _ _))
    obtain ⟨hw',_,huEq⟩ := hUnits d v
      (restrictThreshold hw ((min_le_right _ _).trans (min_le_right _ _))) scale
      (hd₁.trans ha) (lt_of_le_of_lt huLog (by norm_num))
    let u' := referenceCoupling η (d/scale) v
    have hu'₀ : 0 < u' := hw'.coupling_pos
    have hu' : u' ≤ 2*u := by
      change u' = u / (1 - u*(Real.log scale/(2*Real.pi))) at huEq
      rw [huEq, div_le_iff₀ (by linarith only [huLog])]
      have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-u*(Real.log scale/(2*Real.pi)) by
        linarith only [huLog]) (by positivity : 0 ≤ 2*u)
      linarith only [hh]
    have hwI : WeakCoupling η (θ m) (d/scale) v := by
      refine ⟨hw'.d_pos,hw'.d_le_one,hv,hw'.below_pole,hu'₀,?_⟩
      exact hu'.trans ((show 2*u ≤ θI by linarith only [huθ]).trans (hθIm m hm))
    let μ' := μ.map (dilateHeight scale)
    have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hd₁).trans
      (by simpa only [ENNReal.ofReal_one] using hl)
    have hμU : IsStationaryLaw η (d/scale) v (l / ENNReal.ofReal scale) μ' :=
      Foundations.stationaryUnits η d v l hd hv.le hdl hlt μ hμ scale ha₀
    have hμ' : IsStationaryLaw η (d/scale) v l' μ' := hlEq ▸ hμU
    let : IsProbabilityMeasure μ' := hμ'.1
    obtain ⟨Ω,mΩ,PΩ,ξ₀,hPΩ,hξ₀⟩ := Foundations.whiteNoiseExists l' (zero_lt_one.trans_le hl')
    let := mΩ
    let := hPΩ
    obtain ⟨ξ,hξ,_⟩ := Foundations.regularVersion l' Ω PΩ ξ₀ hξ₀
    obtain ⟨Acan,hAcan,hcanMarg⟩ := h4 η d v l hd hd₁ hv hl hlt μ hμ S hSS
    have hBe (a : ℕ) (haK : a ≤ K) : B' a = Acan (m+2*a) := by
      apply projected_ext h5 hl hlt (hB' a haK).1 (hAcan _).1.1
      intro f hf hp hfb
      exact ((hB' a haK).2 f hf hp hfb).trans ((hAcan _).1.2 f hf hp hfb).symm
    let νerr := A - ∑ a ∈ Finset.range (J+1), u^a • F a (B' a)
    have hpνerr : IsProjectedMeasure l νerr := by
      let pL : PositionMeasures m →ₗ[ℝ] PositionMeasures m :=
        VectorMeasure.mapₗ (projectPositions l)
      change pL νerr = νerr
      dsimp only [νerr]
      rw [map_sub, map_sum]
      have hAp : pL A = A := hA.1
      rw [hAp]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul]
      exact congrArg (fun x : PositionMeasures m => u^a • x) (hF a (B' a))
    change weightedVariation 1 νerr ≤ _
    rw [(h5.1 l hl hlt m).2.2.2.2.2 νerr hpνerr 1 measurable_const
      (fun _ _ _ => rfl) (fun _ => zero_le_one) ⟨1,fun _ => le_rfl⟩]
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hfp => iSup_le fun hfB => ?_
    let f' (X : Fin m → Plane) := f (scale • X)
    have hfm : Measurable f' := hf.comp (by fun_prop)
    have hp' : IsPeriodicTest l' f' := by rw [hlEq]; exact periodic_test_rescale ha₀ hfp
    have hfb (X : Fin m → Plane) : |f' X| ≤ 1 := hfB _
    have hf' : f' ∈ unitTests l' m := ⟨hfm,hp',hfb⟩
    let intBound := Cint m * XN^(Cint m) * (u'^(J+1)+u' * Real.exp (-(N:ℝ)))
    have hI := hinterval m (d/scale) v hwI l' hl' hlt' μ' hμ' Ω PΩ ξ hξ N hN
      (s/δ) 1 zero_le_one le_rfl hs J (by omega)
    rw [ENNReal.ofReal_one] at hI
    have hI' : ENNReal.ofReal |(∫ h, ∫ X, f' X ∂Measure.pi
          (fun _ => maximiser (s/δ) h 0) ∂μ') -
        ∫ h, trialIntegral η (d/scale) v l' (s/δ) D 1 J 0 h f' ∂μ'| ≤
          ENNReal.ofReal intBound :=
      stationary_trial_error hdl' hd₁' hv.le hl' hlt' hμ' hξ
        (zero_lt_one.trans_le hs₁) hD f' hf' (by exact hI)
    have hA' : integrateSigned A f = ∫ h, ∫ X, f' X ∂Measure.pi
        (fun _ => maximiser (s/δ) h 0) ∂μ' := by
      rw [hA.2 f hf hfp hfB, ← hδa]
      have hh := sampleIntegral_rescale (zero_lt_one.trans_le hl) hlt hμ ha₀ hs₀ hμU f' hfm
      have he (X : Fin m → Plane) : f' (fun j => scale⁻¹ • X j) = f X := by
        change f (scale • (scale⁻¹ • X)) = f X
        rw [smul_smul, mul_inv_cancel₀ ha₀.ne', one_smul]
      simpa only [he] using hh.symm
    let Q (q : ℕ) := profileTrialTest η (d/scale) l' (s/δ) D f' q 1 0
    let γ (q : ℕ) := ∏ j ∈ Finset.range q, trialStrength η (d/scale) v (D j)
    let g (q : ℕ) := ∫ h, ∫ X, Q q X ∂Measure.pi
      (fun _ => maximiser (s/δ+1) h 0) ∂μ'
    have hQ (q : ℕ) : Measurable (Q q) ∧ IsPeriodicTest l' (Q q) := hG q f hf hfp
    have hQb (q : ℕ) (hq : q ≤ K) (Y : Fin (m+2*q) → Plane) :
        |Q q Y| ≤ P*XN^K := hTr q hq f hf hfp hfB Y
    choose κ hκ hκeq using fun q : ℕ => endpoint_product (zero_lt_one.trans_le hl') hlt'
      (show 0 < s/δ+1 by linarith only [hs₁]) (m+2*q)
    let gκ (q : ℕ) (h : Height) := ∫ X, Q q X ∂κ q h
    have hgκ (q : ℕ) : Measurable (gκ q) :=
      (hQ q).1.stronglyMeasurable.integral_kernel.measurable
    have hgκb (q : ℕ) (hq : q ≤ K) (h : Height) : |gκ q h| ≤ P*XN^K := by
      let := hκ q
      rw [← Real.norm_eq_abs]
      simpa only [gκ, probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := κ q h)
          (ae_of_all _ fun Y => (Real.norm_eq_abs (Q q Y)).trans_le (hQb q hq Y)))
    have hge (q : ℕ) : g q = ∫ h, gκ q h ∂μ' :=
      integral_congr_ae (hμ'.2.1.mono fun h hh => congrArg (fun m => ∫ X, Q q X ∂m)
        (hκeq q h hh.1).symm)
    have hgb (q : ℕ) (hq : q ≤ K) : |g q| ≤ P*XN^K := by
      rw [hge, ← Real.norm_eq_abs]
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := μ')
          (ae_of_all _ fun h => (Real.norm_eq_abs (gκ q h)).trans_le (hgκb q hq h)))
    have htrial : ∫ h, trialIntegral η (d/scale) v l' (s/δ) D 1 J 0 h f' ∂μ' =
        ∑ q ∈ Finset.range (J+1), γ q * g q := by
      have ht (h : Height) (hh : IsPeriodic l' h) :
          trialIntegral η (d/scale) v l' (s/δ) D 1 J 0 h f' =
            ∑ q ∈ Finset.range (J+1), γ q * gκ q h := by
        unfold trialIntegral
        apply Finset.sum_congr rfl
        intro q _
        simp_rw [trialTest_eq_strength_mul_profile]
        rw [integral_const_mul, ← hκeq q h hh]
      rw [integral_congr_ae (hμ'.2.1.mono fun h hh => ht h hh.1),
        integral_finsetSum _ (fun q hq =>
          (KPZ.Trial.integrable_bounded (hgκ q) (hgκb q ((Nat.le_of_lt_succ (Finset.mem_range.mp hq)).trans hJK))
            (μ := μ')).const_mul _)]
      simp_rw [integral_const_mul, ← hge]
    let e (a : ℕ) (q : Fin (a+1)) : Fin (m+2*q) ↪ Fin (m+2*a) :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    have hgb' (a : ℕ) (haK : a ≤ K) (q : Fin (a+1)) :
        integrateSigned (B' a) (fun X => Q q (fun j => scale⁻¹ • X (e a q j))) = g q := by
      have hqK : (q : ℕ) ≤ K := (Nat.le_of_lt_succ q.isLt).trans haK
      have hmap : (B' a).map (fun X => X ∘ e a q) = B' q :=
        (congrArg (fun ν : PositionMeasures (m+2*a) => ν.map (fun X => X ∘ e a q)) (hBe a haK)).trans
          ((hcanMarg _ _ (e a q)).trans (hBe q hqK).symm)
      have ht' : S/scale^2 = s/δ+1 := by rw [hδa, hS]
      exact (scaled_sample_marginal_value (zero_lt_one.trans_le hl) hlt hμ ha₀ hSS hμU
        (hB' q hqK) (e a q) hmap (hQ q).1
        (show IsPeriodicTest (l / ENNReal.ofReal scale) (Q q) from hlEq ▸ (hQ q).2)
        (hQb q hqK)).trans (congrArg (fun t : ℝ => ∫ h, ∫ X, Q q X
          ∂Measure.pi (fun _ => maximiser t h 0) ∂μ') ht')
    let pγ (q : ℕ) := ∑ a ∈ Finset.range (J+1), u^a * b q a
    have hpoly : ∑ a ∈ Finset.range (J+1), u^a * integrateSigned (F a (B' a)) f =
        ∑ q ∈ Finset.range (J+1), pγ q * g q := by
      rw [← coefficient_sum_reorder J u b g (fun q a ha hq hqa =>
        (hb q a (hq.trans hJK) (ha.trans hJK)).2.1 hqa)]
      apply Finset.sum_congr rfl
      intro a ha
      have haK := (Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hJK
      rw [hact a (B' a) f hf hfp ⟨1,hfB⟩]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg (fun z : ℝ => b q a * z) (hgb' a haK q)
    have hTaylor' (q : ℕ) (hq : q ≤ J) :
        |γ q - pγ q| ≤ H^(K+2)*u^(J+1) := by
      have hh := hbrem v (restrictThreshold hw ((min_le_right _ _).trans (min_le_left _ _))) hsmall q J hq hJK
      exact hh.trans (mul_le_mul_of_nonneg_right
        (show CTay*(1+B)^(J+1) ≤ H^(K+2) from by
          rw [show K+2 = (K+1)+1 by omega, pow_succ H (K+1), mul_comm (H^(K+1))]
          exact mul_le_mul (hTayP.trans (le_mul_of_one_le_right hP₀.le hXN))
            ((pow_le_pow_left₀ (by linarith only [hB]) hBH _).trans
              (pow_le_pow_right₀ hH (by omega))) (by positivity) hH₀.le)
        (pow_nonneg hu₀'.le _))
    have hError := coefficient_error_sum J γ pγ g hTaylor' (fun q hq => hgb q (hq.trans hJK))
    have hI'' : |integrateSigned A f - ∑ q ∈ Finset.range (J+1), γ q * g q| ≤
        max intBound 0 := by
      rw [← hA', htrial] at hI'
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp
        (hI'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    rw [show integrateSigned νerr f = integrateSigned A f -
      ∑ a ∈ Finset.range (J+1), u^a * integrateSigned (F a (B' a)) f from
        integrateSigned_sub_sum A J (fun a => F a (B' a)) u f hf hfB, hpoly]
    apply ENNReal.ofReal_le_ofReal
    have hbase := abs_sub_le (integrateSigned A f)
      (∑ q ∈ Finset.range (J+1), γ q * g q)
      (∑ q ∈ Finset.range (J+1), pγ q * g q)
    apply hbase.trans ((add_le_add hI'' hError).trans ?_)
    let E := u^(J+1) + u * Real.exp (-(N:ℝ))
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hIrange : max intBound 0 ≤ P*XN^P*(2:ℝ)^(K+1)*E := by
      apply max_le _ (by positivity)
      have hU₀ : 0 ≤ u'^(J+1)+u' * Real.exp (-(N:ℝ)) := by positivity
      have hpref : Cint m * XN^(Cint m) ≤ P * XN^P :=
        mul_le_mul hCiP (Real.rpow_le_rpow_of_exponent_le hXN hCiP) (by positivity) hP₀.le
      have hu'pow : u'^(J+1) ≤ (2:ℝ)^(K+1) * u^(J+1) := by
        refine (pow_le_pow_left₀ hu'₀.le hu' _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have htwo : (2:ℝ) ≤ 2^(K+1) := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ K+1))
      have htail : u' * Real.exp (-(N:ℝ)) ≤
          (2:ℝ)^(K+1) * (u*Real.exp (-(N:ℝ))) :=
        (mul_le_mul_of_nonneg_right (hu'.trans (mul_le_mul_of_nonneg_right htwo hu₀'.le))
          (Real.exp_pos (-(N:ℝ))).le).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_right hpref hU₀).trans ?_
      calc
        _ ≤ P*XN^P*((2:ℝ)^(K+1)*E) := mul_le_mul_of_nonneg_left
          ((add_le_add hu'pow htail).trans_eq (by dsimp [E]; ring)) (by positivity)
        _ = _ := by ring
    have hRrange : ((J:ℝ)+1) * (H^(K+2)*u^(J+1)) * (P*XN^K) ≤ R*XN^p*E := by
      have hJ' : (J:ℝ)+1 ≤ (K:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hJK
      have hUle : u^(J+1) ≤ E := le_add_of_nonneg_right (by positivity : 0 ≤ u * Real.exp (-(N:ℝ)))
      have hpow : H^(K+2) * (P*XN^K) ≤ P^p * XN^p := by
        dsimp only [H,p]
        rw [mul_pow]
        calc
          _ = P^(K+3)*XN^(2*K+2) := by
            rw [show K+3 = (K+2)+1 by omega, pow_succ,
              show 2*K+2 = (K+2)+K by omega, pow_add]
            ring
          _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hP (by omega)) (pow_le_pow_right₀ hXN (by omega))
            (by positivity) (by positivity)
      calc
        _ = ((J:ℝ)+1)*(H^(K+2)*(P*XN^K))*u^(J+1) := by ring
        _ ≤ (2*((K:ℝ)+1))*(P^p*XN^p)*E := by
          gcongr
          exact hJ'.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
        _ = _ := by dsimp [R]; ring
    refine (add_le_add hIrange hRrange).trans ?_
    have hXp : XN^p ≤ XN^C := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hXN hpC
    have hXP : XN^P ≤ XN^C := Real.rpow_le_rpow_of_exponent_le hXN hPC
    calc
      _ ≤ P*XN^C*(2:ℝ)^(K+1)*E + R*XN^C*E := by gcongr
      _ = R'*XN^C*E := by dsimp only [R']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hE

end KPZ
