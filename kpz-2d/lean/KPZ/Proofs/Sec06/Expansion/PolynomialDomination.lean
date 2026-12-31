module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
public import KPZ.Proofs.Sec06.Expansion.ControlledOutput
import KPZ.Proofs.Sec06.Expansion.IntervalDomination
import KPZ.Proofs.Sec06.Expansion.TrialSamePeriod
import KPZ.Proofs.Sec06.Expansion.ComparisonGrowth
import KPZ.Proofs.Sec06.Expansion.ComparisonBounds
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.OneStep.WeightedProfile

/-! Domination of finite observation coefficients by the free readout law
(Steps 4 and 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial OneStep

/-- At fixed truncation length the polynomial can increase the free
Gaussian variation bound by at most an exponential in that length. -/
public theorem finitePolynomial_domination (η : Mollifier) (K n : ℕ)
    {A αmax : ℝ} (hA : 1 ≤ A) (hαmax : 0 ≤ αmax)
    {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ}
    (hαs : ∀ m q, 3 ≤ αs m q) (hαo : ∀ m r q, 3 ≤ αo m r q)
    (hmaxs : ∀ m ≤ n + 2*K, ∀ q < K, αs m q ≤ αmax)
    (hmaxo : ∀ m ≤ n, ∀ r ≤ n, ∀ q < K, αo m r q ≤ αmax) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {T : ℝ}, T ∈ Icc 0 1 →
    ∀ {n₀ n₁ n₂ r₁ r₂ : ℕ}, n₀+n₁+n₂+r₁+r₂ ≤ n →
    ∀ {P : ℕ → PositionMeasures (n₀+n₁+n₂)},
    PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P →
    ∀ j ≤ K, IsProjectedMeasure l (P j) ∧
      ∀ f ∈ unitTests l (n₀+n₁+n₂), |integrateSigned (P j) f| ≤
        Real.exp (B*((N:ℝ)+1)) * ∫ X, |f X| ∂freeOutputLaw T n₀ n₁ n₂ := by
  obtain ⟨A₀,C₀,hA₀,hC₀,hdom⟩ := uniformTrialDomination η (n+2*K) n K
  let C := 1 + ((K:ℝ)+1)*C₀ + ((K:ℝ)+1)^2 * (n.factorial:ℝ)^2 * C₀^2
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ ((K:ℝ)+1)*C₀ by positivity,
      show 0 ≤ ((K:ℝ)+1)^2*(n.factorial:ℝ)^2*C₀^2 by positivity]
  obtain ⟨B,hB,hamp⟩ := comparisonPrefactor_exponential hA hA₀ hC hαmax K
  refine ⟨B,hB,?_⟩
  intro d hd hd₁ N hN l hl hlt T hT n₀ n₁ n₂ r₁ r₂ hm P D j hj
  let t (i : ℕ) := smoothingSchedule l T i
  have ht (i : ℕ) : 1 ≤ t i := (terminalSchedule_bounds hl hlt hT i).1
  let U := A * (1+(N:ℝ))^A
  let H := A₀ * Real.exp (2*αmax*N)
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg N)) (zero_le_one.trans hA))
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA₀ (Real.one_le_exp_iff.mpr (by positivity))
  have hCU (a : ℕ) : 0 < C * (U*H)^a := by positivity
  have hstep (i m a : ℕ) (hi : i < N) (hm' : m+2*a ≤ n+2*K) (ha : a ≤ K) :
      ControlledMap l l (freeTupleLaw m (t i)) (freeTupleLaw (m+2*a) (t (i+1)))
        (D.intervalMap i m a) (D.intervalMap i m a) (C*(U*H)^a) 0 := by
    let s := t i
    let S := t (i+1)
    let δ := S-s
    let z := Real.sqrt δ
    let J (q : ℕ) := Real.exp (-(αs m q*N))
    have hl₁ : 1 ≤ l.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
    have hδeq : δ = min s (l.toReal^2) := by
      change (s + min s (l.toReal^2))-s = _
      ring
    have hδ : 1 ≤ δ := by rw [hδeq]; exact le_min (ht i) (one_le_pow₀ hl₁)
    have hz : 1 ≤ z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ
    have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ
    have hz₀ : 0 < z := zero_lt_one.trans_le hz
    have hzL : z ≤ l.toReal := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨ENNReal.toReal_nonneg,hδeq ▸ min_le_right _ _⟩
    have hside : 1 ≤ l.toReal/z := (le_div_iff₀ hz₀).mpr (by simpa only [one_mul] using hzL)
    let b (q : Fin (a+1)) := D.intervalScalar i m q a
    have hrow := D.interval i m hi (by omega) a ha
    have hb (q : Fin (a+1)) : |b q| ≤ U := (hrow.1 q (Nat.le_of_lt_succ q.isLt)).1
    have hb₀ (q : Fin (a+1)) (h : a = 0) : |b q| ≤ 1 := by
      have hq : q.val = 0 := by omega
      have hb' := (hrow.1 q (Nat.le_of_lt_succ q.isLt)).2
        (fun j hj => by omega)
      change b q = annularTrialCoefficient z J q a at hb'
      rw [hb',hq,h,annularTrialCoefficient_zero_zero,abs_one]
    have hJ (q : ℕ) : J q ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _,(oneStep_cutoff_le (hαs m q) hN).trans (by norm_num)⟩
    refine controlledInterval_same η hlt hd hd₁ (zero_lt_one.trans_le (ht i)) hδ hside J hJ a b
      (D.intervalMap i m a) hrow.2 (fun q => C₀*H^q.val) (hCU a) ?_ ?_
    · have hĈ : ((K:ℝ)+1)*C₀ ≤ C := by
        dsimp only [C]
        linarith only [show 0 ≤ ((K:ℝ)+1)^2*(n.factorial:ℝ)^2*C₀^2 by positivity]
      exact (intervalComparison_budget ha hU hH (by positivity) b hb hb₀).trans
        (mul_le_mul_of_nonneg_right hĈ (by positivity))
    · intro q δ' z' l' f hf hp U' hU' hfb
      have hlo : 1 ≤ ENNReal.ofReal (l.toReal/z) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hside
      have h := hdom (m := m) (q := q.val) (by omega) (by omega) hlo ENNReal.ofReal_lt_top
        (div_pos hd hz₀) ((div_le_self hd.le hz).trans hd₁)
        (div_pos (zero_lt_one.trans_le (ht i)) hδ₀) hN (αs m) αmax (hαs m) hαmax
        (fun r hr => hmaxs m (by omega) r (by omega)) hf hp U' hU' hfb 1
        (right_mem_Icc.mpr zero_le_one)
      exact ⟨h.1 0,h.2 0 (Nat.zero_le _)⟩
  have hout (a : ℕ) (ha : a ≤ K) :
      ControlledMap l l (freeOutputLaw T n₀ n₁ n₂) (freeTupleLaw (n₀+n₁+n₂+2*a) (t 0))
        (D.outputMap a) (D.outputMap a) (C*(U*H)^a) 0 := by
    let J₁ (q : ℕ) := Real.exp (-(αo n₁ r₁ q*N))
    let J₂ (q : ℕ) := Real.exp (-(αo n₂ r₂ q*N))
    have hJ (m r q : ℕ) : Real.exp (-(αo m r q*N)) ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _,(oneStep_cutoff_le (hαo m r q) hN).trans (by norm_num)⟩
    let b := D.outputScalar
    have hrow := D.output a ha
    have hb (q₁ q₂ : ℕ) (hq : q₁+q₂ ≤ a) : |b q₁ q₂ a| ≤ U := (hrow.1 q₁ q₂ hq).1
    have hb₀ (q₁ q₂ : ℕ) (hq : q₁+q₂ ≤ a) (ha₀ : a = 0) : |b q₁ q₂ a| ≤ 1 := by
      have h₁ : q₁ = 0 := by omega
      have h₂ : q₂ = 0 := by omega
      have hb' := (hrow.1 q₁ q₂ hq).2 (fun j hj => by omega) (fun j hj => by omega)
      change b q₁ q₂ a = ∑ j ∈ Finset.range (a+1),
        annularTrialCoefficient 1 J₁ q₁ j * annularTrialCoefficient 1 J₂ q₂ (a-j) at hb'
      rw [hb',h₁,h₂,ha₀]
      simp only [zero_add,Finset.sum_range_one,Nat.sub_zero,annularTrialCoefficient_zero_zero,
        mul_one,abs_one,le_refl]
    have hrow' (m r q : ℕ) (hm : m ≤ n) (hr : r ≤ n) (hq : q ≤ a) :
        let J (j : ℕ) := Real.exp (-(αo m r j*N))
        TrialRowsClose (n := m) (q := q) T l l
          (fun f Z => profileTrialTest η d l 1 J f q T r Z)
          (fun f Z => profileTrialTest η d l 1 J f q T r Z) (C₀*H^q) 0 := by
      intro J
      refine trialRowsClose_same η hl hlt hd hd₁ hT.1 J (hJ m r) (C₀*H^q) ?_
      intro f hf hp U' hU' hfb
      have h := hdom (m := m) (q := q) (by omega) (by omega) hl hlt hd hd₁ one_pos
        hN (αo m r) αmax (hαo m r) hαmax (fun j hj => hmaxo m hm r hr j (by omega))
        hf hp U' hU' hfb T hT
      exact ⟨h.1 r,h.2 r hr⟩
    change ControlledMap l l (freeOutputLaw T n₀ n₁ n₂) (freeTupleLaw (n₀+n₁+n₂+2*a) (1+T))
      (D.outputMap a) (D.outputMap a) (C*(U*H)^a) 0
    rw [show (0:ℝ) = 2*0 by norm_num]
    refine controlledOutput η hl hlt hl hlt hd hd₁ hd hd₁ J₁ J₂ (hJ n₁ r₁) (hJ n₂ r₂)
      hT.1 n₀ n₁ n₂ r₁ r₂ a b (D.outputMap a) (D.outputMap a) hrow.2 hrow.2
      (fun q => C₀*H^q) (fun q => C₀*H^q) (fun _ => by positivity) (fun _ => by positivity)
      (hCU a) le_rfl ?_ (fun q hq => hrow' n₁ r₁ q (by omega) (by omega) hq)
      (fun q hq => hrow' n₂ r₂ q (by omega) (by omega) hq)
    have hĈ : ((K:ℝ)+1)^2*(n.factorial:ℝ)^2*C₀^2 ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ ((K:ℝ)+1)*C₀ by positivity]
    exact (outputComparison_budget ha (by omega : r₁ ≤ n) (by omega : r₂ ≤ n)
      hU hH (fun x y => b x y a) hb hb₀).trans
      (mul_le_mul_of_nonneg_right hĈ (by positivity))
  let Q := freeOutputLaw T n₀ n₁ n₂
  have h := observationPolynomialComparison hl hlt hl hlt (by omega) hC
    (one_le_mul_of_one_le_of_one_le hU hH) le_rfl t (zero_lt_one.trans_le (ht N))
    D.intervalMap D.intervalMap D.outputMap D.outputMap hstep Q hout j hj
  rw [← D.polynomial] at h
  refine ⟨h.1,fun f hf => ?_⟩
  have hz : (0 : (Fin (n₀+n₁+n₂) → Plane) → ℝ) ∈ unitTests l (n₀+n₁+n₂) :=
    ⟨measurable_zero,fun _ _ _ => rfl,fun _ => by simp⟩
  have he := h.2.2 f hf 0 hz
  change _ ≤ Real.exp (B*((N:ℝ)+1)) * ∫ X, |f X| ∂Q
  rw [show integrateSigned (P j) 0 = 0 from VectorMeasure.integral_zero] at he
  simp only [Pi.zero_apply,sub_zero,mul_zero,add_zero] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _))
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ (((K:ℝ)+1)*C)^(N+1) * (U*H)^j)
    (le_add_of_nonneg_left (Nat.cast_nonneg N))).trans (hamp hj)

end KPZ.Expansion
