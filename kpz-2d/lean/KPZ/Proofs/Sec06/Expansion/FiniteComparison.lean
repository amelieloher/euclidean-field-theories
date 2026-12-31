module

public import KPZ.Proofs.Sec06.Expansion.ControlledOutput
import KPZ.Proofs.Sec06.Expansion.ControlledInterval
import KPZ.Proofs.Sec06.Expansion.UniformAnnular
import KPZ.Proofs.Sec06.Expansion.ComparisonBounds
import KPZ.Proofs.Sec06.Expansion.GaussianWindow
import KPZ.Proofs.Sec06.OneStep.WeightedProfile

/-! Comparison of the finite observation polynomials in the common annular
window of Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Trial OneStep Futures

private theorem scale_gaussian_error {γ l L s : ℝ} (hγ : 0 < γ)
    (hs : 0 < s) {N : ℕ} (ht : s ≤ 2^N) :
    Real.exp (-γ*(min (l/Real.sqrt s) (L/Real.sqrt s))^2) ≤
      Real.exp (-γ*(min l L)^2/(2^N)) := by
  let z := Real.sqrt s
  have hz : 0 < z := Real.sqrt_pos.mpr hs
  have hmin : min (l/z) (L/z) = min l L / z := by
    rcases le_total l L with h | h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hz.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hz.le)]
  change Real.exp (-γ*(min (l/z) (L/z))^2) ≤ _
  rw [hmin,div_pow,show z^2 = s from Real.sq_sqrt hs.le,← mul_div_assoc]
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) hs ht

/-- Two finite annular polynomials can be compared on different periodic
tests, with their disagreement evaluated in the lifted free output law. -/
public theorem finitePolynomial_twoPeriods (η : Mollifier) (K n : ℕ) :
    ∃ γ A₀ C : ℝ, 0 < γ ∧ 1 ≤ A₀ ∧ 1 ≤ C ∧
    ∀ {A αmax : ℝ}, 1 ≤ A → 0 ≤ αmax →
    ∀ {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ},
    (∀ m q, 3 ≤ αs m q) → (∀ m r q, 3 ≤ αo m r q) →
    (∀ m ≤ n+2*K, ∀ q < K, αs m q ≤ αmax) →
    (∀ m ≤ n, ∀ r ≤ n, ∀ q < K, αo m r q ≤ αmax) →
    ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 < e → e ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
    2*d ≤ Real.exp (-(αmax*N)) → 2*e ≤ Real.exp (-(αmax*N)) →
    ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
    (2:ℝ)^(N+2) ≤ l.toReal → (2:ℝ)^(N+2) ≤ L.toReal →
    ∀ {T : ℝ}, T ∈ Icc 0 1 → ∀ {n₀ n₁ n₂ r₁ r₂ : ℕ}, n₀+n₁+n₂+r₁+r₂ ≤ n →
    ∀ {P Q : ℕ → PositionMeasures (n₀+n₁+n₂)},
    PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P →
    PolynomialData η K n A αs αo e L T N n₀ n₁ n₂ r₁ r₂ Q →
    ∀ j ≤ K, ∀ f ∈ unitTests l (n₀+n₁+n₂), ∀ g ∈ unitTests L (n₀+n₁+n₂),
    let U := A * (1+(N:ℝ))^A
    let H := A₀ * Real.exp (2*αmax*N)
    let ε := 2 * Real.exp (-γ*(min l.toReal L.toReal)^2/(2^N))
    |integrateSigned (P j) f - integrateSigned (Q j) g| ≤
      (((K:ℝ)+1)*C)^(N+1) * (U*H)^j *
        ((∫ X, |f X-g X| ∂freeOutputLaw T n₀ n₁ n₂) + (N+1)*ε) := by
  obtain ⟨γ,A₀,C₀,hγ,hA₀,hC₀,htrial⟩ := uniformAnnularTrialRowsClose η (n+2*K) n K
  let C := 1 + ((K:ℝ)+1)*C₀ + ((K:ℝ)+1)^2 * (n.factorial:ℝ)^2 * C₀^2
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ ((K:ℝ)+1)*C₀ by positivity,
      show 0 ≤ ((K:ℝ)+1)^2*(n.factorial:ℝ)^2*C₀^2 by positivity]
  refine ⟨γ,A₀,C,hγ,hA₀,hC,?_⟩
  intro A αmax hA hαmax αs αo hαs hαo hmaxs hmaxo d e hd hd₁ he he₁ N hN hda hea
    l L hl hlt hL hLt hlN hLN T hT n₀ n₁ n₂ r₁ r₂ hm P Q D E j hj f hf g hg U H ε
  let t (i : ℕ) := (2:ℝ)^i*(1+T)
  have ht (i : ℕ) : 0 < t i := mul_pos (by positivity) (by linarith only [hT.1])
  have hlt' (i : ℕ) (hi : i ≤ N) : smoothingSchedule l T i = t i :=
    schedule_before_torus_scale hlt hT hlN i hi
  have hLt' (i : ℕ) (hi : i ≤ N) : smoothingSchedule L T i = t i :=
    schedule_before_torus_scale hLt hT hLN i hi
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg N)) (zero_le_one.trans hA))
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA₀ (Real.one_le_exp_iff.mpr (by positivity))
  have hε : 0 ≤ ε := by positivity
  have hCU (a : ℕ) : 0 < C * (U*H)^a := by positivity
  have hstep (i m a : ℕ) (hi : i < N) (hm' : m+2*a ≤ n+2*K) (ha : a ≤ K) :
      ControlledMap l L (freeTupleLaw m (t i)) (freeTupleLaw (m+2*a) (t (i+1)))
        (D.intervalMap i m a) (E.intervalMap i m a) (C*(U*H)^a) ε := by
    let s := t i
    let z := Real.sqrt s
    let l' := ENNReal.ofReal (l.toReal/z)
    let L' := ENNReal.ofReal (L.toReal/z)
    let J (q : ℕ) := Real.exp (-(αs m q*N))
    have ht' : t (i+1) = 2*s := by dsimp only [t,s]; rw [pow_succ]; ring
    obtain ⟨_,_,hs,hsN,hz,hl',hlr,hlo⟩ := comparisonSchedule hlt hT hi hlN
    obtain ⟨_,_,_,_,_,hL',hLr,hLo⟩ := comparisonSchedule hLt hT hi hLN
    have hαm (q : ℕ) (hq : q < K) := hmaxs m (by omega) q hq
    have hd' (q : ℕ) (hq : q < K) := annular_after_rescale hd.le hz (hαm q hq) hda
    have he' (q : ℕ) (hq : q < K) := annular_after_rescale he.le hz (hαm q hq) hea
    have hsD := D.interval i m hi (by omega) a ha
    have hsE := E.interval i m hi (by omega) a ha
    have hr : 2*s-s = s := by ring
    rw [hlt' i hi.le,hlt' (i+1) (by omega),ht',hr] at hsD
    rw [hLt' i hi.le,hLt' (i+1) (by omega),ht',hr] at hsE
    let b (q : Fin (a+1)) := annularTrialCoefficient z J q a
    have hbeD (q : Fin (a+1)) : D.intervalScalar i m q a = b q :=
      (hsD.1 q (Nat.le_of_lt_succ q.isLt)).2
        (fun h hh => hd' h (by omega))
    have hbeE (q : Fin (a+1)) : E.intervalScalar i m q a = b q :=
      (hsE.1 q (Nat.le_of_lt_succ q.isLt)).2
        (fun h hh => he' h (by omega))
    have hb (q : Fin (a+1)) : |b q| ≤ U :=
      hbeD q ▸ (hsD.1 q (Nat.le_of_lt_succ q.isLt)).1
    have hb₀ (q : Fin (a+1)) (h : a = 0) : |b q| ≤ 1 := by
      have hq : q.val = 0 := by omega
      simp only [b,hq,h,annularTrialCoefficient_zero_zero,abs_one,le_refl]
    have hside₁ : 1 ≤ l.toReal/z := by
      have h1 : (1:ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans hl'
    have hside₂ : 1 ≤ L.toReal/z := by
      have h1 : (1:ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans hL'
    have hrowD (ν : PositionMeasures (m+2*a)) (hν : IsProjectedMeasure l ν) := (hsD.2 ν hν)
    have hrowE (ν : PositionMeasures (m+2*a)) (hν : IsProjectedMeasure L ν) := (hsE.2 ν hν)
    rw [ht']
    refine controlledInterval η hlt hLt hd hd₁ he he₁ hs hside₁ hside₂ J
      (fun q => Real.exp_pos _) a b (D.intervalMap i m a) (E.intervalMap i m a)
      ?_ ?_ (fun q => C₀*H^q.val) (hCU a) hε ?_ ?_
    · intro ν hν
      refine ⟨(hrowD ν hν).1,fun u hu => ?_⟩
      rw [(hrowD ν hν).2 u hu]
      simp_rw [hbeD]
      rfl
    · intro ν hν
      refine ⟨(hrowE ν hν).1,fun u hu => ?_⟩
      rw [(hrowE ν hν).2 u hu]
      simp_rw [hbeE]
      rfl
    · have hĈ : ((K:ℝ)+1)*C₀ ≤ C := by
        dsimp only [C]
        linarith only [show 0 ≤ ((K:ℝ)+1)^2*(n.factorial:ℝ)^2*C₀^2 by positivity]
      exact (intervalComparison_budget ha hU hH (by positivity) b hb hb₀).trans
        (mul_le_mul_of_nonneg_right hĈ (by positivity))
    · intro q z' ll LL
      have hscale : Real.sqrt 2 ≤ min l'.toReal L'.toReal := by
        change Real.sqrt 2 ≤ min (ENNReal.ofReal (l.toReal/z)).toReal (ENNReal.ofReal (L.toReal/z)).toReal
        rw [hlr,hLr]
        exact le_min hl' hL'
      have hz₀ : 0 < z := zero_lt_one.trans_le hz
      have hrows : TrialRowsClose (n := m) (q := q.val) 1 l' L'
          (fun f Z => profileTrialTest η (d/z) l' 1 J f q 1 0 Z)
          (fun f Z => profileTrialTest η (e/z) L' 1 J f q 1 0 Z) (C₀*H^q.val)
          (Real.exp (-γ*(min l'.toReal L'.toReal)^2)) :=
        htrial (by omega) (by omega) hlo ENNReal.ofReal_lt_top hLo ENNReal.ofReal_lt_top hscale
          (div_pos hd hz₀) ((div_le_self hd.le hz).trans hd₁)
          (div_pos he hz₀) ((div_le_self he.le hz).trans he₁) (αs m) αmax (hαs m) hαmax hN
          (fun h hh => hαm h (by omega)) (fun h hh => hd' h (by omega)) (fun h hh => he' h (by omega))
          (right_mem_Icc.mpr zero_le_one) 0 (Nat.zero_le _)
      have hrate : Real.exp (-γ*(min l'.toReal L'.toReal)^2) ≤ ε := by
        change Real.exp (-γ*(min (ENNReal.ofReal (l.toReal/z)).toReal
          (ENNReal.ofReal (L.toReal/z)).toReal)^2) ≤ _
        rw [hlr,hLr]
        exact (scale_gaussian_error hγ (l := l.toReal) (L := L.toReal) (ht i) hsN).trans
          (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
      intro f g hfm hgm hfp hgp U' hU' hfb hgb
      exact hrows.mono le_rfl (by positivity) (by positivity) hrate hfm hgm hfp hgp U' hU' hfb hgb
  have hout (a : ℕ) (ha : a ≤ K) :
      ControlledMap l L (freeOutputLaw T n₀ n₁ n₂) (freeTupleLaw (n₀+n₁+n₂+2*a) (t 0))
        (D.outputMap a) (E.outputMap a) (C*(U*H)^a) ε := by
    let J₁ (q : ℕ) := Real.exp (-(αo n₁ r₁ q*N))
    let J₂ (q : ℕ) := Real.exp (-(αo n₂ r₂ q*N))
    let b (q₁ q₂ a : ℕ) := ∑ j ∈ Finset.range (a+1),
      annularTrialCoefficient 1 J₁ q₁ j * annularTrialCoefficient 1 J₂ q₂ (a-j)
    have hcut (m r q : ℕ) (hm : m ≤ n) (hr : r ≤ n) (hq : q < K) :
        2*d ≤ Real.exp (-(αo m r q*N)) ∧ 2*e ≤ Real.exp (-(αo m r q*N)) := by
      have h := Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (hmaxo m hm r hr q hq) (Nat.cast_nonneg N)))
      exact ⟨hda.trans h,hea.trans h⟩
    have hoD := D.output a ha
    have hoE := E.output a ha
    have hboD (q₁ q₂ : ℕ) (hq : q₁+q₂ ≤ a) : D.outputScalar q₁ q₂ a = b q₁ q₂ a :=
      (hoD.1 q₁ q₂ hq).2 (fun h hh => (hcut n₁ r₁ h (by omega) (by omega) (by omega)).1)
        (fun h hh => (hcut n₂ r₂ h (by omega) (by omega) (by omega)).1)
    have hboE (q₁ q₂ : ℕ) (hq : q₁+q₂ ≤ a) : E.outputScalar q₁ q₂ a = b q₁ q₂ a :=
      (hoE.1 q₁ q₂ hq).2 (fun h hh => (hcut n₁ r₁ h (by omega) (by omega) (by omega)).2)
        (fun h hh => (hcut n₂ r₂ h (by omega) (by omega) (by omega)).2)
    have hb (q₁ q₂ : ℕ) (hq : q₁+q₂ ≤ a) : |b q₁ q₂ a| ≤ U := hboD q₁ q₂ hq ▸ (hoD.1 q₁ q₂ hq).1
    have hb₀ (q₁ q₂ : ℕ) (hq : q₁+q₂ ≤ a) (ha₀ : a = 0) : |b q₁ q₂ a| ≤ 1 := by
      have h₁ : q₁ = 0 := by omega
      have h₂ : q₂ = 0 := by omega
      simp only [b,ha₀,h₁,h₂,zero_add,Finset.sum_range_one,Nat.sub_zero,annularTrialCoefficient_zero_zero,
        mul_one,abs_one,le_refl]
    let δ := Real.exp (-γ*(min l.toReal L.toReal)^2/(2^N))
    have hrate : Real.exp (-γ*(min l.toReal L.toReal)^2) ≤ δ := by
      simpa only [Real.sqrt_one,div_one] using scale_gaussian_error hγ (l := l.toReal) (L := L.toReal) one_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N))
    have hscale : Real.sqrt 2 ≤ min l.toReal L.toReal := by
      have hpow : (2:ℝ) ≤ 2^(N+2) := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ N+2 by omega)
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩).trans
        (le_min (hpow.trans hlN) (hpow.trans hLN))
    have hr (m r q : ℕ) (hm : m ≤ n) (hr : r ≤ n) (hq : q ≤ a) :
        let J (j : ℕ) := Real.exp (-(αo m r j*N))
        TrialRowsClose (n := m) (q := q) T l L
          (fun f Z => profileTrialTest η d l 1 J f q T r Z)
          (fun f Z => profileTrialTest η e L 1 J f q T r Z) (C₀*H^q) δ := by
      intro J
      have hh : TrialRowsClose (n := m) (q := q) T l L
          (fun f Z => profileTrialTest η d l 1 J f q T r Z)
          (fun f Z => profileTrialTest η e L 1 J f q T r Z) (C₀*H^q)
          (Real.exp (-γ*(min l.toReal L.toReal)^2)) :=
        htrial (show m ≤ n+2*K by omega) (show q ≤ K by omega) hl hlt hL hLt hscale
          hd hd₁ he he₁ (αo m r) αmax (hαo m r) hαmax hN
          (fun j hj => hmaxo m hm r hr j (by omega))
          (fun j hj => (hcut m r j hm hr (by omega)).1)
          (fun j hj => (hcut m r j hm hr (by omega)).2) hT r hr
      intro f g hf hg hfp hgp U' hU' hfb hgb
      exact hh.mono le_rfl (by positivity) (by positivity) hrate hf hg hfp hgp U' hU' hfb hgb
    have hJ (m r q : ℕ) : Real.exp (-(αo m r q*N)) ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _,(oneStep_cutoff_le (hαo m r q) hN).trans (by norm_num)⟩
    have ht₀ : t 0 = 1+T := by simp only [t,pow_zero,one_mul]
    rw [ht₀]
    change ControlledMap l L (freeOutputLaw T n₀ n₁ n₂) (freeTupleLaw (n₀+n₁+n₂+2*a) (1+T))
      (D.outputMap a) (E.outputMap a) (C*(U*H)^a) (2*δ)
    refine controlledOutput η hl hlt hL hLt hd hd₁ he he₁ J₁ J₂ (hJ n₁ r₁) (hJ n₂ r₂)
      hT.1 n₀ n₁ n₂ r₁ r₂ a b (D.outputMap a) (E.outputMap a) ?_ ?_
      (fun q => C₀*H^q) (fun q => C₀*H^q) (fun q => by positivity) (fun q => by positivity)
      (hCU a) (Real.exp_pos _).le ?_ (fun q hq => hr n₁ r₁ q (by omega) (by omega) hq)
      (fun q hq => hr n₂ r₂ q (by omega) (by omega) hq)
    · intro ν hν
      refine ⟨(hoD.2 ν hν).1,fun f hf => ?_⟩
      rw [(hoD.2 ν hν).2 f hf]
      congr 1
      funext X
      unfold futureCoefficientRow
      congr 1
      apply Finset.sum_congr rfl
      intro q₁ _
      apply Finset.sum_congr rfl
      intro q₂ _
      split_ifs with h
      · rw [hboD q₁ q₂ h]
      · rfl
    · intro ν hν
      refine ⟨(hoE.2 ν hν).1,fun g hg => ?_⟩
      rw [(hoE.2 ν hν).2 g hg]
      congr 1
      funext X
      unfold futureCoefficientRow
      congr 1
      apply Finset.sum_congr rfl
      intro q₁ _
      apply Finset.sum_congr rfl
      intro q₂ _
      split_ifs with h
      · rw [hboE q₁ q₂ h]
      · rfl
    · have hĈ : ((K:ℝ)+1)^2*(n.factorial:ℝ)^2*C₀^2 ≤ C := by
        dsimp only [C]
        linarith only [show 0 ≤ ((K:ℝ)+1)*C₀ by positivity]
      exact (outputComparison_budget ha (by omega : r₁ ≤ n) (by omega : r₂ ≤ n)
        hU hH (fun x y => b x y a) hb hb₀).trans
        (mul_le_mul_of_nonneg_right hĈ (by positivity))
  rw [D.polynomial,E.polynomial,hlt' N le_rfl,hLt' N le_rfl]
  exact (observationPolynomialComparison hl hlt hL hLt (by omega) hC
    (one_le_mul_of_one_le_of_one_le hU hH) hε t (ht N)
    D.intervalMap E.intervalMap D.outputMap E.outputMap hstep (freeOutputLaw T n₀ n₁ n₂) hout j hj).2.2
    f hf g hg

end KPZ.Expansion
