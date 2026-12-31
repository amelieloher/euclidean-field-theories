module

public import KPZ.Defs.TrialOperators
public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits
import KPZ.Proofs.Sec05.Trial.Bounds
import KPZ.Proofs.Sec05.Trial.MultiplierBounds
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec06.OneStep.Profile
import Mathlib.Analysis.Real.Pi.Bounds

/-! A weak reference parameter used to obtain polynomial bounds for the normalized trials. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.OneStep

public theorem weak_sample_for_profiles (η : Mollifier) {d θ : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hθ : 0 < θ) (D : ℕ → ℝ) (K : ℕ) :
    ∃ v, WeakCoupling η θ d v ∧
      ∀ j < K, referenceCoupling η d v / 2 ≤ trialStrength η d v (D j) := by
  obtain ⟨θ₀, hθ₀, _, inv, _, _, hcoord, hbound, happrox⟩ :=
    Foundations.weakCouplingCoordinate η
  obtain ⟨θ₁, hθ₁, hchange⟩ := Foundations.referenceCouplingChangeUnits η
  obtain ⟨δ,C,hδ,hC,hclose⟩ := happrox d ⟨hd, hd₁⟩
  let L := 1 + ∑ j ∈ Finset.range K, |Real.log (D j) / (2 * Real.pi)|
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let u := min (min θ θ₀) (min (min θ₁ δ) (min (1 / (2 * L)) (1 / C)))
  have hu : 0 < u := lt_min (lt_min hθ hθ₀)
    (lt_min (lt_min hθ₁ hδ) (lt_min (by positivity) (by positivity)))
  have huθ : u ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have huθ₀ : u ≤ θ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have huθ₁ : u ≤ θ₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have huδ : u ≤ δ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have huL : u ≤ 1 / (2 * L) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have huC : u ≤ 1 / C :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let v := inv (u / (1 + u * (Real.log (1 / d) / (2 * Real.pi))))
  have ⟨hw, huv⟩ := hcoord d ⟨hd, hd₁⟩ u ⟨hu,huθ₀⟩
  have huv' : referenceCoupling η d v = u := huv
  have hw' : WeakCoupling η θ₀ d v := hw
  have hweak (a : ℝ) (ha : u ≤ a) : WeakCoupling η a d v :=
    ⟨hd, hd₁, hw'.v_pos, hw'.below_pole, hw'.coupling_pos, huv' ▸ ha⟩
  refine ⟨v,hweak θ huθ,?_⟩
  intro j hj
  rw [trialStrength, huv']
  by_cases hjD : 2*d ≤ D j
  · rw [ite_eq_left hjD]
    let b := Real.log (D j) / (2 * Real.pi)
    have hb : |b| ≤ L := (Finset.single_le_sum (f := fun j => |Real.log (D j) /
      (2 * Real.pi)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)).trans
        (le_add_of_nonneg_left zero_le_one)
    have huL' : u * L ≤ 1/2 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp huL
      linarith only [hh]
    have hubs : |u*b| ≤ 1/2 := by
      rw [abs_mul, abs_of_pos hu]
      exact (mul_le_mul_of_nonneg_left hb hu.le).trans huL'
    have hb₁ : u * b < 1 := by linarith only [(abs_le.mp hubs).2]
    have he := (hchange d v (hweak θ₁ huθ₁) (D j) (by linarith only [hd, hjD])
      (by simpa only [huv'] using hb₁)).2.2
    rw [huv'] at he
    rw [he]
    apply (le_div_iff₀ (sub_pos.mpr hb₁)).2
    have hh := mul_le_mul_of_nonneg_left
      (show 1 - u*b ≤ 2 by linarith only [(abs_le.mp hubs).1])
      (show 0 ≤ u / 2 by positivity)
    linarith only [hh]
  · rw [ite_eq_right hjD]
    have hvu := (hbound d v hw').2.1
    rw [huv'] at hvu
    have hcv : C*v ≤ 1 := by
      have hh := (le_div_iff₀ hC).mp (hvu.trans huC)
      simpa only [mul_comm C v] using hh
    have hcl := (hclose v ⟨hw'.v_pos,hvu.trans huδ⟩).2
    rw [huv'] at hcl
    have hratio : u / v ≤ 2 := by linarith only [(abs_le.mp hcl).2, hcv]
    have hh := (div_le_iff₀ hw'.v_pos).mp hratio
    linarith only [hh]

public theorem profile_sup (η : Mollifier) (K n : ℕ) (α : ℕ → ℝ) (hα : 3 ≤ α 0)
    (hmono : StrictMono α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
      ∀ {M : ℕ}, 1 ≤ M → ∀ {s : ℝ}, (s = 1 ∨ l = 1 ∧ 1 ≤ s) →
      ∀ {f : (Fin n → Plane) → ℝ}, f ∈ unitTests l n → ∀ q ≤ K, ∀ c : ℕ,
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ X,
          |profileTrialTest η d l s (trialCutoff α M) f q τ c X| ≤ C * (1 + (M:ℝ))^q := by
  obtain ⟨θ,C,hθ,hbounds⟩ := trialBounds η K n α hα hmono
  refine ⟨max C 1 * 2^K, mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (by positivity), ?_⟩
  intro d hd hd₁ l hl hlt M hM s hs f hf q hq c τ hτ X
  let D := trialCutoff α M
  obtain ⟨v,hw,hv⟩ := weak_sample_for_profiles η hd hd₁ hθ D K
  let u := referenceCoupling η d v
  have hu : 0 < u := hw.coupling_pos
  have hp : (u/2)^q ≤ ∏ j ∈ Finset.range q, trialStrength η d v (D j) := by
    have hh : (∏ _j ∈ Finset.range q, u/2) = (u/2)^q := by rw [Finset.prod_const, Finset.card_range]
    rw [← hh]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj =>
      hv j ((Finset.mem_range.mp hj).trans_le hq))
  have hp₀ : 0 ≤ ∏ j ∈ Finset.range q, trialStrength η d v (D j) :=
    (pow_nonneg (by positivity) _).trans hp
  have htest := (hbounds d v hw l hl hlt M hM s hs f hf q c hq).2.1 τ hτ |>.2 X
  change |trialTest η d v l s D f q τ c X| ≤ C * u^q * (1+(M:ℝ))^q at htest
  rw [trialTest_eq_strength_mul_profile, abs_mul, abs_of_nonneg hp₀] at htest
  have hcancel := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans htest
  rw [div_pow] at hcancel
  have hq₂ : (2 : ℝ)^q ≤ 2^K := pow_le_pow_right₀ (by norm_num) hq
  have hcancel' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^q)).mp
    (show (u^q * |profileTrialTest η d l s D f q τ c X|) / 2^q ≤
      C * u^q * (1 + M)^q by simpa only [div_mul_eq_mul_div] using hcancel)
  have hmain : |profileTrialTest η d l s D f q τ c X| ≤
      max C 1 * 2^q * (1+(M:ℝ))^q := by
    apply (mul_le_mul_iff_right₀ (pow_pos hu q)).1
    have hh := hcancel'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hu.le q))
      (by positivity : 0 ≤ (1+(M:ℝ))^q)) (by positivity : 0 ≤ (2:ℝ)^q))
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq₂ (by positivity)) (by positivity))

public theorem profile_measurable_periodic (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (s : ℝ) (D : ℕ → ℝ)
    (hD : ∀ j, 0 < D j) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hfp : IsPeriodicTest l f) (q c : ℕ) :
    Measurable (Function.uncurry (fun r => profileTrialTest η d l s D f q r c)) ∧
      ∀ t, IsPeriodicTest l (profileTrialTest η d l s D f q t c) := by
  obtain ⟨v, hw, hv⟩ := weak_sample_for_profiles η hd hd₁ zero_lt_one D q
  let γ := ∏ j ∈ Finset.range q, trialStrength η d v (D j)
  have hγ : 0 < γ := Finset.prod_pos fun i hi =>
    (half_pos hw.coupling_pos).trans_le (hv _ (Finset.mem_range.mp hi))
  have he (r : ℝ) (X : Fin (n+2*q) → Plane) :
      profileTrialTest η d l s D f q r c X = γ⁻¹ * trialTest η d v l s D f q r c X := by
    rw [trialTest_eq_strength_mul_profile]
    change _ = γ⁻¹ * (γ * _)
    rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  constructor
  · have hm := Trial.trial_measurable η (v := v) hd hl hlt s D hD hf q c
    have he' : Function.uncurry (fun r => profileTrialTest η d l s D f q r c) =
        fun p : ℝ × (Fin (n+2*q) → Plane) => γ⁻¹ * trialTest η d v l s D f q p.1 c p.2 :=
      funext (fun p => he p.1 p.2)
    rw [he']
    exact hm.const_mul _
  · intro t β hβ X
    rw [he, he, Trial.trial_periodic η d v l s D hfp q c t β hβ X]

public theorem profile_multiplier_bounds (η : Mollifier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {D : ℝ}, 0 < D → D ≤ 1/8 →
      ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
      let W := periodize l (trialProfile η d D)
      Measurable W ∧ (∀ x, 0 ≤ W x ∧ W x ≤ B / D^2) ∧
        ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ 2 := by
  obtain ⟨θ,A,hθ,hA,hmult⟩ := Trial.multiplier_bounds η
  refine ⟨2*A,by positivity,?_⟩
  intro d hd hd₁ D hD hD₁ l hl hlt W
  obtain ⟨v,hw,hv⟩ := weak_sample_for_profiles η hd hd₁ hθ (fun _ => D) 1
  let u := referenceCoupling η d v
  let γ := trialStrength η d v D
  have hγ₂ : u / 2 ≤ γ := hv 0 (by omega)
  have hγ := (half_pos hw.coupling_pos).trans_le hγ₂
  have he : periodize l (referenceMultiplier η d v D) = fun x => γ * W x :=
    periodized_multiplier_eq_profile _ _ _ _ _
  have hm := (Trial.continuous_multiplier η hd (v := v) hD (zero_lt_one.trans_le hl) hlt).measurable
  rw [he] at hm
  have hmW : Measurable W := by
    convert hm.const_mul γ⁻¹ using 1
    funext x
    rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  obtain ⟨hpos, hmass⟩ := hmult hw hD hD₁ hl hlt
  change (∀ x, 0 ≤ periodize l (referenceMultiplier η d v D) x ∧
    periodize l (referenceMultiplier η d v D) x ≤ A * u / D^2) at hpos
  change (∀ x, (∫⁻ y in cell l, ENNReal.ofReal (periodize l (referenceMultiplier η d v D) (x-y))) ≤
    ENNReal.ofReal u) at hmass
  rw [he] at hpos hmass
  refine ⟨hmW, fun x => ⟨nonneg_of_mul_nonneg_right (hpos x).1 hγ, ?_⟩, ?_⟩
  · have hh := (le_div_iff₀ hγ).2 (by simpa only [mul_comm] using (hpos x).2)
    apply hh.trans
    apply (div_le_iff₀ hγ).2
    have hh := mul_le_mul_of_nonneg_left (show u ≤ 2*γ by linarith only [hγ₂])
      (div_nonneg hA (sq_nonneg D))
    convert hh using 1 <;> ring
  · intro x
    have hh := hmass x
    simp_rw [ENNReal.ofReal_mul hγ.le] at hh
    have hhM : Measurable (fun y => ENNReal.ofReal (W (x-y))) :=
      (hmW.comp (measurable_const.sub measurable_id)).ennreal_ofReal
    rw [lintegral_const_mul _ hhM] at hh
    have hh₂ : ENNReal.ofReal u ≤ ENNReal.ofReal γ * 2 := calc
      _ ≤ ENNReal.ofReal (γ * 2) := ENNReal.ofReal_le_ofReal (by linarith only [hγ₂])
      _ = _ := by rw [ENNReal.ofReal_mul hγ.le]; norm_num
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hγ).ne'
      ENNReal.ofReal_ne_top).mp (hh.trans hh₂)

end KPZ.OneStep
