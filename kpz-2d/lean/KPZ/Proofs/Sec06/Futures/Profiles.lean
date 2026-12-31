module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Interval
public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec05.Trial.Bounds
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.DiskProblem

/-! Removing the scalar strengths from the trial recursion
(Step 2 of the proof of Lemma 6.6 and the proof of Lemma 6.7). The order-by-order sup norm
estimates use the trial bounds from Proposition 5.15. -/

open MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Futures

private theorem scale_transfer {l : ℝ≥0∞} {n : ℕ} (a r t : ℝ)
    (f : (Fin n → Plane) → ℝ) (Z : Fin n → Plane) :
    freeTransfer l r t (fun X => a * f X) Z = a * freeTransfer l r t f Z := by
  unfold freeTransfer
  split_ifs
  · simp_rw [mul_left_comm _ a, integral_const_mul]
  · rfl

private theorem scale_insertion {n : ℕ} (a b : ℝ) (W : Plane → ℝ)
    (f : ℕ → (Fin n → Plane) → ℝ) (c : ℕ) (Z : Fin (n+2) → Plane) :
    insertion (fun x => a * W x) (fun k X => b * f k X) c Z =
      (a * b) * insertion W f c Z := by
  have h (k : ℕ) (X : Fin n → Plane) :
      (if k ≤ c then (fun X => b * f (c-k) X) else 0) X =
        b * (if k ≤ c then f (c-k) else 0) X := by
    split_ifs <;> simp only [Pi.zero_apply, mul_zero]
  unfold insertion insertionJet
  simp_rw [h, ← Finset.mul_sum]
  rw [mul_left_comm (a*b)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- The factorisation of the periodised insertion multiplier. -/
public theorem periodizedMultiplier_strength (η : Mollifier) (d v D : ℝ) (l : ℝ≥0∞) :
    periodize l (referenceMultiplier η d v D) =
      fun x => trialStrength η d v D * periodize l (trialProfile η d D) x := by
  have he : referenceMultiplier η d v D =
      fun x => trialStrength η d v D * trialProfile η d D x := by
    dsimp only [referenceMultiplier, trialProfile, trialStrength]
    split_ifs <;> rfl
  funext x
  rw [he, periodize, periodize, tsum_mul_left]

/-- The factorisation of every coefficient of a trial test. -/
public theorem trialTest_strength (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (s : ℝ) (D : ℕ → ℝ) {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (q : ℕ) (t : ℝ) (c : ℕ) (Z : Fin (n+2*q) → Plane) :
    trialTest η d v l s D f q t c Z =
      (∏ h ∈ Finset.range q, trialStrength η d v (D h)) *
        profileTrialTest η d l s D f q t c Z := by
  induction q generalizing t c with
  | zero => simp [trialTest, profileTrialTest]
  | succ q ih =>
    let g := trialStrength η d v (D q)
    let G := ∏ h ∈ Finset.range q, trialStrength η d v (D h)
    have hW : periodize l (referenceMultiplier η d v (D q)) =
        fun x => g * periodize l (trialProfile η d (D q)) x :=
      periodizedMultiplier_strength η d v (D q) l
    rw [trialTest, profileTrialTest, Finset.prod_range_succ]
    have hfactor (r : ℝ) : trialTest η d v l s D f q r =
        fun k X => G * profileTrialTest η d l s D f q r k X :=
      funext fun k => funext (ih r k)
    simp_rw [hfactor, hW]
    have he (r : ℝ) :
        insertion (fun x => g * periodize l (trialProfile η d (D q)) x)
          (fun k X => G * profileTrialTest η d l s D f q r k X) c =
        fun X => (g * G) * insertion (periodize l (trialProfile η d (D q)))
          (profileTrialTest η d l s D f q r) c X :=
      funext (scale_insertion _ _ _ _ _)
    simp_rw [he, scale_transfer, intervalIntegral.integral_const_mul, mul_comm g G]
    rfl

private theorem smallStrength (η : Mollifier) {u₀ d : ℝ}
    (hu₀ : 0 < u₀) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ v, WeakCoupling η u₀ d v ∧ referenceCoupling η d v ≤ 4 * v ∧
      ∀ D, 0 < D → D ≤ 1 →
        v ≤ trialStrength η d v D ∧ trialStrength η d v D ≤ referenceCoupling η d v := by
  obtain ⟨v₁, C, hv₁, hC, _, _, _, hcut, hdisk⟩ := diskProblem η
  let L := (2 * Real.pi)⁻¹ * Real.log (1/d)
  have hL : 0 ≤ L := mul_nonneg (by positivity)
    (Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hd₁)))
  let v := min (min v₁ (u₀/4)) (min (1/(1+C)) (1/(4*(1+L))))
  have hv : 0 < v := by dsimp [v]; positivity
  have hvv : v ≤ v₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hvu : 4*v ≤ u₀ := by
    have : v ≤ u₀/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hvC := (min_le_right (min v₁ (u₀/4)) _).trans (min_le_left (1/(1+C)) (1/(4*(1+L))))
  have hvL := (min_le_right (min v₁ (u₀/4)) _).trans (min_le_right (1/(1+C)) (1/(4*(1+L))))
  let w := cutoffCoupling η v
  obtain ⟨hwv, hwle⟩ := hcut v ⟨hv.le, hvv⟩
  have hw : 0 < w := hv.trans_le hwv
  have hw₂ : w ≤ 2*v := by
    have hh := (le_div_iff₀ (by linarith : 0 < 1+C)).mp hvC
    have hCv : C*v ≤ 1 := by linarith
    have hh' := mul_le_mul_of_nonneg_right hCv hv.le
    change w ≤ v + C*v^2 at hwle
    nlinarith only [hwle, hh']
  have hLw : L*w ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*(1+L))).mp hvL
    have hh' := mul_le_mul_of_nonneg_left hw₂ hL
    change v * (4 * (1+L)) ≤ 1 at hh
    change L*w ≤ L*(2*v) at hh'
    nlinarith only [hh, hh', hv.le]
  have hp : L < 1/w := (lt_div_iff₀ hw).mpr (hLw.trans_lt (by norm_num))
  let u := referenceCoupling η d v
  have he : 1/u = 1/w - L := (hdisk v hv hvv d hd hd₁ hp).1
  have hu : 0 < u := one_div_pos.mp (he ▸ sub_pos.mpr hp)
  have hu₂ : u ≤ 2*w := by
    apply (one_div_le_one_div (by positivity : 0 < 2*w) hu).mp
    rw [he]
    rw [le_sub_iff_add_le]
    apply (le_div_iff₀ hw).mpr
    rw [add_mul, show 1 / (2*w) * w = 1/2 by field_simp [hw.ne']
    ]
    linarith only [hLw]
  have hu₄ : u ≤ 4*v := hu₂.trans (by linarith only [hw₂])
  have hweak : WeakCoupling η u₀ d v := ⟨hd, hd₁, hv, hp, hu, hu₄.trans hvu⟩
  refine ⟨v, hweak, hu₄, fun D _ hD => ?_⟩
  unfold trialStrength
  split_ifs with h
  · obtain ⟨hnew, heq⟩ := Kernel.coupling_at_radius hweak (by linarith) hD
      (fun he he₁ hp' => (hdisk v hv hvv _ he he₁ hp').1)
    exact ⟨Kernel.strength_le hnew, heq ▸ le_mul_of_one_le_right hnew.coupling_pos.le
      (KPZ.one_le_gammaFactor hweak hD)⟩
  · exact ⟨le_rfl, Kernel.strength_le hweak⟩

/-- A strength-free profile is still a bounded measurable multiplier at each
fixed cutoff. Its uniform trial bound is obtained after time integration. -/
public theorem profileMultiplier_bounded (η : Mollifier) {d D : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hD : 0 < D) (hD₁ : D ≤ 1)
    (hl : 0 < l) (hlt : l < ⊤) :
    Measurable (periodize l (trialProfile η d D)) ∧
      ∃ B, ∀ x, |periodize l (trialProfile η d D) x| ≤ B := by
  obtain ⟨v, hw, _, hstrength⟩ := smallStrength η zero_lt_one hd hd₁
  let γ := trialStrength η d v D
  have hγ : 0 < γ := hw.v_pos.trans_le (hstrength D hD hD₁).1
  have he : periodize l (trialProfile η d D) =
      fun x => γ⁻¹ * periodize l (referenceMultiplier η d v D) x := by
    funext x
    rw [periodizedMultiplier_strength, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  obtain ⟨B,hB⟩ := Trial.bounded_multiplier (v := v) η hd hD hl hlt
  rw [he]
  refine ⟨measurable_const.mul (Trial.continuous_multiplier η hd hD hl hlt).measurable, γ⁻¹ * B,
    fun x => ?_⟩
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hγ.le)]
  exact mul_le_mul_of_nonneg_left (hB x) (inv_nonneg.mpr hγ.le)

/-- The cutoff sequence with all exponents nonnegative is at most one. -/
public theorem trialCutoff_mem_Ioc {α : ℕ → ℝ} (hα : 3 ≤ α 0) (hmono : StrictMono α)
    (N j : ℕ) : trialCutoff α N j ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 3).trans
      (hα.trans (hmono.monotone (Nat.zero_le j)))) (Nat.cast_nonneg N)))⟩

/-- Uniform test bounds for the normalised recursion. A positive auxiliary
strength can be taken as small as needed at the fixed cutoff (d). -/
public theorem profileTrial_bounds (η : Mollifier) (K n : ℕ) (α : ℕ → ℝ)
    (hα : 3 ≤ α 0) (hmono : StrictMono α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {N : ℕ}, 1 ≤ N →
      ∀ f ∈ unitTests l n, ∀ q c : ℕ, q ≤ K →
      let P := profileTrialTest η d l 1 (trialCutoff α N) f q
      Measurable (fun z : ℝ × (Fin (n+2*q) → Plane) => P z.1 c z.2) ∧
        ∀ T ∈ Icc (0 : ℝ) 1, IsPeriodicTest l (P T c) ∧
          ∀ X, |P T c X| ≤ C * (1+(N:ℝ))^q := by
  obtain ⟨u₀, B, hu₀, hb⟩ := trialBounds η K n α hα hmono
  let C := max B 1 * 4 ^ K
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (one_le_pow₀ (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro d hd hd₁ l hl hlt N hN f hf q c hq
  obtain ⟨v, hw, hcomp, hs⟩ := smallStrength η hu₀ hd hd₁
  let D := trialCutoff α N
  let G := ∏ j ∈ Finset.range q, trialStrength η d v (D j)
  have hlow (j : ℕ) : v ≤ trialStrength η d v (D j) :=
    (hs _ (trialCutoff_mem_Ioc hα hmono N j).1 (trialCutoff_mem_Ioc hα hmono N j).2).1
  have hG : v ^ q ≤ G := calc
    _ = ∏ _ ∈ Finset.range q, v := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hw.v_pos.le) (fun j _ => hlow j)
  have hGp : 0 < G := (pow_pos hw.v_pos _).trans_le hG
  have hfactor (T : ℝ) (X : Fin (n+2*q) → Plane) :
      profileTrialTest η d l 1 D f q T c X = G⁻¹ * trialTest η d v l 1 D f q T c X := by
    rw [trialTest_strength, ← mul_assoc, inv_mul_cancel₀ hGp.ne', one_mul]
  obtain ⟨hm, hp, _⟩ := hb d v hw l hl hlt N hN 1 (Or.inl rfl) f hf q c hq
  refine ⟨?_, fun T hT => ?_⟩
  · change Measurable (fun z : ℝ × (Fin (n+2*q) → Plane) =>
      profileTrialTest η d l 1 D f q z.1 c z.2)
    simp_rw [hfactor]
    exact measurable_const.mul hm
  · obtain ⟨hper,hbound⟩ := hp T hT
    refine ⟨fun β hβ X => ?_, fun X => ?_⟩
    · change profileTrialTest η d l 1 D f q T c (X + β) = _
      rw [hfactor, hfactor]
      exact congrArg (G⁻¹ * ·) (hper β hβ X)
    · change |profileTrialTest η d l 1 D f q T c X| ≤ _
      rw [hfactor, abs_mul, abs_of_nonneg (inv_nonneg.mpr hGp.le)]
      calc
        _ ≤ G⁻¹ * (B * referenceCoupling η d v ^ q * (1+(N:ℝ))^q) :=
          mul_le_mul_of_nonneg_left (hbound X) (inv_nonneg.mpr hGp.le)
        _ ≤ G⁻¹ * (max B 1 * (4*v)^q * (1+(N:ℝ))^q) := by
          have hupos := hw.coupling_pos.le
          have hB : B ≤ max B 1 := le_max_left _ _
          gcongr
        _ = max B 1 * 4^q * (v^q / G) * (1+(N:ℝ))^q := by
          rw [mul_pow, div_eq_mul_inv]
          ring
        _ ≤ C * (1+(N:ℝ))^q := by
          dsimp only [C]
          have hp : v^q / G ≤ 1 := (div_le_one₀ hGp).mpr hG
          have h4 : (4:ℝ)^q ≤ 4^K := pow_le_pow_right₀ (by norm_num) hq
          calc
            _ ≤ max B 1 * 4^K * 1 * (1+(N:ℝ))^q := by
              have : 0 ≤ v^q / G := div_nonneg (pow_nonneg hw.v_pos.le _) hGp.le
              gcongr
            _ = _ := by rw [mul_one]

end KPZ.Futures
