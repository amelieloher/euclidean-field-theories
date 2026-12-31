module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec09a.Levels
public import KPZ.Proofs.Sec09a.Room.Median
import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Sec09a.Room.FiniteProfile
import KPZ.Proofs.Sec09a.Room.ProfileTail
import KPZ.Proofs.Sec09a.NewMax.Median
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Closed.ThreefoldMax
import KPZ.Proofs.Sec09a.Deficit.VertexBound

/-!
# Uniform concentration for finite neighbour profiles

Apply the cap to the height at three times the neighbour duration, then apply
the normal-score lemma to the maximum with deterministic offsets, following
Step 1 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem scaled_threefold_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V G : Ω → ℝ) (M : ℝ → Set Ω)
    {m m₃ γ t b ℓ D C c : ℝ} (hC : 0 < C) (hℓ : 1 ≤ ℓ) (hbℓ : ℓ ≤ b)
    (hm₃ : m₃ ≤ 3 * γ * t + 256 * b)
    (hcap : ∀ z : ℝ, 0 ≤ z →
      P.real {ω | z * b < |G ω - m₃|} ≤ 2 * Real.exp (-(c * ℓ * min (z ^ 2) z)))
    (hupper : ∀ u : ℝ, 0 ≤ u →
      7 / 8 * P.real (M u) ≤ P.real {ω | 3 * γ * t + u < G ω} + C * Real.exp (-u / 2))
    (hsub : ∀ z : ℝ, 1 ≤ z → {ω | m + (D + C + 512 + 2 * z) * b < V ω} ⊆ M ((256 + z) * b)) :
    ∀ z : ℝ, 1 ≤ z →
      P.real {ω | m + (D + C + 512 + 2 * z) * b < V ω} ≤
        (8 / 7 * (2 + C)) * Real.exp (-(min c (1 / 2) * ℓ * z)) := by
  intro z hz
  let κ := min c (1 / 2)
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hb₀ : 0 ≤ b := zero_le_one.trans (hℓ.trans hbℓ)
  have htake := hupper ((256 + z) * b) (by positivity)
  have h₁ : P.real {ω | 3 * γ * t + (256 + z) * b < G ω}
        ≤ 2 * Real.exp (-(κ * ℓ * z)) := by
    refine (measureReal_mono (s₂ := {ω | z * b < |G ω - m₃|}) ?_).trans ?_
    · intro ω hω
      change 3 * γ * t + (256 + z) * b < G ω at hω
      change z * b < |G ω - m₃|
      exact lt_abs.mpr (Or.inl (by linarith only [hω, hm₃]))
    · have hz' : z ≤ z ^ 2 := by
        simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hz hz₀
      have hh := hcap z hz₀
      rw [min_eq_right hz'] at hh
      refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have := mul_le_mul_of_nonneg_right (min_le_left c (1 / 2)) (show 0 ≤ ℓ * z by positivity)
      nlinarith only [this]
  have h₂ : Real.exp (-((256 + z) * b) / 2) ≤ Real.exp (-(κ * ℓ * z)) := by
    apply Real.exp_le_exp.mpr
    have hκ' := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2)) (show 0 ≤ ℓ * z by positivity)
    have hz' := mul_le_mul_of_nonneg_left hbℓ hz₀
    nlinarith only [hκ', hz', hb₀]
  have hmono := measureReal_mono (μ := P) (hsub z hz)
  nlinarith only [hmono, htake, h₁, mul_le_mul_of_nonneg_left h₂ hC.le]

private theorem scaled_profile_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Ω → ℝ) (hS : Measurable S)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hcdf : ∀ z, P.real {ω | S ω ≤ z} = cdf (gaussianReal 0 1) (g z))
    {m b ℓ κ A H : ℝ} (hm₁ : 1 / 2 ≤ P.real {ω | S ω ≤ m})
    (hm₂ : 1 / 2 ≤ P.real {ω | m ≤ S ω}) (hb : 0 < b) (hH : 0 ≤ H)
    (hQ : 4 ≤ κ * ℓ / 2) (hA : A ≤ Real.exp (κ * ℓ / 2))
    (hlarge : ∀ z : ℝ, 1 ≤ z →
      P.real {ω | m + (H + 2 * z) * b < S ω} ≤ A * Real.exp (-(κ * ℓ * z))) :
    ∀ z : ℝ, 0 ≤ z → P.real {ω | z * b < |S ω - m|} ≤
      2 * Real.exp (-(κ / (4 * (H + 2) ^ 2) * ℓ * min (z ^ 2) z)) := by
  let R := H + 2
  have hR : 1 ≤ R := by dsimp only [R]; linarith only [hH]
  have hκℓ : 0 ≤ κ * ℓ := by linarith only [hQ]
  have hRt (w : ℝ) (hw₁ : 1 ≤ w) :
      P.real {ω | m + w * (R * b) < S ω} ≤ Real.exp (-(κ * ℓ / 2 * w)) := by
    let z := (w * R - H) / 2
    have hzw : w ≤ z := by
      dsimp only [z, R]
      linarith only [mul_le_mul_of_nonneg_right hw₁ hH]
    have heq : m + w * (R * b) = m + (H + 2 * z) * b := by dsimp only [z]; ring
    rw [heq]
    refine (hlarge z (hw₁.trans hzw)).trans ?_
    rw [show -(κ * ℓ / 2 * w) = κ * ℓ / 2 + (-(κ * ℓ / 2 * w) - κ * ℓ / 2) by ring, Real.exp_add]
    refine mul_le_mul hA (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left hzw hκℓ, mul_le_mul_of_nonneg_left hw₁ hκℓ]
  intro z hz
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have ht' := profile_tail_of_normalScore P S hS hg hcdf hm₁ hm₂ (mul_pos hR₀ hb) hQ hRt
    (z / R) (by positivity)
  rw [show z / R * (R * b) = z * b by field_simp] at ht'
  refine ht'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hmin : min (z ^ 2) z / R ^ 2 ≤ min ((z / R) ^ 2) (z / R) := by
    apply le_min
    · rw [div_pow]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    · apply (div_le_iff₀ (by positivity : 0 < R ^ 2)).mpr
      rw [show z / R * R ^ 2 = z * R by field_simp]
      exact (min_le_right _ _).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hz)
  have Hmul := mul_le_mul_of_nonneg_left hmin (div_nonneg hκℓ (by norm_num : (0 : ℝ) ≤ 4))
  change -(κ * ℓ / 2 / 2 * min ((z / R) ^ 2) (z / R)) ≤
    -(κ / (4 * R ^ 2) * ℓ * min (z ^ 2) z)
  convert neg_le_neg Hmul using 1 <;> ring_nf

/-- The uniform profile estimate for a finite set of endpoints. Each
coordinate family lies in a square of side at most the coarse scale. -/
public theorem finite_level_profile_bound (hcap : LevelCap.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ c' : ℝ, 0 < ε₀ ∧ 0 < c' ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
      IsLevelBase η Cw ε P ξ d v N s a b ℓ →
    ∀ (c₁ c₂ : Plane) (r₁ r₂ : ℝ),
      0 ≤ r₁ → r₁ ≤ Real.sqrt ((levelSbar s ℓ : ℝ) * b) →
      0 ≤ r₂ → r₂ ≤ Real.sqrt ((levelSbar s ℓ : ℝ) * b) →
    ∀ n : ℕ, 0 < n → ∀ (x y : Fin n → Plane) (α : Fin n → ℝ),
      (∀ j, x j ∈ closedSquare c₁ r₁) → (∀ j, y j ∈ closedSquare c₂ r₂) →
      let S : Ω → ℝ := fun ω => ⨆ j, twoEndedHeight η d v ξ 0 (levelSbar s ℓ) (x j) (y j) ω + α j
      ∀ z : ℝ, 0 ≤ z →
        P.real {ω | z * b < |S ω - lowerMedian P S|} ≤
          2 * Real.exp (-(c' * ℓ * min (z ^ 2) z)) := by
  obtain ⟨εcap, Cσ, c, hεcap, hCσ, hc, hcap⟩ := hcap η Cw hCw
  obtain ⟨C, hC, hthree⟩ := threefoldMax η Cw hCw 257 (by norm_num)
  let κ := min c (1 / 2)
  have hκ : 0 < κ := lt_min hc (by norm_num)
  let A := (8 / 7 : ℝ) * (2 + C)
  have hA : 0 < A := by dsimp [A]; positivity
  let D := 256 + 2 * Cσ
  let H := D + C + 512
  let R := H + 2
  have hH : 0 ≤ H := by dsimp [H, D]; positivity
  let L := max 1 (max (8 / κ) (2 * Real.log A / κ))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min εcap L⁻¹, κ / (4 * R ^ 2), lt_min hεcap (inv_pos.mpr hL),
    by positivity, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hbase c₁ c₂ r₁ r₂ hr₁ hr₁' hr₂ hr₂' n hn x y α hx hy
  have hb₀ : IsLevelBase η Cw ε P ξ d v N s a b ℓ := hbase
  rcases hbase with ⟨hε₀, hε₁, hw, hN, hs, _, hb, hℓ, _, _, hhat, _, _, hbudget, htN, _, _⟩
  have hℓL : L ≤ ℓ := by
    refine le_trans ?_ hℓ
    have hh := hε.trans (min_le_right _ _)
    rw [inv_eq_one_div] at hh
    exact (le_div_iff₀ hε₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hL).mp hh)
  have hℓ₁ : 1 ≤ ℓ := (le_max_left 1 _).trans hℓL
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ₁
  let t := levelSbar s ℓ
  have ht := neighbour_duration hs hℓ₀
  have ht₄ : 4 ≤ t := hs.trans ht.1
  have ht₄' : (4 : ℝ) ≤ t := by exact_mod_cast ht₄
  have hN₄' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have htN' : (t : ℝ) ≤ N := htN.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg N) ((min_le_left _ _).trans hε₁))
  have ht₀ : 0 < (t : ℝ) := by linarith only [ht₄']
  have hlog := Real.log_le_log ht₀ htN'
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith only [hN₄'])
  have hbudget' : ℓ + Real.log N ≤ b :=
    hbudget.trans (mul_le_of_le_one_left (zero_le_one.trans hb) hε₁)
  have hbℓ : ℓ ≤ b := le_trans (le_add_of_nonneg_right hlogN) hbudget'
  have hlogb : Real.log t ≤ b := hlog.trans ((le_add_of_nonneg_left hℓ₀).trans hbudget')
  have htlt : (t : ℝ) < s * Real.exp ℓ := ht.2.2.trans_lt
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith only [hℓ₁])) (by positivity))
  have hhat' : hatGrowthSize η d v P ξ t + Real.log t ≤ 257 * b := by
    linarith only [hhat t ht₄ htlt, hlogb]
  let γ := velocity η d v P ξ
  have ht₂ : (2 : ℝ) < t := by linarith only [ht₄']
  have h3t₂ : (2 : ℝ) < 3 * t := by linarith only [ht₄']
  have hεcap' := hε.trans (min_le_left _ _)
  obtain ⟨_, hmean, hsd⟩ := hcap Ω P ξ hξ ε hεcap' d v N s a b ℓ hb₀ t ht₄ (by omega)
  obtain ⟨htail, hmean₃, _⟩ := hcap Ω P ξ hξ ε hεcap' d v N s a b ℓ hb₀
    (3 * t) (by omega) (by omega)
  push_cast at htail hmean₃
  obtain ⟨g₃, hg₃, hcdf₃, hhalf₃⟩ := NewMax.normalScore_and_median_le_mean
    concavityTails_partMax η hw.d_pos hw.v_pos P ξ hξ h3t₂
  have hmeas₃ := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 (3 * t) (by simpa only [zero_add] using h3t₂.le)).2.1 0 0
  obtain ⟨m₃, hm₃, hm₃₁, hm₃₂⟩ := NewMax.exists_median_le P hmeas₃ hg₃ hcdf₃ hhalf₃
  have hm₃' : m₃ ≤ 3 * γ * t + 256 * b := by
    have h := (abs_le.mp hmean₃).2
    change m₃ ≤ meanHeight η d v P ξ (3 * t) at hm₃
    dsimp only [γ]
    linarith only [h, hm₃]
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let S : Ω → ℝ := fun ω => ⨆ j, twoEndedHeight η d v ξ 0 t (x j) (y j) ω + α j
  obtain ⟨hS, _, _, g, hg, hcdf⟩ :=
    finite_profile_normalScore P η hw.d_pos hw.v_pos ξ hξ (s := 0) (t := t)
      (by simpa only [zero_add] using ht₂) n hn x y α
  let m := lowerMedian P S
  have hm₁ : 1 / 2 ≤ P.real {ω | S ω ≤ m} := (lowerMedian_le_iff P hS _).mp le_rfl
  have hm₂ := lowerMedian_half_le P hS
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := α)
  let a₀ := α j₀
  have hα (j : Fin n) : α j ≤ a₀ := by
    change α j ≤ α j₀
    rw [hj₀]
    exact le_ciSup (Finite.bddAbove_range α) j
  have hm : a₀ + γ * t - D * b ≤ m := by
    let F := twoEndedHeight η d v ξ 0 t (x j₀) (y j₀)
    let G := twoEndedHeight η d v ξ 0 t 0 0
    have h₁ : 1 / 2 ≤ P.real {ω | F ω ≤ m - a₀} := hm₁.trans (measureReal_mono (fun ω hω => by
      have hh := le_ciSup (Finite.bddAbove_range
        (fun j => twoEndedHeight η d v ξ 0 t (x j) (y j) ω + α j)) j₀
      change S ω ≤ m at hω
      change F ω + a₀ ≤ S ω at hh
      change F ω ≤ m - a₀
      linarith only [hω, hh]))
    have hid := deficit_height_identDistrib (η := η) hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le 0 t
      (by simpa only [zero_add] using ht₂.le) (x j₀) (y j₀)
    rw [sub_zero] at hid
    have heq : P.real {ω | F ω ≤ m - a₀} = P.real {ω | G ω ≤ m - a₀} := by
      exact congrArg ENNReal.toReal (hid.measure_mem_eq (s := Iic (m - a₀)) measurableSet_Iic)
    have hLp := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top
      Ω P ξ hξ.toIsWhiteNoise 0 t (by simpa only [zero_add] using ht₂.le) 0 0 2 (by simp)
    have hmed := KPZ.sub_two_sd_le_of_median P hLp (heq ▸ h₁)
    have hroot : 1 ≤ Real.sqrt ℓ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hℓ₁
    have hsd' : Real.sqrt (variance G P) ≤ Cσ * b :=
      hsd.trans (div_le_self (by positivity) hroot)
    change meanHeight η d v P ξ t - 2 * Real.sqrt (variance G P) ≤ m - a₀ at hmed
    change |meanHeight η d v P ξ t - γ * t| ≤ 256 * b at hmean
    dsimp only [D]
    nlinarith only [hmed, hsd', (abs_le.mp hmean).1]
  have hsub (z : ℝ) (_hz : 1 ≤ z) : {ω | m + (H + 2 * z) * b < S ω} ⊆
      {ω | ∃ x ∈ closedSquare c₁ r₁, ∃ y ∈ closedSquare c₂ r₂,
        γ * t + C * b + 2 * ((256 + z) * b) < twoEndedHeight η d v ξ 0 t x y ω} := by
    intro ω hω
    change m + (H + 2 * z) * b <
      ⨆ j, twoEndedHeight η d v ξ 0 t (x j) (y j) ω + α j at hω
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hω
    refine ⟨x j, hx j, y j, hy j, ?_⟩
    dsimp only [H] at hj
    nlinarith only [hj, hα j, hm]
  have hlarge := scaled_threefold_tail P S (twoEndedHeight η d v ξ 0 (3 * t) 0 0)
    (fun u => {ω | ∃ x ∈ closedSquare c₁ r₁, ∃ y ∈ closedSquare c₂ r₂,
      γ * t + C * b + 2 * u < twoEndedHeight η d v ξ 0 t x y ω})
    hC hℓ₁ hbℓ hm₃' (htail m₃ hm₃₁ hm₃₂)
    (hthree Ω P ξ hξ d v hw t b ht₄' hb hhat' c₁ c₂ r₁ r₂ hr₁ hr₁' hr₂ hr₂') hsub
  have hQ : 4 ≤ κ * ℓ / 2 := by
    have h : 8 / κ ≤ ℓ := (le_max_left (8 / κ) _).trans ((le_max_right 1 _).trans hℓL)
    have := (div_le_iff₀ hκ).mp h
    linarith only [this]
  have hA' : A ≤ Real.exp (κ * ℓ / 2) := by
    have h : 2 * Real.log A / κ ≤ ℓ :=
      (le_max_right (8 / κ) _).trans ((le_max_right 1 _).trans hℓL)
    rw [← Real.exp_log hA, Real.exp_le_exp]
    have := (div_le_iff₀ hκ).mp h
    linarith only [this]
  exact scaled_profile_tail P S hS hg hcdf hm₁ hm₂
    (zero_lt_one.trans_le hb) hH hQ hA' hlarge

end KPZ.Room
