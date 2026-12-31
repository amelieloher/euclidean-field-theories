module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Local

/-!
# YMFlow.Lib.Haar.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.Bmoments.Event`: `lintegral_pow_le`
- `YMFlow.M1.Proofs.Bmoments.Levels`: `tau_lower`
- `YMFlow.M1.Proofs.Bmoments.Meas`: `measurable_loopHol`, `measurable_Bfield`, `norm_Bfield_le`, `norm_Bfield_le_of_small`
- `YMFlow.M1.Proofs.Bmoments.Num`: `count_le`, `tau_ge`, `min_ge`, `tail_numeric`, `small_numeric`, `moment_numeric`
- `YMFlow.M1.Proofs.Bmoments.Prob`: `measurableSet_smallPlaqT`, `card_plaqWithin`, `measure_not_smallPlaqT`
- `YMFlow.M1.Proofs.Bmoments.Small`: `norm_Bfield_le_smallPlaq`
- `YMFlow.M1.Proofs.Bmoments.Assemble`: `law_not_small`, `bfield_small`
-/

@[expose] public section

section

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped ENNReal

/-- `E[(1+g)^p] ≤ (1+a)^p + (1+b)^p q` if `g ≤ a` on a Borel set `S`, `g ≤ b` off it and
`μ(Sᶜ) ≤ q`, for a probability measure. -/
theorem lintegral_pow_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) {g : X → ℝ≥0∞} {a b q p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 ≤ q)
    (hp : 0 ≤ p) (hga : ∀ x ∈ S, g x ≤ ENNReal.ofReal a) (hgb : ∀ x ∉ S, g x ≤ ENNReal.ofReal b)
    (hq : μ Sᶜ ≤ ENNReal.ofReal q) :
    ∫⁻ x, (1 + g x) ^ p ∂μ ≤ ENNReal.ofReal ((1 + a) ^ p + (1 + b) ^ p * q) := by
  have hpt : ∀ x, (1 + g x) ^ p ≤
      ENNReal.ofReal ((1 + a) ^ p) + Sᶜ.indicator (fun _ => ENNReal.ofReal ((1 + b) ^ p)) x := by
    intro x
    by_cases hx : x ∈ S
    · have h1 : (1 + g x) ^ p ≤ ENNReal.ofReal ((1 + a) ^ p) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp]
        apply ENNReal.rpow_le_rpow _ hp
        calc 1 + g x ≤ 1 + ENNReal.ofReal a := by gcongr; exact hga x hx
          _ = ENNReal.ofReal (1 + a) := by rw [ENNReal.ofReal_add (by norm_num) ha]; simp
      exact h1.trans le_self_add
    · have h1 : (1 + g x) ^ p ≤ ENNReal.ofReal ((1 + b) ^ p) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp]
        apply ENNReal.rpow_le_rpow _ hp
        calc 1 + g x ≤ 1 + ENNReal.ofReal b := by gcongr; exact hgb x hx
          _ = ENNReal.ofReal (1 + b) := by rw [ENNReal.ofReal_add (by norm_num) hb]; simp
      refine h1.trans ?_
      rw [Set.indicator_of_mem (show x ∈ Sᶜ from hx)]
      exact le_add_self
  calc ∫⁻ x, (1 + g x) ^ p ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal ((1 + a) ^ p) +
          Sᶜ.indicator (fun _ => ENNReal.ofReal ((1 + b) ^ p)) x) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal ((1 + a) ^ p) + ENNReal.ofReal ((1 + b) ^ p) * μ Sᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hS.compl]
    _ ≤ ENNReal.ofReal ((1 + a) ^ p) + ENNReal.ofReal ((1 + b) ^ p) * ENNReal.ofReal q := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

end YMFlow.Lib.Haar
end

section

namespace YMFlow.Lib.Haar

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The lower bound for `τ_m α^{1/2}` from the admissible data (note, Definition d.admissible). -/
theorem tau_lower (F : Flow K) (m : ℕ) (hm : F.Def m) :
    K.c ≤ F.tau m hm * F.βs m ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log (F.βs m)) ^ 2)) :=
  (F.adm m hm).tau_bounds.1

end YMFlow.Lib.Haar
end

section

namespace YMFlow.Lib.Haar

open MeasureTheory

variable {R : Type} [CommRing R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G]

theorem measurable_loopHol (o : Pt R) (z : Pt ℤ) (i : Dir) :
    Measurable (fun U : Link R → G => loopHol U o z i) := by
  unfold loopHol
  exact ((YMFlow.Lib.Graphs.measurable_pathProd _ _).mul (measurable_pi_apply _)).mul (YMFlow.Lib.Graphs.measurable_pathProd _ _).inv

theorem measurable_Bfield {N : ℕ} {L : ℕ+} {c₁ : ℝ} (h : LogRadius N c₁) (β : ℝ) (X₀ : Lie N)
    (R : ℕ) : Measurable (Bfield β c₁ X₀ R : Field (Torus L) (SU N) → Field ℤ (Lie N)) := by
  refine measurable_pi_iff.2 fun e => ?_
  unfold Bfield
  by_cases hb : InBox R e
  · simp only [hb, if_true]
    have := ((YMFlow.Lib.Misc.measurable_logIte' h X₀).comp (measurable_loopHol (G := SU N) (0 : Pt (Torus L)) e.1 e.2)).const_smul
      (Real.sqrt β)
    convert this using 2 with U
    split_ifs <;> simp_all
  · simp only [hb, if_false]
    exact measurable_const

/-- The bound `|B_e| ≤ 2 β^{1/2}` (note:1820; `|log V| ≤ π/2 |V| < 2` on `|V| < c₁ ≤ 1`). -/
theorem norm_Bfield_le {N : ℕ} {L : ℕ+} {c₁ : ℝ} (h : LogRadius N c₁) {β : ℝ}
    {X₀ : Lie N} (hX : ‖X₀‖ = 1) (R : ℕ) (U : Field (Torus L) (SU N)) (e : Link ℤ) :
    ‖Bfield β c₁ X₀ R U e‖ ≤ 2 * Real.sqrt β := by
  have hs := Real.sqrt_nonneg β
  unfold Bfield
  split_ifs with h1 h2
  · obtain ⟨-, hc1, h3, -⟩ := h
    have h4 := (h3 _ h2).2.2
    rw [norm_smul, Real.norm_of_nonneg hs]
    have h5 := Real.pi_le_four
    have h6 : ‖logSU (loopHol U (0 : Pt (Torus L)) e.1 e.2)‖ ≤ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - Real.pi / 2)
        (YMFlow.Lib.Misc.absSU_nonneg' (loopHol U (0 : Pt (Torus L)) e.1 e.2))]
    exact (mul_le_mul_of_nonneg_left h6 hs).trans (by linarith)
  · rw [norm_smul, Real.norm_of_nonneg hs, hX]; linarith
  · simp

/-- On a link of the box with `|(g_U U)_e| ≤ a`: `|B_e| ≤ β^{1/2} a (2 + c₁⁻¹)`
(`|log V| ≤ π/2 |V|` if `|V| < c₁`, and `1 ≤ a/c₁` otherwise). -/
theorem norm_Bfield_le_of_small {N : ℕ} {L : ℕ+} {c₁ : ℝ} (h : LogRadius N c₁) {β : ℝ}
    {X₀ : Lie N} (hX : ‖X₀‖ = 1) (R : ℕ) (U : Field (Torus L) (SU N)) (e : Link ℤ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha : InBox R e → absSU (loopHol U (0 : Pt (Torus L)) e.1 e.2) ≤ a) :
    ‖Bfield β c₁ X₀ R U e‖ ≤ Real.sqrt β * a * (2 + c₁⁻¹) := by
  have hs := Real.sqrt_nonneg β
  have hc0 := h.1
  unfold Bfield
  split_ifs with h1 h2
  · obtain ⟨-, hc1, h3, -⟩ := h
    have h4 := (h3 _ h2).2.2
    have h5 := Real.pi_le_four
    rw [norm_smul, Real.norm_of_nonneg hs]
    have h6 : ‖logSU (loopHol U (0 : Pt (Torus L)) e.1 e.2)‖ ≤ 2 * a := by
      nlinarith [ha h1, YMFlow.Lib.Misc.absSU_nonneg' (loopHol U (0 : Pt (Torus L)) e.1 e.2)]
    have h7 : 0 ≤ c₁⁻¹ := inv_nonneg.2 hc0.le
    calc _ ≤ Real.sqrt β * (2 * a) := mul_le_mul_of_nonneg_left h6 hs
      _ ≤ _ := by nlinarith [mul_nonneg hs ha0, mul_nonneg (mul_nonneg hs ha0) h7]
  · rw [norm_smul, Real.norm_of_nonneg hs, hX]
    have : 1 ≤ a * c₁⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc0]; linarith [ha h1]
    have h7 : 0 ≤ c₁⁻¹ := inv_nonneg.2 hc0.le
    nlinarith [mul_nonneg hs ha0, mul_nonneg (mul_nonneg hs ha0) h7]
  · simp only [norm_zero]
    have h7 : 0 ≤ c₁⁻¹ := inv_nonneg.2 hc0.le
    positivity

end YMFlow.Lib.Haar
end

section

namespace YMFlow.Lib.Haar

/-- The number of plaquettes of the cube is at most `exp(14 + 24 L)`, `L = log β_M ≥ 1`. -/
theorem count_le {L : ℝ} (hL : 1 ≤ L) :
    (16 * (2 * (⌈L ^ 6⌉₊ : ℝ) + 1) ^ 4 : ℝ) ≤ Real.exp (14 + 24 * L) := by
  have hR : (⌈L ^ 6⌉₊ : ℝ) < L ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have h1 : 2 * (⌈L ^ 6⌉₊ : ℝ) + 1 ≤ 5 * L ^ 6 := by linarith
  have h2 : (2 * (⌈L ^ 6⌉₊ : ℝ) + 1) ^ 4 ≤ (5 * L ^ 6) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h3 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h4 : L ^ 24 ≤ Real.exp (24 * L) := by
    have := Real.exp_nat_mul L 24
    push_cast at this
    rw [this]
    exact pow_le_pow_left₀ (by linarith) h3 24
  have h5 : (16384 : ℝ) ≤ Real.exp 14 := by
    have := Real.exp_nat_mul 1 14
    push_cast at this
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h8 := pow_le_pow_left₀ (by norm_num) h7 14
    rw [mul_one] at this
    rw [this]
    linarith [(by norm_num : (2 : ℝ) ^ 14 = 16384)]
  rw [Real.exp_add]
  have h9 : (5 * L ^ 6) ^ 4 = 625 * L ^ 24 := by ring
  have h10 : 0 ≤ L ^ 24 := by positivity
  calc _ ≤ 16 * (625 * L ^ 24) := by rw [← h9]; linarith
    _ ≤ Real.exp 14 * Real.exp (24 * L) := by
        nlinarith [Real.exp_pos (24 * L), mul_le_mul h5 h4 h10 (by positivity)]

/-- `τ α^{1/2} ≥ (log α)²` from the bounds on `τ` of the admissible data (note:44 of the construction):
`c ≤ τ α^{1/2} exp(-(log log α)²)` and `log log α ≥ 2 + |log c|`. -/
theorem tau_ge {c τ s ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ)
    (hτ : c ≤ τ * s * Real.exp (-(Real.log ℓ ^ 2))) (hu : 2 + |Real.log c| ≤ Real.log ℓ) :
    ℓ ^ 2 ≤ τ * s := by
  have h1 : c * Real.exp (Real.log ℓ ^ 2) ≤ τ * s := by
    have := mul_le_mul_of_nonneg_right hτ (Real.exp_pos (Real.log ℓ ^ 2)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    exact this
  have h2 : 2 * Real.log ℓ ≤ Real.log c + Real.log ℓ ^ 2 := by
    have := neg_abs_le (Real.log c)
    have := abs_nonneg (Real.log c)
    nlinarith
  have h3 : ℓ ^ 2 ≤ c * Real.exp (Real.log ℓ ^ 2) := by
    have : ℓ ^ 2 = Real.exp (2 * Real.log ℓ) := by
      rw [← Real.exp_log hℓ]
      rw [← Real.exp_nat_mul]
      simp
    rw [this]
    calc Real.exp (2 * Real.log ℓ) ≤ Real.exp (Real.log c + Real.log ℓ ^ 2) := Real.exp_le_exp.2 h2
      _ = _ := by rw [Real.exp_add, Real.exp_log hc]
  exact h3.trans h1

/-- `β min{t², τ t} ≥ (log β)^4` for `t = β^{-1/2}(log β)²` when `τ β^{1/2} ≥ (log β)²`. -/
theorem min_ge {α τ : ℝ} (hα : 0 < α)
    (hτ : Real.log α ^ 2 ≤ τ * α ^ (1 / 2 : ℝ)) :
    Real.log α ^ 4 ≤ α * min ((α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2) ^ 2)
      (τ * (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2)) := by
  set s : ℝ := α ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hα _
  have hss : s * s = α := by
    rw [hs, ← Real.rpow_add hα]; norm_num
  have hneg : α ^ (-(1 / 2 : ℝ)) = s⁻¹ := Real.rpow_neg hα.le _
  rw [hneg]
  have e1 : α * (s⁻¹ * Real.log α ^ 2) ^ 2 = Real.log α ^ 4 := by
    rw [← hss]; field_simp
  have e2 : α * (τ * (s⁻¹ * Real.log α ^ 2)) = τ * s * Real.log α ^ 2 := by
    rw [← hss]; field_simp
  rw [mul_min_of_nonneg _ _ hα.le, e1, e2]
  refine le_min le_rfl ?_
  have : 0 ≤ Real.log α ^ 2 := by positivity
  nlinarith

/-- The probability bound of the complement of the event of small plaquettes. -/
theorem tail_numeric {ct C c τ α βM : ℝ} (hct : 0 < ct) (hc : 0 < c) (hβ0 : 0 < βM)
    (hτ : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)))
    (hα : βM / 2 ≤ α) (hαM : α ≤ βM) (hL : 1 ≤ Real.log βM)
    (hL2 : 2 ≤ Real.log βM) (hL' : 32 * (38 + |C|) / ct ≤ Real.log βM)
    (hu : 2 + |Real.log c| ≤ Real.log (Real.log α)) :
    16 * (2 * (⌈Real.log βM ^ 6⌉₊ : ℝ) + 1) ^ 4 *
      (α ^ C * Real.exp (-(ct * α * min ((α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2) ^ 2)
        (τ * (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2))))) ≤
      Real.exp (-(ct / 32 * Real.log βM ^ 4)) := by
  set L := Real.log βM with hLdef
  have hβM : Real.exp 2 ≤ βM := (Real.le_log_iff_exp_le hβ0).1 hL2
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have := Real.exp_nat_mul 1 2
    push_cast at this
    rw [mul_one] at this
    rw [this]; nlinarith
  have hα1 : 2 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hℓ0 : 0 < Real.log α := Real.log_pos (by linarith)
  have hℓL : L / 2 ≤ Real.log α := by
    have h1 : Real.log (βM / 2) ≤ Real.log α := Real.log_le_log (by positivity) hα
    rw [Real.log_div hβ0.ne' (by norm_num)] at h1
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hts : Real.log α ^ 2 ≤ τ * α ^ (1 / 2 : ℝ) := tau_ge hc hℓ0 hτ hu
  have hm := min_ge hα0 hts
  have hct4 : ct * (L / 2) ^ 4 ≤ ct * α * min ((α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2) ^ 2)
      (τ * (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2)) := by
    have h1 : (L / 2) ^ 4 ≤ Real.log α ^ 4 := pow_le_pow_left₀ (by linarith) hℓL 4
    nlinarith
  have hexp1 : Real.exp (-(ct * α * min ((α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2) ^ 2)
        (τ * (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2)))) ≤ Real.exp (-(ct * (L / 2) ^ 4)) :=
    Real.exp_le_exp.2 (by linarith)
  have hpow : α ^ C ≤ Real.exp (|C| * L) := by
    calc α ^ C ≤ α ^ |C| := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self C)
      _ ≤ βM ^ |C| := Real.rpow_le_rpow hα0.le hαM (abs_nonneg C)
      _ = Real.exp (|C| * L) := by
        rw [hLdef, mul_comm, Real.exp_mul, Real.exp_log hβ0]
  have hcount := count_le hL
  have hbig : 14 + 24 * L + |C| * L - ct * (L / 2) ^ 4 ≤ -(ct / 32 * L ^ 4) := by
    have h1 : 32 * (38 + |C|) ≤ ct * L := by
      have := (div_le_iff₀ hct).1 hL'
      linarith
    have h2 : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    have h3 : 32 * (38 + |C|) ≤ ct * L ^ 3 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L)
    have h5 : 14 ≤ 14 * L := by linarith
    have h6 : L ^ 3 * L = L ^ 4 := by ring
    nlinarith [abs_nonneg C]
  calc _ ≤ Real.exp (14 + 24 * L) * (Real.exp (|C| * L) * Real.exp (-(ct * (L / 2) ^ 4))) := by
        apply mul_le_mul hcount (mul_le_mul hpow hexp1 (Real.exp_pos _).le (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = Real.exp (14 + 24 * L + |C| * L - ct * (L / 2) ^ 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 hbig

/-- On the event of small plaquettes: `β^{1/2} 3R t (2 + c₁⁻¹) ≤ (log β_M)^9`. -/
theorem small_numeric {α βM c₁ : ℝ} (hc₁ : 0 < c₁) (hα : 1 ≤ α) (hαM : α ≤ βM)
    (hL : 1 ≤ Real.log βM) (hL' : 6 * (2 + c₁⁻¹) ≤ Real.log βM) :
    Real.sqrt α * (3 * (⌈Real.log βM ^ 6⌉₊ : ℝ) * (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2)) *
      (2 + c₁⁻¹) ≤ Real.log βM ^ 9 := by
  set L := Real.log βM with hLdef
  have hα0 : 0 < α := by linarith
  have h1 : Real.sqrt α * α ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα0]; norm_num
  have hℓ0 : 0 ≤ Real.log α := Real.log_nonneg hα
  have hℓL : Real.log α ≤ L := Real.log_le_log hα0 hαM
  have hR : (⌈L ^ 6⌉₊ : ℝ) < L ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have hℓ2 : Real.log α ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hℓ0 hℓL 2
  have hc : 0 ≤ 2 + c₁⁻¹ := by positivity
  have e1 : Real.sqrt α * (3 * (⌈L ^ 6⌉₊ : ℝ) * (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2)) *
      (2 + c₁⁻¹) = 3 * (⌈L ^ 6⌉₊ : ℝ) * Real.log α ^ 2 * (2 + c₁⁻¹) := by
    calc _ = (Real.sqrt α * α ^ (-(1 / 2 : ℝ))) * (3 * (⌈L ^ 6⌉₊ : ℝ) * Real.log α ^ 2) *
          (2 + c₁⁻¹) := by ring
      _ = _ := by rw [h1]; ring
  rw [e1]
  have h2 : 3 * (⌈L ^ 6⌉₊ : ℝ) * Real.log α ^ 2 ≤ 6 * L ^ 8 := by
    have h3 : (⌈L ^ 6⌉₊ : ℝ) ≤ 2 * L ^ 6 := by linarith
    have h4 : 3 * (⌈L ^ 6⌉₊ : ℝ) * Real.log α ^ 2 ≤ 3 * (2 * L ^ 6) * L ^ 2 := by
      apply mul_le_mul (by linarith) hℓ2 (by positivity) (by positivity)
    nlinarith
  calc _ ≤ 6 * L ^ 8 * (2 + c₁⁻¹) := mul_le_mul_of_nonneg_right h2 hc
    _ = (6 * (2 + c₁⁻¹)) * L ^ 8 := by ring
    _ ≤ L * L ^ 8 := mul_le_mul_of_nonneg_right hL' (by positivity)
    _ = L ^ 9 := by ring

/-- The moments: `(1 + L^9)^p + (1 + 2√α)^p e^{-cL⁴} ≤ C(p) L^{9p}`. -/
theorem moment_numeric {α L c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (hL : 1 ≤ L) (hα : 1 ≤ α)
    (hαL : α ≤ Real.exp L) :
    (1 + L ^ 9) ^ p + (1 + 2 * Real.sqrt α) ^ p * Real.exp (-(c * L ^ 4)) ≤
      (2 ^ p + 3 ^ p * Real.exp (p * max 1 (p / (2 * c)) / 2)) * L ^ (9 * p) := by
  have hL0 : 0 < L := by linarith
  have hLp : 1 ≤ L ^ (9 * p) := Real.one_le_rpow hL (by linarith)
  have h1 : (1 + L ^ 9) ^ p ≤ 2 ^ p * L ^ (9 * p) := by
    have : 1 + L ^ 9 ≤ 2 * L ^ 9 := by nlinarith [one_le_pow₀ hL (n := 9)]
    calc (1 + L ^ 9) ^ p ≤ (2 * L ^ 9) ^ p :=
          Real.rpow_le_rpow (by positivity) this (by linarith)
      _ = 2 ^ p * L ^ (9 * p) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast L 9,
            ← Real.rpow_mul hL0.le]; norm_num
  have hsq : Real.sqrt α ≤ Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow]
    calc α ^ (1 / 2 : ℝ) ≤ (Real.exp L) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hαL (by norm_num)
      _ = Real.exp (L / 2) := by rw [← Real.exp_mul]; ring_nf
  have hsq1 : 1 ≤ Real.sqrt α := by rw [Real.one_le_sqrt]; exact hα
  have h3 : 1 + 2 * Real.sqrt α ≤ 3 * Real.exp (L / 2) := by
    have : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
    linarith
  have h4 : (1 + 2 * Real.sqrt α) ^ p ≤ 3 ^ p * Real.exp (p * (L / 2)) := by
    calc (1 + 2 * Real.sqrt α) ^ p ≤ (3 * Real.exp (L / 2)) ^ p :=
          Real.rpow_le_rpow (by positivity) h3 (by linarith)
      _ = 3 ^ p * Real.exp (p * (L / 2)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_mul, mul_comm (L / 2) p]
  set t₀ := max 1 (p / (2 * c)) with ht₀
  have ht1 : 1 ≤ t₀ := le_max_left _ _
  have h5 : p * (L / 2) - c * L ^ 4 ≤ p * t₀ / 2 := by
    by_cases hLt : L ≤ t₀
    · have : 0 ≤ c * L ^ 4 := by positivity
      nlinarith
    · push Not at hLt
      have h6 : p / (2 * c) ≤ t₀ := le_max_right _ _
      have h7 : p ≤ 2 * c * t₀ := by
        rw [div_le_iff₀ (by positivity)] at h6; linarith
      have h8 : t₀ ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) hLt.le 3
      have h9 : t₀ ≤ L ^ 3 := by nlinarith [sq_nonneg t₀]
      have : p * L ≤ 2 * c * L ^ 4 := by
        have := mul_le_mul h7 h9 (by linarith) (by positivity)
        nlinarith
      nlinarith [pow_pos hL0 4, mul_pos hc hL0]
  have h10 : (1 + 2 * Real.sqrt α) ^ p * Real.exp (-(c * L ^ 4)) ≤
      3 ^ p * Real.exp (p * t₀ / 2) := by
    calc _ ≤ 3 ^ p * Real.exp (p * (L / 2)) * Real.exp (-(c * L ^ 4)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 3 ^ p * Real.exp (p * (L / 2) - c * L ^ 4) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)
  have h11 : 3 ^ p * Real.exp (p * t₀ / 2) ≤ 3 ^ p * Real.exp (p * t₀ / 2) * L ^ (9 * p) :=
    le_mul_of_one_le_right (by positivity) hLp
  calc _ ≤ 2 ^ p * L ^ (9 * p) + 3 ^ p * Real.exp (p * t₀ / 2) * L ^ (9 * p) := add_le_add h1 (h10.trans h11)
    _ = _ := by ring

end YMFlow.Lib.Haar
end

section

namespace YMFlow.Lib.Haar

open MeasureTheory
open scoped ENNReal

theorem measurableSet_smallPlaqT {N : ℕ} {L : ℕ+} (R : ℕ) (t : ℝ) :
    MeasurableSet {U : Field (Torus L) (SU N) | SmallPlaqT R t U} := by
  unfold SmallPlaqT
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (YMFlow.Lib.Misc.measurable_absHol p) measurable_const

open scoped Classical in
/-- The plaquettes with vertices in the cube are at most `16 (2R+1)^4`. -/
theorem card_plaqWithin (L : ℕ+) (R : ℕ) :
    (Finset.univ.filter (fun p : Plaq (Torus L) => PlaqWithin (InCubeT 0 R) p)).card ≤
      16 * (2 * R + 1) ^ 4 := by
  let S : Finset (Pt (Torus L)) :=
    Finset.image (proj L) (Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R)
  have h1 : S.card ≤ (2 * R + 1) ^ 4 := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have : (R : ℤ) + 1 - -(R : ℤ) = ((2 * R + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h2 : Finset.univ.filter (fun p : Plaq (Torus L) => PlaqWithin (InCubeT 0 R) p) ⊆
      S ×ˢ (Finset.univ : Finset {ij : Dir × Dir // ij.1 < ij.2}) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    obtain ⟨z, hz, hx⟩ := (hp 0).1
    refine Finset.mem_image.2 ⟨z, ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      intro α
      exact abs_le.1 (hz α)
    · have : (p.links 0).1 = p.1 := rfl
      rw [← this, hx]; simp
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product]
  have h3 : (Finset.univ : Finset {ij : Dir × Dir // ij.1 < ij.2}).card ≤ 16 := by
    rw [Finset.card_univ]
    exact (Fintype.card_subtype_le _).trans (by simp)
  nlinarith [h1, h3, Nat.zero_le S.card]

open scoped Classical in
/-- The union bound: if `μ` has the tail bound (e.tail) with `β, τ, c, C`, then the event of a
large plaquette of the cube has probability at most `16 (2R+1)^4 β^C exp(-c β min(t², τ t))`. -/
theorem measure_not_smallPlaqT {N : ℕ} {L : ℕ+} (μ : Measure (Field (Torus L) (SU N)))
    {β τ c C : ℝ} (hb : Tail.Bound μ β τ c C) (R : ℕ) {t : ℝ} (ht : 0 < t) :
    μ {U | ¬ SmallPlaqT R t U} ≤
      (16 * (2 * R + 1) ^ 4 : ℕ) *
        ENNReal.ofReal (β ^ C * Real.exp (-(c * β * min (t ^ 2) (τ * t)))) := by
  set S := Finset.univ.filter (fun p : Plaq (Torus L) => PlaqWithin (InCubeT 0 R) p) with hS
  have hsub : {U : Field (Torus L) (SU N) | ¬ SmallPlaqT R t U} ⊆
      ⋃ p ∈ S, {U | t < absSU (hol U p)} := by
    intro U hU
    simp only [SmallPlaqT, not_forall, not_le] at hU
    obtain ⟨p, hp, hlt⟩ := hU
    simp only [Set.mem_iUnion]
    exact ⟨p, by simp [hS, hp], hlt⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans ?_)
  calc ∑ p ∈ S, μ {U | t < absSU (hol U p)}
      ≤ ∑ _p ∈ S, ENNReal.ofReal (β ^ C * Real.exp (-(c * β * min (t ^ 2) (τ * t)))) :=
        Finset.sum_le_sum fun p _ => hb p t ht
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (β ^ C * Real.exp (-(c * β * min (t ^ 2) (τ * t)))) := by
        simp
    _ ≤ _ := by
      gcongr
      exact_mod_cast card_plaqWithin L R

end YMFlow.Lib.Haar
end

section

namespace YMFlow.Lib.Haar

theorem norm_Bfield_le_smallPlaq {N : ℕ} {L : ℕ+} (hT : TreeGauge.Stmt N) {c₁ : ℝ}
    (h : LogRadius N c₁) {β : ℝ} {X₀ : Lie N} (hX : ‖X₀‖ = 1) {R : ℕ} (hR : 1 ≤ R)
    (hL : 4 * R < (L : ℕ)) {t : ℝ} (ht : 0 ≤ t) {U : Field (Torus L) (SU N)}
    (hU : SmallPlaqT R t U) (e : Link ℤ) :
    ‖Bfield β c₁ X₀ R U e‖ ≤ Real.sqrt β * (3 * R * t) * (2 + c₁⁻¹) := by
  refine norm_Bfield_le_of_small h hX R U e (by positivity) fun hb => ?_
  exact (hT.2.1 L 0 R hR hL).2.2.2.2 U t hU |>.2 e.1 e.2 hb.1 hb.2

end YMFlow.Lib.Haar
end

section

namespace YMFlow.Lib.Haar

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The complement of the small-plaquette event has probability at most `exp(-(c_t/32) L⁴)`. -/
theorem law_not_small (F : Flow K) {m' : ℕ} (hm : F.Def m') {ct Ct : ℝ} (hct : 0 < ct)
    (hbody : Tail.Body F m' hm ct Ct) {βM : ℝ} (hβ0 : 0 < βM) (hα : βM / 2 ≤ F.βs m')
    (hαM : F.βs m' ≤ βM) (hL : 1 ≤ Real.log βM) (hL2 : 2 ≤ Real.log βM)
    (hL' : 32 * (38 + |Ct|) / ct ≤ Real.log βM)
    (hu : 2 + |Real.log K.c| ≤ Real.log (Real.log (F.βs m'))) :
    F.law m' hm {U | ¬ SmallPlaqT ⌈Real.log βM ^ 6⌉₊
        (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U} ≤
      ENNReal.ofReal (Real.exp (-(ct / 32 * Real.log βM ^ 4))) := by
  have hnum := tail_numeric hct K.c_pos hβ0 (tau_lower F m' hm) hα hαM hL hL2 hL' hu
  have hα1 : 1 < F.βs m' := by
    have hβ3 : 3 ≤ βM := by
      have : Real.exp 2 ≤ βM := (Real.le_log_iff_exp_le hβ0).1 hL2
      have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have := Real.exp_nat_mul 1 2
      push_cast at this
      rw [mul_one] at this
      nlinarith
    linarith
  have hℓ : 0 < Real.log (F.βs m') := Real.log_pos hα1
  have ht : 0 < F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
  refine (measure_not_smallPlaqT (F.law m' hm) hbody _ ht).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact hnum

/-- On the event of small plaquettes `|B_e| ≤ (log β_M)^9`. -/
theorem bfield_small (hT : TreeGauge.Stmt N) {c₁ : ℝ} (h : LogRadius N c₁) {L : ℕ+}
    {X₀ : Lie N} (hX : ‖X₀‖ = 1) {α βM : ℝ} (hα1 : 1 ≤ α) (hαM : α ≤ βM)
    (hL : 1 ≤ Real.log βM) (hL' : 6 * (2 + c₁⁻¹) ≤ Real.log βM)
    (hside : 4 * ⌈Real.log βM ^ 6⌉₊ < (L : ℕ)) (U : Field (Torus L) (SU N))
    (hU : SmallPlaqT ⌈Real.log βM ^ 6⌉₊ (α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2) U) (e : Link ℤ) :
    ‖Bfield α c₁ X₀ ⌈Real.log βM ^ 6⌉₊ U e‖ ≤ Real.log βM ^ 9 := by
  have hα0 : 0 < α := by linarith
  have hR1 : 1 ≤ ⌈Real.log βM ^ 6⌉₊ := by
    rw [Nat.one_le_ceil_iff]; positivity
  have ht : 0 ≤ α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2 := by positivity
  exact (norm_Bfield_le_smallPlaq hT h hX hR1 hside ht hU e).trans
    (small_numeric (by exact h.1) hα1 hαM hL hL')

end YMFlow.Lib.Haar
end
