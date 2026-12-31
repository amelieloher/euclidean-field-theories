module

public import YMFlow.Lib.Haar.PJ1
public import YMFlow.Lib.Misc.PJ1
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.M2.Proofs.LocalExp.Levels
public import YMFlow.M2.Proofs.LocalExp.Assemble

/-!
# p.local: the bounds (e.bmoments) at the levels of Step 1 (12:109-111)

At a defined level `m' ≥ m` with `β_m/2 ≤ β_{m'} ≤ β_m` and `β_m` large, the field `B_{m'}` with the cube
of radius `⌈(log β_m)^6⌉` is at most `(log β_m)^9` on a Borel set whose complement has probability at most
`exp(-c(log β_m)^4)` (`good_event`); everywhere it is at most `2β_{m'}^{1/2}`. So the expectation of a
random variable bounded by `A(1+|B|)^D` is at most `A C (1 + log β_m)^{9(D+1)}` (`moment`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow.Lib.Haar

variable {N : ℕ} {ε : ℝ}

/-! ## Numerical thresholds -/

/-- `4⌈(log β)^6⌉ < e^{aβ - b}` for large `β`. -/
theorem eventually_side (a b : ℝ) (ha : 0 < a) :
    ∀ᶠ β : ℝ in atTop, 4 * ((Real.log β) ^ 6 + 1) < Real.exp (a * β - b) := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 6)).def (show (0 : ℝ) < a / 8 by positivity)
  filter_upwards [h1, eventually_gt_atTop (2 * (|b| + 4) / a), eventually_gt_atTop (0 : ℝ)] with β h2 h3 h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos h0] at h2
  have h4 := (le_abs_self _).trans h2
  rw [div_lt_iff₀ ha] at h3
  have h5 := Real.add_one_le_exp (a * β - b)
  have h6 := le_abs_self b
  nlinarith

/-- `b^k ≥ e^k` for `b ≥ 3`. -/
theorem exp_le_pow {b : ℕ} (hb : 3 ≤ b) (k : ℕ) : Real.exp k ≤ (b : ℝ) ^ k := by
  have h := Real.exp_nat_mul 1 k
  rw [mul_one] at h
  rw [h]
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  exact pow_le_pow_left₀ (Real.exp_pos _).le (h3.trans (by exact_mod_cast hb)) k

/-- The number of the remaining steps: `β_m/2 ≤ β_{m'}` gives
`β_m/4 ≤ β_* + κ(n - m' + 1) log b`. -/
theorem steps_left (K : Construction N ε) (Fl : Flow K) {m' : ℕ} (hm' : Fl.Def m') :
    Fl.βs m' ≤ 2 * (K.βstar + kappa N * ((Fl.n : ℝ) - m' + 1) * Real.log K.b) := by
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
  have hl : 0 ≤ Real.log K.b := Real.log_nonneg hb
  have hκ : 0 ≤ kappa N := by unfold kappa; positivity
  cases m' with
  | zero =>
    have h := Fl.hi
    unfold hseq at h
    have := mul_nonneg hκ hl
    push_cast at h ⊢
    nlinarith
  | succ k =>
    have h := (hm'.2 k (Nat.lt_succ_self k)).2
    unfold hseq at h
    have hr := (rough_steps Fl (mul_nonneg hκ hl) k 1 hm').2
    push_cast
    have e : (Fl.n : ℝ) - (k + 1) + 1 = Fl.n - k := by ring
    rw [e]
    exact hr.trans h

/-- The side of `Λ_{m'}` exceeds `4⌈(log β_m)^6⌉`. -/
theorem side_large (K : Construction N ε) : ∃ B₀ : ℝ, ∀ (Fl : Flow K) (m m' : ℕ), Fl.Def m' →
    B₀ ≤ Fl.βs m → Fl.βs m / 2 ≤ Fl.βs m' →
      4 * ⌈Real.log (Fl.βs m) ^ 6⌉₊ < (Fl.side m' : ℕ) := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have hl : 0 < Real.log K.b := Real.log_pos hb
  have hκ : 0 < kappa N := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := K.two_le_N; omega)
    unfold kappa; positivity
  set κ := kappa N * Real.log K.b with hκdef
  have hκ0 : 0 < κ := mul_pos hκ hl
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 (eventually_side (1 / (4 * κ)) (K.βstar / κ + 1) (by positivity))
  refine ⟨B₀, fun Fl m m' hm' hβ hhalf => ?_⟩
  have h1 := hB₀ _ hβ
  have h2 := steps_left K Fl hm'
  have hle : m' ≤ Fl.n := hm'.1
  have hk : ((Fl.n - m' : ℕ) : ℝ) = (Fl.n : ℝ) - m' := by push_cast [Nat.cast_sub hle]; ring
  have h3 : 1 / (4 * κ) * Fl.βs m - (K.βstar / κ + 1) ≤ ((Fl.n - m' : ℕ) : ℝ) := by
    rw [hk]
    have h4 : Fl.βs m / 4 ≤ K.βstar + κ * ((Fl.n : ℝ) - m' + 1) := by
      rw [hκdef]; linarith
    have h5 : Fl.βs m / 4 / κ ≤ (K.βstar + κ * ((Fl.n : ℝ) - m' + 1)) / κ :=
      div_le_div_of_nonneg_right h4 hκ0.le
    rw [add_div, mul_div_cancel_left₀ _ hκ0.ne'] at h5
    have h6 : 1 / (4 * κ) * Fl.βs m = Fl.βs m / 4 / κ := by field_simp
    linarith
  have h7 : Real.exp ((Fl.n - m' : ℕ) : ℝ) ≤ (K.b : ℝ) ^ (Fl.n - m') := exp_le_pow K.three_le_b _
  have h8 : (K.b : ℝ) ^ (Fl.n - m') ≤ ((Fl.side m' : ℕ) : ℝ) := by
    have e : (Fl.side m' : ℕ) = K.b ^ (Fl.n - m') * Fl.L' := rfl
    rw [e]
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Fl.L'.pos)
  have h9 : (⌈Real.log (Fl.βs m) ^ 6⌉₊ : ℝ) < Real.log (Fl.βs m) ^ 6 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h10 := Real.exp_le_exp.2 h3
  have : (4 * ⌈Real.log (Fl.βs m) ^ 6⌉₊ : ℝ) < ((Fl.side m' : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-! ## The event `|B_{m'}| ≤ (log β_m)^9` -/

/-- **(e.bmoments), the event** at the levels of Step 1. -/
theorem good_event (K : Construction N ε) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (hT : Tail.Stmt N ε K)
    (hTG : TreeGauge.Stmt N) : ∃ c B₀ : ℝ, 0 < c ∧ Real.exp 2 ≤ B₀ ∧
    ∀ (X₀ : Lie N), ‖X₀‖ = 1 → ∀ (Fl : Flow K) (m m' : ℕ) (hm' : Fl.Def m'), B₀ ≤ Fl.βs m →
      Fl.βs m / 2 ≤ Fl.βs m' → Fl.βs m' ≤ Fl.βs m →
      ∃ S : Set (Field (Torus (Fl.side m')) (SU N)), MeasurableSet S ∧
        (∀ U ∈ S, ∀ e, ‖Bfield (Fl.βs m') c₁ X₀ (cubeRadius Fl m) U e‖ ≤ Real.log (Fl.βs m) ^ 9) ∧
        Fl.law m' hm' Sᶜ ≤ ENNReal.ofReal (Real.exp (-(c * Real.log (Fl.βs m) ^ 4))) := by
  obtain ⟨ct, Ct, hct, hbody⟩ := hT
  obtain ⟨B₁, hB₁⟩ := side_large K
  set ℓ₀ := max 2 (max (32 * (38 + |Ct|) / ct) (max (6 * (2 + c₁⁻¹))
    (2 * Real.exp (2 + |Real.log K.c|)))) with hℓ₀
  refine ⟨ct / 32, max B₁ (Real.exp ℓ₀), by positivity,
    (Real.exp_le_exp.2 (le_max_left _ _)).trans (le_max_right _ _), ?_⟩
  intro X₀ hX₀ Fl m m' hm' hβ hhalf hle
  have hβe : Real.exp ℓ₀ ≤ Fl.βs m := (le_max_right _ _).trans hβ
  have hβ0 : 0 < Fl.βs m := (Real.exp_pos _).trans_le hβe
  have hL : ℓ₀ ≤ Real.log (Fl.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hL2 : 2 ≤ Real.log (Fl.βs m) := (le_max_left _ _).trans hL
  have hrest := (le_max_right _ _).trans hL
  have hL3 : 32 * (38 + |Ct|) / ct ≤ Real.log (Fl.βs m) := (le_max_left _ _).trans hrest
  have hrest2 := (le_max_right _ _).trans hrest
  have hL4 : 6 * (2 + c₁⁻¹) ≤ Real.log (Fl.βs m) := (le_max_left _ _).trans hrest2
  have hL5 : 2 * Real.exp (2 + |Real.log K.c|) ≤ Real.log (Fl.βs m) := (le_max_right _ _).trans hrest2
  have hβ3 : 3 ≤ Fl.βs m := by
    have := Real.add_one_le_exp ℓ₀
    have : 2 ≤ ℓ₀ := le_max_left _ _
    linarith
  have hα1 : 1 ≤ Fl.βs m' := by linarith
  have hlog : Real.log (Fl.βs m) / 2 ≤ Real.log (Fl.βs m') := by
    have h1 : Real.log (Fl.βs m / 2) ≤ Real.log (Fl.βs m') := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div hβ0.ne' (by norm_num)] at h1
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hu : 2 + |Real.log K.c| ≤ Real.log (Real.log (Fl.βs m')) := by
    have h1 : Real.exp (2 + |Real.log K.c|) ≤ Real.log (Fl.βs m') := by linarith
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).2 h1
  refine ⟨{U | SmallPlaqT ⌈Real.log (Fl.βs m) ^ 6⌉₊
    (Fl.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (Fl.βs m') ^ 2) U}, measurableSet_smallPlaqT _ _, ?_, ?_⟩
  · intro U hU e
    exact bfield_small hTG hc₁ hX₀ hα1 hle (by linarith) hL4
      (hB₁ Fl m m' hm' ((le_max_left _ _).trans hβ) hhalf) U hU e
  · exact law_not_small Fl hm' hct (hbody Fl m' hm') hβ0 hhalf hle (by linarith) hL2 hL3 hu

/-! ## Expectations -/

/-- `|∫ g| ≤ a + bq` if `|g| ≤ a` on `S`, `|g| ≤ b` off `S` and `μ(Sᶜ) ≤ q`. -/
theorem int_split {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {S : Set Y}
    (hS : MeasurableSet S) {g : Y → ℝ} {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 ≤ q)
    (hga : ∀ y ∈ S, |g y| ≤ a) (hgb : ∀ y, y ∉ S → |g y| ≤ b) (hq : μ Sᶜ ≤ ENNReal.ofReal q) :
    |∫ y, g y ∂μ| ≤ a + b * q := by
  have hpt : ∀ y, ENNReal.ofReal ‖g y‖ ≤
      ENNReal.ofReal a + Sᶜ.indicator (fun _ => ENNReal.ofReal b) y := fun y => by
    by_cases hy : y ∈ S
    · exact (ENNReal.ofReal_le_ofReal (hga y hy)).trans le_self_add
    · rw [Set.indicator_of_mem (show y ∈ Sᶜ from hy)]
      exact (ENNReal.ofReal_le_ofReal (hgb y hy)).trans le_add_self
  have h1 : ∫⁻ y, ENNReal.ofReal ‖g y‖ ∂μ ≤ ENNReal.ofReal (a + b * q) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const hS.compl, ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hb]
    gcongr
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm g).trans ?_
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

/-- **(e.bmoments), the moments**: the expectation of a random variable at most `A(1+L^9)^D` on `S` and
`A(1+2α^{1/2})^D` off `S` is at most `A C L^{9(D+1)}`, if `μ(Sᶜ) ≤ e^{-cL^4}`. -/
theorem moment (D : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {S : Set Y},
      MeasurableSet S → ∀ {α L A : ℝ}, 1 ≤ L → 1 ≤ α → α ≤ Real.exp L → 0 ≤ A →
      μ Sᶜ ≤ ENNReal.ofReal (Real.exp (-(c * L ^ 4))) → ∀ {g : Y → ℝ},
      (∀ y ∈ S, |g y| ≤ A * (1 + L ^ 9) ^ D) → (∀ y, y ∉ S → |g y| ≤ A * (1 + 2 * Real.sqrt α) ^ D) →
      |∫ y, g y ∂μ| ≤ A * C * L ^ (9 * (D + 1)) := by
  refine ⟨2 ^ (D + 1) + 3 ^ (D + 1) *
    Real.exp (((D + 1 : ℕ) : ℝ) * max 1 (((D + 1 : ℕ) : ℝ) / (2 * c)) / 2), by positivity, ?_⟩
  intro Y _ μ _ S hS α L A hL hα hαL hA hq g h1 h2
  have hp : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hnum := moment_numeric hc hp hL hα hαL
  have hs := Real.sqrt_nonneg α
  rw [show (9 : ℝ) * ((D + 1 : ℕ) : ℝ) = ((9 * (D + 1) : ℕ) : ℝ) by push_cast; ring] at hnum
  simp only [Real.rpow_natCast] at hnum
  have hi := int_split μ hS (a := A * (1 + L ^ 9) ^ D) (b := A * (1 + 2 * Real.sqrt α) ^ D)
    (by positivity) (by positivity) (Real.exp_pos _).le h1 h2 hq
  refine hi.trans ?_
  have e1 : (1 + L ^ 9) ^ D ≤ (1 + L ^ 9) ^ (D + 1) :=
    pow_le_pow_right₀ (by linarith [pow_pos (show 0 < L by linarith) 9]) (Nat.le_succ D)
  have e2 : (1 + 2 * Real.sqrt α) ^ D ≤ (1 + 2 * Real.sqrt α) ^ (D + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ D)
  calc A * (1 + L ^ 9) ^ D + A * (1 + 2 * Real.sqrt α) ^ D * Real.exp (-(c * L ^ 4))
      ≤ A * (1 + L ^ 9) ^ (D + 1) + A * (1 + 2 * Real.sqrt α) ^ (D + 1) * Real.exp (-(c * L ^ 4)) := by
        gcongr
    _ = A * ((1 + L ^ 9) ^ (D + 1) + (1 + 2 * Real.sqrt α) ^ (D + 1) * Real.exp (-(c * L ^ 4))) := by
        ring
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnum hA

/-! ## The values of the polynomials at `B_{m'}` -/

/-- `B_{m'}(U)` has finite support. -/
theorem bfield_finite {L : ℕ+} (β c₁ : ℝ) (X₀ : Lie N) (R : ℕ) (U : Field (Torus L) (SU N)) :
    {e | Bfield β c₁ X₀ R U e ≠ 0}.Finite := by
  refine (YMFlow.Lib.Misc.boxLinks R).finite_toSet.subset fun e he => ?_
  rw [Finset.mem_coe, YMFlow.Lib.Misc.mem_boxLinks]
  by_contra h
  exact he (by unfold Bfield; rw [if_neg h])

/-- `U ↦ R(B_{m'}(U))` is Borel. -/
theorem measurable_zeval {L : ℕ+} {c₁ : ℝ} (hc₁ : LogRadius N c₁) (β : ℝ) (X₀ : Lie N) (r : ℕ)
    {R : ZPoly N} {D : ℕ} (hD : R.DegLE D) (hS : R.IsSymm) {ν : ℝ} (hν : 0 ≤ ν)
    (hn : ZPoly.wnorm ν R ≠ ⊤) :
    Measurable fun U : Field (Torus L) (SU N) => R.eval (Bfield β c₁ X₀ r U) := by
  have hne := ne_top_of_le_ne_top hn (YMFlow.Lib.Taylor.wnorm_toPoly R hD hS ν)
  have e : (fun U : Field (Torus L) (SU N) => R.eval (Bfield β c₁ X₀ r U)) = fun U =>
      ∑ l ∈ Finset.range (D + 1), ∑ es ∈ Fintype.piFinset (fun _ : Fin l => YMFlow.Lib.Misc.boxLinks r),
        (YMFlow.Lib.Taylor.toPoly R hD hS).coef l es (fun i => Bfield β c₁ X₀ r U (es i)) := by
    funext U
    have h1 := YMFlow.Lib.Poly.eval_toZ (YMFlow.Lib.Taylor.toPoly R hD hS) hν hne
      (bfield_finite β c₁ X₀ r U)
    rw [YMFlow.Lib.Poly.toZ_toPoly] at h1
    rw [h1]
    refine YMFlow.Lib.Poly.eval_eq_finite _ _ fun e he => ?_
    rw [YMFlow.Lib.Misc.mem_boxLinks] at he
    unfold Bfield; rw [if_neg he]
  rw [e]
  have hB := measurable_Bfield (L := L) hc₁ β X₀ r
  refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun es _ => ?_
  have hc : Continuous fun v : Fin l → Lie N => (YMFlow.Lib.Taylor.toPoly R hD hS).coef l es v :=
    ((YMFlow.Lib.Taylor.toPoly R hD hS).coef l es).cont
  exact hc.measurable.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply (es i)).comp hB)

end YMFlow.M2.Proofs.LocalExp
