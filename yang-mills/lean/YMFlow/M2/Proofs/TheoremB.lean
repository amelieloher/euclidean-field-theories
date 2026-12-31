module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Lib.OneStep.XM1

/-!
# Theorem t.maxwellflow (Theorem B)

The coarse-grained coefficient `ā_m` follows the flow of `β_m` (e.betaflow with `q = 2`) up to
`|ā_m - β_m| ≤ C β_m^{-2}` (l.torusmoment); the first coefficient converges by p.coefficients, the second
to `-θκ² log b` (the two-loop number), both at the exponential rate of the named limits of the flow.
The decrease and the bounds at the level `M` come from (e.rough) and the conclusions of c.exit.
-/

public section

namespace YMFlow.M2.Proofs.TheoremB

open YMFlow Filter Topology

/-! ## The step estimate (pure real arithmetic) -/

/-- The recursion for `ā` from the recursion for `β`: the replacement of `β_m`, `β_{m+1}` by `ā_m`, `ā_{m+1}`
costs `O(ā_m^{-2})` (05:102). -/
private theorem step_bound {b0 b1 A0 A1 a1 a2 k t E C1 C3 : ℝ}
    (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1) (hA0 : 1 ≤ A0) (hb01 : b0 ≤ 2 * b1) (hA0b : A0 ≤ 2 * b0)
    (hflow : |b1 - b0 - (a1 + a2 / b0)| ≤ C1 * (b0 ^ 2)⁻¹)
    (h1 : |a1 + k| ≤ E) (h2 : |a2 + t| ≤ E)
    (he0 : |A0 - b0| ≤ C3 * (b0 ^ 2)⁻¹) (he1 : |A1 - b1| ≤ C3 * (b1 ^ 2)⁻¹) (hC3 : 0 ≤ C3) :
    |A1 - A0 + k + t / A0| ≤ 2 * E + 4 * (|C1| + 5 * C3 + |t| * C3) * (A0 ^ 2)⁻¹ := by
  have hb0p : 0 < b0 := by linarith
  have hA0p : 0 < A0 := by linarith
  have hu0 : 0 ≤ (b0 ^ 2)⁻¹ := by positivity
  have hu1 : (b1 ^ 2)⁻¹ ≤ 4 * (b0 ^ 2)⁻¹ := by
    have : (b1 ^ 2)⁻¹ ≤ (b0 ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    rwa [inv_div, div_eq_mul_inv] at this
  have hu0A : (b0 ^ 2)⁻¹ ≤ 4 * (A0 ^ 2)⁻¹ := by
    have : (b0 ^ 2)⁻¹ ≤ (A0 ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    rwa [inv_div, div_eq_mul_inv] at this
  have hE : 0 ≤ E := (abs_nonneg _).trans h1
  have hX3 : |(a2 + t) / b0| ≤ E := by
    rw [abs_div, abs_of_pos hb0p]
    exact (div_le_self (abs_nonneg _) hb0).trans h2
  have hX6 : |t / A0 - t / b0| ≤ |t| * C3 * (b0 ^ 2)⁻¹ := by
    have heq : t / A0 - t / b0 = t * (b0 - A0) * (A0 * b0)⁻¹ := by field_simp
    rw [heq, abs_mul, abs_mul, abs_inv, abs_of_pos (mul_pos hA0p hb0p), abs_sub_comm b0 A0]
    have hinv : (A0 * b0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    calc |t| * |A0 - b0| * (A0 * b0)⁻¹ ≤ |t| * |A0 - b0| * 1 := by
          gcongr
      _ ≤ |t| * (C3 * (b0 ^ 2)⁻¹) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left he0 (abs_nonneg _)
      _ = |t| * C3 * (b0 ^ 2)⁻¹ := by ring
  have hdec : A1 - A0 + k + t / A0 = (b1 - b0 - (a1 + a2 / b0)) + (a1 + k) + (a2 + t) / b0 +
      (A1 - b1) - (A0 - b0) + (t / A0 - t / b0) := by
    field_simp; ring
  have hC1 : C1 * (b0 ^ 2)⁻¹ ≤ |C1| * (b0 ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) hu0
  have hcoef : 0 ≤ |C1| + 5 * C3 + |t| * C3 := by positivity
  have hfin : (|C1| + 5 * C3 + |t| * C3) * (b0 ^ 2)⁻¹ ≤
      (|C1| + 5 * C3 + |t| * C3) * (4 * (A0 ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hu0A hcoef
  have he1' : C3 * (b1 ^ 2)⁻¹ ≤ C3 * (4 * (b0 ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hu1 hC3
  rw [hdec]
  calc _ ≤ |b1 - b0 - (a1 + a2 / b0)| + |a1 + k| + |(a2 + t) / b0| + |A1 - b1| + |A0 - b0| +
        |t / A0 - t / b0| := by
        have t1 := abs_add_le (b1 - b0 - (a1 + a2 / b0) + (a1 + k) + (a2 + t) / b0 + (A1 - b1) - (A0 - b0))
          (t / A0 - t / b0)
        have t2 := abs_sub (b1 - b0 - (a1 + a2 / b0) + (a1 + k) + (a2 + t) / b0 + (A1 - b1)) (A0 - b0)
        have t3 := abs_add_le (b1 - b0 - (a1 + a2 / b0) + (a1 + k) + (a2 + t) / b0) (A1 - b1)
        have t4 := abs_add_le (b1 - b0 - (a1 + a2 / b0) + (a1 + k)) ((a2 + t) / b0)
        have t5 := abs_add_le (b1 - b0 - (a1 + a2 / b0)) (a1 + k)
        linarith
    _ ≤ 2 * E + (|C1| + 5 * C3 + |t| * C3) * (b0 ^ 2)⁻¹ := by nlinarith
    _ ≤ 2 * E + 4 * (|C1| + 5 * C3 + |t| * C3) * (A0 ^ 2)⁻¹ := by linarith

/-! ## The inputs in the form used here -/

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `κ log b > 0` and `κ > 0` (`b ≥ 3`, `N ≥ 2`). -/
private theorem kpos_and (K : Construction N ε) : 0 < kappa N * Real.log K.b ∧ 0 < kappa N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := K.two_le_N; omega)
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have hk : 0 < kappa N := by unfold kappa; positivity
  exact ⟨mul_pos hk (Real.log_pos hb), hk⟩

/-- (e.rough) with `ε ≤ 1/4`: `β_{m+1} ≤ β_m - (3/4)κ log b` and `β_m ≤ β_{m+1} + (5/4)κ log b`. -/
private theorem rough_le (F : Flow K) {m : ℕ} (hm : F.Def (m + 1)) :
    F.βs (m + 1) ≤ F.βs m - 3 / 4 * (kappa N * Real.log K.b) ∧
    F.βs m ≤ F.βs (m + 1) + 5 / 4 * (kappa N * Real.log K.b) := by
  have hk := (kpos_and K).1
  have h := abs_le.1 (F.rough m hm)
  have e : ε * kappa N * Real.log K.b ≤ 1 / 4 * (kappa N * Real.log K.b) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right K.ε_le hk.le
  constructor <;> linarith [h.1, h.2]

/-- (e.betaflow) with `q = 2` (t.energy): `|β_{m+1} - β_m - a_{m,1} - a_{m,2}/β_m| ≤ C₁ β_m^{-2}`. -/
private theorem betaflow_two (hE : _root_.YMFlow.M2.Energy.Stmt N ε K) (Fd : M2.PertFlow K 2) :
    ∃ C1 : ℝ, ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → 0 < F.βs m →
      |F.βs (m + 1) - F.βs m - (Fd.a m 1 + Fd.a m 2 / F.βs m)| ≤ C1 * (F.βs m ^ 2)⁻¹ := by
  obtain ⟨C1, hC1⟩ := hE.2 2 Fd
  refine ⟨C1, fun F m hm hpos => ?_⟩
  have h := hC1 F m hm
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_pair (by norm_num)] at h
  have e1 : F.βs m ^ ((1 : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have e2 : F.βs m ^ ((1 : ℝ) - ((2 : ℕ) : ℝ)) = (F.βs m)⁻¹ := by norm_num [Real.rpow_neg_one]
  have e3 : F.βs m ^ (-((2 : ℕ) : ℝ)) = (F.βs m ^ 2)⁻¹ := by
    rw [Real.rpow_neg hpos.le]; norm_num
  rw [e1, e2, e3] at h
  simpa [div_eq_mul_inv] using h

/-- l.torusmoment with `j = 2`: `ā_0 = β_0` and `|ā_m - β_m| ≤ C₃ β_m^{-2}`. -/
private theorem torus_two (hT : _root_.YMFlow.M2.TorusMoment.Stmt N ε K) :
    (∀ (F : Flow K) (h0 : F.Def 0), F.abar 0 h0 = F.βs 0) ∧
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 0 < F.βs m →
      |F.abar m hm - F.βs m| ≤ C3 * (F.βs m ^ 2)⁻¹ := by
  obtain ⟨_, _, _, _, h0, _, hj, _⟩ := hT
  obtain ⟨C3, hC3, h⟩ := hj 2
  refine ⟨h0, C3, hC3, fun F m hm hpos => ?_⟩
  have := (h F m hm).2
  have e3 : F.βs m ^ (-((2 : ℕ) : ℝ)) = (F.βs m ^ 2)⁻¹ := by
    rw [Real.rpow_neg hpos.le]; norm_num
  rwa [e3] at this

/-- The first two coefficients converge at one exponential rate: `a_{m,1} → -κ log b` (p.coefficients and the
named limit of the flow) and `a_{m,2} → -θκ² log b` (the limit `a_{∞,2}` is the limit of the two-loop number). -/
private theorem rates {θ : ℝ} (hθ : K.IsTwoLoopNumber θ)
    (hC : _root_.YMFlow.M2.Coefficients1.Stmt N ε K) (Fd : M2.PertFlow K 2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ m : ℕ, |Fd.a m 1 + kappa N * Real.log K.b| ≤ C * Real.exp (-(c * m)) ∧
      |Fd.a m 2 + θ * kappa N ^ 2 * Real.log K.b| ≤ C * Real.exp (-(c * m)) := by
  obtain ⟨c, ν, hc, -, ⟨C, hC'⟩, -⟩ := Fd.isLimit
  have h1 : Fd.ainf 1 = -(kappa N * Real.log K.b) := (hC 2 (by norm_num) Fd).1
  have hexp : Tendsto (fun m : ℕ => C * Real.exp (-(c * m))) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => -(c * m)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul C
  have hlim : Tendsto (fun m => Fd.a m 2) atTop (𝓝 (Fd.ainf 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hexp
    rw [Real.norm_eq_abs]; exact hC' m 2 (by norm_num) le_rfl
  have h2 : Fd.ainf 2 = -(θ * kappa N ^ 2 * Real.log K.b) :=
    tendsto_nhds_unique hlim (hθ.2 2 Fd.c Fd.Cj Fd.a Fd.W le_rfl Fd.isFlow)
  refine ⟨c, C, hc, fun m => ⟨?_, ?_⟩⟩
  · have := hC' m 1 le_rfl (by norm_num); rwa [h1, sub_neg_eq_add] at this
  · have := hC' m 2 (by norm_num) le_rfl; rwa [h2, sub_neg_eq_add] at this

/-! ## One exit flow -/

/-- Above the floor `4 + 2k + C₃/μ`, `μ = min 1 (k/8)`, the error `C₃ x^{-2}` of l.torusmoment is at most `μ`. -/
private theorem small_of_large {k C3 x : ℝ} (hk : 0 < k) (hC3 : 0 < C3)
    (hx : 4 + 2 * k + C3 / min 1 (k / 8) ≤ x) : C3 * (x ^ 2)⁻¹ ≤ min 1 (k / 8) := by
  have hμ : 0 < min 1 (k / 8) := lt_min one_pos (by positivity)
  have hq : 0 ≤ C3 / min 1 (k / 8) := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hxx : x ≤ x ^ 2 := by nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h1 : C3 ≤ min 1 (k / 8) * x := (div_le_iff₀' hμ).1 (by linarith)
  nlinarith

/-- The claims of the theorem for one flow whose coefficients stay above the floor up to the level `M`. -/
private theorem flow_part {θ C1 C3 c C5 : ℝ} (hC3 : 0 < C3) (F : Flow K) (M : ℕ)
    (hdef : ∀ m, m ≤ M → F.Def m)
    (hβM : 4 + 2 * (kappa N * Real.log K.b) + C3 / min 1 (kappa N * Real.log K.b / 8) ≤ F.βs M)
    (a : ℕ → ℕ → ℝ)
    (hflow : ∀ m, F.Def (m + 1) → 0 < F.βs m →
      |F.βs (m + 1) - F.βs m - (a m 1 + a m 2 / F.βs m)| ≤ C1 * (F.βs m ^ 2)⁻¹)
    (hab : ∀ m (hm : F.Def m), 0 < F.βs m → |F.abar m hm - F.βs m| ≤ C3 * (F.βs m ^ 2)⁻¹)
    (hrate : ∀ m : ℕ, |a m 1 + kappa N * Real.log K.b| ≤ C5 * Real.exp (-(c * m)) ∧
      |a m 2 + θ * kappa N ^ 2 * Real.log K.b| ≤ C5 * Real.exp (-(c * m))) :
    3 ≤ F.abar M (hdef M le_rfl) ∧ F.abar M (hdef M le_rfl) ≤ F.βs M + 1 ∧
    ∀ m (hm : m < M),
      F.abar (m + 1) (hdef (m + 1) hm) < F.abar m (hdef m hm.le) ∧
      |F.abar (m + 1) (hdef (m + 1) hm) - F.abar m (hdef m hm.le) + kappa N * Real.log K.b +
          θ * kappa N ^ 2 * Real.log K.b / F.abar m (hdef m hm.le)| ≤
        2 * (C5 * Real.exp (-(c * m))) + 4 * (|C1| + 5 * C3 + |θ * kappa N ^ 2 * Real.log K.b| * C3) *
          (F.abar m (hdef m hm.le) ^ 2)⁻¹ := by
  have hk := (kpos_and K).1
  have hμ1 : min 1 (kappa N * Real.log K.b / 8) ≤ 1 := min_le_left _ _
  have hμ2 : min 1 (kappa N * Real.log K.b / 8) ≤ kappa N * Real.log K.b / 8 := min_le_right _ _
  have hq : 0 ≤ C3 / min 1 (kappa N * Real.log K.b / 8) :=
    div_nonneg hC3.le (lt_min one_pos (by positivity)).le
  have hβ : ∀ m, m ≤ M →
      4 + 2 * (kappa N * Real.log K.b) + C3 / min 1 (kappa N * Real.log K.b / 8) ≤ F.βs m :=
    fun m hm => hβM.trans (YMFlow.Lib.OneStep.beta_anti F hdef hm)
  have hsm : ∀ m (hm : m ≤ M), |F.abar m (hdef m hm) - F.βs m| ≤
      min 1 (kappa N * Real.log K.b / 8) := fun m hm =>
    (hab m (hdef m hm) (by linarith [hβ m hm])).trans (small_of_large hk hC3 (hβ m hm))
  have hM := abs_le.1 (hsm M le_rfl)
  have hβM4 := hβ M le_rfl
  refine ⟨by linarith, by linarith, fun m hm => ?_⟩
  have h0 := abs_le.1 (hsm m hm.le)
  have h1 := abs_le.1 (hsm (m + 1) hm)
  have hb0 := hβ m hm.le
  have hb1 := hβ (m + 1) hm
  have hr := rough_le F (hdef (m + 1) hm)
  refine ⟨by linarith, ?_⟩
  exact step_bound (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (hflow m (hdef (m + 1) hm) (by linarith)) (hrate m).1 (hrate m).2
    (hab m _ (by linarith)) (hab (m + 1) _ (by linarith)) hC3.le

/-! ## Theorem B -/

/-- **Theorem t.maxwellflow** (01:108-114, proof 05:95-110), with the two-loop number `θ`. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Exit.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) →
    (_root_.YMFlow.M2.Energy.Stmt N ε K) → (_root_.YMFlow.M2.Coefficients1.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    _root_.YMFlow.M2.TheoremB.Stmt N ε K := by
  intro N ε K _ hT hE hC hP hCo θ hθ Cx hCx
  obtain ⟨Fd⟩ := hP.1 2 (by norm_num)
  obtain ⟨C1, hC1⟩ := betaflow_two hE Fd
  obtain ⟨h0, C3, hC3, hab⟩ := torus_two hT
  obtain ⟨c, C5, hc, hrate⟩ := rates hθ hC Fd
  have hk := (kpos_and K).1
  refine ⟨4 + 2 * (kappa N * Real.log K.b) + C3 / min 1 (kappa N * Real.log K.b / 8), ?_⟩
  intro βss hβss δ j βbar hX
  obtain ⟨hset, -, hall⟩ := hX
  have hq : 0 ≤ C3 / min 1 (kappa N * Real.log K.b / 8) :=
    div_nonneg hC3.le (lt_min one_pos (by positivity)).le
  set X := |C1| + 5 * C3 + |θ * kappa N ^ 2 * Real.log K.b| * C3
  set Y := 2 * (kappa N * Real.log (1 / δ)) + 4 * (kappa N * Real.log K.b) + 1
  have hX0 : 0 ≤ X := by positivity
  refine ⟨hset, c, 1 + 2 * |C5| + 4 * X + |Y|, hc, by positivity, ?_⟩
  intro β hβ M hM F hF
  obtain ⟨hh, -, hup2, hss, hdefs, -⟩ := hall β hβ M hM F hF
  have hβM := hβss.trans hss
  have hdef : ∀ m, m ≤ M → F.Def m := fun m hm => hdefs m (by
    have : (m : ℝ) ≤ M := by exact_mod_cast hm
    have : 0 ≤ F.βs M / Cx := div_nonneg (by linarith) hCx.le
    linarith)
  obtain ⟨h3, hup, hstep⟩ := flow_part hC3 F M hdef hβM Fd.a (hC1 F) (hab F) hrate
  refine ⟨hdef, hCo.2.2 F M hdef, (h0 F _).trans hF.2.1, h3, ?_, fun m hm => ⟨(hstep m hm).1, ?_⟩⟩
  · have := le_abs_self Y
    linarith [hh.2, abs_nonneg C5, hup2]
  · have hb := (hstep m hm).2
    rw [zpow_neg, zpow_ofNat]
    have he := Real.exp_pos (-(c * m))
    have hu : 0 ≤ (F.abar m (hdef m hm.le) ^ 2)⁻¹ := by positivity
    have h5 : C5 * Real.exp (-(c * m)) ≤ |C5| * Real.exp (-(c * m)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) he.le
    have h6 : 2 * |C5| * Real.exp (-(c * m)) ≤ (1 + 2 * |C5| + 4 * X + |Y|) * Real.exp (-(c * m)) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Y]) he.le
    have h7 : 4 * X * (F.abar m (hdef m hm.le) ^ 2)⁻¹ ≤
        (1 + 2 * |C5| + 4 * X + |Y|) * (F.abar m (hdef m hm.le) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Y, abs_nonneg C5]) hu
    rw [mul_add]
    linarith

end YMFlow.M2.Proofs.TheoremB
