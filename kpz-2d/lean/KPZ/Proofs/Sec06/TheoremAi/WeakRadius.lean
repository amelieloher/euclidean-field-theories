module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Statements.Sec08.Disk
public import KPZ.Statements.Sec06.Step

/-!
Numerical deductions shared by Theorems A(i) and B.
-/

public section

open scoped ENNReal

namespace KPZ

/-- At every weak radius, the reciprocal denominator in (2.12) is positive and the reference
coupling is at most the exit strength, by comparison with the denominator at R_e. -/
private theorem weakCouplingAtRadius {η : Mollifier} {v uStar ε R : ℝ}
    (hv : 0 < v) (ha : 0 < cutoffCoupling η v) (hu : 0 < uStar) (hε : 0 < ε)
    (hεR : ε ≤ R) (hR : R ≤ exitRadius η v uStar ε)
    (hDisk : ∀ d : ℝ, 0 < d → d ≤ 1 →
      (2 * Real.pi)⁻¹ * Real.log (1 / d) < 1 / cutoffCoupling η v →
      1 / referenceCoupling η d v = 1 / cutoffCoupling η v -
        (2 * Real.pi)⁻¹ * Real.log (1 / d)) :
    WeakCoupling η uStar (ε / R) v ∧
    (referenceCoupling η (ε / R) v)⁻¹ = (cutoffCoupling η v)⁻¹ -
      (2 * Real.pi)⁻¹ * Real.log (R / ε) := by
  have hRp : 0 < R := hε.trans_le hεR
  have hd : 0 < ε / R := div_pos hε hRp
  have hd₁ : ε / R ≤ 1 := (div_le_one hRp).mpr hεR
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog : Real.log (R / ε) ≤ 2 * Real.pi / cutoffCoupling η v - 2 * Real.pi / uStar := by
    calc
      Real.log (R / ε) ≤ Real.log (exitRadius η v uStar ε / ε) :=
        Real.log_le_log (div_pos hRp hε) (div_le_div_of_nonneg_right hR hε.le)
      _ = _ := by
        unfold exitRadius
        rw [mul_comm ε, mul_div_cancel_right₀ _ hε.ne', Real.log_exp]
  have hden : uStar⁻¹ ≤ (cutoffCoupling η v)⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R / ε) := by
    have hh := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hπ.le)
    have hform : (2 * Real.pi)⁻¹ *
        (2 * Real.pi / cutoffCoupling η v - 2 * Real.pi / uStar) =
          (cutoffCoupling η v)⁻¹ - uStar⁻¹ := by
      field_simp
    rw [hform] at hh
    linarith
  have hratio : 1 / (ε / R) = R / ε := by
    rw [one_div, inv_div]
  have hbelow : (2 * Real.pi)⁻¹ * Real.log (1 / (ε / R)) < 1 / cutoffCoupling η v := by
    rw [hratio, one_div]
    linarith [inv_pos.mpr hu]
  have heq := hDisk _ hd hd₁ hbelow
  rw [hratio, one_div, one_div] at heq
  have huinv : 0 < (referenceCoupling η (ε / R) v)⁻¹ := by
    rw [heq]
    exact (inv_pos.mpr hu).trans_le hden
  have hu' := inv_pos.mp huinv
  exact ⟨⟨hd, hd₁, hv, hbelow, hu', (inv_le_inv₀ hu hu').mp (heq ▸ hden)⟩, heq⟩

/-- Write the bound for one step in radius units, then sum using Proposition 6.14 in its interval
form. -/
theorem sumInverseCouplingStepErrorsAtRadii
    (hstep : SumInverseCouplingStepErrors.Stmt) {a θ C₀ c₀ c₁ : ℝ}
    (ha : 1 < a) (hθ : 0 < θ) (hC₀ : 0 ≤ C₀) :
    ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 < C ∧
      ∀ ε L b : ℝ, 0 < ε → ε ≤ L → ∀ g u : ℕ → ℝ, ∀ i j : ℕ, i < j →
        let R := fun k : ℕ => ε * a ^ k
        u j ≤ u₀ → R j ≤ L →
        (∀ k ∈ Finset.Icc i j, 0 < u k ∧ 0 < g k ∧
          (u k)⁻¹ = b - k * Real.log a / (2 * Real.pi) ∧
          |(2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
            C₀ * (u k ^ 2 + (ε / R k) ^ θ + (R k / L) ^ θ)) →
        (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log a|) ≤
          C * (g j + (ε / R i) ^ θ + (R j / L) ^ θ) := by
  obtain ⟨u₀, C, hu₀, hC, hsum⟩ := hstep a θ C₀ c₀ c₁ ha hθ hC₀
  refine ⟨u₀, C, hu₀, hC, ?_⟩
  intro ε L b hε hεL g u i j hij R huj hRL h
  have hεratio (k : ℕ) : (ε / R k) ^ θ = a ^ (-(k : ℝ) * θ) := by
    have ha' : 0 < a := by linarith
    have : ε / R k = (a ^ k)⁻¹ := by
      dsimp [R]
      field_simp
    rw [this, ← Real.rpow_natCast a k, ← Real.rpow_neg ha'.le, ← Real.rpow_mul ha'.le]
  have hu (k : ℕ) (hk : k ∈ Finset.Icc i j) :
      u k = (b - k * Real.log a / (2 * Real.pi))⁻¹ := by
    rw [← (h k hk).2.2.1, inv_inv]
  have hj : j ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
  have hjp : 0 < b - j * Real.log a / (2 * Real.pi) := by
    rw [← (h j hj).2.2.1]
    exact inv_pos.mpr (h j hj).1
  rw [hεratio]
  have huj' : (b - j * Real.log a / (2 * Real.pi))⁻¹ ≤ u₀ := by
    rw [← hu j hj]
    exact huj
  refine hsum ε L b hε hεL g i j hij hjp huj' hRL ?_
  intro k hk
  dsimp only
  rw [← hu k hk, ← hεratio]
  exact ⟨(h k hk).2.1, (h k hk).2.2.2⟩

/-- The weak-radius and exit-radius bounds used in both theorem assemblies. -/
theorem weakRadiusDomainOfDisk (hDisk : DiskProblem.Stmt) (η : Mollifier)
    (uStar : ℝ) (hu : 0 < uStar) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ →
      ∀ ε : ℝ, 0 < ε →
        ε ≤ exitRadius η v uStar ε ∧
        ∀ R : ℝ, ε ≤ R → R ≤ exitRadius η v uStar ε →
          WeakCoupling η uStar (ε/R) v ∧
          (referenceCoupling η (ε/R) v)⁻¹ =
            (cutoffCoupling η v)⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R/ε) := by
  obtain ⟨v₁, C, hv₁, hC, _, _, _, hcutoff, hdisk⟩ := hDisk η
  refine ⟨min v₁ (min (uStar / 2) (1 / (C+1))), ?_, ?_⟩
  · exact lt_min hv₁ (lt_min (half_pos hu) (by positivity))
  intro v hv hv₀ ε hε
  have hv₁' := hv₀.trans (min_le_left _ _)
  have hvu := hv₀.trans ((min_le_right _ _).trans (min_le_left (uStar / 2) (1 / (C+1))))
  have hvC := hv₀.trans ((min_le_right _ _).trans (min_le_right (uStar / 2) (1 / (C+1))))
  obtain ⟨hlo, hhi⟩ := hcutoff v ⟨hv.le, hv₁'⟩
  have ha := hv.trans_le hlo
  have ha' : cutoffCoupling η v ≤ uStar := by
    have hCv : C * v ≤ 1 := by
      rw [le_div_iff₀ (by positivity : 0 < C + 1)] at hvC
      nlinarith
    nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hCv)]
  refine ⟨?_, ?_⟩
  · unfold exitRadius
    have hexp : 0 ≤ 2 * Real.pi / cutoffCoupling η v - 2 * Real.pi / uStar :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) ha ha')
    exact le_mul_of_one_le_right hε.le (Real.one_le_exp_iff.mpr hexp)
  intro R hεR hR
  exact weakCouplingAtRadius hv ha hu hε hεR hR
    (fun d hd hd₁ hb => (hdisk v hv hv₁' d hd hd₁ hb).1)

/-- The period in units of R lies in the finite torus range. -/
theorem periodAtRadius {ε L R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hRL : R ≤ L) :
    1 ≤ ENNReal.ofReal (L/R) ∧ ENNReal.ofReal (L/R) < ⊤ ∧
      (ENNReal.ofReal (L/R)).toReal = L/R := by
  have hRp := hε.trans_le hεR
  have hdiv : 1 ≤ L/R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  exact ⟨by simpa using ENNReal.ofReal_le_ofReal hdiv, ENNReal.ofReal_lt_top,
    ENNReal.toReal_ofReal (by linarith)⟩

/-- The affine inverse reference coupling on the geometric radius grid. -/
theorem inverseReferenceAtGeometricRadius {η : Mollifier} {ε v a : ℝ}
    (hε : 0 < ε) {k : ℕ}
    (h : (referenceCoupling η (ε / (ε * a ^ k)) v)⁻¹ =
      (cutoffCoupling η v)⁻¹ - (2 * Real.pi)⁻¹ * Real.log (ε * a ^ k / ε)) :
    (referenceCoupling η (ε / (ε * a ^ k)) v)⁻¹ =
      (cutoffCoupling η v)⁻¹ - k * Real.log a / (2 * Real.pi) := by
  rw [h, mul_comm ε, mul_div_cancel_right₀ _ hε.ne', Real.log_pow]
  ring

/-- The cutoff-period reciprocal error in the form used by the step proposition. -/
theorem periodRatioRpow {R L θ : ℝ} (hR : 0 < R) (hL : 0 < L) :
    (L/R) ^ (-θ) = (R/L) ^ θ := by
  rw [Real.rpow_neg (div_nonneg hL.le hR.le), ← Real.inv_rpow (div_nonneg hL.le hR.le),
    inv_div]

end KPZ
