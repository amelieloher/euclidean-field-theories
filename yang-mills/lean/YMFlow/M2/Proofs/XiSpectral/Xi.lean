module

public import YMFlow.M2.Proofs.XiSpectral.Alg
public import YMFlow.M2.Statements.Main

/-!
# x.xispectral, step 6: `e^{-1/ξ}` and the quotients `B₁(Ψ,Ψ)/B(Ψ,Ψ)`

With `r = expNegInv (correlationLength μ)`: (a) every `Ψ ∈ 𝒜_c` with mean zero has
`B₁(Ψ,Ψ) ≤ r B(Ψ,Ψ)`; (b) if `ξ ≠ 0`, every `a < r` is beaten by some such `Ψ` with `B(Ψ,Ψ) > 0`.
-/

public section

open MeasureTheory Filter Topology

namespace YMFlow.M2.Proofs.XiSpectral

open YMFlow

variable {N : ℕ} {μ : ProbabilityMeasure (Field ℤ (SU N))}

private theorem expNegInv_nonneg (ξ : ENNReal) : 0 ≤ M2.expNegInv ξ := by
  unfold M2.expNegInv
  split_ifs
  · norm_num
  · norm_num
  · exact (Real.exp_pos _).le

private theorem exp_mono {X t : ℝ} (hX : 0 < X) (h : X ≤ t) :
    Real.exp (-1 / X) ≤ Real.exp (-1 / t) := by
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le hX h

private theorem le_xi {X : ℝ} (hX : 0 < X) (h : CorrelationLengthAtLeast μ X) :
    ENNReal.ofReal X ≤ correlationLength μ :=
  le_iSup₂ (f := fun (X : ℝ) (_ : 0 < X ∧ CorrelationLengthAtLeast μ X) => ENNReal.ofReal X)
    X ⟨hX, h⟩

/-- (a) `B₁(Ψ,Ψ) ≤ r B(Ψ,Ψ)` for `Ψ ∈ 𝒜_c` with mean zero. -/
theorem xi_upper (hP : Murp.Props μ) {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Ψ ∈ positiveAlgebra N)
    (hm : ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0) :
    Murp.B1 μ Ψ Ψ ≤ M2.expNegInv (correlationLength μ) * Murp.B μ Ψ Ψ := by
  have hT := B1_le hP hΨ
  have hr0 := expNegInv_nonneg (correlationLength μ)
  rcases (hP.2.2.2 Ψ hΨ).1.lt_or_eq with hpos | h0
  · by_contra hlt'
    have hlt := not_le.mp hlt'
    set r := M2.expNegInv (correlationLength μ) with hr
    set q := Murp.B1 μ Ψ Ψ / Murp.B μ Ψ Ψ with hqdef
    have hq1 : q ≤ 1 := by rw [hqdef, div_le_one hpos]; exact hT
    have hrq : r < q := by rw [hqdef, lt_div_iff₀ hpos]; exact hlt
    have good : ∀ X, 0 < X → Real.exp (-1 / X) ≤ q → ENNReal.ofReal X ≤ correlationLength μ := by
      intro X hX hle
      refine le_xi hX fun _ a ha => ⟨Ψ, hΨ, hm, hpos, ?_⟩
      have : a < q := lt_of_lt_of_le ha hle
      rw [hqdef, lt_div_iff₀ hpos] at this
      exact this
    by_cases htop : correlationLength μ = ⊤
    · rw [hr, M2.expNegInv, if_pos htop] at hrq
      linarith
    · rcases hq1.lt_or_eq with hq1 | hq1
      · have hq0 : 0 < q := lt_of_le_of_lt hr0 hrq
        have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
        set X₀ := -1 / Real.log q with hX₀def
        have hX₀ : 0 < X₀ := div_pos_of_neg_of_neg (by norm_num) hlog
        have hexp : Real.exp (-1 / X₀) = q := by
          have e : -1 / X₀ = Real.log q := by rw [hX₀def]; field_simp
          rw [e, Real.exp_log hq0]
        have hle := good X₀ hX₀ hexp.le
        have hne0 : correlationLength μ ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hX₀) hle)
        rw [hr, M2.expNegInv, if_neg htop, if_neg hne0] at hrq
        have h1 : X₀ ≤ (correlationLength μ).toReal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
        have h2 := exp_mono hX₀ h1
        linarith
      · apply htop
        refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
        have hX : (0 : ℝ) < c + 1 := by positivity
        have h1 := good (c + 1) hX (by
          rw [hq1, Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hX.le)
        refine le_trans ?_ h1
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← h0] at hT ⊢
    simpa using hT

/-- A `Y > 0` below `ξ` with `a < e^{-1/Y}`, for `0 < ξ` and `a < e^{-1/ξ}`. -/
private theorem exists_below {a : ℝ} (hξ : correlationLength μ ≠ 0)
    (ha : a < M2.expNegInv (correlationLength μ)) :
    ∃ Y : ℝ, 0 < Y ∧ a < Real.exp (-1 / Y) ∧ ENNReal.ofReal Y < correlationLength μ := by
  by_cases htop : correlationLength μ = ⊤
  · rw [M2.expNegInv, if_pos htop] at ha
    rw [htop]
    rcases le_or_gt a 0 with ha0 | ha0
    · exact ⟨1, one_pos, lt_of_le_of_lt ha0 (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
    · have hlog : Real.log a < 0 := Real.log_neg ha0 ha
      refine ⟨-2 / Real.log a, div_pos_of_neg_of_neg (by norm_num) hlog, ?_, ENNReal.ofReal_lt_top⟩
      have e : -1 / (-2 / Real.log a) = Real.log a / 2 := by
        field_simp
      rw [e]
      calc a = Real.exp (Real.log a) := (Real.exp_log ha0).symm
        _ < Real.exp (Real.log a / 2) := by rw [Real.exp_lt_exp]; linarith
  · rw [M2.expNegInv, if_neg htop, if_neg hξ] at ha
    set t := (correlationLength μ).toReal with htdef
    have ht : 0 < t := ENNReal.toReal_pos hξ htop
    have hc : ContinuousAt (fun Y : ℝ => Real.exp (-1 / Y)) t :=
      (continuousAt_const.div continuousAt_id ht.ne').rexp
    have h1 : ∀ᶠ Y in 𝓝[<] t, a < Real.exp (-1 / Y) :=
      nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds ha))
    have h2 : ∀ᶠ Y in 𝓝[<] t, Y ∈ Set.Ioo 0 t := Ioo_mem_nhdsLT ht
    obtain ⟨Y, hY1, hY2⟩ := (h1.and h2).exists
    refine ⟨Y, hY2.1, hY1, ?_⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal hY2.1.le htop).mpr hY2.2

/-- (b) If `ξ ≠ 0`, every `a < r` is beaten by a quotient. -/
theorem xi_lower {a : ℝ} (hξ : correlationLength μ ≠ 0)
    (ha : a < M2.expNegInv (correlationLength μ)) :
    ∃ Ψ ∈ positiveAlgebra N, ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧
      0 < Murp.B μ Ψ Ψ ∧ a * Murp.B μ Ψ Ψ < Murp.B1 μ Ψ Ψ := by
  obtain ⟨Y, hY0, haY, hYξ⟩ := exists_below hξ ha
  unfold correlationLength at hYξ
  obtain ⟨X, hX⟩ := lt_iSup_iff.mp hYξ
  obtain ⟨⟨hX0, hXgood⟩, hYX⟩ := lt_iSup_iff.mp hX
  have hYX' : Y < X := (ENNReal.ofReal_lt_ofReal_iff hX0).mp hYX
  exact hXgood hX0 a (lt_of_lt_of_le haY (exp_mono hY0 hYX'.le))

end YMFlow.M2.Proofs.XiSpectral
