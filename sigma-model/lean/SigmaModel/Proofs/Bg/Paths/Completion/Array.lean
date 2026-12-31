module

public import SigmaModel.Proofs.Bg.Paths.Completion.MeshLimit
public import SigmaModel.Proofs.Bg.Paths.Completion.RowCharacteristic
public import SigmaModel.Proofs.Bg.Paths.Completion.RowCost

/-!
# Regularization and convergence of mesh arrays for GaussCompletion

The discrete limit corresponding to the cost and Gaussian law of L8230–L8236.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology Matrix

namespace SigmaModel.Bg.GaussCompletion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} (R : (m : ℕ) → MeshRow P d (m + 1))

/-- The sum of the fourth moments of the row increments. -/
noncomputable def rowFourth (m : ℕ) : ℝ := ∑ k, ∫ o, ‖(R m).step k o‖ ^ 4 ∂P

omit [IsProbabilityMeasure P] in
lemma rowFourth_nonneg (m : ℕ) : 0 ≤ rowFourth R m :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma rowFourth_tendsto
    (h : Tendsto (fun m => ∑ k, ∫⁻ o, ‖(R m).step k o‖ₑ ^ 4 ∂P) atTop (𝓝 0)) :
    Tendsto (rowFourth R) atTop (𝓝 0) := by
  have he (m : ℕ) : ENNReal.ofReal (rowFourth R m) =
      ∑ k, ∫⁻ o, ‖(R m).step k o‖ₑ ^ 4 ∂P := by
    rw [rowFourth, ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => by positivity)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi : Integrable (fun o => ‖(R m).step k o‖ ^ 4) P :=
      ((R m).step_memLp k).integrable_norm_pow' (p := 4)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hh : Tendsto (fun m => ENNReal.ofReal (rowFourth R m)) atTop (𝓝 0) := by
    simpa only [he] using h
  simpa only [Function.comp_def, ENNReal.toReal_ofReal, rowFourth_nonneg, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hh

private lemma projected_second_sum {K : ℝ} (hcap : ∀ m, (R m).cap = K / meshSize m)
    (ξ : Amb d) (m : ℕ) :
    (∑ k, ∫ o, (R m).projected (stepRegularization (rowFourth R) m) ξ k o ^ 2 ∂P) ≤
      K * ‖ξ‖ ^ 2 := by
  have ha := stepRegularization_pos (rowFourth_nonneg R) m
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun k _ =>
    (R m).projected_integral_sq_le ha ξ k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, hcap] at h
  have he : ((m : ℝ) + 1) * (K / meshSize m * ‖ξ‖ ^ 2) = K * ‖ξ‖ ^ 2 := by
    have hm := (meshSize_pos m).ne'
    change meshSize m * (K / meshSize m * ‖ξ‖ ^ 2) = _
    field_simp
  rwa [he] at h

private lemma projected_fourth_tendsto {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ m, (R m).cap = K / meshSize m)
    (hq : Tendsto (rowFourth R) atTop (𝓝 0)) (ξ : Amb d) :
    Tendsto (fun m => ∑ k, ∫ o, |(R m).projected (stepRegularization (rowFourth R) m) ξ k o| ^ 4 ∂P)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (scaled_fourth_tendsto (rowFourth_nonneg R) hq K ‖ξ‖ hK)
    (fun m => Finset.sum_nonneg fun k _ => integral_nonneg fun o => by positivity) ?_
  intro m
  have ha := stepRegularization_pos (rowFourth_nonneg R) m
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun k _ =>
    (R m).projected_integral_fourth_le ha ξ k
  simpa only [hcap, ← Finset.mul_sum, rowFourth] using he

omit [IsProbabilityMeasure P] in
private lemma mesh_trace_error_tendsto {K : ℝ} (hcap : ∀ m, (R m).cap = K / meshSize m)
    (ξ : Amb d) :
    Tendsto (fun m => 3 * ((m + 1 : ℕ) : ℝ) * ((R m).cap * ‖ξ‖ ^ 2) ^ 2) atTop (𝓝 0) := by
  have he (m : ℕ) : 3 * ((m + 1 : ℕ) : ℝ) * ((R m).cap * ‖ξ‖ ^ 2) ^ 2 =
      (3 * K ^ 2 * ‖ξ‖ ^ 4) * (meshSize m)⁻¹ := by
    rw [hcap m, Nat.cast_add, Nat.cast_one]
    have hm := (meshSize_pos m).ne'
    change 3 * meshSize m * (K / meshSize m * ‖ξ‖ ^ 2) ^ 2 = _
    field_simp
  simp_rw [he]
  simpa using meshSize_inv_tendsto.const_mul (3 * K ^ 2 * ‖ξ‖ ^ 4)

/-- The second joint marginal converges to the conditionally Gaussian law. -/
lemma row_law_target_tendsto {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ m, (R m).cap = K / meshSize m)
    (hq : Tendsto (rowFourth R) atTop (𝓝 0)) {E : Ω → Amb n} (hE : Measurable E)
    (hE₀ : ∀ m, @Measurable Ω (Amb n) ((R m).filtration 0) _ E)
    {V : Ω → Cov d} (hV : Measurable V) (hV₀ : ∀ o, (V o).PosSemidef)
    (hVsum : ∀ m, (fun o => ∑ k, (R m).target k o) =ᵐ[P] V) :
    Tendsto (fun m => ((R m).law (stepRegularization (rowFourth R) m) hE).map
        (fun z => (z.1, z.2.2))) atTop (𝓝 (gaussianJoint P hE hV)) := by
  apply tendsto_probability_joint_char
  intro η ξ
  let φ (e : Amb n) := Complex.exp (Complex.I * (inner ℝ η e : ℂ))
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  have hφ₁ (e : Amb n) : ‖φ e‖ ≤ 1 := by
    dsimp only [φ]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let a := stepRegularization (rowFourth R)
  let t (m : ℕ) := (R m).projected (a m) ξ
  have ha := stepRegularization_pos (rowFourth_nonneg R)
  have h₃ := summed_cubic_tendsto (P := P) t (fun m k => (R m).projected_memLp (ha m) ξ k)
    (K * ‖ξ‖ ^ 2) (mul_nonneg hK (sq_nonneg _)) (projected_second_sum R hcap ξ)
    (projected_fourth_tendsto R hK hcap hq ξ)
  have hlim : Tendsto (fun m => (4 + Real.exp 1) * (∑ k, ∫ o, |t m k o| ^ 3 ∂P) +
      3 * ((m + 1 : ℕ) : ℝ) * ((R m).cap * ‖ξ‖ ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using (h₃.const_mul (4 + Real.exp 1)).add (mesh_trace_error_tendsto R hcap ξ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) ?_
  intro m
  have h := (R m).law_characteristic_error (ha m) hE (hE₀ m) ξ hφ zero_le_one hφ₁
  have he : (∫ o, φ (E o) * gaussianChar (inner ℝ ξ (applyCov (∑ k, (R m).target k o) ξ)) ∂P) =
      ∫ o, φ (E o) * gaussianChar (inner ℝ ξ (applyCov (V o) ξ)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hVsum m] with o ho
    rw [show (∑ k, (R m).target k o) = V o from ho]
  have hp : Measurable (fun z : Amb n × Amb d × Amb d => (z.1, z.2.2)) := by fun_prop
  have hg : Measurable (fun z : Amb n × Amb d =>
      φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))) :=
    (hφ.comp measurable_fst).mul (by fun_prop)
  change ‖(∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))
      ∂((((R m).law (a m) hE).map (fun z => (z.1, z.2.2))) : Measure (Amb n × Amb d))) -
        ∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))
          ∂(gaussianJoint P hE hV : Measure (Amb n × Amb d))‖ ≤ _
  rw [gaussianJoint_char hE hV hV₀ ξ hφ hφ₁, ProbabilityMeasure.toMeasure_map,
    integral_map hp.aemeasurable hg.aestronglyMeasurable]
  rw [he] at h
  simpa only [one_mul, φ, t, a] using h

/-- The asymptotic cost estimate from an eventual bound on the covariance discrepancy. -/
lemma row_law_cost_eventually (hPS : PowersStormer.Stmt) {D : ℝ} (hD : 0 ≤ D)
    (hq : Tendsto (rowFourth R) atTop (𝓝 0))
    (hdiscrepancy : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      (∑ k, ∫⁻ o, ENNReal.ofReal (completionHS ((R m).source k o - (R m).target k o)) ∂P) ≤
        ENNReal.ofReal (D + η))
    {E : Ω → Amb n} (hE : Measurable E) (ε : ℝ≥0) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2
        ∂((R m).law (stepRegularization (rowFourth R) m) hE : Measure (Amb n × Amb d × Amb d))) ≤
          ENNReal.ofReal (Real.sqrt d * D) + ε := by
  let c := Real.sqrt d * D
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) hD
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hnear : Tendsto (fun u : ℝ => (1 + u) * Real.sqrt d * (D + u)) (𝓝[>] 0) (𝓝 c) := by
    have hct : Continuous (fun u : ℝ => (1 + u) * Real.sqrt d * (D + u)) := by fun_prop
    simpa [c] using (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu', hsmall⟩ := (hpos.and
    (hnear.eventually_lt_const (lt_add_of_pos_right c hε'))).exists
  let a := stepRegularization (rowFourth R)
  let C := (1 + u) * Real.sqrt d
  let L := C * Real.sqrt d + (1 + u⁻¹) * d
  have hlim :
      Tendsto (fun m => C * (D + u) + L * rowRegularization (rowFourth R) m) atTop
        (𝓝 (C * (D + u))) := by
    simpa using tendsto_const_nhds.add ((rowRegularization_tendsto hq).const_mul L)
  have hsmall' : C * (D + u) < c + ε := hsmall
  filter_upwards [hdiscrepancy u hu', hlim.eventually_lt_const hsmall'] with m hm hml
  have ha := stepRegularization_pos (rowFourth_nonneg R) m
  have h := (R m).law_cost_bound hPS ha hu' hE
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hterm₀ : 0 ≤ L * rowRegularization (rowFourth R) m := by
    have hL : 0 ≤ L := by dsimp [L]; positivity
    exact mul_nonneg hL (rowRegularization_pos (rowFourth_nonneg R) m).le
  have he : C * (a m * Real.sqrt d) * (m + 1 : ℕ) +
      (1 + u⁻¹) * a m * d * (m + 1 : ℕ) = L * rowRegularization (rowFourth R) m := by
    have hm' := (meshSize_pos m).ne'
    rw [Nat.cast_add, Nat.cast_one]
    change C * (a m * Real.sqrt d) * meshSize m +
      (1 + u⁻¹) * a m * d * meshSize m = _
    dsimp only [a, stepRegularization, L]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hm (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal C from zero_le)
  have he' := congrArg ENNReal.ofReal he
  refine h.trans ((add_le_add hmul he'.le).trans ?_)
  rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_add (mul_nonneg hC₀ (by positivity)) hterm₀,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add hc (by positivity : 0 ≤ (ε : ℝ))]
  exact ENNReal.ofReal_le_ofReal hml.le

end SigmaModel.Bg.GaussCompletion
