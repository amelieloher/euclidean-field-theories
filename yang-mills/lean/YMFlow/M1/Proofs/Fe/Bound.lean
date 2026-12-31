module

public import YMFlow.M1.Proofs.Fe.Poly
public import YMFlow.M1.Proofs.Fe.Deriv
public import YMFlow.M1.Proofs.Fe.Local

public section

namespace YMFlow.M1.Fe

open MeasureTheory MvPolynomial

theorem add_pow_le_two_pow (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (l : ℕ) :
    (c + x) ^ l ≤ 2 ^ l * (c ^ l + x ^ l) := by
  rcases le_total c x with h | h
  · calc (c + x) ^ l ≤ (2 * x) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ l * x ^ l := mul_pow _ _ _
      _ ≤ 2 ^ l * (c ^ l + x ^ l) :=
        mul_le_mul_of_nonneg_left (by have := pow_nonneg hc l; linarith) (by positivity)
  · calc (c + x) ^ l ≤ (2 * c) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ l * c ^ l := mul_pow _ _ _
      _ ≤ 2 ^ l * (c ^ l + x ^ l) :=
        mul_le_mul_of_nonneg_left (by have := pow_nonneg hx l; linarith) (by positivity)

variable {σ τ Ω : Type} [Fintype σ] [Fintype τ] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ζ : σ → Ω → ℝ}

/-- The dominating functions of the coordinates of the path: `c + |ζ_p|` and `β`. -/
@[expose] noncomputable def uvec (c β : ℝ) (ζ : σ → Ω → ℝ) (ω : Ω) : σ ⊕ τ → ℝ :=
  Sum.elim (fun p => c + |ζ p ω|) (fun _ => β)

/-- The moment bound `M` for the monomials of degree at most `d`. -/
@[expose] noncomputable def Mb (K : ℕ → ℝ) (d : ℕ) (c β : ℝ) : ℝ :=
  1 + ∑ l ∈ Finset.range (d + 1), 2 ^ l * (c ^ l + K l + β ^ l)

omit [Fintype σ] [Fintype τ] in
theorem uvec_int (hζ : ZetaOK ζ μ) (c β : ℝ) (hc : 0 ≤ c) (i : σ ⊕ τ) (l : ℕ) :
    Integrable (fun ω => uvec (τ := τ) c β ζ ω i ^ l) μ := by
  rcases i with p | q
  · refine Integrable.mono' (g := fun ω => 2 ^ l * (c ^ l + |ζ p ω| ^ l))
      (((integrable_const _).add (hζ.int p l)).const_mul _) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((measurable_const.add (continuous_abs.measurable.comp (hζ.meas p))).pow_const _).aestronglyMeasurable
    · simp only [uvec, Sum.elim_inl, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      exact add_pow_le_two_pow _ _ hc (abs_nonneg _) l
  · simp [uvec]

omit [Fintype σ] [Fintype τ] in
theorem uvec_moment (hζ : ZetaOK ζ μ) (K : ℕ → ℝ) (hK : ∀ p l, ∫ ω, |ζ p ω| ^ l ∂μ ≤ K l)
    (hK0 : ∀ l, 0 ≤ K l) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (d : ℕ) (i : σ ⊕ τ) (l : ℕ)
    (hl : l ≤ d) : ∫ ω, uvec (τ := τ) c β ζ ω i ^ l ∂μ ≤ Mb K d c β := by
  have hterm : 2 ^ l * (c ^ l + K l + β ^ l) ≤ Mb K d c β - 1 :=
    Finset.single_le_sum (f := fun l => 2 ^ l * (c ^ l + K l + β ^ l))
      (fun l _ => by have := hK0 l; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      |>.trans (by unfold Mb; linarith)
  rcases i with p | q
  · have h1 : ∫ ω, (c + |ζ p ω|) ^ l ∂μ ≤ ∫ ω, 2 ^ l * (c ^ l + |ζ p ω| ^ l) ∂μ :=
      integral_mono (by simpa [uvec] using uvec_int (τ := τ) hζ c β hc (Sum.inl p) l)
        (((integrable_const _).add (hζ.int p l)).const_mul _)
        fun ω => add_pow_le_two_pow _ _ hc (abs_nonneg _) l
    have h2 : ∫ ω, 2 ^ l * (c ^ l + |ζ p ω| ^ l) ∂μ = 2 ^ l * (c ^ l + ∫ ω, |ζ p ω| ^ l ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hζ.int p l)]; simp
    simp only [uvec, Sum.elim_inl]
    have h3 := hK p l
    have : (2 : ℝ) ^ l * (c ^ l + ∫ ω, |ζ p ω| ^ l ∂μ) ≤ 2 ^ l * (c ^ l + K l + β ^ l) :=
      mul_le_mul_of_nonneg_left (by have := pow_nonneg hβ l; linarith) (by positivity)
    linarith
  · simp only [uvec, Sum.elim_inr, integral_const, probReal_univ, one_smul]
    have : β ^ l ≤ 2 ^ l * (c ^ l + K l + β ^ l) := by
      have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      have := pow_nonneg hc l; have := hK0 l; have := pow_nonneg hβ l
      nlinarith
    linarith

theorem Mb_ge_one (K : ℕ → ℝ) (hK0 : ∀ l, 0 ≤ K l) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (d : ℕ) :
    1 ≤ Mb K d c β := by
  unfold Mb
  have : 0 ≤ ∑ l ∈ Finset.range (d + 1), 2 ^ l * (c ^ l + K l + β ^ l) :=
    Finset.sum_nonneg fun l _ => by have := hK0 l; positivity
  linarith

variable (J : σ → τ → ℝ)

omit [Fintype σ] [IsProbabilityMeasure μ] in
theorem measurable_pathVal (hζ : ZetaOK ζ μ) (θ : ℝ) (a : σ → ℝ) (bb : τ → ℝ) (i : σ ⊕ τ) :
    Measurable fun ω => pathVal J (fun p => ζ p ω) θ a bb i := by
  rcases i with p | q
  · simp only [pathVal, Sum.elim_inl]
    exact (measurable_const.add (measurable_const.mul (hζ.meas p)))
  · simp [pathVal]

omit [Fintype σ] [MeasurableSpace Ω] in
theorem abs_pathVal_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : σ → ℝ) (bb : τ → ℝ) (c β : ℝ)
    (hA : ∀ p, |a p| + |∑ q, J p q * bb q| ≤ c) (hB : ∀ q, |bb q| ≤ β) (ω : Ω) (i : σ ⊕ τ) :
    |pathVal J (fun p => ζ p ω) θ a bb i| ≤ uvec c β ζ ω i := by
  obtain ⟨h0, h1⟩ := hθ
  rcases i with p | q
  · simp only [pathVal, uvec, Sum.elim_inl]
    have hs : Real.sqrt (1 - θ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    have hs0 : 0 ≤ Real.sqrt (1 - θ ^ 2) := Real.sqrt_nonneg _
    have h2 := hA p
    calc |θ * a p + (1 - θ) * ∑ q, J p q * bb q + Real.sqrt (1 - θ ^ 2) * ζ p ω|
        ≤ |θ * a p| + |(1 - θ) * ∑ q, J p q * bb q| + |Real.sqrt (1 - θ ^ 2) * ζ p ω| :=
          (abs_add_three _ _ _)
      _ = θ * |a p| + (1 - θ) * |∑ q, J p q * bb q| + Real.sqrt (1 - θ ^ 2) * |ζ p ω| := by
          have e1 : |θ * a p| = θ * |a p| := by rw [abs_mul, abs_of_nonneg h0]
          have e2 : |(1 - θ) * ∑ q, J p q * bb q| = (1 - θ) * |∑ q, J p q * bb q| := by
            rw [abs_mul, abs_of_nonneg (by linarith)]
          have e3 : |Real.sqrt (1 - θ ^ 2) * ζ p ω| = Real.sqrt (1 - θ ^ 2) * |ζ p ω| := by
            rw [abs_mul, abs_of_nonneg hs0]
          rw [e1, e2, e3]
      _ ≤ c + |ζ p ω| := by
          have h4 := abs_nonneg (a p); have h5 := abs_nonneg (∑ q, J p q * bb q)
          have h6 := mul_le_mul_of_nonneg_right hs (abs_nonneg (ζ p ω))
          nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_nonneg (sub_nonneg.mpr h1) h5]
  · simpa [pathVal, uvec] using hB q

omit [Fintype σ] [Fintype τ] [MeasurableSpace Ω] in
theorem uvec_nonneg {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (ω : Ω) (i : σ ⊕ τ) :
    0 ≤ uvec (τ := τ) c β ζ ω i := by
  rcases i with p | q
  · simp only [uvec, Sum.elim_inl]; positivity
  · simpa [uvec] using hβ

theorem bound_path (hζ : ZetaOK ζ μ) (K : ℕ → ℝ) (hK : ∀ p l, ∫ ω, |ζ p ω| ^ l ∂μ ≤ K l)
    (hK0 : ∀ l, 0 ≤ K l) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (P : MvPolynomial (σ ⊕ τ) ℝ) {d : ℕ}
    (hd : P.totalDegree ≤ d) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : σ → ℝ) (bb : τ → ℝ)
    (hA : ∀ p, |a p| + |∑ q, J p q * bb q| ≤ c) (hB : ∀ q, |bb q| ≤ β) :
    Integrable (fun ω => eval (pathVal J (fun p => ζ p ω) θ a bb) P) μ ∧
      ∫ ω, |eval (pathVal J (fun p => ζ p ω) θ a bb) P| ∂μ ≤ l1 P * Mb K d c β :=
  integral_eval_le P (fun i ω => pathVal J (fun p => ζ p ω) θ a bb i)
    (fun i ω => uvec c β ζ ω i)
    (measurable_pathVal J hζ θ a bb) (fun i ω => abs_pathVal_le J hθ a bb c β hA hB ω i)
    (fun i ω => uvec_nonneg hc hβ ω i) (uvec_int hζ c β hc) d hd _ (Mb_ge_one K hK0 hc hβ d)
    fun i l hl => uvec_moment hζ K hK hK0 hc hβ d i l hl

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] [Fintype σ] in
theorem pathVal_add_delta (θ : ℝ) (a δ : σ → ℝ) (bb : τ → ℝ) (ζ' : σ → ℝ) :
    pathVal J ζ' θ (a + δ) bb = pathVal J ζ' θ a bb + θ • (Sum.elim δ 0 : σ ⊕ τ → ℝ) := by
  funext i
  rcases i with p | q
  · simp [pathVal]; ring
  · simp [pathVal]

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] [Fintype σ] in
theorem pathVal_add_smul (θ c' : ℝ) (a δ : σ → ℝ) (bb : τ → ℝ) (ζ' : σ → ℝ) :
    pathVal J ζ' θ a bb + c' • (θ • (Sum.elim δ 0 : σ ⊕ τ → ℝ)) = pathVal J ζ' θ (a + c' • δ) bb := by
  rw [pathVal_add_delta]
  congr 1
  rw [smul_comm]
  congr 1
  funext i
  rcases i with p | q <;> simp

omit [Fintype σ] [Fintype τ] [IsProbabilityMeasure μ] in
theorem measurable_uvec (hζ : ZetaOK ζ μ) {c β : ℝ} (i : σ ⊕ τ) :
    Measurable fun ω => uvec (τ := τ) c β ζ ω i := by
  rcases i with p | q
  · simp only [uvec, Sum.elim_inl]
    exact measurable_const.add (continuous_abs.measurable.comp (hζ.meas p))
  · simp [uvec]

theorem incr_bound (hζ : ZetaOK ζ μ) (K : ℕ → ℝ) (hK : ∀ p l, ∫ ω, |ζ p ω| ^ l ∂μ ≤ K l)
    (hK0 : ∀ l, 0 ≤ K l) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (P : MvPolynomial (σ ⊕ τ) ℝ) {d : ℕ}
    (hd : P.totalDegree ≤ d) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a bb : _) (δ : σ → ℝ)
    (hA : ∀ p, |a p| + |δ p| + |∑ q, J p q * bb q| ≤ c) (hB : ∀ q, |bb q| ≤ β) :
    Integrable (fun ω => eval (pathVal J (fun p => ζ p ω) θ (a + δ) bb) P -
        eval (pathVal J (fun p => ζ p ω) θ a bb) P) μ ∧
      ∫ ω, |eval (pathVal J (fun p => ζ p ω) θ (a + δ) bb) P -
        eval (pathVal J (fun p => ζ p ω) θ a bb) P| ∂μ ≤
        θ * (∑ p, |δ p| * l1 (pderiv (Sum.inl p) P)) * Mb K d c β := by
  classical
  have hA1 : ∀ p, |a p| + |∑ q, J p q * bb q| ≤ c := fun p => by
    have := hA p; have := abs_nonneg (δ p); linarith
  have hA2 : ∀ p, |(a + δ) p| + |∑ q, J p q * bb q| ≤ c := fun p => by
    have := hA p; have := abs_add_le (a p) (δ p); simp only [Pi.add_apply]; linarith
  have h1 := bound_path J hζ K hK hK0 hc hβ P hd hθ a bb hA1 hB
  have h2 := bound_path J hζ K hK hK0 hc hβ P hd hθ (a + δ) bb hA2 hB
  have hmaj : ∀ p : σ, Integrable (fun ω => maj (pderiv (Sum.inl p) P) (fun i => uvec c β ζ ω i)) μ ∧
      ∫ ω, maj (pderiv (Sum.inl p) P) (fun i => uvec c β ζ ω i) ∂μ ≤
        l1 (pderiv (Sum.inl p) P) * Mb K d c β := fun p =>
    integral_maj_le (pderiv (Sum.inl p) P) (fun i ω => uvec c β ζ ω i)
      (fun i => measurable_uvec hζ i) (fun i ω => uvec_nonneg hc hβ ω i) (uvec_int hζ c β hc) d
      (totalDegree_pderiv_le _ P hd) _ (Mb_ge_one K hK0 hc hβ d)
      fun i l hl => uvec_moment hζ K hK hK0 hc hβ d i l hl
  have hpt : ∀ ω, |eval (pathVal J (fun p => ζ p ω) θ (a + δ) bb) P -
      eval (pathVal J (fun p => ζ p ω) θ a bb) P| ≤
      θ * ∑ p, |δ p| * maj (pderiv (Sum.inl p) P) (fun i => uvec c β ζ ω i) := fun ω => by
    obtain ⟨c', h0, h1', hmv⟩ := exists_mean_value P (pathVal J (fun p => ζ p ω) θ a bb)
      (θ • (Sum.elim δ 0 : σ ⊕ τ → ℝ))
    rw [← pathVal_add_delta] at hmv
    rw [hmv, Fintype.sum_sum_type]
    simp only [Pi.smul_apply, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, Sum.elim_inl, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1]
    have e := pathVal_add_smul J θ c' a δ bb (fun p => ζ p ω)
    have hle := abs_eval_le_maj (pderiv (Sum.inl p) P)
      (pathVal J (fun p => ζ p ω) θ a bb + c' • (θ • (Sum.elim δ 0 : σ ⊕ τ → ℝ)))
      (fun i => uvec c β ζ ω i) (fun i => by
        rw [e]
        refine abs_pathVal_le J hθ (a + c' • δ) bb c β (fun p => ?_) hB ω i
        have := hA p
        have h3 : |(a + c' • δ) p| ≤ |a p| + |δ p| := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_pos h0]
          exact mul_le_of_le_one_left (abs_nonneg _) h1'.le
        linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) hθ.1
  have hMint : Integrable (fun ω => θ * ∑ p, |δ p| *
      maj (pderiv (Sum.inl p) P) (fun i => uvec c β ζ ω i)) μ :=
    (integrable_finsetSum _ fun p _ => (hmaj p).1.const_mul _).const_mul _
  refine ⟨h2.1.sub h1.1, ?_⟩
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hMint
    (Filter.Eventually.of_forall hpt)) ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ => (hmaj p).1.const_mul _]
  simp_rw [integral_const_mul]
  have : ∑ p, |δ p| * ∫ ω, maj (pderiv (Sum.inl p) P) (fun i => uvec c β ζ ω i) ∂μ ≤
      (∑ p, |δ p| * l1 (pderiv (Sum.inl p) P)) * Mb K d c β := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmaj p).2 (abs_nonneg _)
  calc θ * ∑ p, |δ p| * ∫ ω, maj (pderiv (Sum.inl p) P) (fun i => uvec c β ζ ω i) ∂μ
      ≤ θ * ((∑ p, |δ p| * l1 (pderiv (Sum.inl p) P)) * Mb K d c β) :=
        mul_le_mul_of_nonneg_left this hθ.1
    _ = _ := by ring

omit [Fintype σ] [Fintype τ] [IsProbabilityMeasure μ] in
theorem abs_interval_le {F : ℝ → Ω → ℝ} {B : ℝ}
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∫ ω, |F θ ω| ∂μ ≤ B) :
    |∫ θ in (0 : ℝ)..1, ∫ ω, F θ ω ∂μ| ≤ B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => ∫ ω, F θ ω ∂μ) (C := B) fun θ hθ => by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      exact (norm_integral_le_integral_norm _).trans (h θ ⟨hθ.1.le, hθ.2⟩)
  simpa using this

end YMFlow.M1.Fe
