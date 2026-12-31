module

public import SigmaModel.Proofs.Grad.FrameRule.Limit

/-!
# GradNormalizedWallLimit: convergence of the unnormalized integrals (P2:L3188)

Domination of the integrands and of their derivatives, uniformly in the wall index, and the
convergence of the integrals with their first jets at the field.
-/

public section

open MeasureTheory Set Filter Metric SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} {Ft : Config g.X (d+1) → ℝ}

@[expose] def massA (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ) (m : ℕ)
    (u : g.Y → Amb (d+1)) : ℝ :=
  ∫ z, gA D V e Ft m u z

@[expose] def massL (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ)
    (u : g.Y → Amb (d+1)) : ℝ :=
  ∫ z, gL D V e Ft u z

/-- The derivative of the integrand with the site factor `φ`. -/
private def derivA (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ) (φ : ℝ → ℝ)
    (u : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) : (g.Y → Amb (d+1)) →L[ℝ] ℝ :=
  productDerivative φ (ampA D V e Ft u z) (fderiv ℝ (fun v => ampA D V e Ft v z) u)
    (fun x => sA D V e u z x) (fun x => fderiv ℝ (fun v => sA D V e v z x) u)

theorem continuous_gA (F : Facts D V e)
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    {u : g.Y → Amb (d+1)} (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous fun z => gA D V e Ft m u z :=
  (continuous_ampA F hFt hg).mul (continuous_finsetProd _ fun x _ =>
    (siteFactor_contDiff F.valid D.penCut D.wallCut D.b hm).continuous.comp (continuous_sA u x))

theorem continuous_gL (F : Facts D V e)
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    {u : g.Y → Amb (d+1)} (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) :
    Continuous fun z => gL D V e Ft u z :=
  (continuous_ampA F hFt hg).mul (continuous_finsetProd _ fun x _ =>
    (siteLimit_contDiff F.valid D.penCut D.b).continuous.comp (continuous_sA u x))

private theorem dominate (F : Facts D V e)
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    {r M : ℝ} (B : Bounds D V e Ft r M) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ φ : ℝ → ℝ, Differentiable ℝ φ →
      (∀ t, |φ t| ≤ C * Real.exp (-(4 * (D.b * kap D + 2) * t)) ∧
        |deriv φ t| ≤ C * Real.exp (-(4 * (D.b * kap D + 2) * t))) →
      ∀ u ∈ closedBall (coarseA V) r, ∀ z : EuclidCoords g.X d,
        HasFDerivAt (fun v => ampA D V e Ft v z * ∏ x, φ (sA D V e v z x))
          (derivA D V e Ft φ u z) u ∧
        ‖ampA D V e Ft u z * ∏ x, φ (sA D V e u z x)‖ ≤ K * Real.exp (-sqN z) ∧
        ‖derivA D V e Ft φ u z‖ ≤ K * Real.exp (-sqN z) := by
  have hb := F.b_pos.le
  have hk : 0 ≤ kap D := kap_nonneg
  have hM := B.nonneg
  set n : ℝ := (Fintype.card g.X : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set lam : ℝ := 4 * (D.b * kap D + 2) with hlam
  have hlam0 : 0 ≤ lam := by
    have := mul_nonneg hb hk
    linarith
  set c : ℝ := D.b * (2 * kap D * M) with hc
  have hc0 : 0 ≤ c := mul_nonneg hb (mul_nonneg (mul_nonneg zero_le_two hk) hM)
  set E : ℝ := C ^ Fintype.card g.X * Real.exp (lam * n) with hE
  have hE0 : 0 ≤ E := mul_nonneg (pow_nonneg hC _) (Real.exp_pos _).le
  refine ⟨M * (2 * (1 + 2 * c)) * ((1 + 2 * n * M) * 3) * E, fun φ hφ hbd u hu z => ?_⟩
  obtain ⟨had, ha, ha'⟩ := amp_bound F B hu hFt hb z
  have hs := fun x => sA_bound F B hu x z
  set N := sqN z with hN
  have hN0 : 0 ≤ N := sqN_nonneg z
  set X : ℝ := Real.exp (D.b * (kap D * N)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set a₁ : ℝ := M * (2 + c * N) * X with ha₁
  set b₁ : ℝ := 2 * M * (1 + N) with hb₁
  have hMX : 0 ≤ M * X := mul_nonneg hM hX0.le
  have hcN : 0 ≤ c * N := mul_nonneg hc0 hN0
  have hA1 : |ampA D V e Ft u z| ≤ a₁ := by
    refine ha.trans ?_
    have : M * (1 + c * N) * X ≤ M * (2 + c * N) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM) hX0.le
    exact this
  have hA2 : ‖fderiv ℝ (fun v => ampA D V e Ft v z) u‖ ≤ a₁ := by
    refine ha'.trans_eq ?_
    rw [ha₁]
    ring
  have hprod := hasFDerivAt_product hφ had.hasFDerivAt fun x => (hs x).1.hasFDerivAt
  have hbound := norm_product_le hC hlam0 hbd hA1 hA2 (s := fun x => sA D V e u z x)
    (q := fun x => ‖euclidSite z x‖^2/4 - 1) (b₁ := b₁)
    (s' := fun x => fderiv ℝ (fun v => sA D V e v z x) u)
    (fun x => (hs x).2.1) fun x => (hs x).2.2
  have hq : ∑ x, (‖euclidSite z x‖^2/4 - 1) = N/4 - n := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rfl
  rw [hq] at hbound
  have ha0 : 0 ≤ a₁ := (abs_nonneg _).trans hA1
  have hb0 : 0 ≤ n * b₁ :=
    mul_nonneg hn0 (mul_nonneg (mul_nonneg zero_le_two hM) (by linarith))
  have hkey : a₁ * (1 + n * b₁) * (C ^ Fintype.card g.X * Real.exp (-(lam * (N/4 - n)))) ≤
      M * (2 * (1 + 2 * c)) * ((1 + 2 * n * M) * 3) * E * Real.exp (-N) := by
    have hexp : X * Real.exp (-(lam * (N/4 - n))) =
        Real.exp (lam * n) * (Real.exp (-N) * (Real.exp (-(N/2)) * Real.exp (-(N/2)))) := by
      rw [hX]
      simp only [← Real.exp_add]
      congr 1
      rw [hlam]
      ring
    have h1 : (2 + c * N) * Real.exp (-(N/2)) ≤ 2 * (1 + 2 * c) := by
      have h := one_add_mul_le_exp hc0 hN0
      have h' : 2 + c * N ≤ 2 * (1 + 2 * c) * Real.exp (N/2) := by linarith
      refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h2 : (1 + n * b₁) * Real.exp (-(N/2)) ≤ (1 + 2 * n * M) * 3 := by
      have h := one_add_mul_le_exp zero_le_one hN0
      rw [one_mul, mul_one] at h
      have h' : 1 + n * b₁ ≤ (1 + 2 * n * M) * 3 * Real.exp (N/2) := by
        have h3 : 1 + n * b₁ ≤ (1 + 2 * n * M) * (1 + N) := by
          have : n * b₁ = 2 * n * M * (1 + N) := by rw [hb₁]; ring
          rw [this]
          nlinarith
        refine h3.trans ?_
        rw [mul_assoc (1 + 2 * n * M)]
        have h2n : (1 : ℝ) + 2 = 3 := by norm_num
        rw [h2n] at h
        exact mul_le_mul_of_nonneg_left h
          (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hn0) hM))
      refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h3 := mul_le_mul h1 h2 (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (by positivity)
    have h4 : 0 ≤ M * E * Real.exp (-N) := mul_nonneg (mul_nonneg hM hE0) (Real.exp_pos _).le
    calc a₁ * (1 + n * b₁) * (C ^ Fintype.card g.X * Real.exp (-(lam * (N/4 - n))))
        = M * (2 + c * N) * (1 + n * b₁) * C ^ Fintype.card g.X *
            (X * Real.exp (-(lam * (N/4 - n)))) := by rw [ha₁]; ring
      _ = M * E * Real.exp (-N) * ((2 + c * N) * Real.exp (-(N/2)) *
            ((1 + n * b₁) * Real.exp (-(N/2)))) := by rw [hexp, hE]; ring
      _ ≤ M * E * Real.exp (-N) * (2 * (1 + 2 * c) * ((1 + 2 * n * M) * 3)) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  refine ⟨hprod, hbound.1.trans (le_trans ?_ hkey), hbound.2.trans hkey⟩
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (pow_nonneg hC _) (Real.exp_pos _).le)
  exact le_mul_of_one_le_right ha0 (by linarith)

private theorem tendsto_derivA {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (h : ∀ t, Tendsto (fun m => φ m t) atTop (𝓝 (ψ t)) ∧
      Tendsto (fun m => deriv (φ m) t) atTop (𝓝 (deriv ψ t)))
    (u : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) :
    Tendsto (fun m => derivA D V e Ft (φ m) u z) atTop (𝓝 (derivA D V e Ft ψ u z)) := by
  unfold derivA productDerivative
  refine Tendsto.add ?_ ((tendsto_finsetProd _ fun x _ => (h _).1).smul_const _)
  refine Tendsto.const_smul (tendsto_finsetSum _ fun x _ => ?_) _
  exact (tendsto_finsetProd _ fun y _ => (h _).1).smul ((h _).2.smul_const _)

/-- The integrals with smooth walls and their derivatives at the field converge to those of the
hard walls. -/
theorem tendsto_mass (F : Facts D V e)
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    (h0 : ∀ ζ ∈ cutRange D, GoodPair D V e (coarseA V) ζ) :
    Tendsto (fun m => massA D V e Ft m (coarseA V)) atTop (𝓝 (massL D V e Ft (coarseA V))) ∧
      ∃ (m₀ : ℕ) (L : ℕ → (g.Y → Amb (d+1)) →L[ℝ] ℝ) (Ll : (g.Y → Amb (d+1)) →L[ℝ] ℝ),
        (∀ m ≥ m₀, HasFDerivAt (massA D V e Ft m) (L m) (coarseA V)) ∧
        HasFDerivAt (massL D V e Ft) Ll (coarseA V) ∧ Tendsto L atTop (𝓝 Ll) := by
  obtain ⟨r, M, hr, B⟩ := exists_bounds F hFt h0
  have hb := F.b_pos.le
  have hlam : 0 ≤ 4 * (D.b * kap D + 2) := by
    have := mul_nonneg hb (kap_nonneg (D := D))
    linarith
  obtain ⟨C, m₀, hC, hm₀, hsite⟩ :=
    siteFactor_bound F.valid D.penCut D.wallCut D.b hb _ hlam
  have htend := fun t => siteFactor_tendsto F.valid D.penCut D.wallCut D.b t
  have hlimb : ∀ t, |siteLimit D.tests D.penCut D.b t| ≤
        C * Real.exp (-(4 * (D.b * kap D + 2) * t)) ∧
      |deriv (siteLimit D.tests D.penCut D.b) t| ≤
        C * Real.exp (-(4 * (D.b * kap D + 2) * t)) := by
    intro t
    constructor
    · exact le_of_tendsto (htend t).1.abs
        (eventually_atTop.2 ⟨m₀, fun m hm => (hsite m hm t).1⟩)
    · exact le_of_tendsto (htend t).2.abs
        (eventually_atTop.2 ⟨m₀, fun m hm => (hsite m hm t).2⟩)
  obtain ⟨K, hK⟩ := dominate F hFt B hC
  have hfac := fun m (hm : m₀ ≤ m) => hK (siteFactor D.tests D.penCut D.wallCut D.b m)
    ((siteFactor_contDiff F.valid D.penCut D.wallCut D.b (hm₀.trans hm)).differentiable
      one_ne_zero) (hsite m hm)
  have hlimit := hK (siteLimit D.tests D.penCut D.b)
    ((siteLimit_contDiff F.valid D.penCut D.b).differentiable one_ne_zero) hlimb
  have hsub : ball (coarseA V) r ⊆ closedBall (coarseA V) r := ball_subset_closedBall
  have hmain := tendsto_integral_and_derivative (μ := (volume : Measure (EuclidCoords g.X d)))
    (G := fun m u z => gA D V e Ft m u z) (Gl := fun u z => gL D V e Ft u z)
    (D := fun m u z => derivA D V e Ft (siteFactor D.tests D.penCut D.wallCut D.b m) u z)
    (Dl := fun u z => derivA D V e Ft (siteLimit D.tests D.penCut D.b) u z)
    (u₀ := coarseA V) hr (bound := fun z => K * Real.exp (-sqN z))
    (integrable_exp_sqN.const_mul K) (m₀ := m₀)
    (fun m hm u hu => (continuous_gA F hFt (B.good u (hsub hu))
      (hm₀.trans hm)).aestronglyMeasurable)
    (fun u hu => (continuous_gL F hFt (B.good u (hsub hu))).aestronglyMeasurable)
    (fun m hm u hu z => (hfac m hm u (hsub hu) z).1)
    (fun u hu z => (hlimit u (hsub hu) z).1)
    (fun m hm u hu z => (hfac m hm u (hsub hu) z).2)
    (fun u hu z => (hlimit u (hsub hu) z).2)
    (fun z => tendsto_const_nhds.mul (tendsto_finsetProd _ fun x _ => (htend _).1))
    (fun z => tendsto_derivA htend _ z)
  exact ⟨hmain.1, m₀, hmain.2⟩

end

end SigmaModel.GradNormalizedWallLimit
