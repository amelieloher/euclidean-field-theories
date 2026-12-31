module

public import SigmaModel.Statements.Del.Balls
import SigmaModel.Proofs.Del.MicroscopicBalls.Chain

/-!
# `DelMicroscopicBalls.proof` (l.del.balls without jumps, microscopically; P2:L3915–3944)

A joining path is followed by averages of the function over product balls of a fixed radius `r`
in the patch, with the exterior of the pair. Two consecutive averages differ by at most
`e^{β(M + 5 eps)}` times the Dirichlet integral over the whole fibre, where `M` is the larger
endpoint energy. The factor `e^{β M}` is removed by the marginal at the higher endpoint, and the
two end differences by the marginals at both ends. No representative path or partition of the
pair measure into cells is needed, and no path is chosen measurably.
-/

public section

namespace SigmaModel.DelMicroscopicBalls

open Compact Del Grad MeasureTheory Set
open scoped ENNReal

private theorem card_patch_le {R : ℕ} (o : Site R R) (radius : ℕ) :
    (Compact.ball o radius).card ≤ (2 * radius + 1) ^ 2 := by
  unfold Compact.ball square
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_range, pow_two]

/-- Integration of a pointwise bound by a sum of one function at both ends. -/
private theorem lintegral_le_of_marginals {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {pair : Measure (X × X)} (hfst : pair.map Prod.fst ≤ μ)
    (hsnd : pair.map Prod.snd ≤ μ) {F : X × X → ℝ} {Φ : X → ℝ} {k B : ℝ} (hk : 0 ≤ k)
    (hΦm : Measurable Φ) (hΦi : Integrable Φ μ) (hΦ0 : ∀ q, 0 ≤ Φ q)
    (hF : ∀ᵐ z ∂pair, F z ≤ k * (Φ z.1 + Φ z.2)) (hB : k * (2 * ∫ q, Φ q ∂μ) ≤ B) :
    ∫⁻ z, ENNReal.ofReal (F z) ∂pair ≤ ENNReal.ofReal B := by
  have hmarg : ∀ π : X × X → X, Measurable π → pair.map π ≤ μ →
      ∫⁻ z, ENNReal.ofReal (Φ (π z)) ∂pair ≤ ENNReal.ofReal (∫ q, Φ q ∂μ) := by
    intro π hπ hle
    rw [ofReal_integral_eq_lintegral_ofReal hΦi (ae_of_all _ hΦ0),
      ← lintegral_map hΦm.ennreal_ofReal hπ]
    exact lintegral_mono' hle le_rfl
  have hm1 : Measurable (fun z : X × X => ENNReal.ofReal (Φ z.1)) :=
    (hΦm.comp measurable_fst).ennreal_ofReal
  have h0 : 0 ≤ ∫ q, Φ q ∂μ := integral_nonneg hΦ0
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal k *
          (ENNReal.ofReal (Φ z.1) + ENNReal.ofReal (Φ z.2)) ∂pair := by
        refine lintegral_mono_ae ?_
        filter_upwards [hF] with z hz
        rw [← ENNReal.ofReal_add (hΦ0 _) (hΦ0 _), ← ENNReal.ofReal_mul hk]
        exact ENNReal.ofReal_le_ofReal hz
    _ ≤ ENNReal.ofReal k *
          (ENNReal.ofReal (∫ q, Φ q ∂μ) + ENNReal.ofReal (∫ q, Φ q ∂μ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
        exact mul_le_mul_right (add_le_add (hmarg _ measurable_fst hfst)
          (hmarg _ measurable_snd hsnd)) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_mul hk, ← two_mul]
        exact ENNReal.ofReal_le_ofReal hB

/-- The real form of the estimate, for one real function. -/
private theorem real_bound (eps length : ℝ) (radius : ℕ) (heps : 0 < eps)
    (hlength : 0 ≤ length) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (β : ℝ), 0 ≤ β → ∀ (o : Site R R)
      (pair : Measure (Spins R 3 × Spins R 3)),
      pair.map Prod.fst ≤ torusLaw β R R 3 → pair.map Prod.snd ≤ torusLaw β R R 3 →
      (∀ᵐ z ∂pair, JoinPath Finset.univ (Compact.ball o radius) z.1 z.2 length
        (max (energy z.1) (energy z.2) + 4 * eps)) →
      ∀ g : Spins R 3 → ℝ, Smooth g →
      ∫⁻ z, ENNReal.ofReal ((g z.1 - g z.2) ^ 2) ∂pair ≤
        ENNReal.ofReal (B * Real.exp (7 * eps * β)) *
          ∫⁻ q, ENNReal.ofReal (siteSum (Compact.ball o radius) g q) ∂torusLaw β R R 3 := by
  classical
  set N := (2 * radius + 1) ^ 2 with hN
  have hN0 : (0 : ℝ) < N := by
    rw [hN]
    positivity
  set r := min (1 / 30 : ℝ) (eps / (160 * N)) with hrdef
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hrN : 160 * N * r ≤ eps := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 160 * N by positivity)).1
      (min_le_right (1 / 30 : ℝ) (eps / (160 * N)))
    rw [← hrdef] at h
    linarith
  obtain ⟨A, hA, hest⟩ := ball_estimates N r hr (min_le_left _ _)
  obtain ⟨T, -, hT, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set (Sph 3))) hr
  set n := hT.toFinset.card + 1 with hn
  set K := ⌈length / r⌉₊ + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos _
  have hstep : length / K ≤ r := by
    rw [div_le_iff₀ (by exact_mod_cast hKpos)]
    have h := Nat.le_ceil (length / r)
    rw [div_le_iff₀ hr] at h
    have : (⌈length / r⌉₊ : ℝ) ≤ K := by exact_mod_cast Nat.le_succ _
    nlinarith [mul_le_mul_of_nonneg_right this hr.le]
  refine ⟨2 * (K + 4) * ((n : ℝ) ^ N * A + (K + 2) * A) + 1, by positivity,
    fun R _ β hβ o pair hfst hsnd hjoin g hg => ?_⟩
  set P := Compact.ball o radius with hPdef
  have hP : P.card ≤ N := card_patch_le o radius
  have hsmall : 96 * P.card * r ≤ eps := by
    have hPN : (P.card : ℝ) ≤ N := by exact_mod_cast hP
    nlinarith [mul_le_mul_of_nonneg_right hPN hr.le, mul_nonneg hN0.le hr.le]
  have : IsFiniteMeasure (torusLaw β R R 3) := by
    unfold torusLaw
    infer_instance
  set D := ∫ q, siteSum P g q ∂torusLaw β R R 3 with hD
  have hD0 : 0 ≤ D := integral_nonneg (siteSum_nonneg P g)
  set net : Finset (Config P 3) := Fintype.piFinset fun _ : P => hT.toFinset with hnet
  have hnetcard : (net.card : ℝ) ≤ (n : ℝ) ^ N := by
    have h : net.card ≤ n ^ N := by
      rw [hnet, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hP)
    exact_mod_cast h
  have hmem : ∀ p : Config P 3, ∃ a ∈ net, dist p a < r := by
    intro p
    have h : ∀ i, ∃ y ∈ T, p i ∈ Metric.ball y r := fun i => by
      simpa only [mem_iUnion, exists_prop] using hcov (mem_univ (p i))
    choose a ha ha' using h
    exact ⟨a, Fintype.mem_piFinset.2 fun i => hT.mem_toFinset.2 (ha i),
      (dist_pi_lt_iff hr).2 fun i => ha' i⟩
  set Q := (K + 2 : ℝ) * A * Real.exp (5 * eps * β) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Φ : Spins R 3 → ℝ := fun q => (∑ a ∈ net, endTerm P g r a q) + Q * weighted P g β q
    with hΦ
  have hΦ0 : ∀ q, 0 ≤ Φ q := fun q =>
    add_nonneg (Finset.sum_nonneg fun a _ => endTerm_nonneg P g r a q)
      (mul_nonneg hQ0 (weighted_nonneg P g β q))
  have hWi : Integrable (weighted P g β) (torusLaw β R R 3) :=
    integrable_of_cont (continuous_weighted P β hg)
  have hHi : Integrable (fun q => ∑ a ∈ net, endTerm P g r a q) (torusLaw β R R 3) :=
    integrable_finsetSum _ fun a _ => integrable_endTerm P hg r a _
  have hΦi : Integrable Φ (torusLaw β R R 3) := hHi.add (hWi.const_mul _)
  have hΦm : Measurable Φ :=
    (Finset.measurable_sum _ fun a _ => measurable_endTerm P hg r a).add
      ((continuous_weighted P β hg).measurable.const_mul _)
  have hpoint : ∀ᵐ z ∂pair, (g z.1 - g z.2) ^ 2 ≤ (K + 4) * (Φ z.1 + Φ z.2) := by
    filter_upwards [hjoin] with z hz
    exact sq_sub_le_of_joinPath P β hg hβ hr hsmall hA
      (fun e v v' h => (hest R P hP g hg e).2 v v' h) hlength hKpos hstep net hmem hz
  have hΦint : ∫ q, Φ q ∂torusLaw β R R 3 ≤
      (((n : ℝ) ^ N * A + (K + 2) * A) * Real.exp (7 * eps * β)) * D := by
    have h2 : Real.exp (2 * eps * β) ≤ Real.exp (7 * eps * β) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg heps.le hβ])
    have h5 : Real.exp (5 * eps * β) ≤ Real.exp (7 * eps * β) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg heps.le hβ])
    have hHs : ∑ a ∈ net, ∫ q, endTerm P g r a q ∂torusLaw β R R 3 ≤
        (n : ℝ) ^ N * (Real.exp (7 * eps * β) * A * D) := by
      refine (Finset.sum_le_sum (g := fun _ => Real.exp (7 * eps * β) * A * D)
        fun a _ => ?_).trans ?_
      · refine (integral_endTerm_le P β hg hβ hr hsmall hA a
          (fun e => (hest R P hP g hg e).1 a)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hA) hD0
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hnetcard (by positivity)
    have hQD : Q * D ≤ (K + 2) * A * Real.exp (7 * eps * β) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) hD0
    obtain ⟨c, -, hlaw⟩ := exists_integral_torusLaw (R := R) β
    have hW : ∫ q, weighted P g β q ∂torusLaw β R R 3 = D :=
      (integral_weighted_and_fibre P β hg hlaw).1
    rw [hΦ, integral_add hHi (hWi.const_mul _),
      integral_finsetSum _ fun a _ => integrable_endTerm P hg r a _, integral_const_mul, hW]
    linear_combination hHs + hQD
  have hDl : ∫⁻ q, ENNReal.ofReal (siteSum P g q) ∂torusLaw β R R 3 = ENNReal.ofReal D :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_of_cont (hg.continuous_siteSum P))
      (ae_of_all _ (siteSum_nonneg P g))).symm
  rw [hDl, ← ENNReal.ofReal_mul (by positivity)]
  refine lintegral_le_of_marginals hfst hsnd (by positivity) hΦm hΦi hΦ0 hpoint ?_
  have h := mul_le_mul_of_nonneg_left hΦint (show (0 : ℝ) ≤ 2 * (K + 4) by positivity)
  have h1 : 0 ≤ Real.exp (7 * eps * β) * D := mul_nonneg (Real.exp_nonneg _) hD0
  linear_combination h + h1

end SigmaModel.DelMicroscopicBalls

namespace SigmaModel

open Compact Del Grad MeasureTheory DelMicroscopicBalls
open scoped ENNReal

theorem DelMicroscopicBalls.proof : DelMicroscopicBalls.Stmt := by
  intro eps length radius heps hlength
  obtain ⟨B, hB, h⟩ := real_bound eps length radius heps hlength
  refine ⟨B, hB, fun R _ _ β hβ o pair => ?_⟩
  intro μ P hfst hsnd hS f _ hf
  obtain ⟨S, -, hae, hjoin⟩ := hS
  have hj : ∀ᵐ z ∂pair, JoinPath Finset.univ (Compact.ball o radius) z.1 z.2 length
      (max (energy z.1) (energy z.2) + 4 * eps) := by
    filter_upwards [hae] with z hz
    exact hjoin z hz
  have hsmooth : ∀ L : ℂ →L[ℝ] ℝ, Smooth (fun q => L (f q)) := by
    intro L
    have he : normalizedExtension (fun q => L (f q)) = L ∘ normalizedExtension f := by
      funext v
      unfold normalizedExtension
      simp only [Function.comp_apply]
      split_ifs <;> simp
    unfold Smooth
    rw [he]
    exact L.contDiff.comp_contDiffOn hf
  have hsre : Smooth (fun q => (f q).re) := hsmooth Complex.reCLM
  have hsim : Smooth (fun q => (f q).im) := hsmooth Complex.imCLM
  have h1 := h R β (by linarith) o pair hfst hsnd hj _ hsre
  have h2 := h R β (by linarith) o pair hfst hsnd hj _ hsim
  have hre := hsre.continuous
  have hl : pairCost f pair = (∫⁻ z, ENNReal.ofReal (((f z.1).re - (f z.2).re) ^ 2) ∂pair) +
      ∫⁻ z, ENNReal.ofReal (((f z.1).im - (f z.2).im) ^ 2) ∂pair := by
    have hm : Measurable (fun z : Spins R 3 × Spins R 3 =>
        ENNReal.ofReal (((f z.1).re - (f z.2).re) ^ 2)) :=
      (((hre.comp continuous_fst).sub (hre.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    rw [pairCost, ← lintegral_add_left hm]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring_nf
  have hr : ∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂μ =
      (∫⁻ q, ENNReal.ofReal (siteSum P (fun q => (f q).re) q) ∂μ) +
        ∫⁻ q, ENNReal.ofReal (siteSum P (fun q => (f q).im) q) ∂μ := by
    have hm : Measurable (fun q => ENNReal.ofReal (siteSum P (fun q => (f q).re) q)) :=
      (hsre.continuous_siteSum P).measurable.ennreal_ofReal
    rw [← lintegral_add_left hm]
    refine lintegral_congr fun q => ?_
    rw [← ENNReal.ofReal_add (siteSum_nonneg _ _ _) (siteSum_nonneg _ _ _)]
    simp only [siteSum, complexSiteSq, Finset.sum_add_distrib]
  rw [hl, hr, mul_add]
  exact add_le_add h1 h2

end SigmaModel
