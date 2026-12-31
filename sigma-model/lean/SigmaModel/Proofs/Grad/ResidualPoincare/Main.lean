module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ResidualPoincare.Limit

/-!
# GradResidualPoincare: the compact residual Poincare inequality (P2:L3592–3602)

`GradResidualPoincare.proof_of` derives the statement from `GradNormalizedWallLimit`. The
smoothed coordinate laws satisfy `EuclidPoincare`, and the wall limit identifies the limit of
their images with the compact residual law.
-/

public section

namespace SigmaModel.GradResidualPoincare

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff MeasureTheory Filter Set
open scoped Topology

/-- With a positive normalizer the compact residual law is a probability measure, and its spins
are within twice the wall radius of the centres. -/
theorem compactResidual_support {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (hσ : 0 < D.tests.σ)
    (hZ : ∀ q ∈ chart D.tests.τ, 0 ≤ D.Z (q, V))
    (hpos : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) :
    IsProbabilityMeasure (compactResidual D V) ∧
      ∀ᵐ q ∂compactResidual D V, ∀ x, residualChord q (D.centres V) x < 2 * D.tests.σ := by
  set ν : Measure (Config g.X (d+1)) :=
    (productUnif g.X (d+1)).restrict (chart D.tests.τ) with hν
  set f : Config g.X (d+1) → ℝ := fun q =>
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V with hf
  set c : ℝ := g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V with hc
  have hfc : ∫ q, f q ∂ν = c := rfl
  have hfi : Integrable f ν := Integrable.of_integral_ne_zero (hfc.symm ▸ hpos.ne')
  have hres : compactResidual D V = ν.withDensity fun q => ENNReal.ofReal (f q / c) := rfl
  have hmem : ∀ᵐ q ∂ν, q ∈ chart D.tests.τ :=
    ae_restrict_mem (CompactLocalCentres.isOpen_chart _).measurableSet
  have hξ : ∀ r, 0 ≤ D.tests.ξ r := fun r => by
    unfold Tests.ξ
    split
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hf0 : 0 ≤ᵐ[ν] fun q => f q / c := by
    filter_upwards [hmem] with q hq
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hZ q hq))
      (Finset.prod_nonneg fun _ _ => hξ _)) hpos.le
  refine ⟨⟨?_⟩, ?_⟩
  · rw [hres, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hfi.div_const c) hf0, integral_div, hfc,
      div_self hpos.ne', ENNReal.ofReal_one]
  · rw [hres, ae_withDensity_iff' (hfi.div_const c).aemeasurable.ennreal_ofReal]
    refine ae_of_all _ fun q hq x => ?_
    have hfq : f q ≠ 0 := fun h => hq (by rw [h, zero_div, ENNReal.ofReal_zero])
    have hprod : (∏ x, D.tests.ξ (residualChord q (D.centres V) x)) ≠ 0 :=
      right_ne_zero_of_mul hfq
    have hx := Finset.prod_ne_zero_iff.mp hprod x (Finset.mem_univ x)
    unfold Tests.ξ at hx
    split at hx
    · next h =>
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      linarith
    · exact absurd rfl hx

end SigmaModel.GradResidualPoincare

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff MeasureTheory Filter Set
open SigmaModel.GradResidualPoincare
open scoped Topology

/-- `GradResidualPoincare` from the normalized wall limit. P2:L3592–3602. -/
theorem GradResidualPoincare.proof_of (wall : GradNormalizedWallLimit.Stmt) :
    GradResidualPoincare.Stmt := by
  intro d hd trunc γ hγ
  obtain ⟨K, hK, hspin⟩ := exists_spin_derivative (d := d) trunc
  refine ⟨K^2 / γ, by positivity, ?_⟩
  intro g D c₁ B₁ a₁ csp M' p Cc ac Ch ch vh M Ader j htr hin V hV E hE hc hz hconv hfac F hF
  have hinput := hin
  obtain ⟨-, -, hvalid, -, -, -, hbτ, -, hhist⟩ := hinput
  have hτ : 0 < D.tests.τ := hvalid.2.2.2.2.1
  have hτ1 : D.tests.τ < 1 := hvalid.2.2.2.2.2.1
  have hσ : 0 < D.tests.σ := hvalid.2.2.2.2.2.2.2.2.2.2.1
  have hb : 0 < D.b := lt_of_lt_of_le (by positivity) hbτ
  have hZ : ∀ q ∈ chart D.tests.τ, 0 ≤ D.Z (q, V) := fun q hq =>
    (hhist.2.2.1 (q, V) ⟨hq, fun e => (hV e).trans_le (by linarith)⟩).le
  obtain ⟨hprob, hsupp⟩ := compactResidual_support D V hσ hZ hfac
  -- the frames as isometries
  choose e he using fun x => (hE x).2.1
  have hT : ∀ x, ‖D.pred V x‖ = 1 := fun x => (hE x).1
  have hperp : ∀ x a, inner ℝ (D.pred V x) (e x a) = 0 := fun x a => by
    rw [← he]
    exact (hE x).2.2 a
  have hq : ∀ z : EuclidCoords g.X d,
      D.q V E z = siteSpins (D.pred V) e (cutSites trunc D.tests.τ z) := by
    intro z
    funext x
    change spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x)) =
      spinAt (D.pred V x) (e x) (cutCoord trunc D.tests.τ (euclidSite z x))
    rw [he x, htr]
  -- the predictions lie in the half chart
  have hpred : ∀ b : Bond g.fine, ‖D.pred V b.1 - D.pred V b.tip‖ < D.tests.τ / 2 := by
    have h0 : D.q V E 0 = D.pred V := by
      rw [hq]
      funext x
      have h1 : euclidSite (0 : EuclidCoords g.X d) x = 0 := rfl
      simp [siteSpins, cutSites, h1, cutCoord, spinAt]
    obtain ⟨hne, hch⟩ := h0 ▸ (hz 0).2
    intro b
    have hhat : ∀ x, hat (D.pred V x) = D.pred V x := fun x => by simp [hat, hT x]
    have h := hch b
    change ‖hat (D.pred V b.1) - hat (D.pred V b.tip)‖ < D.tests.τ / 2 at h
    rwa [hhat, hhat] at h
  have hchart : ∀ᵐ q ∂compactResidual D V, q ∈ chart (11 * D.tests.τ / 16) := by
    filter_upwards [hsupp] with q hq b
    have hnear : ∀ x, ‖(q x : Amb (d+1)) - D.pred V x‖ < D.tests.τ / 32 := fun x => by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1))
        (D.centres V x : Amb (d+1)) (D.pred V x)
      have h2 : ‖(q x : Amb (d+1)) - (D.centres V x : Amb (d+1))‖ < 2 * D.tests.σ := hq x
      linarith [hc x]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (q b.1 : Amb (d+1)) (D.pred V b.1)
      (q b.tip : Amb (d+1))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (D.pred V b.1) (D.pred V b.tip)
      (q b.tip : Amb (d+1))
    have h3 := hnear b.tip
    rw [norm_sub_rev] at h3
    change ‖(q b.1 : Amb (d+1)) - (q b.tip : Amb (d+1))‖ < _
    linarith [hnear b.1, hpred b]
  -- the wall limit at order zero
  obtain ⟨N₀, hN₀⟩ := hconv
  have hγ' : 0 < γ / (g.L : ℝ)^2 := (hN₀ N₀ le_rfl).1
  have hframe : D.localFrame V E V = E := by
    funext x u
    simp [ConditionalData.localFrame, transport, (hE x).2.2 u]
  have hlim : ∀ H : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ) →
      Tendsto (fun m => ∫ z, normalizedExtension H
          (siteSpins (D.pred V) e (cutSites trunc D.tests.τ z))
          ∂euclidLaw D.b (D.WM V E m)) atTop (𝓝 (∫ q, H q ∂compactResidual D V)) := by
    intro H hH
    have h := wall d hd g D c₁ B₁ a₁ csp M' p Cc ac Ch ch vh M Ader j hin V hV E hE hc hz
      ⟨_, N₀, hγ', hN₀⟩ hfac H hH 0 (by norm_num) Fin.elim0 Fin.elim0
    have hfam : ∀ m, D.family V E (some m) V = D.WM V E m := fun m => by
      change D.WM V (D.localFrame V E V) m = D.WM V E m
      rw [hframe]
    simp only [jet, iteratedFDeriv_zero_apply, CompactLocalCentres.normalizedExtension_coe,
      hframe, hfam, hq] at h
    exact h
  -- the inequality for real tests
  have key : ∀ F₀ : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F₀) (ambientChart (chart D.tests.τ)) →
      ∃ G S : Config g.X (d+1) → ℝ, Continuous G ∧ Continuous S ∧
        (∀ᵐ q ∂compactResidual D V, F₀ q = G q) ∧
        (∀ᵐ q ∂compactResidual D V, ∑ x, siteDerivativeSq F₀ q x = S q) ∧
        D.b * ((∫ q, G q ^ 2 ∂compactResidual D V) - (∫ q, G q ∂compactResidual D V) ^ 2) ≤
          K^2 / (γ / (g.L : ℝ)^2) * ∫ q, S q ∂compactResidual D V := by
    intro F₀ hF₀
    obtain ⟨G, hG, hGF⟩ := exists_chart_extension hτ F₀ hF₀
    refine ⟨G, fun q => ∑ x, siteDerivativeSq G q x, continuous_of_ambient G hG,
      continuous_of_ambient _ (contDiffOn_sum_siteDerivativeSq G hG), ?_, ?_, ?_⟩
    · filter_upwards [hchart] with q hq
      exact (hGF q hq).1.symm
    · filter_upwards [hchart] with q hq
      simp only [siteDerivativeSq, (hGF q hq).2]
    · exact poincare_of_limit trunc hτ hτ1 hb (D.pred V) e hT hperp
        (fun x z => hspin _ hτ hτ1 _ _ (hT x) (hperp x) z) (D.WM V E) ⟨N₀, hN₀⟩ _ hlim G hG
  -- real and imaginary parts
  have hpart : ∀ L : ℂ →L[ℝ] ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => L (F q)))
        (ambientChart (chart D.tests.τ)) := by
    intro L
    refine (L.contDiff.comp_contDiffOn hF).congr fun v _ => ?_
    unfold normalizedExtension
    by_cases h : ∀ x, v x ≠ 0
    · rw [dite_eq_left h, Function.comp_apply, dite_eq_left h]
    · rw [dite_eq_right h, Function.comp_apply, dite_eq_right h, map_zero]
  obtain ⟨G₁, S₁, hG₁, hS₁, hFG₁, hFS₁, h₁⟩ := key _ (hpart Complex.reCLM)
  obtain ⟨G₂, S₂, hG₂, hS₂, hFG₂, hFS₂, h₂⟩ := key _ (hpart Complex.imCLM)
  simp only [Complex.reCLM_apply] at hFG₁ hFS₁
  simp only [Complex.imCLM_apply] at hFG₂ hFS₂
  set μ := compactResidual D V with hμ
  have hint : ∀ f : Config g.X (d+1) → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hFint : Integrable F μ := by
    have hcont : Continuous (fun q => (G₁ q : ℂ) + (G₂ q : ℂ) * Complex.I) := by fun_prop
    refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr ?_
    filter_upwards [hFG₁, hFG₂] with q h1 h2
    rw [← h1, ← h2, Complex.re_add_im]
  have hre : (∫ q, F q ∂μ).re = ∫ q, G₁ q ∂μ :=
    (integral_re hFint).symm.trans (integral_congr_ae hFG₁)
  have him : (∫ q, F q ∂μ).im = ∫ q, G₂ q ∂μ :=
    (integral_im hFint).symm.trans (integral_congr_ae hFG₂)
  have hsq : ∀ G : Config g.X (d+1) → ℝ, Continuous G →
      ∫ q, (G q - ∫ q', G q' ∂μ)^2 ∂μ = (∫ q, G q ^ 2 ∂μ) - (∫ q, G q ∂μ)^2 := by
    intro G hG
    set a := ∫ q', G q' ∂μ with ha
    have h1 : Integrable (fun q => G q ^ 2) μ := hint _ (hG.pow 2)
    have h2 : Integrable (fun q => 2 * a * G q) μ := (hint _ hG).const_mul _
    have h3 : (fun q => (G q - a)^2) = fun q => G q ^ 2 - 2 * a * G q + a^2 := by
      funext q
      ring
    rw [h3, integral_add (f := fun q => G q ^ 2 - 2 * a * G q) (h1.sub h2) (integrable_const _),
      integral_sub h1 h2, integral_const_mul, integral_const, ← ha]
    simp only [probReal_univ, one_smul]
    ring
  have hvar : varL2 μ F = (∫ q, (G₁ q - ∫ q', G₁ q' ∂μ)^2 ∂μ) +
      ∫ q, (G₂ q - ∫ q', G₂ q' ∂μ)^2 ∂μ := by
    have h1 : Integrable (fun q => (G₁ q - ∫ q', G₁ q' ∂μ)^2) μ :=
      hint _ ((hG₁.sub continuous_const).pow 2)
    have h2 : Integrable (fun q => (G₂ q - ∫ q', G₂ q' ∂μ)^2) μ :=
      hint _ ((hG₂.sub continuous_const).pow 2)
    rw [varL2, ← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hFG₁, hFG₂] with q h1 h2
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, h1, h2]
    ring
  have hrhs : (∫ q, ∑ x, complexSiteSq F q x ∂μ) = (∫ q, S₁ q ∂μ) + ∫ q, S₂ q ∂μ := by
    rw [← integral_add (hint _ hS₁) (hint _ hS₂)]
    refine integral_congr_ae ?_
    filter_upwards [hFS₁, hFS₂] with q h1 h2
    simp only [complexSiteSq, Finset.sum_add_distrib, h1, h2]
  rw [hvar, hrhs, hsq G₁ hG₁, hsq G₂ hG₂]
  have hL : (g.L : ℝ) ≠ 0 := by
    intro h
    simp [h] at hγ'
  have hconst : K^2 / (γ / (g.L : ℝ)^2) = D.b * (K^2 / γ * (g.L : ℝ)^2 / D.b) := by
    field_simp
  rw [hconst, mul_assoc] at h₁ h₂
  have h₁' := le_of_mul_le_mul_left h₁ hb
  have h₂' := le_of_mul_le_mul_left h₂ hb
  rw [mul_add]
  exact add_le_add h₁' h₂'

end SigmaModel
