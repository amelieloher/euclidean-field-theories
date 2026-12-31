module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.InfBounds.Momenta

/-!
# Infinite-volume response bounds (Lemma 13.7, paper lines 4681 and 4709)

Take limits at fixed response lengths and levels. The finite-volume estimates
already use the Gibbs spin law, and the same law is used in the convergence
hypothesis.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem toReal_le_of_le_ofReal {a : ℝ≥0∞} {r : ℝ}
    (hr : 0 ≤ r) (h : a ≤ ENNReal.ofReal r) : a.toReal ≤ r := by
  simpa only [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem sq_mul_le_sq_mul {c C : ℝ} (hc : 0 ≤ c) (hle : c ≤ C) (x : ℝ) :
    (c * x) ^ 2 ≤ (C * x) ^ 2 := by
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hle 2) (sq_nonneg _)

private theorem eventual_one_le : ∀ᶠ M : ℕ in atTop, 1 ≤ M := eventually_ge_atTop 1

/-- Lemma 13.7, the bounds at the critical mass, from the torus estimates and response limits. -/
public theorem infiniteVolumePartBounds_of
    (h1 : InfiniteVolume.partLimits.Stmt) (h2 : ResponseComparison.Stmt)
    (h3 : ResponseUpToWavelength.Stmt) (h4 : ShortWaves.Stmt)
    (h5 : ResponseAllMomenta.Stmt) (h6 : ResponseFamily.ExistsUnique.Stmt)
    (_h7 : TunedMass.Stmt) (_h8 : TorusLangevinExists.Stmt)
    (_h9 : ChainConsistency.Stmt) (_h10 : ChainDomination.Stmt) :
    InfiniteVolume.partBounds.Stmt := by
  unfold InfiniteVolume.partBounds.Stmt TunedSetup.Eventually
  unfold InfiniteVolume.partLimits.Stmt ResponseComparison.Stmt ResponseUpToWavelength.Stmt
    ShortWaves.Stmt ResponseAllMomenta.Stmt at *
  filter_upwards [h1, h2, h3, h4, h5] with kap h1 h2 h3 h4 h5
  filter_upwards [h1, h2, h3, h4, h5, eventually_ge_atTop 2] with b h1 h2 h3 h4 h5 hb
  intro hb₀ hodd
  filter_upwards [h1 hb₀ hodd, h2 hb₀ hodd, h3 hb₀ hodd, h4 hb₀ hodd, h5 hb₀ hodd] with θ h1 h2 h3 h4 h5
  intro Q hQ hratio
  filter_upwards [h1 Q hQ hratio, h2 Q hQ hratio, h3 Q hQ hratio, h4 Q hQ hratio, h5 Q hQ hratio]
    with Cbar h1 h2 h3 h4 h5
  filter_upwards [h1, h2, h3, h4, h5] with K' h1 h2 h3 h4 h5
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', hb₀, hQ⟩
  obtain ⟨C₂, hC₂, h2⟩ := h2
  obtain ⟨C₃, hC₃, h3⟩ := h3
  obtain ⟨C₄, hC₄, h4⟩ := h4
  obtain ⟨C₅, hC₅, h5⟩ := h5
  let C := max (max C₂ C₃) (max C₄ C₅)
  have hc₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc₃ : C₃ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc₄ : C₄ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₅ : C₅ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC₂.trans_le hc₂, ?_⟩
  filter_upwards [h1, h2, h3, h4, h5, eventually_mem_nhdsWithin] with g h1 h2 h3 h4 h5 hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ
  obtain ⟨hlim, _, _, hcont, _, _, _⟩ := h1 T Ω P ξ φ hφ
  have hfamily (M : ℕ) (k : TorusSite (D.side M)) :
      ∃ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G :=
    (h6 (D.side M) (T.lam M) g hg₀ k).2.2.1
  choose A Z G hf using hfamily
  let w (ks : ∀ M, TorusSite (D.side M)) (R : ℝ) (M : ℕ) :=
    sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave (ks M)) (Z M (ks M) R))
  let a (ks : ∀ M, TorusSite (D.side M)) (R : ℝ) (M : ℕ) :=
    responseCoeff (T.gibbs M) (wave (ks M)) (Z M (ks M) R)
  have limits {q : Fin 4 → ℝ} (hq : q ∈ brillouinZone) {ks : ∀ M, TorusSite (D.side M)}
      (hk : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 q)) {R : ℝ} (hR : 0 < R) :
      Tendsto (a ks R) atTop (𝓝 (alphaSymbol φ P R q)) ∧
        Tendsto (fun M => (w ks R M).toReal) atTop (𝓝 (responseSqNormZ4 φ P R q)) :=
    (hlim q hq ks hk R hR).2.2
      (fun M => A M (ks M)) (fun M => Z M (ks M)) (fun M => G M (ks M))
      (fun M _ => hf M (ks M))
  intro p hp
  obtain ⟨ks, hk, hω⟩ := InfBounds.momentum_approximation D hb hp
  refine ⟨?_, ?_, ?_⟩
  · intro R R' hR' hRR'
    have hR := hR'.trans_le hRR'
    obtain ⟨ha, hw⟩ := limits hp hk hR
    obtain ⟨ha', hw'⟩ := limits hp hk hR'
    have htor (M : ℕ) (hM : 1 ≤ M) (r r' : ℝ) (hr' : 0 < r') (hrr' : r' ≤ r) :=
      h2 T M hM (ks M) (A M (ks M)) (Z M (ks M)) (G M (ks M)) (hf M (ks M)) r r' hr' hrr'
    have hfin (M : ℕ) (hM : 1 ≤ M) : w ks R' M ≠ ∞ :=
      ne_of_lt ((htor M hM R' R' hR' le_rfl).1.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨le_of_tendsto hw ?_, le_of_tendsto_of_tendsto hw (hw'.const_mul _) ?_,
      le_of_tendsto_of_tendsto ha' ha ?_,
      le_of_tendsto_of_tendsto (ha.sub ha') ((hw'.const_mul _).div_const _) ?_,
      ge_of_tendsto ha ?_, le_of_tendsto (ha.sub_const 1) ?_⟩
    · filter_upwards [eventual_one_le] with M hM
      have h := toReal_le_of_le_ofReal (sq_nonneg _) (htor M hM R R' hR' hRR').1
      exact h.trans (by
        rw [mul_assoc, mul_assoc]
        exact sq_mul_le_sq_mul hC₂.le hc₂ _)
    · filter_upwards [eventual_one_le] with M hM
      have hfin' : ENNReal.ofReal ((R / R') ^ 4) * w ks R' M ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin M hM)
      have h : w ks R M ≤ ENNReal.ofReal ((R / R') ^ 4) * w ks R' M :=
        (htor M hM R R' hR' hRR').2.1
      simpa only [ENNReal.toReal_ofReal_mul _ _ (pow_nonneg (div_nonneg hR.le hR'.le) _)] using
        ENNReal.toReal_mono hfin' h
    · exact eventual_one_le.mono fun M hM => (htor M hM R R' hR' hRR').2.2.2.1
    · exact eventual_one_le.mono fun M hM => (htor M hM R R' hR' hRR').2.2.2.2.1
    · exact eventual_one_le.mono fun M hM => (htor M hM R R' hR' hRR').2.2.2.2.2.1
    · filter_upwards [eventual_one_le] with M hM
      exact (htor M hM R R' hR' hRR').2.2.2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _)) (sq_nonneg _))
  · intro m R hR
    have hR₀ : 0 < R := (show 0 < D.ell m by unfold TunedSetup.ell; positivity).trans_le hR.1
    obtain ⟨ha, hw⟩ := limits hp hk hR₀
    obtain ⟨M₀, hM₀⟩ := h5 T m
    constructor
    · refine le_of_tendsto_of_tendsto hw
        ((((T.tendsto_coup m).const_mul C).mul_const R).pow 2) ?_
      filter_upwards [eventual_one_le, eventually_ge_atTop M₀] with M hM hM'
      have h := hM₀ M hM' hM (ks M) (A M (ks M)) (Z M (ks M)) (G M (ks M)) (hf M (ks M)) R hR
      exact (toReal_le_of_le_ofReal (sq_nonneg _) h).trans (by
        rw [mul_assoc, mul_assoc]
        exact sq_mul_le_sq_mul hC₅.le hc₅ _)
    · intro hpω
      refine le_of_tendsto ha ?_
      filter_upwards [eventual_one_le, eventually_ge_atTop m, hω] with M hM hmM hωM
      have hkω : omegaSymbol (torusMomentum (ks M)) ≤ (D.ell m ^ 2)⁻¹ := by
        rw [InfBounds.omega_torusMomentum_eq]
        exact hωM.trans hpω
      have h := h3 T M hM m hmM (ks M) hkω
        (A M (ks M)) (Z M (ks M)) (G M (ks M)) (hf M (ks M))
      exact ((h.2.1 R hR).2).trans (add_le_add_right (mul_le_mul_of_nonneg_right hc₃ hg₀.le) 1)
  · intro hp₀ m hm
    let i := momentumLevel D.b (euclidNorm p)
    let f := (D.b : ℝ) ^ (-(D.kap * ((m : ℝ) - i) / 2))
    have hℓ : 0 < D.ell m := by unfold TunedSetup.ell; positivity
    apply InfBounds.bound_at_momentumLevel hb (hcont _ hℓ).2.2 hp hp₀ (rfl : _ = i)
    intro q hq hi hprev
    obtain ⟨js, hj, _⟩ := InfBounds.momentum_approximation D hb hq
    have hjlevel := InfBounds.eventually_momentumLevel hb hj hi hprev
    have hlimq := (limits hq hj hℓ).2
    obtain ⟨M₀, hM₀⟩ := h4 T m
    refine le_of_tendsto_of_tendsto hlimq
      (((((T.tendsto_coup i).const_mul C).mul_const f).mul_const (D.ell m)).pow 2) ?_
    filter_upwards [eventual_one_le, eventually_ge_atTop M₀, hjlevel] with M hM hM' hjM
    have h := hM₀ M hM' hM (js M) hjM.1
    dsimp only at h
    rw [hjM.2] at h
    have hsq := h hm (A M (js M)) (Z M (js M)) (G M (js M)) (hf M (js M))
    exact (toReal_le_of_le_ofReal (sq_nonneg _) hsq).trans (by
      change (C₄ * T.coup M i * f * D.ell m) ^ 2 ≤ _
      simp only [mul_assoc]
      exact sq_mul_le_sq_mul hC₄.le hc₄ _)

end Phi44.Proofs
