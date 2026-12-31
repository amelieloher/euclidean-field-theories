module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ResponseStep
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.MobilityExp.TorusBand

/-!
# The response at late levels, at `λ_c` (paper lines 4907–4914)

For a lag `k`, `n ≥ 2k`, `ℓ_n ≤ r ≤ ℓ_{n+1}`, `j = n − k`:
`g_j√(I₀ − ε) − C b^{-2κk} g_n ≤ ‖W_r(0)‖/r ≤ g_j√(I₀ + ε) + C b^{-2κk} g_n`.
On the tuned torus of depth `M` this is Theorem 12.9 (at `p = 0`, with `δ_i = Cg_i` from Theorem 12.10) read in `L²`
(`torus_triangle`) and Lemma 13.10 at the rate `σ = ℓ_j²r^{-2} ∈ [b^{-2k-2}, b^{-2k}]`; Lemma 13.7 passes it to `M → ∞`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44.Proofs.MobilityExpAux

private theorem torusMomentumBZ_zero (N : ℕ) : Phi44.torusMomentumBZ (0 : Phi44.TorusSite N) = 0 := by
  funext k
  simp [Phi44.torusMomentumBZ]

private theorem zero_mem_brillouinZone : (0 : Fin 4 → ℝ) ∈ Phi44.brillouinZone := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [Real.pi_pos.le]

private theorem omegaSymbol_zero (N : ℕ) : Phi44.omegaSymbol (Phi44.torusMomentum (0 : Phi44.TorusSite N)) = 0 := by
  simp [Phi44.omegaSymbol, Phi44.torusMomentum]

/-- **The late bands at `λ_c`.** -/
public theorem z4_band (h2 : Phi44.InfiniteVolume.partLimits.Stmt) (h4 : Phi44.ResponseStep.Stmt)
    (h5 : Phi44.ResponseUpToWavelength.Stmt) (h6 : Phi44.CubicIntegral.Stmt)
    (h9 : Phi44.ResponseFamily.ExistsUnique.Stmt) (h11 : Phi44.ChainConsistency.Stmt)
    (h12 : Phi44.ChainDomination.Stmt) :
    Phi44.TunedSetup.Eventually fun D => ∃ C₄ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ s₀ > (0 : ℝ),
      ∀ k : ℕ, 1 ≤ k → (((D.b : ℝ) ^ k) ^ 2)⁻¹ ≤ s₀ → ∃ δ > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : Phi44.TunedFlow D g,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Phi44.Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Phi44.Field), Phi44.IsCriticalLangevin g ξ φ P →
      ∀ n : ℕ, 2 * k ≤ n → T.critG (n - k) < δ → ∀ r ∈ Set.Icc (D.ell n) (D.ell (n + 1)),
        0 ≤ Phi44.responseSqNormZ4 φ P r 0 ∧
        T.critG (n - k) * Real.sqrt (Phi44.cubicIntegral - ε) -
            C₄ * (D.b : ℝ) ^ (-(2 * D.kap * k)) * C₅ * T.critG n ≤
          Real.sqrt (Phi44.responseSqNormZ4 φ P r 0) / r ∧
        Real.sqrt (Phi44.responseSqNormZ4 φ P r 0) / r ≤
          T.critG (n - k) * Real.sqrt (Phi44.cubicIntegral + ε) +
            C₄ * (D.b : ℝ) ^ (-(2 * D.kap * k)) * C₅ * T.critG n := by
  have e := MobilityAux.tunedEventually_and h2 (MobilityAux.tunedEventually_and h4
    (MobilityAux.tunedEventually_and h5 (MobilityAux.tunedEventually_and h6
      MobilityAux.tunedEventually_three_le_b)))
  refine MobilityAux.tunedEventually_mono ?_ e
  rintro D ⟨a2, ⟨C₄, hC₄, a4⟩, ⟨C₅, hC₅, a5⟩, ⟨g₀, hg₀, a6⟩, hb3⟩
  refine ⟨C₄, hC₄, C₅, hC₅, fun ε hε => ?_⟩
  obtain ⟨s₀, hs₀, a6'⟩ := a6 ε hε
  refine ⟨s₀, hs₀, fun k hk hks₀ => ?_⟩
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (by omega : 1 < D.b)
  have hb0 : (0 : ℝ) < D.b := by linarith
  set s₁ : ℝ := (((D.b : ℝ) ^ (k + 1)) ^ 2)⁻¹ with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁s₀ : s₁ ≤ s₀ := by
    refine le_trans ?_ hks₀
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.le (Nat.le_succ k)) 2
  obtain ⟨δ, hδ, a6''⟩ := a6' s₁ ⟨hs₁0, hs₁s₀⟩
  refine ⟨δ, hδ, ?_⟩
  have hIoo : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 g₀ := Ioo_mem_nhdsGT hg₀
  filter_upwards [a2, a4 k hk, a5, hIoo] with g hg2 hg4 hg5 hgI
  intro T Ω _ P _ ξ φ hφ n hn hδj r hr
  have hg0 : 0 < g := hgI.1
  have hr0 : 0 < r := lt_of_lt_of_le (pow_pos hb0 n) hr.1
  set j := n - k with hj
  -- the response families of the tori
  have hex : ∀ M, ∃ (A : ℝ → ℝ) (Z : ℝ → Phi44.TorusField (D.side M) → ℂ)
      (G : ℝ → Phi44.TorusField (D.side M) → Phi44.TorusSite (D.side M) → ℂ),
      Phi44.IsResponseFamily (T.gibbs M) (Phi44.wave 0) (Phi44.waveCoeff 0) A Z G :=
    fun M => (h9 (D.side M) (T.lam M) g hg0 0).2.2.1
  choose A Z G hZ using hex
  have hX : ∀ M, MemLp (Phi44.wave (0 : Phi44.TorusSite (D.side M))) 2 (T.gibbs M) :=
    fun M => (h9 (D.side M) (T.lam M) g hg0 0).1
  -- convergence of `‖W_r‖²` (Lemma 13.7)
  have hlim : Tendsto (fun M => (Phi44.sqNorm (T.gibbs M)
      (Phi44.nonlinearResponse (T.gibbs M) (Phi44.wave 0) (Z M r))).toReal) atTop
      (𝓝 (Phi44.responseSqNormZ4 φ P r 0)) := by
    have := ((hg2 T Ω P ξ φ hφ).1 0 zero_mem_brillouinZone (fun M => 0)
      (by simp only [torusMomentumBZ_zero]; exact tendsto_const_nhds) r hr0).2.2 A Z G
      (fun M _ => hZ M)
    exact this.2
  -- the torus bounds, for `M` large
  obtain ⟨M₀, hM₀⟩ := a6'' g hgI T j
  set Dk : ℝ := C₄ * (D.b : ℝ) ^ (-(2 * D.kap * k)) * C₅ with hDk
  have hDk0 : 0 ≤ Dk := by positivity
  have hev : ∀ᶠ M in atTop,
      T.coup M j * Real.sqrt (Phi44.cubicIntegral - ε) - Dk * T.coup M n ≤
        Real.sqrt (Phi44.sqNorm (T.gibbs M)
          (Phi44.nonlinearResponse (T.gibbs M) (Phi44.wave 0) (Z M r))).toReal / r ∧
      Real.sqrt (Phi44.sqNorm (T.gibbs M)
          (Phi44.nonlinearResponse (T.gibbs M) (Phi44.wave 0) (Z M r))).toReal / r ≤
        T.coup M j * Real.sqrt (Phi44.cubicIntegral + ε) + Dk * T.coup M n := by
    filter_upwards [eventually_ge_atTop (max (max M₀ 1) n),
      (T.tendsto_coup j).eventually (gt_mem_nhds hδj)] with M hM hcδ
    have hM₀M : M₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    have hnM : n ≤ M := le_trans (le_max_right _ _) hM
    have hjM : j ≤ M := le_trans (Nat.sub_le n k) hnM
    -- the rate `σ`
    set σ : ℝ := ((D.b : ℝ) ^ (n - k)) ^ 2 / r ^ 2 with hσ
    have hσ0 : 0 < σ := by positivity
    have hσI : σ ∈ Set.Icc s₁ s₀ := by
      have hnk : n = (n - k) + k := by omega
      have hbn : (D.b : ℝ) ^ n = (D.b : ℝ) ^ (n - k) * (D.b : ℝ) ^ k := by
        rw [← pow_add, ← hnk]
      have hbn1 : (D.b : ℝ) ^ (n + 1) = (D.b : ℝ) ^ (n - k) * (D.b : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      have hr1 : (D.b : ℝ) ^ (n - k) * (D.b : ℝ) ^ k ≤ r := by rw [← hbn]; exact hr.1
      have hr2 : r ≤ (D.b : ℝ) ^ (n - k) * (D.b : ℝ) ^ (k + 1) := by rw [← hbn1]; exact hr.2
      have hp := pow_pos hb0 (n - k)
      have hbk := pow_pos hb0 k
      have hbk1 := pow_pos hb0 (k + 1)
      have hq1 : ((D.b : ℝ) ^ (k + 1))⁻¹ ≤ (D.b : ℝ) ^ (n - k) / r := by
        rw [le_div_iff₀ hr0]
        calc ((D.b : ℝ) ^ (k + 1))⁻¹ * r ≤ ((D.b : ℝ) ^ (k + 1))⁻¹ * ((D.b : ℝ) ^ (n - k) * (D.b : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hr2 (by positivity)
          _ = (D.b : ℝ) ^ (n - k) := by field_simp
      have hq2 : (D.b : ℝ) ^ (n - k) / r ≤ ((D.b : ℝ) ^ k)⁻¹ := by
        rw [div_le_iff₀ hr0]
        calc (D.b : ℝ) ^ (n - k) = ((D.b : ℝ) ^ k)⁻¹ * ((D.b : ℝ) ^ (n - k) * (D.b : ℝ) ^ k) := by field_simp
          _ ≤ ((D.b : ℝ) ^ k)⁻¹ * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
      have eσ : σ = ((D.b : ℝ) ^ (n - k) / r) ^ 2 := by rw [hσ, div_pow]
      rw [eσ]
      constructor
      · rw [hs₁, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hq1 2
      · refine le_trans ?_ hks₀
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hq2 2
    obtain ⟨hcpos, -, ⟨f, Gf, hfres⟩, hcub⟩ := hM₀ M hM₀M hM1 hjM hcδ.le σ hσI
    -- Theorem 12.10: Hypothesis 12.6 with `δ_i = C₅ g_i`
    have hRH := (hg5 T M hM1 n hnM 0 (by rw [omegaSymbol_zero]; positivity) (A M) (Z M) (G M) (hZ M)).1
    -- Theorem 12.9
    have hJ := hg4 T M hM1 0 (A M) (Z M) (G M) (hZ M) n hnM (fun i => C₅ * T.coup M i) hRH hn r hr f Gf hfres
    have hRes := hZ M r hr0
    have hW : MemLp (Phi44.nonlinearResponse (T.gibbs M) (Phi44.wave 0) (Z M r)) 2 (T.gibbs M) :=
      hRes.2.1.1.sub ((hX M).const_mul _)
    have hDM : 0 ≤ C₄ * (D.b : ℝ) ^ (-(2 * D.kap * k)) * (C₅ * T.coup M n) := by
      have := le_of_lt (lt_of_lt_of_le (hRH.2.1 0 (Nat.zero_le _)).1 le_rfl)
      have h0 := (hRH.2.1 n le_rfl).1
      positivity
    have htri := torus_triangle h11 h12 D.b D.Q M (T.lam M) g hg0 j hjM _ hW f hfres.2.2.1.1 hr0 hDM hJ
    have hfin : T.coup M j * Real.sqrt (Phi44.cubicIntegral - ε) ≤
          Real.sqrt σ * Real.sqrt (Phi44.sqNorm (Phi44.levelLaw D.b D.Q M (T.lam M) g j) f).toReal ∧
        Real.sqrt σ * Real.sqrt (Phi44.sqNorm (Phi44.levelLaw D.b D.Q M (T.lam M) g j) f).toReal ≤
          T.coup M j * Real.sqrt (Phi44.cubicIntegral + ε) :=
      cubic_sqrt (y := (Phi44.sqNorm (T.law M j) f).toReal) hcpos hσ0 (hcub f Gf hfres)
    have e1 : C₄ * (D.b : ℝ) ^ (-(2 * D.kap * k)) * (C₅ * T.coup M n) = Dk * T.coup M n := by
      rw [hDk]; ring
    rw [e1, abs_le, ← hσ] at htri
    constructor
    · change _ ≤ Real.sqrt (Phi44.sqNorm (Phi44.spinLaw D.b D.Q M (T.lam M) g) _).toReal / r
      linarith [hfin.1, htri.2]
    · change Real.sqrt (Phi44.sqNorm (Phi44.spinLaw D.b D.Q M (T.lam M) g) _).toReal / r ≤ _
      linarith [hfin.2, htri.1]
  -- the limit `M → ∞`
  have hlimS : Tendsto (fun M => Real.sqrt (Phi44.sqNorm (T.gibbs M)
      (Phi44.nonlinearResponse (T.gibbs M) (Phi44.wave 0) (Z M r))).toReal / r) atTop
      (𝓝 (Real.sqrt (Phi44.responseSqNormZ4 φ P r 0) / r)) :=
    (hlim.sqrt).div_const r
  have hcj := T.tendsto_coup j
  have hcn := T.tendsto_coup n
  refine ⟨ge_of_tendsto' hlim fun M => ENNReal.toReal_nonneg, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto ((hcj.mul_const _).sub (hcn.const_mul Dk)) hlimS ?_
    filter_upwards [hev] with M hM using hM.1
  · refine le_of_tendsto_of_tendsto hlimS ((hcj.mul_const _).add (hcn.const_mul Dk)) ?_
    filter_upwards [hev] with M hM using hM.2

end Phi44.Proofs.MobilityExpAux
