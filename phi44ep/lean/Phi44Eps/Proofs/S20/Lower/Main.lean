module

public import Phi44Eps.Statements.S20.BlockStatement
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S15.Rate.Main
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Lower.Arith
import Phi44Eps.Proofs.S20.Lower.Blocks
import Phi44Eps.Proofs.S20.Lower.Spins
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Statements.P1a.LateCoupling

/-!
# The lower bound for the exponent (Proposition 20.1, first sentence)

Paper `paper/phi44eps.tex`, `p.lower` (line 8607), proof lines 8763–8780, from Proposition 20.4 (`LowerBlockStep.Stmt`). For a small rate `κ` let `R = κ^{-1/(α+γ')}`. Close to criticality the torus is good up to `R`, and the blocks between
`R` and `R_g` give a function of the spins with `κ Γ_κ[v₀] ≤ C_{g,ε} R^{-γ'} + 4 κ R^α` (`torus_bound`). This passes to the critical limit. The constant is `γ' = γ₂ε² - ε^{2+c}`, with the `c` of Proposition 20.4. If `γ' < 0`, the claim follows
from `a(κ) ≥ 1` and `L(κ) → ∞` (line 8764); so no smallness of `ε` is needed for the sign of `γ'`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs

namespace LowerExponent

/-- The bound on one torus (lines 8771–8777), from the step for each of the `J` blocks. -/
private theorem torus_bound {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hg' : B.g < ⊤) (hr : 0 < B.r₀) {R C₁ C₂ q κ : ℝ} (hR : B.r₀ ≤ R) (hq : q ≤ 1) (hκ : 0 < κ)
    (h0 : B.IsAdmissible C₁ C₂ (-1) (fun _ => 0) 1) {J : ℕ} (h : ∀ j < J, StepBound (block B j) C₁ C₂ q) :
    κ * torusSpinResponse B.ε B.g B.lam B.N κ (zeroWave B.N) ≤ q ^ J + 4 * (κ * R ^ alphaExp B.ε) := by
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have h1 := isAdmissible_trial h0 h J le_rfl
  have h2 := integral_trial_sq_le hε hε1 hg hr hch hq h0 h
  have hα : 0 ≤ alphaExp B.ε := by unfold alphaExp; linarith
  have h3 : B.r₀ ^ B.α ≤ R ^ alphaExp B.ε := Real.rpow_le_rpow hr.le hR hα
  refine (response_le (B := block B J) hε hε1 hg hg' (block_r_pos hr J) hch (-1) h1.trial hκ).trans (add_le_add h1.energy ?_)
  calc κ * ∫ ω, trial B J ((block B J).path H ω (-1)) ^ 2 ∂P ≤ κ * (4 * R ^ alphaExp B.ε) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hκ.le
    _ = _ := by ring

end LowerExponent

open LowerExponent

/-- **Proposition 20.1, Lower bound for the exponent**, the first sentence (`Phi44Eps.ExponentLowerBound.partBound.Stmt`, `p.lower`, e.lower), from Proposition 20.4. -/
theorem exponentLowerBoundBound_of (h : Phi44Eps.LowerBlockStep.Stmt) : Phi44Eps.ExponentLowerBound.partBound.Stmt := by
  obtain ⟨Cw, ⟨h1, h2⟩, h3⟩ := ((goodToriExist.and weightSize).and h).exists
  obtain ⟨G, h1⟩ := h1
  obtain ⟨S, -, ⟨⟨⟨ε₁, hε₁, h1⟩, h2⟩, h3⟩, -, -, hS⟩ :=
    (((h1.and (h2 G)).and (h3 G)).and (forStaticConstants_bounds Cw (δ₀ := 1) one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  obtain ⟨Cs, -, h2⟩ := h2 1
  obtain ⟨C₁, h3, hC₁⟩ := (h3.and (eventually_ge_atTop Cs)).exists
  obtain ⟨C₂, h3⟩ := h3.exists
  obtain ⟨cΞ, h3, hcΞ⟩ := (h3.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨c, hc, ε₃, hε₃, h3⟩ := h3
  obtain ⟨ε₂, hε₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨ε₄, hε₄, h4⟩ := responseRateDependenceCritical
  refine ⟨c, 1, min (min ε₁ ε₂) (min (min ε₃ ε₄) (1 / 5)), hc, by positivity, ?_⟩
  rintro ε ⟨h0, hε⟩ g hg hg'
  simp only [lt_min_iff] at hε
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5⟩ := hε
  have hε5 : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, l5.le⟩
  set γ := gammaTwo * ε ^ 2 - 1 * ε ^ (2 + c) with hγdef
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  have ha {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → Field} {κ : ℝ} (hm : HasMobility φ P κ) : 0 < invMobility φ P κ := inv_pos.2 hm.pos
  rcases lt_or_ge γ 0 with hγ | hγ
  · -- `γ' < 0` (line 8764)
    refine ⟨0, fun Ω _ P _ W φ hφ => ?_⟩
    have hmob (κ : ℝ) (hκ : 0 < κ) : HasMobility φ P κ := (mobilityOfResponse ε hε5 g hg hg' Ω P W φ hφ κ hκ).1
    refine ⟨hmob, ?_⟩
    filter_upwards [(h4 ε h0 l4 g hg hg' Ω P W φ hφ).2.2.2.2.eventually_ge_atTop 1, self_mem_nhdsWithin] with κ hL hκ
    have h5 : 0 ≤ Real.log (invMobility φ P κ) := Real.log_nonneg ((one_le_inv₀ (hmob κ hκ).pos).2 (hmob κ hκ).le_one)
    linarith [mul_nonpos_of_nonpos_of_nonneg hγ.le (Real.log_nonneg hL)]
  -- the numbers that depend on `ε` and `g`
  set K : ℝ := ((⌈ε ^ (-(1 / 2) : ℝ)⌉₊ : ℕ) : ℝ) with hK
  have hK1 : 0 < K := Nat.cast_pos.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos h0 _))
  set Rg := lateLength S.Rstar ε g with hRgdef
  have hRgs : S.Rstar ≤ Rg := le_lateLength g (zero_le_one.trans hS) h0 (by linarith)
  have hRg : 0 < Rg := one_pos.trans_le (hS.trans hRgs)
  set A := Real.exp (γ * (K + Real.log Rg)) with hA
  have hαγ : 0 < alphaExp ε + γ := by linarith
  refine ⟨Real.log (A + 4) * (1 + γ / alphaExp ε), fun Ω _ P _ W φ hφ => ?_⟩
  have hmob (κ : ℝ) (hκ : 0 < κ) := mobilityOfResponse ε hε5 g hg hg' Ω P W φ hφ κ hκ
  refine ⟨fun κ hκ => (hmob κ hκ).1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-((alphaExp ε + γ) * (Real.log Rg + K))))] with κ ⟨hκ, hκ₀⟩
  obtain ⟨hm, hdyn, -⟩ := hmob κ hκ
  -- the length `R` and the number of blocks
  set ℓ := -Real.log κ / (alphaExp ε + γ) with hℓ
  have hκℓ : Real.log κ = -((alphaExp ε + γ) * ℓ) := by rw [hℓ, mul_div_cancel₀ _ hαγ.ne', neg_neg]
  have hℓ1 : Real.log Rg + K ≤ ℓ := by
    have h5 := (Real.log_le_iff_le_exp hκ).2 hκ₀
    refine le_of_mul_le_mul_left ?_ hαγ
    linarith
  set R := Real.exp ℓ with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hlogR : Real.log (R / Rg) = ℓ - Real.log Rg := by rw [Real.log_div hR.ne' hRg.ne', hRdef, Real.log_exp]
  have hRgR : Rg ≤ R := by
    rw [hRdef, ← Real.log_le_iff_le_exp hRg]
    linarith
  set J := ⌊Real.log (R / Rg) / K⌋₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.one_le_floor_iff _ |>.2 ((one_le_div hK1).2 (by linarith))
  have hJ2 : (J : ℝ) * K ≤ Real.log (R / Rg) := (le_div_iff₀ hK1).1 (Nat.floor_le (div_nonneg (by linarith) hK1.le))
  have hJ3 : Real.log (R / Rg) ≤ (J + 1) * K := ((div_lt_iff₀ hK1).1 (Nat.lt_floor_add_one _)).le
  obtain ⟨n₀, h3⟩ := h3 ε g R
  -- the bound on the tori
  have key : ∀ᶠ p : ℝ × ℕ+ in criticalLimit ε g, κ * torusSpinResponse ε g p.1 p.2 κ (zeroWave p.2) ≤ A * R ^ (-γ) + 4 * (κ * R ^ alphaExp ε) := by
    filter_upwards [h1 ε h0 l1 g hg R (hRgs.trans hRgR), LocalLimits.tendsto_criticalLimit_snd.eventually_ge_atTop n₀] with p hgood hn
    let B : LowerBlock := { ε := ε, g := g, lam := p.1, N := p.2, r₀ := R * Real.exp (-1), cΞ := cΞ }
    have hr : 0 < B.r₀ := mul_pos hR (Real.exp_pos _)
    have hset (j : ℕ) (hj : j < J) {e : ℝ} (he : ε < e) : (block B j).Setting S G e R := by
      have hlen (t : ℝ) : (block B j).len t = R * Real.exp (-(j * K + t + 1)) := by
        rw [block_len, LowerBlock.len]
        change R * Real.exp (-1) * Real.exp (-(j * K + t)) = _
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      have hj' : ((j : ℝ) + 1) ≤ J := by exact_mod_cast hj
      refine ⟨h0, he, hg', hgood, ?_, ?_⟩
      · change Rg ≤ _
        rw [hlen]
        change Rg ≤ R * Real.exp (-(j * K + (K - 1) + 1))
        have h5 := (mul_le_mul_of_nonneg_right hj' hK1.le).trans hJ2
        rw [hlogR] at h5
        rw [hRdef, ← Real.exp_add, ← Real.log_le_iff_le_exp hRg]
        linarith
      · rw [hlen]
        refine mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 ?_)
        have : 0 ≤ (j : ℝ) * K := by positivity
        linarith
    have hstep (j : ℕ) (hj : j < J) : StepBound (block B j) C₁ C₂ (1 - γ * K) := by
      intro F 𝒩 hF
      obtain ⟨h5, h6⟩ := h3 (block B j) rfl rfl rfl hn (hset j hj l3) F 𝒩 hF
      have e : (block B j).nextBound c 𝒩 = (1 - γ * K) * 𝒩 := by
        change (1 - gammaTwo * ε ^ 2 * K + ε ^ (2 + c) * K) * 𝒩 = _
        rw [hγdef]
        ring
      rw [e] at h5
      exact ⟨h5, h6⟩
    have hB0 : block B 0 = B := by
      have h5 : B.r₀ * Real.exp (-(((0 : ℕ) : ℝ) * B.K)) = B.r₀ := by simp
      exact congrArg (fun r => ({ B with r₀ := r } : LowerBlock)) h5
    have hzero : B.IsAdmissible C₁ C₂ (-1) (fun _ => 0) 1 := by
      refine isAdmissible_zero h0 l5.le hgood.ferroParam hr fun x => ?_
      have h5 := ((h2 B R rfl (hB0 ▸ hset 0 hJ1 l2)) (-1) le_rfl (by linarith [LowerIdentity.last_nonneg (B := B) h0]) x).2
      simp only [pow_one] at h5
      exact ⟨h5.1, h5.2.trans hC₁⟩
    have hq0 : 0 < 1 - γ * K := by
      have h5 := (isAdmissible_trial hzero hstep 1 hJ1).pos
      rwa [pow_one] at h5
    have hR1 : B.r₀ ≤ R := mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (by norm_num))
    refine (torus_bound h0 l5.le hgood.ferroParam hg' hr hR1 (by linarith [mul_nonneg hγ hK1.le]) hκ hzero hstep).trans ?_
    exact add_le_add_left (pow_blocks_le rfl hq0.le hγ hRg hR hJ3) _
  -- the critical limit
  have hlim := le_of_tendsto ((responseLimits ε hε5 g hg hg' Ω P W φ hφ κ hκ).1.const_mul κ) key
  rw [← hdyn] at hlim
  have hL : 0 < relaxLength ε φ P κ := Real.rpow_pos_of_pos (mul_pos hκ (ha hm)) _
  refine log_mobility_ge hκ (ha hm) hL hα hγ (Real.exp_pos _) hR (by rw [hRdef, Real.log_exp]; exact hκℓ) (hm.relaxLength_rpow hκ h0.le) ?_
  rw [invMobility, inv_inv]
  exact hlim

end Phi44Eps.Proofs
