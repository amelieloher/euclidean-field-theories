module

public import Phi44Eps.Statements.S19.ExponentStatements
import Phi44Eps.Proofs.S15.Fluctuations.Variance
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S19.Block.Moment
import Phi44Eps.Proofs.S19.Block.Recursion
import Phi44Eps.Proofs.S19.Block.Step
import Phi44Eps.Proofs.S19.Block.Variance
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S19.Upper.Response
import Phi44Eps.Statements.P1a.LateCoupling

/-!
# The upper bound for the exponent (Proposition 19.1, first sentence)

Paper `paper/phi44eps.tex`, `p.upper` (line 8006), proof lines 8579–8600. For a small rate `κ` the length `R₀` is chosen with `κ C_{g,ε} R₀^{α+γ₊} = c`. Close to criticality the torus is good up to `R₀`, and `response_lower` gives
`Γ_κ[v₀] ≥ c R₀^α`. In the critical limit this is `L(κ) ≥ c R₀`, and `a(κ) = κ⁻¹ L(κ)^{-α}` gives e.upper. The constant and the bound for `κ` depend on `ε` and `g` only: on the tori `χ_{R_g}` and `|λ|` are compared with the numbers of the
critical field. That `L(κ) → ∞` is not needed.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs

namespace ExponentUpper

/-- Every block of the chain satisfies the conditions of Section 19. -/
private theorem setting_block {X : UpperChain} {T : GoodTorusConstants} {Rstar : ℝ} (hRs : 1 ≤ Rstar) (hε : 0 < X.ε) (hε1 : X.ε ≤ 1) (hg : X.g < ⊤) (hRg : X.Rg = lateLength Rstar X.ε X.g)
    (hG : IsGoodUpTo T Rstar X.ε X.g X.lam X.N X.R₀) (hM : 1 ≤ X.M) (hK1 : 1 ≤ X.K) (hK2 : X.K ≤ 1 / 16 * Real.log (1 / X.ε)) {j : ℕ} (hj : j < X.M) : (X.block j).Setting T Rstar := by
  have h0 : 0 < X.R₀ := zero_lt_one.trans_le (hRs.trans hG.Rstar_le)
  have hK : 0 ≤ X.K := zero_le_one.trans hK1
  have h1 : Rstar ≤ X.Rg := hRg ▸ le_lateLength X.g (zero_le_one.trans hRs) hε hε1
  have h2 : X.Rg ≤ X.len (j + 1) := (X.len_last (by omega) h0 (zero_lt_one.trans_le (hRs.trans h1))).symm.trans_le (BlockChain.len_anti h0 hK hj)
  have h3 : X.len j ≤ X.R₀ := (BlockChain.len_anti h0 hK (Nat.zero_le j)).trans_eq (BlockChain.len_zero X)
  have h4 := BlockChain.len_pos h0 j
  exact
    { coupling_lt_top := hg
      good := hG.mono ((h1.trans h2).trans (BlockChain.len_anti h0 hK (Nat.le_succ j))) h3
      late := hRg ▸ h2
      pos := BlockChain.len_pos h0 (j + 1)
      lt := by
        change X.len (j + 1) < X.len j
        rw [BlockChain.len_succ]
        exact mul_lt_of_lt_one_right h4 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
      one_le := (BlockChain.block_K h0 j).symm ▸ hK1
      le_log := (BlockChain.block_K h0 j).symm ▸ hK2 }

/-- **The bound on a good torus** (lines 8588–8596), for the chain of blocks `X`: the numbers of the torus are replaced by those of the critical field. -/
private theorem response_of_good (X : UpperChain) {T : GoodTorusConstants} {Rstar C₂ C₅ c₅ : ℝ} (hRs : 1 ≤ Rstar) (h0 : 0 < X.ε) (hε : X.ε ≤ 1 / 10) (hg : 0 < X.g) (hg' : X.g < ⊤)
    (hRg : X.Rg = lateLength Rstar X.ε X.g) (hG : IsGoodUpTo T Rstar X.ε X.g X.lam X.N X.R₀) (hM : 1 ≤ X.M) (hK1 : 1 ≤ X.K) (hK2 : X.K ≤ 1 / 16 * Real.log (1 / X.ε))
    (hB : ∀ j, (X.block j).Setting T Rstar → (X.block j).IsContractive) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat,
      (∀ j < X.M, Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J j h)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField X.N) (H : ℝ → Ω → TorusField X.N), IsTorusChain X.N X.ε X.g X.lam ⊤ 0 φ H P →
        Integrable (fun ω => sqNorm (X.vec J (fun j => H (X.len j) ω) X.M)) P ∧ ∫ ω, sqNorm (X.vec J (fun j => H (X.len j) ω) X.M) ∂P ≤ Q)
    (f1 : BlockLate.LateFacts C₅ c₅ X.ε X.g X.lam X.N X.Rg) (f2 : BlockLate.LateFacts C₅ c₅ X.ε X.g X.lam X.N X.R₀) (hC₂ : 0 < C₂) (hC₅ : 0 < C₅) (hsm : X.ε * (2 * C₂ * (4 + C₅)) < 1)
    (hV : |cutMass X.ε X.R₀ * meanCondCov X.N X.ε X.g X.lam X.R₀ ⊤ 0 (fieldPairing (zeroWave X.N)) (fieldPairing (zeroWave X.N)) - 1| ≤ C₂ * runningCoupling X.ε X.g (criticalMass X.ε X.g) X.R₀)
    {Y Λ κ : ℝ} (hY0 : 0 ≤ Y) (hY : cutChi X.ε X.g (criticalMass X.ε X.g) X.Rg + runningCoupling X.ε X.g (criticalMass X.ε X.g) X.Rg ^ 2 * X.Rg ^ alphaExp X.ε ≤ Y) (hΛ : |X.lam| ≤ Λ) (hκ : 0 < κ)
    (hsmall : κ * (2 * cutMass X.ε X.Rg ^ 2 * (Y * Q * Real.exp (Y * (1 + Λ)))) ≤ cutMass X.ε X.R₀) :
    1 / (4 * cutMass X.ε X.R₀) ≤ torusSpinResponse X.ε X.g X.lam X.N κ (zeroWave X.N) := by
  have hgr : C₂ * runningCoupling X.ε X.g (criticalMass X.ε X.g) X.R₀ ≤ 1 / 2 := by
    have a1 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
    have a2 : runningCoupling X.ε X.g (criticalMass X.ε X.g) X.R₀ ≤ (4 + C₅) * X.ε := by
      refine f2.coupling_le.trans ?_
      have b1 := mul_le_mul_of_nonneg_right a1 h0.le
      have b2 : C₅ * X.ε ^ 2 ≤ C₅ * X.ε := mul_le_mul_of_nonneg_left (by nlinarith) hC₅.le
      linarith
    have a4 := mul_le_mul_of_nonneg_left a2 hC₂.le
    linarith
  have hchi := (abs_le.1 f1.chi_sub).2
  have a1 := (abs_le.1 hV).1
  exact response_lower X ⟨h0, by linarith⟩ hg hg' (zero_lt_one.trans_le f2.one_le) (zero_lt_one.trans_le f1.one_le) (by linarith) hM
    (fun j hj => hB j (setting_block hRs h0 (by linarith) hg' hRg hG hM hK1 hK2 hj)) hQ0 hQ hY0 (by linarith) hΛ f2.mass_pos (by linarith) hκ hsmall

/-- The choice of `R₀ = e^ℓ` (line 8594). -/
private theorem small_arith {κ d Y C E G Rg γ α ℓ : ℝ} (hκ : 0 < κ) (hD : 0 < 2 * d ^ 2 * (Y * C * E) * G) (hG : 0 < G) (hRg : 0 < Rg)
    (h : Real.log κ + (Real.log (2 * d ^ 2 * (Y * C * E) * G) - Real.log Rg * γ) + (α + γ) * ℓ = 0) :
    κ * (2 * d ^ 2 * (Y * (C * (Real.exp ℓ / Rg) ^ γ) * E)) ≤ Real.exp ℓ ^ (-α) / G := by
  rw [le_div_iff₀ hG, Real.rpow_def_of_pos (div_pos (Real.exp_pos ℓ) hRg), Real.rpow_def_of_pos (Real.exp_pos ℓ), Real.log_div (Real.exp_pos ℓ).ne' hRg.ne', Real.log_exp]
  set D := 2 * d ^ 2 * (Y * C * E) * G with hDdef
  refine le_of_eq ?_
  calc _ = κ * D * Real.exp ((ℓ - Real.log Rg) * γ) := by rw [hDdef]; ring
    _ = Real.exp (Real.log κ + Real.log D + (ℓ - Real.log Rg) * γ) := by rw [Real.exp_add, Real.exp_add, Real.exp_log hκ, Real.exp_log hD]
    _ = _ := by
        congr 1
        linarith

/-- From `L^α ≥ c R₀^α` to e.upper (line 8598). -/
private theorem final_arith {κ a L G γ α ℓ D : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hL : 0 < L) (hG : 0 < G) (hα : 0 < α) (hγ : 0 ≤ γ) (h : Real.log κ + D + (α + γ) * ℓ = 0) (h1 : L ^ (-α) = κ * a)
    (h2 : 1 / (4 * (Real.exp ℓ ^ (-α) / G)) ≤ L ^ α) : Real.log a ≤ γ * Real.log L + (D - (α + γ) / α * Real.log (G / 4)) := by
  have e1 : -α * Real.log L = Real.log κ + Real.log a := by rw [← Real.log_rpow hL, h1, Real.log_mul hκ.ne' ha.ne']
  have e2 : 1 / (4 * (Real.exp ℓ ^ (-α) / G)) = G / 4 * Real.exp (ℓ * α) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos ℓ), Real.log_exp, mul_neg, Real.exp_neg]
    have := Real.exp_pos (ℓ * α)
    field_simp
  rw [e2] at h2
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hL] at h3
  have h4 : ℓ ≤ Real.log L - Real.log (G / 4) / α := by
    rw [← sub_nonneg]
    have : Real.log L - Real.log (G / 4) / α - ℓ = (α * Real.log L - (Real.log (G / 4) + ℓ * α)) / α := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) hα.le
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ α + γ)
  have h6 : (α + γ) * (Real.log L - Real.log (G / 4) / α) = α * Real.log L + γ * Real.log L - (α + γ) / α * Real.log (G / 4) := by ring
  linarith

end ExponentUpper

open ExponentUpper

/-- **Proposition 19.1, Upper bound for the exponent**, the first sentence (`Phi44Eps.ExponentUpperBound.partGrowth.Stmt`, `p.upper`, e.upper). -/
theorem exponentUpperBoundGrowth : Phi44Eps.ExponentUpperBound.partGrowth.Stmt := by
  obtain ⟨Cw, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := (((goodToriExist.and varianceGivenObservation).and (transportedMoment.and BlockChain.stepBds)).and BlockLate.exists_lateFacts).exists
  obtain ⟨T, h1⟩ := h1
  obtain ⟨C₂, hC₂, h2⟩ := h2 T
  obtain ⟨C, hC, _, _, h3⟩ := h3 T
  obtain ⟨C₄, _, _, _, h4⟩ := h4 T
  obtain ⟨C₅, hC₅, _, _, h5⟩ := h5 T
  obtain ⟨A, -, ⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ⟨ε₃, hε₃, h3⟩, ε₄, hε₄, h4⟩, hA, ε₅, hε₅, hε₅', h5⟩ := (((h1.and h2).and (h3.and h4)).and h5).exists
  have hC₂₅ : 0 < 2 * C₂ * (4 + C₅) := by positivity
  refine ⟨C, hC, min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ (min (Real.exp (-32)) (1 / (2 * C₂ * (4 + C₅))))),
    ⟨lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃.1 hε₄.1)) (lt_min hε₅.1 (lt_min (Real.exp_pos _) (by positivity))), ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hε₅.2⟩, ?_⟩
  rintro ε ⟨h0, hε⟩ g hg hg'
  simp only [lt_min_iff] at hε
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6, l7⟩ := hε
  have hε10 : ε ≤ 1 / 10 := l5.le.trans hε₅'
  have hε5 : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, by linarith⟩
  have hlog : 32 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    linarith [(Real.log_lt_iff_lt_exp h0).2 l6]
  -- the numbers that depend on `ε` and `g`
  set γ := gammaTwo * ε ^ 2 + C * ε ^ 2 / Real.log (1 / ε) with hγdef
  have hγ : 0 ≤ γ := add_nonneg (mul_nonneg BlockVar.gammaTwo_nonneg (sq_nonneg _)) (div_nonneg (by positivity) (by linarith))
  set α := alphaExp ε with hαdef
  have hα : 0 < α := by rw [hαdef, alphaExp]; linarith
  set G := Real.Gamma (1 - α / 2) with hGdef
  have hG : 0 < G := Real.Gamma_pos_of_pos (by rw [hαdef, alphaExp]; linarith)
  set Rg := lateLength A.Rstar ε g with hRgdef
  have hRgs : A.Rstar ≤ Rg := le_lateLength g (zero_le_one.trans hA) h0 (by linarith)
  have hRg : 0 < Rg := zero_lt_one.trans_le (hA.trans hRgs)
  set Y := |cutChi ε g (criticalMass ε g) Rg + runningCoupling ε g (criticalMass ε g) Rg ^ 2 * Rg ^ α| + 1 with hYdef
  have hY : 0 < Y := by positivity
  set Λ := |criticalMass ε g| + 1 with hΛdef
  set E := Real.exp (Y * (1 + Λ)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hdg : 0 < cutMass ε Rg := div_pos (Real.rpow_pos_of_pos hRg _) hG
  have hD : 0 < 2 * cutMass ε Rg ^ 2 * (Y * C * E) * G := by positivity
  set D := Real.log (2 * cutMass ε Rg ^ 2 * (Y * C * E) * G) - Real.log Rg * γ with hDdef
  set ℓ₀ := Real.log Rg + 1 / 16 * Real.log (1 / ε) with hℓ₀
  refine ⟨D - (α + γ) / α * Real.log (G / 4), Real.exp (-D - (α + γ) * ℓ₀), Real.exp_pos _, ?_⟩
  rintro Ω _ P _ W φ hφ κ ⟨hκ, hκ₀⟩
  obtain ⟨hmob, -, hLα⟩ := mobilityOfResponse ε hε5 g hg hg' Ω P W φ hφ κ hκ
  refine ⟨hmob, ?_⟩
  -- the length `R₀`
  have hαγ : 0 < α + γ := by linarith
  set ℓ := -(Real.log κ + D) / (α + γ) with hℓdef
  have hℓ : Real.log κ + D + (α + γ) * ℓ = 0 := by
    rw [hℓdef, mul_div_cancel₀ _ hαγ.ne']
    ring
  have hℓ1 : ℓ₀ ≤ ℓ := by
    have a1 := (Real.log_lt_iff_lt_exp hκ).2 hκ₀
    refine le_of_mul_le_mul_left ?_ hαγ
    linarith
  set R₀ := Real.exp ℓ with hR₀def
  have hR₀ : 0 < R₀ := Real.exp_pos _
  have hlogR : Real.log (R₀ / Rg) = ℓ - Real.log Rg := by rw [Real.log_div hR₀.ne' hRg.ne', hR₀def, Real.log_exp]
  have hRgR : Rg ≤ R₀ := by
    rw [hR₀def, ← Real.log_le_iff_le_exp hRg]
    linarith
  obtain ⟨M, hM, hK1, hK2⟩ := exists_blockCount (a := Real.log (R₀ / Rg)) (l := Real.log (1 / ε)) (by linarith) (by rw [hlogR]; linarith)
  obtain ⟨n₀, h3⟩ := h3 ε ⟨h0, l3⟩ Rg R₀
  have hd : 0 < cutMass ε R₀ := div_pos (Real.rpow_pos_of_pos hR₀ _) hG
  have l7' := (lt_div_iff₀ hC₂₅).1 l7
  have hQ0 : 0 ≤ C * (R₀ / Rg) ^ γ := by positivity
  have hsmall : κ * (2 * cutMass ε Rg ^ 2 * (Y * (C * (R₀ / Rg) ^ γ) * E)) ≤ cutMass ε R₀ := small_arith hκ hD hG hRg hℓ
  -- the bound on the tori
  have key : ∀ᶠ q : ℝ × ℕ+ in criticalLimit ε g, 1 / (4 * cutMass ε R₀) ≤ torusSpinResponse ε g q.1 q.2 κ (zeroWave q.2) := by
    have hmass : ∀ᶠ q : ℝ × ℕ+ in criticalLimit ε g, |q.1| ≤ Λ :=
      ((LocalLimits.tendsto_criticalLimit_fst.mono_right nhdsWithin_le_nhds).abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
    filter_upwards [h1 ε h0 l1 g hg R₀ (hRgs.trans hRgR), hmass, LocalLimits.tendsto_criticalLimit_snd.eventually_ge_atTop n₀] with q hgood hq hn
    let X : UpperChain := { ε := ε, g := g, lam := q.1, N := q.2, Rg := Rg, R₀ := R₀, M := M }
    have hmom := h3 X rfl rfl rfl hn hg' rfl hgood hM hK1 hK2
    have hK1' : 1 ≤ X.K := le_trans (by linarith) hK1
    have hYc : cutChi ε g (criticalMass ε g) Rg + runningCoupling ε g (criticalMass ε g) Rg ^ 2 * Rg ^ α ≤ Y := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    exact response_of_good X hA h0 hε10 hg hg' rfl hgood hM hK1' hK2 (fun j hj => (h4 ε ⟨h0, l4⟩ (X.block j) rfl hj).contractive) hQ0 hmom (h5 ε ⟨h0, l5⟩ g q.1 q.2 Rg le_rfl (hgood.mono hRgs hRgR))
      (h5 ε ⟨h0, l5⟩ g q.1 q.2 R₀ hRgR hgood) hC₂ hC₅ l7' (h2 ε h0 l2 g hg q.1 q.2 R₀ hgood R₀ ⟨hRgs.trans hRgR, le_rfl⟩).2 hY.le hYc hq hκ hsmall
  -- the critical limit
  have hlim := ge_of_tendsto (responseLimits ε hε5 g hg hg' Ω P W φ hφ κ hκ).1 key
  rw [← hLα] at hlim
  have ha : 0 < invMobility φ P κ := inv_pos.2 hmob.pos
  exact final_arith hκ ha (Real.rpow_pos_of_pos (mul_pos hκ ha) _) hG hα hγ hℓ (hmob.relaxLength_rpow hκ h0.le) hlim

end Phi44Eps.Proofs
