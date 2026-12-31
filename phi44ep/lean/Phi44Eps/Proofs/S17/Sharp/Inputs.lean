module

public import Phi44Eps.Statements.S16.Dependence
public import Phi44Eps.Statements.S17.GoodRates
public import Phi44Eps.Statements.S17.LowerJunction
public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.S16.Dependence.Forget
import Phi44Eps.Proofs.S16.Dependence.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Bounds
import Phi44Eps.Proofs.S16.MobilityBounds.Defect
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Shell.Convolution
import Phi44Eps.Proofs.S17.Shell.SizeMoment
import Phi44Eps.Proofs.S17.TestVectors.Main

/-!
# The inputs of the sharp lower junction, with their constants

Paper `paper/phi44eps.tex`, Proposition 17.6, lines 7199–7273. `Inputs c₁ D E J M R_max` collects the estimates that enter the proof for one model: one constant `D` for all factors, and the exponent `E` of Proposition 17.5. Both
are chosen before `k` and `Λ` (`exists_inputs`). Afterwards `Λ` is large depending on `D`, `E` and `k`, so that `D ≤ Λ`, and `k` is larger than an absolute number.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Sharp

/-- The estimates that enter the proof, for one model. -/
structure Inputs (c₁ D E : ℝ) (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ) : Prop where
  adm : M.IsAdmissible
  two_le : 2 ≤ M.s₀
  le_side : Rmax ≤ M.N
  k_ge : 1000000 ≤ J.k
  Λ_ge : D ≤ J.Λ
  Λ_ge' : 100 ≤ J.Λ
  pow_le : J.Λ ^ (10 * J.k) ≤ Real.exp (J.Λ / 2)
  /-- (e.junc.conv), functions of `h_s`. -/
  conv : ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 → Real.log (R / s) ≤ J.Λ → ∀ f : M.Fld → M.Fld,
    M.weightedSq R h x₀ s (fun k => Matrix.circulant 𝒦 *ᵥ f k) ≤ .ofReal (D * J.Λ * kernelNorm c₁ R 𝒦 ^ 2) * M.weightedSq R h x₀ s f
  /-- (e.junc.conv), fixed functions. -/
  conv_const : ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 → ∀ b : M.Fld,
    M.weightedSq R h x₀ s (fun _ => Matrix.circulant 𝒦 *ᵥ b) ≤ .ofReal (D * J.Λ * kernelNorm c₁ R 𝒦 ^ 2 * starNormSq (c₁ / 8) R x₀ b)
  /-- Lemma 16.1, the range of `Σ_R`. -/
  range : ∀ R : ℝ, M.s₀ < R → HasRange c₁ R D fun x => M.mobility (.ofReal R) x 0
  /-- Lemma 16.1(iii). -/
  defect : ∀ s R : ℝ, 2 * M.s₀ ≤ s → s ≤ R → ∃ k : M.Fld, HasRange c₁ R D k ∧ ∀ f : M.Fld, 0 ≤ f → ∀ x,
    |(M.smooth s *ᵥ ((1 - M.mobility (.ofReal R)) *ᵥ f)) x| ≤ D * (M.s₀ / s) ^ M.α * (Matrix.circulant k *ᵥ (M.smooth s *ᵥ f)) x
  /-- (e.obs.gammabound). -/
  kernel : ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ Rmax → ∀ κ : ℝ, 0 < κ → ∀ (h : M.Fld) (x y : TorusSite M.N),
    M.smoothResponse ρ h κ x y ∈ Set.Icc 0 (D * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y))
  /-- (e.obs.forget) for the kernel, line 6703. -/
  forget : ∀ ρ s : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ Rmax → ∀ κ : ℝ, 0 < κ →
    (∀ k x y, Integrable (fun q => M.smoothResponse ρ q κ x y) (M.obsLaw ρ (.ofReal s) k)) ∧
    ∀ k k' x, ∑ y, |∫ q, M.smoothResponse ρ q κ x y ∂M.obsLaw ρ (.ofReal s) k - ∫ q, M.smoothResponse ρ q κ x y ∂M.obsLaw ρ (.ofReal s) k'| *
      decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) ≤ D * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) ^ (1 / 6 : ℝ)
  /-- Lemma 16.2(i), the first moment. -/
  size : ∀ (R s : ℝ) (h : M.Fld) (x : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → ∫⁻ k, .ofReal (M.size s x k) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (D * (1 + M.size R x h))
  /-- The bounds at a good rate. -/
  good : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
    Real.exp (2 * J.Λ) * M.s₀ ≤ M.length (.ofReal T) κ ∧ M.length (.ofReal T) κ ≤ J.Λ ^ (-J.k) * T ∧ M.invMob (.ofReal T) κ ≤ 8 * M.slopeEnv J.slope T (M.length (.ofReal T) κ)
  /-- Proposition 17.1 at a good rate. -/
  lower : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) → ∀ R ∈ Set.Icc (M.length (.ofReal T) κ) T, 4 * M.s₀ ≤ R → ∀ (h b : M.Fld) (x₀ : TorusSite M.N) (s : ℝ), 0 ≤ b →
    4 * M.s₀ ≤ s → s ≤ R → let s' := min s (M.length (.ofReal T) κ)
      ∫⁻ k, .ofReal (M.size s x₀ k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k)) ∂M.obsLaw s (.ofReal R) h ≤
        .ofReal ((J.Λ ^ 2 + Real.log (R / s')) ^ 12 * M.rateNormSq c₁ T R h κ x₀ b / (M.invMob (.ofReal T) κ * M.slopeEnv J.slope T s'))
  /-- Lemma 17.4. -/
  err : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
    let ℓ := M.length (.ofReal T) κ
    ∀ ρ r s R : ℝ, ℓ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → ρ < R → ∀ (h b : M.Fld) (x₀ : TorusSite M.N), 0 ≤ b → ∀ u : M.Fld → M.Fld, Measurable u →
      let v : M.Fld → M.Fld := M.testVector r s ρ R h u
      .ofReal (|M.mobTerm ρ (.ofReal R) h κ κ v b| + |M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ b)|) ≤
        .ofReal (D * (J.Λ ^ 2 + Real.log (R / ℓ)) ^ 7 * (ℓ / ρ) ^ (M.α / 10) * √(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ) * M.testSq R h x₀ ℓ ρ s u ^ (1 / 2 : ℝ)
  /-- Proposition 17.5. -/
  sat : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
    let ℓ := M.length (.ofReal T) κ
    ∀ ρ ∈ Set.Icc ℓ (ℓ * (T / ℓ) ^ (1 / 14 : ℝ)),
      let Γ : M.Fld → ℝ := fun k => M.response (.ofReal ρ) k κ (zeroWave M.N) (zeroWave M.N)
      Integrable Γ (M.obsLaw ρ (.ofReal T) 0) ∧ 0 ≤ ℓ ^ M.α - ∫ k, Γ k ∂M.obsLaw ρ (.ofReal T) 0 ∧
      ℓ ^ M.α - ∫ k, Γ k ∂M.obsLaw ρ (.ofReal T) 0 ≤ J.Λ ^ E * (ℓ / ρ) ^ (M.α / 20) * ℓ ^ M.α
  /-- Lemma 17.2. -/
  test : ∀ (ρ r s R T κ' : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → T ≤ Rmax → ρ < R → 0 < κ' →
    4 * M.s₀ ≤ M.length (.ofReal T) κ' → M.length (.ofReal T) κ' ≤ ρ → ∀ u : M.Fld → M.Fld, Measurable u →
      (M.testSq R h x₀ (M.length (.ofReal T) κ') ρ s u < ⊤ → M.IsTestVector ρ (.ofReal R) h (M.testVector r s ρ R h u)) ∧
      ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ' (M.testVector r s ρ R h u k) (M.testVector r s ρ R h u k)) ∂M.obsLaw ρ (.ofReal R) h ≤
        .ofReal (D * M.length (.ofReal T) κ' ^ M.α) * M.testSq R h x₀ (M.length (.ofReal T) κ') ρ s u

/-! ### The order of the constants -/

/-- A statement with constants of Section 16 is a statement of Section 17, for a constant that is chosen before `k` and `Λ`. -/
private theorem toJunction {K : GoodTorusConstants} {P : ObsModel → ℝ → ℝ → Prop} {g₀ : ℝ} (hg₀ : 0 < g₀)
    (h : ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ g₀ → ObsSetting K Rstar εstar gbar Rmax M → P M gbar Rmax) :
    ForJunctionSettings K fun J M Rmax => P M J.gbar Rmax := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 h
  have hsmall := forJunctionConstants_small hg₀
  unfold ForJunctionConstants at hsmall
  refine ⟨r₀, ?_⟩
  filter_upwards [hsmall] with k hk
  filter_upwards [hk] with Λ hΛ Rs hRs
  obtain ⟨ε₀, hε₀, H⟩ := hr₀ Rs hRs
  obtain ⟨s, hs⟩ := hΛ.exists
  exact ⟨ε₀, hε₀, fun M Rm hM => H M _ Rm hs.1.2 hM⟩

private theorem admissible (K : GoodTorusConstants) : ForJunctionSettings K fun _ M Rmax => M.IsAdmissible ∧ 2 ≤ M.s₀ ∧ Rmax ≤ M.N :=
  ⟨2, Eventually.of_forall fun _ => Eventually.of_forall fun _ Rs hRs => ⟨1 / 5, by norm_num, fun _ _ hM => ⟨hM.isAdmissible le_rfl (by linarith), hRs.trans hM.Rstar_le, hM.good.le_side⟩⟩⟩

/-- **The inputs hold**, with constants that depend on `K` and `c₁` only; `D` is at least a given function `A` of `c₁`. -/
theorem exists_inputs (hG : GoodRateBounds.Stmt) (hE : ErrorTerms.Stmt) (hS : ResponseSaturation.Stmt) (hL : LowerJunction.Stmt) (K : GoodTorusConstants) (A : ℝ → ℝ) :
    ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), 0 < c₁ ∧ c₁ ≤ 1 / 8 ∧ ∃ D : ℝ, 1 ≤ D ∧ A c₁ ≤ D ∧ ∃ E : ℝ, ForJunctionSettings K (Inputs c₁ D E) := by
  obtain ⟨Cv, hCv, hv⟩ := testVectors K
  obtain ⟨C₀, -, hg⟩ := hG K
  obtain ⟨E, hs⟩ := hS K
  filter_upwards [weightedConvolution K, obsMobilityBounds K, obsMobilityDefect K, responseDependenceKernel K, responseDependenceForgetKernel K, Shell.sizeFirstMoment K, hE K, hL K,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)]
    with c₁ ⟨C₁, h₁, H₁⟩ ⟨C₂, h₂, g₂, hg₂, H₂⟩ ⟨C₃, h₃, g₃, hg₃, H₃⟩ ⟨C₄, h₄, g₄, hg₄, H₄⟩ ⟨C₅, h₅, g₅, hg₅, H₅⟩ ⟨C₆, h₆, g₆, hg₆, H₆⟩ ⟨C₇, h₇, H₇⟩ H₈ hc
  have hA := le_abs_self (A c₁)
  have hA' := abs_nonneg (A c₁)
  set D := 1 + |A c₁| + Cv + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ with hD
  refine ⟨hc.1, hc.2.le, D, by linarith, by linarith, E, ?_⟩
  refine ((((admissible K).and (hv.and (hg.and (hs.and (H₁.and ((toJunction hg₂ H₂).and ((toJunction hg₃ H₃).and ((toJunction hg₄ H₄).and ((toJunction hg₅ H₅).and
    ((toJunction hg₆ H₆).and (H₇.and (H₈ C₀)))))))))))).with_conditions 0 fun _ => D + 100)).mono ?_
  rintro J M Rmax ⟨⟨-, b1, -, b2, b3⟩, ⟨hM, hs2, hN⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hs0 := hM.s₀_pos
  have hD0 : 0 < D := by linarith
  have hΛ : 0 < J.Λ := by linarith
  have hsize {s : ℝ} (hs : 4 * M.s₀ ≤ s) (x : TorusSite M.N) (k : M.Fld) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_obsSize (by linarith) x k)
  have hrg {R q : ℝ} {k : M.Fld} (hq : q ≤ D) (h : HasRange c₁ R q k) : HasRange c₁ R D k := ⟨h.1, h.2.trans hq⟩
  have hlen {T κ : ℝ} (hT : T ≤ Rmax) (h : M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2)) : 4 * M.s₀ ≤ M.length (.ofReal T) κ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs0.le) (a2 T κ hT h).1
    linarith [Real.add_one_le_exp (2 * J.Λ)]
  refine
    { adm := hM
      two_le := hs2
      le_side := hN
      k_ge := by rw [junctionC₄, junctionC₃] at b1; linarith
      Λ_ge := by linarith
      Λ_ge' := by linarith
      pow_le := b3
      conv := fun R s h x₀ 𝒦 h1 h2 h3 h4 h5 h6 f => ((a4 R s h x₀ 𝒦 h1 h2 h3 h4 h5).1 h6 f).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; linarith)) le_rfl)
      conv_const := fun R s h x₀ 𝒦 h1 h2 h3 h4 h5 b => ((a4 R s h x₀ 𝒦 h1 h2 h3 h4 h5).2 b).trans (ENNReal.ofReal_le_ofReal ?_)
      range := fun R hR => hrg (by linarith) (a5.2.1 R hR)
      defect := fun s R h1 h2 => ?_
      kernel := fun ρ h1 h2 κ h3 h x y => ?_
      forget := fun ρ s h1 h2 h3 κ h4 => ⟨(a8 ρ s h1 h2 h3 κ h4).1, fun k k' x => ((a8 ρ s h1 h2 h3 κ h4).2 k k' x).trans ?_⟩
      size := fun R s h x h1 h2 h3 => (a9 R s h x h1 h2 h3).trans (ENNReal.ofReal_le_ofReal ?_)
      good := fun T κ h1 h2 => ⟨(a2 T κ h1 h2).1, (a2 T κ h1 h2).2.1, (a2 T κ h1 h2).2.2.2⟩
      lower := fun T κ h1 h2 R hR h3 h b x₀ s h4 h5 h6 => a11 T R κ h3 hR.2 h1 ((a2 T κ h1 h2).2.2.1 R hR) h b x₀ s h4 h5 h6
      err := fun T κ h1 h2 ρ r s R h3 h4 h5 h6 h7 h8 h b x₀ h9 u h10 => (a10 T κ h1 h2 ρ r s R h3 h4 h5 h6 h7 h8 h b x₀ h9 u h10).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      sat := a3
      test := fun ρ r s R T κ' h x₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 u hu => ⟨((a1 ρ r s R T κ' h x₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).1 u hu).1,
        ((a1 ρ r s R T κ' h x₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).1 u hu).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩ }
  · have : 0 ≤ starNormSq (c₁ / 8) R x₀ b := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    gcongr
    linarith
  · obtain ⟨k, hk, H⟩ := a6.1 s R h1 h2
    have hs' : 0 < s := by linarith
    refine ⟨k, hrg (by linarith) hk, fun f hf x => (H f hf x).trans ?_⟩
    have h3 : 0 ≤ (Matrix.circulant k *ᵥ (M.smooth s *ᵥ f)) x :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hk.1 _) (Finset.sum_nonneg fun z _ => mul_nonneg (SmoothGrad.smooth_nonneg M s _ _) (hf z))
    gcongr
    linarith
  · obtain ⟨h4, h5⟩ := (a7 ρ h1 h2 κ h3 h h).1 x y
    refine ⟨h4, h5.trans ?_⟩
    have hρ : 0 < ρ := by linarith
    have : 0 ≤ decayWeight c₁ ρ (x - y) := (Real.exp_pos _).le
    gcongr
    linarith
  · have hρ : 0 < ρ := by linarith
    have := hsize (h1.trans h2) x (k - k')
    have hs' : 0 < s := by linarith
    gcongr
    linarith
  · have := hsize (h1.trans h2) x h
    gcongr
    linarith
  · have hℓ := hlen h1 h2
    have hρ : 0 < ρ := by linarith
    have h11 : 0 < M.length (.ofReal T) κ := by linarith
    have h12 : 0 ≤ Real.log (R / M.length (.ofReal T) κ) := Real.log_nonneg ((one_le_div h11).2 (by linarith))
    have h13 : 1 ≤ M.invMob (.ofReal T) κ := by
      have hκ : 0 < κ := h2.elim (fun h => h.rate_pos) fun h => by linarith [h.rate_pos]
      exact (lengthSlopes M hM (.ofReal T) (ENNReal.ofReal_le_ofReal (by linarith)) κ hκ).2.2.2.1
    gcongr
    linarith
  · have : 0 < M.length (.ofReal T) κ' := by linarith
    gcongr
    linarith

end Phi44Eps.Proofs.Sharp
