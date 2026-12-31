module

public import Phi44Eps.Statements.S17.LowerJunction
public import Phi44Eps.Statements.S16.Flux
public import Phi44Eps.Statements.S16.Mobility
public import Phi44Eps.Statements.S16.Cost
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Flux.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Positive
import Phi44Eps.Proofs.S16.Noise.Main
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S17.TestVectors.Main

/-!
# The inputs of the lower junction, with their constants

Paper `paper/phi44eps.tex`, Proposition 17.1, lines 6897–7078. The proof uses eight estimates of Sections 16 and 17. `Inputs c₁ C J M R_max` collects them for one model, with the constants `C` (`Consts`). The constants
are chosen before `k` and `Λ` (`exists_inputs`), and afterwards `Λ` is large and `ḡ`, `δ` are small depending on them (`forJunctionSettings_large`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Lower

/-- The constants of the inputs. -/
structure Consts where
  /-- Lemma 16.1(ii). -/
  pos : ℝ
  /-- Proposition 16.8(i). -/
  start : ℝ
  /-- Proposition 16.8(ii). -/
  growth : ℝ
  /-- Lemma 16.10, the tail. -/
  tail : ℝ
  /-- Lemma 16.6. -/
  noise : ℝ
  /-- Lemma 16.1(iv). -/
  cov : ℝ
  /-- Lemma 16.2(ii), fourth moments. -/
  linear : ℝ
  /-- Lemma 17.2. -/
  test : ℝ

/-- All constants are positive. -/
structure Consts.Pos (C : Consts) : Prop where
  pos : 0 < C.pos
  start : 0 < C.start
  growth : 0 < C.growth
  tail : 0 < C.tail
  noise : 0 < C.noise
  cov : 0 < C.cov
  linear : 0 < C.linear
  test : 0 < C.test

/-- The estimates that enter the proof of the lower junction, for one model. -/
structure Inputs (c₁ : ℝ) (C : Consts) (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ) : Prop where
  adm : M.IsAdmissible
  two_le : 2 ≤ M.s₀
  /-- Lemma 16.1(ii). -/
  positive : ∀ (R : ℝ≥0∞) (r : ℝ) (f : M.Fld), .ofReal (2 * M.s₀) ≤ R → M.s₀ ≤ r → 0 ≤ f → M.smooth r *ᵥ f ≤ C.pos • (M.smooth r *ᵥ (M.mobility R *ᵥ f))
  /-- Proposition 16.8(i). -/
  start : M.cost (4 * M.s₀) ≤ .ofReal C.start
  /-- Proposition 16.8(ii). -/
  growth : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax → M.cost R ≤ .ofReal (C.growth * (R / r) ^ (C.growth * J.gbar)) * M.cost r
  /-- Lemma 16.10, the tail. -/
  tail : ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ κ : ℝ, 0 < κ → κ ≤ M.θ → ∀ (x₀ : TorusSite M.N) (b : M.Fld), 0 ≤ b → ∀ j : ℝ, 0 ≤ j →
    (∀ x, Integrable (fun η => M.flux (.ofReal R) h κ b η x ^ 2) (M.etaLaw (.ofReal R) h)) ∧
    ∫ η, ∑ x with (2 : ℝ) ^ j * R < torusNorm (x - x₀), (1 + torusNorm (x - x₀) / R) ^ 8 * M.flux (.ofReal R) h κ b η x ^ 2 ∂M.etaLaw (.ofReal R) h ≤
      C.tail * (R / M.s₀) ^ 5 * Real.exp (-(c₁ / 8 * (2 : ℝ) ^ j / 4)) * starNormSq (c₁ / 8) R x₀ b
  /-- Lemma 16.6. -/
  noise : ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ < R → ρ ≤ Rmax → ∀ κ' : ℝ, 0 < κ' → ∀ v : M.Fld → M.Fld, M.IsTestVector ρ R h v →
    ∀ (ψ : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient R h ψ V →
    ∀ i₀ : ℕ, 4 * M.s₀ ≤ layerLength ρ i₀ → ∀ w : ℕ → M.Fld → ℝ, (∀ i ∈ Finset.Icc 1 i₀, Measurable (w i) ∧ ∀ k, 0 < w i k) →
      M.TowerIntegrable ρ R h (M.noiseIntegrand ρ R h κ' v V) ∧
      ENNReal.ofReal |M.noiseTerm ρ R h κ' v V| ≤
        .ofReal (C.noise * √(M.d ρ)) * ∑ i ∈ Finset.Icc 1 i₀, M.layerSigmaSq ρ R h κ' v (w i) i ^ (1 / 2 : ℝ) * M.weightedGradSq (layerLength ρ i) R h (w i) V ^ (1 / 2 : ℝ) +
        (.ofReal (2 * M.d ρ) * M.layerVarMean ρ R h κ' v (fun _ => 1) i₀ * .ofReal (M.energy R h V V)) ^ (1 / 2 : ℝ)
  /-- Lemma 16.1(iv), the sum. -/
  cov : ∀ R : ℝ, 2 * M.s₀ ≤ R → R ≤ Rmax → (∀ x, 0 ≤ M.xi (.ofReal R) x 0) ∧ ∑ x, M.xi (.ofReal R) x 0 * Real.exp (4 * c₁ * torusNorm x / R) ≤ C.cov * R ^ M.α
  /-- Lemma 16.2(ii), fourth moments. -/
  linear : ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax →
    (∀ f : M.Fld, eLpNorm (M.centred (.ofReal R) h f) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C.linear * R ^ (M.α / 2) * √(sqNorm f))) ∧
    ∀ x : TorusSite M.N, eLpNorm (M.centred (.ofReal R) h (M.smooth R *ᵥ Pi.single x 1)) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C.linear * R ^ (-((3 - M.α) / 2)))
  /-- Lemma 17.2. -/
  test : ∀ (ρ r s R T κ' : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → T ≤ Rmax → ρ < R → 0 < κ' →
    4 * M.s₀ ≤ M.length (.ofReal T) κ' → M.length (.ofReal T) κ' ≤ ρ →
    let ℓ' := M.length (.ofReal T) κ'
    let t := ρ / ℓ'
    let v : (M.Fld → M.Fld) → M.Fld → M.Fld := M.testVector r s ρ R h
    let Msq : (M.Fld → M.Fld) → ℝ≥0∞ := M.testSq R h x₀ ℓ' ρ s
    (∀ u : M.Fld → M.Fld, Measurable u →
      (Msq u < ⊤ → M.IsTestVector ρ (.ofReal R) h (v u)) ∧
      ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ' (v u k) (v u k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal (C.test * ℓ' ^ M.α) * Msq u) ∧
    ((∀ s' ∈ Set.Icc (4 * M.s₀) ℓ', M.cost s' ≤ .ofReal (Real.exp J.Λ * M.invMob (.ofReal T) κ')) →
      ∃ i₁ : ℕ, i₁ ≤ C.test * (J.Λ + Real.log t) ∧ ∀ u : M.Fld → M.Fld, Measurable u → ∀ i : ℕ, 4 * M.s₀ ≤ layerLength ρ i →
        (1 ≤ i → (.ofReal (M.d ρ) * M.layerSigmaSq ρ (.ofReal R) h κ' (v u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i) ^ (1 / 2 : ℝ) ≤
          .ofReal (C.test * t ^ (-(M.α / 8)) * Real.exp (-(M.α * max ((i : ℝ) - i₁) 0 / 16))) * Msq u ^ (1 / 2 : ℝ)) ∧
        .ofReal (M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (v u) (fun _ => 1) i ≤
          .ofReal (C.test * min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ C.test * (layerLength ρ i / ℓ') ^ (M.α / 4))) * Msq u)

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

private theorem admissible (K : GoodTorusConstants) : ForJunctionSettings K fun _ M _ => M.IsAdmissible ∧ 2 ≤ M.s₀ :=
  ⟨2, Eventually.of_forall fun _ => Eventually.of_forall fun _ Rs hRs => ⟨1 / 5, by norm_num, fun _ _ hM => ⟨hM.isAdmissible le_rfl (by linarith), hRs.trans hM.Rstar_le⟩⟩⟩

/-- `Λ` is large, and `ḡ` and the slope `δ` are small, with `ḡ` smaller than `δ`, depending on a given number `A`. -/
theorem forJunctionSettings_large (K : GoodTorusConstants) (A : ℝ) :
    ForJunctionSettings K fun J _ _ => A ≤ J.Λ ∧ 1 ≤ J.Λ ∧ 0 < J.gbar ∧ A * J.gbar ≤ J.slope ∧ 0 < J.slope ∧ A * J.slope ≤ 1 := by
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with k hk
  filter_upwards [eventually_ge_atTop (max A 1)] with Λ hΛ Rs _
  refine ⟨1, one_pos, fun M _ _ => ?_⟩
  have hA : A ≤ Λ := (le_max_left _ _).trans hΛ
  have h1 : 1 ≤ Λ := (le_max_right _ _).trans hΛ
  have h0 : 0 < Λ := by linarith
  have key (p q : ℝ) (hpq : p + 1 ≤ q) : A * Λ ^ (-q) ≤ Λ ^ (-p) := by
    calc A * Λ ^ (-q) ≤ Λ ^ (1 : ℝ) * Λ ^ (-q) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg h0.le _)
      _ = Λ ^ (1 - q) := by rw [← Real.rpow_add h0, sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  refine ⟨hA, h1, Real.rpow_pos_of_pos h0 _, key _ _ (by nlinarith), Real.rpow_pos_of_pos h0 _, ?_⟩
  have := key 0 k (by linarith)
  simpa [JunctionConstants.slope] using this

private theorem linear_four : ForObsSettings fun _ C M _ Rmax => ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax →
    (∀ f : M.Fld, eLpNorm (M.centred (.ofReal R) h f) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C * R ^ (M.α / 2) * √(sqNorm f))) ∧
    ∀ x : TorusSite M.N, eLpNorm (M.centred (.ofReal R) h (M.smooth R *ᵥ Pi.single x 1)) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C * R ^ (-((3 - M.α) / 2))) := by
  refine CostBounds.forObsSettings_moment obsNaturalSizeLinearBounds 4 fun c₁ C M _ Rmax H R h hR hRm => ?_
  obtain ⟨h1, h2⟩ := H R h hR hRm 4 (by norm_num)
  have e : ENNReal.ofReal 4 = 4 := by norm_num
  rw [e] at h1 h2
  exact ⟨fun f => (h1 f).2, fun x => (h2 x).2⟩

/-- **The inputs hold**, with constants that depend on `K` and `c₁` only. -/
theorem exists_inputs (K : GoodTorusConstants) : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), 0 < c₁ ∧ c₁ ≤ 1 / 8 ∧ ∃ C : Consts, C.Pos ∧ ForJunctionSettings K (Inputs c₁ C) := by
  obtain ⟨Cv, hCv, hv⟩ := testVectors K
  filter_upwards [obsMobilityPositive K, costStart K, costGrowth K, fluxTail K, noiseTermBound K, obsMobilityCovariance K, linear_four K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)]
    with c₁ ⟨C₁, h₁, g₁, hg₁, H₁⟩ ⟨C₂, h₂, g₂, hg₂, H₂⟩ ⟨C₃, h₃, g₃, hg₃, H₃⟩ ⟨C₄, h₄, g₄, hg₄, H₄⟩ ⟨C₅, h₅, g₅, hg₅, H₅⟩ ⟨C₆, h₆, g₆, hg₆, H₆⟩ ⟨C₇, h₇, g₇, hg₇, H₇⟩ hc
  refine ⟨hc.1, hc.2.le, ⟨C₁, C₂, C₃, C₄, C₅, C₆, C₇, Cv⟩, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hCv⟩, ?_⟩
  refine ((admissible K).and ((toJunction hg₁ H₁).and ((toJunction hg₂ H₂).and ((toJunction hg₃ H₃).and ((toJunction hg₄ H₄).and ((toJunction hg₅ H₅).and
    ((toJunction hg₆ H₆).and ((toJunction hg₇ H₇).and hv)))))))).mono ?_
  rintro J M Rmax ⟨⟨a0, a1⟩, a2, a3, a4, a5, a6, a7, a8, a9⟩
  exact ⟨a0, a1, a2, a3.2, fun r R hr hrR hR => (a4 r R hr hrR hR).2.1, a5, a6, fun R h1 h2 => ⟨(a7 R h1 h2).1, (a7 R h1 h2).2.1⟩, a8, a9⟩

end Phi44Eps.Proofs.Lower
