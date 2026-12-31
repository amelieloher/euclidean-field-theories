module

public import Phi44.Proofs.S12.OneLink.StepFinal
public import Phi44.Proofs.S12.OneLink.Mult
public import Phi44.Proofs.S12.OneLink.Growth
public import Phi44.Proofs.S12.OneLink.Level
public import Phi44.Proofs.S12.OneLink.Ref
public import Phi44.Proofs.S12.OneLink.Large
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Mathlib.Tactic.Linarith

/-!
# Lemma 12.1 (`l.onelink`): one link
-/

open MeasureTheory Filter
open scoped Topology ENNReal Matrix ContDiff

namespace Phi44.Proofs

public theorem conditionalLinkBounds_of (h1 : Phi44.TransferBounds.Stmt) (h2 : Phi44.HSInverse.OfClassical.Stmt)
    (h3 : Phi44.EnergyExpansion.Stmt) (h4 : Phi44.BoundsAtEveryField.Stmt) (h5 : Phi44.TunedMass.Stmt)
    (h6 : Phi44.GaussianReference.Stmt) (h7 : Phi44.ConditionalLawBounds.Stmt)
    (h8 : Phi44.TransferMatrix.SmoothInParameters.Stmt) (h9 : Phi44.MixtureCoercivity.Stmt)
    (_h10 : Phi44.FlowDomain.Stmt) : Phi44.ConditionalLinkBounds.Stmt := by
  obtain ⟨c9, hc9, H9⟩ := h9
  obtain ⟨_c4, _hc4, H4⟩ := h4
  obtain ⟨cd, hcd, Cd, hCd, hdec⟩ := oneLink_refJ_decay h6 Phi44.Proofs.referenceChainCompose
  -- the absolute constants
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_mem_nhdsWithin
  obtain ⟨c₀, a1, a7, a9, hc₀⟩ := (h1.and (h7.and (H9.and pos))).exists
  obtain ⟨ϱ, a1, a7, a9, a5, a4⟩ := (a1.and (a7.and (a9.and (h5.and H4)))).exists
  obtain ⟨κ, a1, a7, a9, a5, a4⟩ := (a1.and (a7.and (a9.and (a5.and a4)))).exists
  obtain ⟨δ, a1, a7, a9, a5, a4⟩ := (a1.and (a7.and (a9.and (a5.and a4)))).exists
  obtain ⟨Λ, a1, a7, a9, a5, a4⟩ := (a1.and (a7.and (a9.and (a5.and a4)))).exists
  obtain ⟨ζ, a1, a7, a9, hζ⟩ := (a1.and (a7.and (a9.and pos))).exists
  obtain ⟨ϱ', a1, a7, a9, a5, a4, a3, hϱ'⟩ := (a1.and (a7.and (a9.and (a5.and (a4.and (h3.and pos)))))).exists
  obtain ⟨C1, hC1, a1⟩ := a1
  obtain ⟨C7, hC7, a7⟩ := a7
  obtain ⟨C4, hC4, a4⟩ := a4
  have hs0 : 0 < min (min c₀ ϱ') cd := lt_min (lt_min hc₀ hϱ') hcd
  obtain ⟨s, hs⟩ : ∃ s, s = min (min c₀ ϱ') cd := ⟨_, rfl⟩
  rw [← hs] at hs0
  have hsc : s ≤ c₀ := hs ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hsρ : s ≤ ϱ' := hs ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hsd : s ≤ cd := hs ▸ min_le_right _ _
  refine ⟨s / 128, by positivity, ?_⟩
  refine Filter.Eventually.of_forall fun kap => ?_
  have hsm1 := oneLink_eventually_small ζ (4 * C7) 1 hζ one_pos
  have hsm2 := oneLink_eventually_small ζ (C7 * (Real.exp (2 * c₀) * coerciveExpMass c₀)) (1 / 4) hζ (by norm_num)
  filter_upwards [a1, a7, a9, a5, eventually_ge_atTop 3, hsm1, hsm2] with b ha1 ha7 ha9 ha5 hb3 hsm1 hsm2
  intro hbpos hodd
  have : NeZero b := ⟨hbpos.ne'⟩
  obtain ⟨ε₀, hA1, hA7, hA9, hε₀⟩ := (ha1.and (ha7.and (ha9.and pos))).exists
  obtain ⟨CE, hCE, a3b⟩ := a3 b hb3 hodd
  have ha4b := a4 b hb3 hodd
  obtain ⟨CE₁, Cx, Cy, hCE₁, hCx, hCy, hstep⟩ := oneLink_stepfinal h2 h8 b (s := s) (C₁ := C1)
    (C₀ := 2 * Real.exp (8 * C7) * Real.exp 1 * (Real.exp (2 * c₀) + 1)) (CJ := Cd / b) (c9 := c9) hs0 hC1.le
    (by positivity) (by positivity) hc9
  filter_upwards [ha5 hodd, ha4b, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hθ5 hθ4 hθI
  obtain ⟨Λ', hΛ5, hΛ4⟩ := (hθ5.and hθ4).exists
  obtain ⟨ς, hς5, hς4⟩ := (hΛ5.and hΛ4).exists
  obtain ⟨Cb, hCb, hS1, -⟩ := hς4
  intro Q hQ hdr
  have : NeZero Q := ⟨hQ.ne'⟩
  have hθ0 : 0 < θ := hdr.1
  have hQe : Even Q := hdr.2.2.1
  obtain ⟨K, hKb, hK0⟩ := ((hς5 Q hdr).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨c5, hc5, C5, hC5, hCbar⟩ := hKb
  filter_upwards [hCbar] with Cbar hK'
  filter_upwards [hK', eventually_ge_atTop (0 : ℝ)] with K' hg5 hK'0
  have hCF0 := oneLink_firstConst_nonneg b C1 c₀ hC1.le
  have hCE'0 : 0 ≤ CE * (1 + C5 * K') := by positivity
  have hBc0 : 0 ≤ Cb * K ^ 2 := by positivity
  refine ⟨1 + oneLinkFirstConst b C1 c₀ + CE₁ * (CE * (1 + C5 * K')) + Cx * (Cb * K ^ 2) * oneLinkFirstConst b C1 c₀ +
    Cy * (Cx * (Cb * K ^ 2) * oneLinkFirstConst b C1 c₀), by positivity, ?_⟩
  filter_upwards [hg5, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), oneLink_eventually_small_g K ε₀ hε₀] with
    g hg5 hgI hgε
  intro T M hM
  dsimp only
  intro j hj Jl hJl φ' u x y y'
  rw [oneLink_chain_step b Q M (T.lam M) g j hj] at hJl ⊢
  have hg0 : 0 < g := hgI.1
  have hg12 : g ≤ 1 / 2 := hgI.2
  have hlev := oneLink_level ⟨kap, b, θ, Q, Cbar, K', hbpos, hQ⟩ g T ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ rfl hb3 hodd hθ0 hQe
    hg0 hg12 hK0 hC5.le
    (fun M' s' mass hmass => by
      obtain ⟨α, β, hα, hβ, hU, hAll⟩ := (hg5 M' s').2 mass hmass
      refine ⟨α, β, hα, hβ, hU, fun ν r gm hFC m hm => ?_⟩
      obtain ⟨hwin, -, -, -, hper⟩ := hAll ν r gm hFC
      exact ⟨(hwin m hm).2.2.2 mass ⟨hα, hβ⟩, (hper m hm).1, (hper m hm).2.1⟩)
    (fun N _ hN m t H ν r g' hco hg0' hg1 hrem hr => by
      have h := a3b θ ⟨hθ0, by linarith [hθI.2]⟩ (C5 * K') (by positivity) N hN m t H ν r g' hco hg0' hg1 hrem hr
      exact ⟨h.1, h.2.2⟩)
    (fun N _ hN m ε H hadm ν hν t ht a ha hh φ xs =>
      (hS1 N hN m ε H hadm ν hν t ht a ha hh φ).2.2.2.2.2.2.2.1 xs)
    M hM hgε j hj
  obtain ⟨hcp, hc2, hnu, hs0j, hsj, hmixV, hcd, hf0, hpd, hhess, hd3⟩ := hlev
  have hQN : Even (levelSide Q b M (j + 1)) := hQe.mul_right _
  have hB1 := hA1 θ hθI Λ' ς hodd _ hQN j _ hmixV
  have hB7 := hA7 θ hθI Λ' ς hodd _ hQN j _ hmixV φ'
  have hB9 := hA9 θ hθI Λ' ς hodd _ hQN j _ hmixV
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hgj1 : T.coup M j ≤ 1 := by linarith
  have hnu' : T.nu M j ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have := abs_le.mp hnu
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsch1 : (b : ℝ) ^ 2 * schedAt b M θ j ≤ 1 := by
    have := (le_div_iff₀ (show (0 : ℝ) < (b : ℝ) ^ 2 by positivity)).mp hsj
    nlinarith [hθI.2]
  have hJr : ∀ (y : TorusSite (levelSide Q b M (j + 1))) (x : TorusSite (b * levelSide Q b M (j + 1))),
      |refJ b j (levelSide Q b M (j + 1)) (T.nu M j) (schedAt b M θ j) x y| ≤
        Cd / b * Real.exp (-(cd / b) * torusDist x (scaleSite b y)) :=
    fun y x => hdec b hb3 hodd _ hQN j _ _ hnu' hs0j hsch1 x y
  have hCz : 0 ≤ C7 * (b : ℝ) ^ (-ζ) := by positivity
  have hGr := fun w => oneLink_growth (μ := conditionalLaw b (stepEnergy b Q M (T.lam M) g j) φ') φ' (C := C7) hc₀ hCz
    (by linarith [hsm1]) (by rw [show C7 * (b : ℝ) ^ (-ζ) * (Real.exp (2 * c₀) * coerciveExpMass c₀) =
      C7 * (Real.exp (2 * c₀) * coerciveExpMass c₀) * (b : ℝ) ^ (-ζ) by ring]; exact hsm2)
    hB7.2.2.1 hB7.2.2.2.2.1 (hB7.2.2.2.2.2 hf0) w
  have hcoef : CE * (1 + C5 * K' * T.coup M j) * T.coup M j ≤ CE * (1 + C5 * K') * T.coup M j := by
    have := mul_le_of_le_one_right (mul_nonneg hC5.le hK'0) hgj1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCE.le) hcp.le
  have hHB : ∀ (φ : TorusField (b * levelSide Q b M (j + 1))) (x y : TorusSite (b * levelSide Q b M (j + 1))),
      |hessian (stepEnergy b Q M (T.lam M) g j) φ x y -
        (refCov b j (b * levelSide Q b M (j + 1)) (T.nu M j) (schedAt b M θ j))⁻¹ x y| ≤
        (CE * (1 + C5 * K') * T.coup M j) * envGrowth ϱ' (fun _ => 1) ![x, y] φ :=
    fun φ x y => (hhess φ x y).trans (mul_le_mul_of_nonneg_right hcoef (oneLink_envGrowth_nonneg _ _ _))
  have hco : ∀ φ f : TorusField (b * levelSide Q b M (j + 1)), c9 * (f ⬝ᵥ ((-laplacian (b * levelSide Q b M (j + 1)) +
      ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * levelSide Q b M (j + 1))) (TorusSite (b * levelSide Q b M (j + 1))) ℝ)) *ᵥ f)) ≤
      f ⬝ᵥ ((hessian (stepEnergy b Q M (T.lam M) g j) φ + (blockAvg b (levelSide Q b M (j + 1)))ᵀ *
        blockAvg b (levelSide Q b M (j + 1))) *ᵥ f) := by
    intro φ f
    simpa using hB9.2 (fun _ => 1) (oneLink_isMultiplier_one b hc₀.le hζ.le) φ f
  exact hstep _ φ' Jl _ (refJ b j (levelSide Q b M (j + 1)) (T.nu M j) (schedAt b M θ j)) hsc hsρ hsd hCE'0 hBc0 hcp.le
    le_rfl hB9.1 hJl (fun ψ' => (hB1 ψ').1) hco hB7.2.1 hB7.2.2.1 (hB1 φ').2.2
    (oneLink_refJ_eq j (T.nu M j) (schedAt b M θ j) hpd) hHB hd3 hJr hGr y u x y'

end Phi44.Proofs
