module

public import Phi44.Proofs.S1011.Link.HamiltonianFlow
import Phi44.Proofs.S1011.Link.PhaseDensity
import Phi44.Proofs.S1011.Link.Splitting
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stationary trajectories of the link

At a fixed mean, the exact flow preserves the phase-space Gibbs law. Measurability
in the mean and time follows from the same splitting approximations that give
volume domination, so the endpoint can be used directly in a Markov kernel.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped Matrix MatrixOrder ContDiff Topology

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The energy in the density of the position at a fixed link mean. -/
@[expose] noncomputable def linkEnergy (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (a x : X → ℝ) : ℝ :=
  (1 / 2) * ((x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a))) + V x

private theorem contDiff_linkEnergy (S : Matrix X X ℝ) {V : (X → ℝ) → ℝ}
    (hV : ContDiff ℝ ∞ V) (a : X → ℝ) : ContDiff ℝ ∞ (linkEnergy S V a) := by
  unfold linkEnergy dotProduct
  simp only [← mulVecCLM_apply]
  fun_prop

private theorem linkEnergy_lower (S : Matrix X X ℝ) (hS : S.PosDef)
    {V : (X → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, -C * (1 + ∑ i, x i ^ 2) ≤ V x)
    (a x : X → ℝ) : -C * (1 + ∑ i, x i ^ 2) ≤ linkEnergy S V a x := by
  have hh := hS.inv.posSemidef.dotProduct_mulVec_nonneg (x - a)
  have he : 0 ≤ (x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a)) := by simpa only [star_trivial] using hh
  exact (hC x).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) he))

/-- The real covariance square root is symmetric. -/
private theorem isSymm_sqrt (S : Matrix X X ℝ) : (CFC.sqrt S).IsSymm :=
  (CFC.sqrt_nonneg S).isSelfAdjoint.isHermitian.isSymm

private theorem phase_energy_const {W : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ ∞ W) {L : Matrix X X ℝ} (hL : L.IsSymm)
    {γ : ℝ → (X → ℝ) × (X → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ
      (L *ᵥ (γ t).2, -(L *ᵥ coordinateGradient W (γ t).1)) t) :
    W (γ T).1 + kineticEnergy (γ T).2 = W (γ 0).1 + kineticEnergy (γ 0).2 := by
  let H (t : ℝ) := W (γ t).1 + kineticEnergy (γ t).2
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt H (0 : ℝ) t := by
    have h₁ : HasDerivAt (fun s => (γ s).1) (L *ᵥ (γ t).2) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
        (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have h₂ : HasDerivAt (fun s => (γ s).2) (-(L *ᵥ coordinateGradient W (γ t).1)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
        (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    simpa only [H, kineticEnergy] using
      hasDerivAt_hamiltonian_zero (x := fun s => (γ s).1) (p := fun s => (γ s).2)
        (t := t) hL (hW.differentiable (by simp) _) h₁ h₂
  have hc : ContinuousOn H (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun _ _ => le_rfl)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun _ _ => le_rfl)
  exact le_antisymm (ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
    (hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)

/-- Configuration and canonical momentum. -/
abbrev Phase (X : Type*) := (X → ℝ) × (X → ℝ)

omit [DecidableEq X] in
private theorem measurable_approximants {A : (X → ℝ) → X → ℝ}
    {B : (X → ℝ) → (X → ℝ) → X → ℝ}
    (hA : Measurable A) (hB : Measurable (Function.uncurry B)) (n j : ℕ) :
    Measurable (fun p : (ℝ × (X → ℝ)) × Phase X =>
      (splitStep A (B p.1.2) (p.1.1 / (n + 1 : ℕ)))^[j] p.2) := by
  induction j with
  | zero => exact measurable_snd
  | succ j ih =>
    simp only [Function.iterate_succ_apply', splitStep]
    have ht : Measurable (fun p : (ℝ × (X → ℝ)) × Phase X => p.1.1 / (n + 1 : ℕ)) := by
      fun_prop
    have hs : Measurable (fun p : (ℝ × (X → ℝ)) × Phase X => p.1.2) := measurable_fst.snd
    have hp := ih.snd
    have hx := ih.fst.add (ht.smul (hA.comp hp))
    exact hx.prodMk (hp.add (ht.smul (hB.comp (hs.prodMk hx))))

omit [DecidableEq X] in
private theorem split_limit_family {A : (X → ℝ) → X → ℝ}
    {B : (X → ℝ) → (X → ℝ) → X → ℝ} {T : ℝ} {α : (X → ℝ) → Phase X → ℝ → Phase X}
    (hA : ContDiff ℝ 1 A) (hB : ∀ a, ContDiff ℝ 1 (B a))
    (ha : ∀ a z, α a z 0 = z ∧ ∀ t ∈ Icc 0 T,
      HasDerivAt (α a z) (A (α a z t).2, B a (α a z t).1) t)
    (a : X → ℝ) (z : Phase X) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n : ℕ => (splitStep A (B a) (t / (n + 1 : ℕ)))^[n + 1] z)
      atTop (𝓝 (α a z t)) := by
  have hh := tendsto_splitStep hA (hB a) ht.1
    (γ := α a z) (fun s hs => (ha a z).2 s ⟨hs.1, hs.2.trans ht.2⟩)
  rwa [(ha a z).1] at hh

omit [DecidableEq X] in
private theorem measurable_flow_family {A : (X → ℝ) → X → ℝ}
    {B : (X → ℝ) → (X → ℝ) → X → ℝ} {T : ℝ} {α : (X → ℝ) → Phase X → ℝ → Phase X}
    (hA : Measurable A) (hB : Measurable (Function.uncurry B))
    (hlim : ∀ a z t, t ∈ Icc 0 T →
      Tendsto (fun n : ℕ => (splitStep A (B a) (t / (n + 1 : ℕ)))^[n + 1] z)
        atTop (𝓝 (α a z t))) :
    Measurable (fun p : Icc (0 : ℝ) T × ((X → ℝ) × Phase X) =>
      α p.2.1 p.2.2 p.1) := by
  let G (n : ℕ) (p : Icc (0 : ℝ) T × ((X → ℝ) × Phase X)) :=
    (splitStep A (B p.2.1) ((p.1 : ℝ) / (n + 1 : ℕ)))^[n + 1] p.2.2
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_approximants hA hB n (n + 1)).comp
      (((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd.fst).prodMk
        measurable_snd.snd)
  apply measurable_of_tendsto_metrizable hG
  apply tendsto_pi_nhds.mpr
  intro p
  exact hlim p.2.1 p.2.2 p.1 p.1.2

/-- Existence of a jointly measurable Hamiltonian flow, stationary in each
normalisable phase-space Gibbs law. -/
theorem exists_stationary_link_flow (S : Matrix X X ℝ) (hS : S.PosDef)
    {V : (X → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) {k : ℝ} (hfloor : HessianGE (-k) V)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : (X → ℝ) → Phase X → ℝ → Phase X,
      (∀ a z, α a z 0 = z ∧ ∀ t ∈ Icc 0 T, HasDerivAt (α a z)
        (CFC.sqrt S *ᵥ (α a z t).2,
         -(CFC.sqrt S *ᵥ coordinateGradient (linkEnergy S V a) (α a z t).1)) t) ∧
      Measurable (fun p : Icc (0 : ℝ) T × ((X → ℝ) × Phase X) =>
        α p.2.1 p.2.2 p.1) ∧
      ∀ a, HasGibbsDensity (linkEnergy S V a) → ∀ t ∈ Icc 0 T,
        MeasurePreserving (fun z => α a z t)
          ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ)))
          ((linkLaw S V a).prod (centredGaussian (1 : Matrix X X ℝ))) := by
  obtain ⟨C, hC, hC'⟩ := semiconvex_quadratic_lower hV hfloor
  let L := CFC.sqrt S
  let A (p : X → ℝ) := L *ᵥ p
  let B (a x : X → ℝ) := -(L *ᵥ coordinateGradient (linkEnergy S V a) x)
  have hW (a : X → ℝ) := contDiff_linkEnergy S hV a
  have hA : ContDiff ℝ 1 A := by simpa only [A, ← mulVecCLM_apply] using (mulVecCLM L).contDiff
  have hB (a : X → ℝ) : ContDiff ℝ 1 (B a) := by
    simp only [B, ← mulVecCLM_apply]
    exact ((mulVecCLM L).contDiff.comp (contDiff_coordinateGradient (hW a))).neg
  have hBm : Measurable (Function.uncurry B) := by
    have he (p : (X → ℝ) × (X → ℝ)) : B p.1 p.2 =
        -mulVecCLM L (mulVecCLM S⁻¹ (p.2 - p.1) + coordinateGradient V p.2) := by
      change -(L *ᵥ coordinateGradient (linkEnergy S V p.1) p.2) = _
      unfold linkEnergy
      rw [coordinateGradient_linkEnergy S hS.isHermitian V p.1 p.2
        (hV.differentiable (by simp) _)]
      simp only [mulVecCLM_apply]
    simp only [Function.uncurry_def, he]
    have hg := (contDiff_coordinateGradient hV).continuous.measurable
    fun_prop
  have hE (a : X → ℝ) := exists_hamiltonian_flow L (isSymm_sqrt S)
    (linkEnergy S V a) (hW a) hC (linkEnergy_lower S hS hC' a) hT
  choose F hF using hE
  let α (a : X → ℝ) (z : Phase X) (t : ℝ) := F a (z, t)
  have ha (a : X → ℝ) (z : Phase X) : α a z 0 = z ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (α a z) (A (α a z t).2, B a (α a z t).1) t := hF a z
  have hlim := split_limit_family hA hB ha
  have hmeas := measurable_flow_family hA.continuous.measurable hBm hlim
  refine ⟨α, ha, hmeas, fun a hag t ht => ?_⟩
  have hm (z : Phase X) := hlim a z t ht
  have hf : Measurable (fun z => α a z t) := hmeas.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
      Measurable (fun z : Phase X => ((⟨t, ht⟩ : Icc 0 T), (a, z))))
  have hvol := map_le_of_tendsto_measurePreserving (volume.prod volume) hf
    (fun n => (measurePreserving_splitStep hA.continuous.measurable (hB a).continuous.measurable
      (t / (n + 1 : ℕ))).iterate (n + 1)) hm
  have he (z : Phase X) :
      linkEnergy S V a (α a z t).1 + kineticEnergy (α a z t).2 =
        linkEnergy S V a z.1 + kineticEnergy z.2 := by
    have H := phase_energy_const (hW a) (isSymm_sqrt S) (γ := α a z) ht.1
      (fun s hs => (ha a z).2 s ⟨hs.1, hs.2.trans ht.2⟩)
    rwa [(ha a z).1] at H
  exact preserve_phase_density (hW a).continuous.measurable hag hf hvol he

end Phi44.Proofs.Link
