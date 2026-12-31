module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Separation.Lemmas

/-!
# Continuous branches of the complex logarithm

Local differentiability and uniqueness on connected sets, used in P2:L5263–5268.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.EntropyLogBranch

/-- A continuous logarithm of a holomorphic function on an open set is holomorphic. -/
theorem differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U)
    {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (hG : ContinuousOn G U)
    (hexp : EqOn (Complex.exp ∘ G) F U) : DifferentiableOn ℂ G U := by
  intro z hz
  have hFn := (hF z hz).differentiableAt (hU.mem_nhds hz)
  have hGn := (hG z hz).continuousAt (hU.mem_nhds hz)
  have heq : Complex.exp ∘ G =ᶠ[𝓝 z] F :=
    Filter.mem_of_superset (hU.mem_nhds hz) fun w hw => hexp hw
  exact (HasDerivAt.of_comp_left hGn (Complex.hasDerivAt_exp (G z))
    hFn.hasDerivAt (Complex.exp_ne_zero _) heq).differentiableAt.differentiableWithinAt

/-- Two continuous logarithms with a common value agree throughout a preconnected set. -/
theorem eqOn_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {G H : X → ℂ}
    (hG : ContinuousOn G S) (hH : ContinuousOn H S)
    (hexp : EqOn (Complex.exp ∘ G) (Complex.exp ∘ H) S)
    {x : X} (hx : x ∈ S) (heq : G x = H x) : EqOn G H S := by
  let D : X → ℂ := fun y => G y - H y
  have hD : ContinuousOn D S := hG.sub hH
  have hsubset : D '' S ⊆ Complex.exp ⁻¹' {1} := by
    rintro _ ⟨y, hy, rfl⟩
    exact Set.mem_singleton_iff.mpr (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (hexp hy))
  have hcount : (Complex.exp ⁻¹' ({1} : Set ℂ)).Countable :=
    Complex.countable_preimage_exp.mpr (Set.countable_singleton _)
  have hsingle := hcount.isTotallyDisconnected (D '' S) hsubset (hS.image D hD)
  intro y hy
  have h := hsingle (mem_image_of_mem D hy) (mem_image_of_mem D hx)
  change G y - H y = G x - H x at h
  rw [heq, sub_self] at h
  exact sub_eq_zero.mp h

/-- A holomorphic nonvanishing function on a simply connected open set admits a
holomorphic logarithm with any prescribed compatible value at a base point. -/
theorem exists_normalized {U : Set ℂ} (hU : IsOpen U) (hc : IsSimplyConnected U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (hnz : ∀ z ∈ U, F z ≠ 0)
    {x c : ℂ} (hx : x ∈ U) (hec : Complex.exp c = F x) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ EqOn (Complex.exp ∘ G) F U ∧ G x = c := by
  have hzero : 0 ∉ F '' U := by
    rintro ⟨z, hz, heq⟩
    exact hnz z hz heq
  obtain ⟨L, hL, heL⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hc hU hF.continuousOn hzero
  let G : ℂ → ℂ := fun z => L z - L x + c
  have heG : EqOn (Complex.exp ∘ G) F U := by
    intro z hz
    change Complex.exp (L z - L x + c) = F z
    rw [Complex.exp_add, Complex.exp_sub, show Complex.exp (L z) = F z from heL hz,
      show Complex.exp (L x) = F x from heL hx, hec]
    exact div_mul_cancel₀ _ (hnz x hx)
  have hGc : ContinuousOn G U := (hL.sub continuousOn_const).add continuousOn_const
  exact ⟨G, differentiableOn_of_exp_eq hU hF hGc heG, heG, by simp [G]⟩

end SigmaModel.EntropyLogBranch
