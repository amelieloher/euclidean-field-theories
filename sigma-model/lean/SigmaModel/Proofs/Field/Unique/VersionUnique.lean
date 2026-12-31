module

public import SigmaModel.Statements.Field.LimitLaws
import SigmaModel.Proofs.Bg.Laws.Wasserstein.HNegSeparable
import Mathlib.Topology.Compactness.Lindelof

/-!
# Uniqueness of continuous field versions (L8266, L8295–L8297)

Proves `FieldProfileVersionUnique.Stmt` and `FieldCutoffVersionUnique.Stmt`.
A countable dense set of times suffices for continuous paths.
-/

public section

open MeasureTheory
open scoped SchwartzMap

namespace SigmaModel

private theorem ae_eq_of_eval_ae_eq {Ω X V : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] [TopologicalSpace V] [T2Space V]
    {P : Measure Ω} {Y Y' : Ω → C(X, V)} (h : ∀ t, ∀ᵐ o ∂P, Y o t = Y' o t) :
    Y =ᵐ[P] Y' := by
  obtain ⟨s, hs, hdense⟩ := TopologicalSpace.exists_countable_dense X
  let : Countable s := hs.to_subtype
  filter_upwards [ae_all_iff.mpr (fun t : s => h t)] with o ho
  exact ContinuousMap.ext (congrFun ((Y o).continuous.ext_on hdense (Y' o).continuous
    fun t ht => ho ⟨t, ht⟩))

theorem FieldProfileVersionUnique.proof : FieldProfileVersionUnique.Stmt := by
  intro n k T _ h f Ω _ P E W Y Y' hY hY'
  apply ae_eq_of_eval_ae_eq
  intro t
  filter_upwards [hY t, hY' t] with o ho ho'
  apply PiLp.ext
  intro i
  exact (ho i.1 i.2).trans (ho' i.1 i.2).symm

private theorem continuous_schwartz_pairing {n : ℕ} {ε : ℝ} (g : 𝓢(E2, ℂ)) :
    Continuous (fun u : HNeg n ε => u.toDistr g) := by
  let V := EuclideanSpace ℂ (Fin n)
  have heval : Continuous fun f : 𝓢'(E2, V) => f g := continuous_eval_const g
  have hbessel := (TemperedDistribution.besselPotential E2 V (-(-ε))).continuous
  have hLp := (Lp.toTemperedDistributionCLM V (volume : Measure E2) 2).continuous
  have htoLp := (BesselPotentialSpace.toLpₗᵢ E2 V (-ε) 2).continuous
  simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply,
    Lp.toTemperedDistributionCLM_apply, BesselPotentialSpace.besselPotential_neg_toLp_eq]
    using heval.comp (hbessel.comp (hLp.comp htoLp))

/-- The open sets of pairs separated by individual tests cover the complement of the diagonal. -/
private theorem exists_countable_separating_tests (n : ℕ) (ε : ℝ) :
    ∃ s : Set (𝓢(E2, ℂ)), s.Countable ∧
      ∀ u v : HNeg n ε, (∀ g ∈ s, u.toDistr g = v.toDistr g) → u = v := by
  classical
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  let D : Set (HNeg n ε × HNeg n ε) := {p | p.1 ≠ p.2}
  let U (g : 𝓢(E2, ℂ)) : Set (HNeg n ε × HNeg n ε) :=
    {p | p.1.toDistr g ≠ p.2.toDistr g}
  have hopen (g : 𝓢(E2, ℂ)) : IsOpen (U g) :=
    (isClosed_eq ((continuous_schwartz_pairing g).comp continuous_fst)
      ((continuous_schwartz_pairing g).comp continuous_snd)).isOpen_compl
  have hcover : D ⊆ ⋃ g, U g := by
    intro p hp
    apply Set.mem_iUnion.mpr
    by_contra! heq
    apply hp
    apply BesselPotentialSpace.ext
    exact DFunLike.ext p.1.toDistr p.2.toDistr fun g => not_not.mp (heq g)
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover U hopen hcover
  refine ⟨s, hs, fun u v heq => ?_⟩
  by_contra hne
  obtain ⟨g, hg, hsep⟩ := Set.mem_iUnion₂.mp (hsub (show (u, v) ∈ D from hne))
  exact hsep (heq g hg)

theorem FieldCutoffVersionUnique.proof : FieldCutoffVersionUnique.Stmt := by
  intro n ε T _ _ h χ _ Ω _ P E W Y Y' hY hY'
  obtain ⟨s, hs, hsep⟩ := exists_countable_separating_tests n ε
  let : Countable s := hs.to_subtype
  apply ae_eq_of_eval_ae_eq
  intro t
  have hagree (g : s) : ∀ᵐ o ∂P, (Y o t).toDistr g = (Y' o t).toDistr g := by
    filter_upwards [hY t g, hY' t g] with o ho ho'
    exact ho.trans ho'.symm
  filter_upwards [ae_all_iff.mpr hagree] with o ho
  exact hsep (Y o t) (Y' o t) (fun g hg => ho ⟨g, hg⟩)

end SigmaModel
