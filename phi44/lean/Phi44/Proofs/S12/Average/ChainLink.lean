module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Proofs.S12.Average.MixedNorm
import Phi44.Proofs.S12.EChain.Marginal

/-!
# Mixed-norm contraction along the observation chain

Step 5 of Proposition 12.7 (paper line 4267), using the one-step
marginals to pass from posterior (L^2) norms to the level norms.
-/

open Filter MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.Average

private theorem cast_embed {A B : ℕ} (h : A = B) :
    MeasurableEmbedding (castField h : TorusField A → TorusField B) := by
  subst B
  exact MeasurableEmbedding.id

private theorem one_step_posterior (C : ObservationChain) (e : ℕ) (h : e ≤ C.M)
    (q : TorusField (C.extSide (e + 1))) :
    C.stepLawUp e 1 (by omega) q = C.stepLaw e h q := by
  change (C.stepLaw e h q).bind Measure.dirac = _
  exact Measure.bind_dirac

/-- A one-link bound in the native two level types. The array has one
row, which can be any row of the increment Hessian or its transfers. -/
public theorem block_link_row_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ)
    (hg : 0 < g) (j : ℕ) (hj : j < M) :
    let C := depthChain b Q M mass g
    let N := C.side (j + 1)
    let e := j + 1
    let V := C.stepEnergy j hj
    let hs := C.side_step j (show j < C.M from hj)
    ∀ (J : C.LinkFamily), C.IsLinkFamily J →
    let Jl := fun (s : TorusField N) (z : TorusField (b * N)) (u : TorusSite (b * N)) (y : TorusSite N) =>
      J e s (castField hs.symm z) (castSite hs.symm u) y
    ∀ K : TorusSite (b * N) → TorusSite N → ℝ≥0∞, ∀ q : ℝ≥0∞,
      (∀ s u y, eLpNorm (fun z => Jl s z u y) 2 (conditionalLaw b V s) ≤ K u y) →
      (∀ u, ∑ y, K u y ≤ q) →
    ∀ a : TorusField (C.extSide e) → TorusSite (C.extSide e) → ℂ,
      (∀ u, Measurable (fun z => a z u)) →
      (∀ u, MemLp (fun z => a z u) 2 (C.extLaw e)) →
    let out := fun s y => C.linkStepExt J e (by change j + 1 ≤ M; omega) (fun z (_ : Unit) u => a z u) s () y
    (∀ y, AEStronglyMeasurable (fun s => out s y) (C.extLaw (e + 1))) →
    ∑ y, eLpNorm (fun s => out s y) 2 (C.extLaw (e + 1)) ≤
        q * ∑ u, eLpNorm (fun z => a z u) 2 (C.extLaw e) := by
  intro C N e V hs J hJ Jl K q hK hq a ha ha₂ out hout
  have he : e ≤ C.M := hj
  let P := C.stepLaw e he
  have hh (n : ℕ) : Measurable (C.H n) :=
    (EChain.continuousFlowEnergy hD b Q M mass g hg n).measurable
  have hP : Measurable P := EChain.measurable_stepLaw C hh e he
  have hbind := EChain.bind_stepLaw C hh e he (hCons b Q M mass g hg e he)
  have hdom (s : TorusField N) : ∃ K : ℝ≥0∞, K < ∞ ∧ P s ≤ K • C.extLaw e := by
    have hh := (hDom b Q M mass g hg e 0 (by change j + 1 + (0 + 1) ≤ M + 1; omega) s).2
    rwa [one_step_posterior C e he s] at hh
  let k (u : TorusSite (C.side j)) (y : TorusSite N) := K (castSite hs u) y
  have hk (s : TorusField N) (u : TorusSite (C.side j)) (y : TorusSite N) :
      MemLp (fun z => J e s z u y) 2 (P s) ∧
        eLpNorm (fun z => J e s z u y) 2 (P s) ≤ k u y := by
    let f := fun z => J e s z u y
    let τ := conditionalLaw b V s
    have hτ : P s = τ.map (castField hs.symm) := rfl
    have hz : (fun z => Jl s z (castSite hs u) y) = f ∘ castField hs.symm := by
      have hh {A B : ℕ} (h : A = B) (x : TorusSite A) :
          castSite h.symm (castSite h x) = x := by subst B; rfl
      funext z
      change J e s (castField hs.symm z) (castSite hs.symm (castSite hs u)) y =
        J e s (castField hs.symm z) u y
      exact congrArg (fun u' => J e s (castField hs.symm z) u' y) (hh hs u)
    have hm : MemLp (fun z => Jl s z (castSite hs u) y) 2 τ :=
      ((hJ.2 j hj) s).memLp (castSite hs u) y
    rw [hz] at hm
    have hm' : MemLp f 2 (P s) := hτ ▸ (cast_embed hs.symm).memLp_map_measure_iff.mpr hm
    refine ⟨hm', ?_⟩
    have hLp : eLpNorm f 2 (P s) = eLpNorm (f ∘ castField hs.symm) 2 τ := by
      rw [hτ]
      exact (cast_embed hs.symm).eLpNorm_map_measure
    rw [hLp, ← hz]
    exact hK s (castSite hs u) y
  have hPoint (s : TorusField N) (y : TorusSite N) :
      ‖out s y‖ₑ ≤ ∑ u, k u y * eLpNorm (fun z => a z u) 2 (P s) := by
    obtain ⟨Cs, hCs, hCs'⟩ := hdom s
    exact one_link_entry_le (P s) (fun z u => J e s z u y) a (fun u => k u y)
      (fun u => (hk s u y).1) (fun u => (ha₂ u).of_measure_le_smul hCs.ne hCs')
      (fun u => (hk s u y).2)
  apply sum_link_columns k (fun u => eLpNorm (fun z => a z u) 2 (C.extLaw e))
    (fun y => eLpNorm (fun s => out s y) 2 (C.extLaw (e + 1))) q ?_ (fun u => hq (castSite hs u))
  intro y
  have h := one_link_marginal_le (C.extLaw (e + 1)) P hP a ha _ (hout y)
    (fun u => k u y) (ae_of_all _ fun s => hPoint s y)
  rw [hbind] at h
  exact h

end Phi44.Proofs.Average
