module

public import Phi44.Proofs.P1.DynExist.Descent

/-!
# Existence of the critical dynamics on the given probability space
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

theorem target1 (h1 : CriticalPoint.Stmt) (h2 : TunedTori.Stmt) (h4 : TunedFlowExists.Stmt)
    (h6 : FreeStateLaw.Stmt) (h7 : FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (h8 : TorusLangevinExists.Stmt) (h10 : TorusLangevinStationaryReversible.Stmt)
    (h11 : RestrictNoiseIsWhite.Stmt) (h12 : WalkBounds.Stmt) :
    CriticalLangevinExists.Stmt := by
  obtain ⟨g₀, hg₀, hmaster⟩ := master h1 h2 h4 h6 h7 h8 h10 h11 h12
  refine ⟨g₀, hg₀, fun g hg => ?_⟩
  obtain ⟨hW, hM⟩ := hmaster g hg
  refine ⟨hW, fun Ω _ P _ ξ φ₀ hξ hl hind => ?_⟩
  have hae : φ₀ =ᵐ[P] hl.aemeasurable.mk φ₀ := hl.aemeasurable.ae_eq_mk
  have hl' : HasLaw (hl.aemeasurable.mk φ₀) (criticalLaw g) P := hl.congr hae.symm
  have hind' : IndepFun (hl.aemeasurable.mk φ₀) (noiseLpCoordinates latticeNoiseIntensity ξ) P :=
    hind.congr hae (Filter.EventuallyEq.refl _ _)
  obtain ⟨Y, hY, hY0, -, -⟩ := hM Ω P ξ _ hl.aemeasurable.measurable_mk hξ hl' hind'
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Rnd → Ω) (P.prod rnd) P :=
    Measure.quasiMeasurePreserving_fst
  have hY0' : ∀ᵐ q ∂(P.prod rnd), Y 0 q = φ₀ q.1 := by
    filter_upwards [hq.ae hae, hY0] with q h1 h2
    rw [h2, h1]
  obtain ⟨u, h0, hc, hgr, heq⟩ := exists_good_slice hξ hY hY0'
  set φ : ℝ → Ω → Field := fun t ω => if t = 0 then φ₀ ω else Y t (ω, u) with hφ
  have hφ0 : φ 0 = φ₀ := funext fun ω => by simp [hφ]
  have hfun : ∀ ω, Y 0 (ω, u) = φ₀ ω → (fun s => φ s ω) = fun s => Y s (ω, u) := fun ω h => funext fun s => by
    by_cases hs : s = 0
    · subst hs; simp [hφ, h]
    · simp [hφ, hs]
  refine ⟨φ, hφ0, ?_⟩
  exact
    { noise := hξ
      initial_law := hφ0 ▸ hl
      indep := hφ0 ▸ hind
      continuous := by
        filter_upwards [h0, hc] with ω h0 hc x
        have := congrFun (hfun ω h0) 
        simpa only [this] using hc x
      growth := by
        filter_upwards [h0, hgr] with ω h0 hgr t
        rw [hfun ω h0]; exact hgr t
      integral_eq := fun t ht x => by
        filter_upwards [h0, heq t ht x] with ω h0 he
        have e := hfun ω h0
        have e0 : φ 0 ω = Y 0 (ω, u) := congrFun e 0
        have et : φ t ω = Y t (ω, u) := congrFun e t
        have hint : ∀ s, φ s ω = Y s (ω, u) := fun s => congrFun e s
        rw [et, e0]
        simp only [hint]
        exact he }

end Phi44.Proofs.DynExist
