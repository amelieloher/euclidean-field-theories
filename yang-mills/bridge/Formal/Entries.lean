import Tracks

/-!
Expose the three inverse entries of a measured track with all
quantifiers on the solution. Even the choice of the source depends
only on the gauge group and the side.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native Weak
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {m : Side} {a : Levels G} {R : Recipe a}
  {N k v i : ℕ} {ε : ℝ} {T : Trail a v}

def fromInverse (μ : Measure (Config G m)) [IsFiniteMeasure μ]
    (w : Forms μ) (P : Test G m) :=
  Real.log (-⟪w,grad μ P⟫_ℝ) - Real.log (∫ Y, P.f Y ∂prior G m)

theorem Track.entries [PreconnectedSpace G.El] (hG : G.Simple)
    (h : Track R ε N k v T) (hk : k ≤ i) (hn : i ≤ N) :
    ∃ hp : IsProbabilityMeasure (law (T i)),
      letI := hp
      let F := Weak.source G (a.S.side i v)
      let u := rotor a v i
      let η := rate a i / 2
      let p := testing a i v u η
      GaugeInvariant (T i).eval ∧ GaugeInvariant F.f ∧
      ∃! w, Inverse (law (T i)) F w ∧
        (∀ X, X = 1 ∨ X = field _ u ∨ X = field _ u⁻¹ →
          GaugeInvariant (p X).f ∧ 0 < ∫ Y, (p X).f Y ∂prior G _ ∧
            0 < -⟪w,grad (law (T i)) (p X)⟫_ℝ) ∧
        Z T i = triple a i v u η (fromInverse (law (T i)) w) := by
  have g := Native.positive h.valid i hk hn
  haveI := g.toGenuine.probability
  have hs := Weak.solved g
  have j := h.panel i hk hn
  refine ⟨inferInstance,invariant h.valid hk hn,source_invariant,
    solution _ _,⟨hs.1,?_,?_⟩,?_⟩
  · intro X hX
    let u := rotor a v i
    let η := rate a i / 2
    have d : Localized a v i X (loc a i v u η) (testing a i v u η X) := by
      rcases hX with rfl|rfl|rfl
      · exact j.flat
      · exact j.plus
      · exact j.minus
    exact ⟨d.invariant,d.haar_mass,(hs.2 _).symm ▸ (d.output_eq hG h.valid hk hn).1⟩
  · have eq : logOutput (law (T i)) =
        fromInverse (law (T i)) (solution _ (Weak.source G (a.S.side i v))) := by
      funext P
      rw [logOutput,hs.2,fromInverse]
    unfold Z observe observeThree
    rw [eq]
  intro y hy
  exact (unique_inverse g _).unique hy.1 hs.1

#print axioms Track.entries

end YM.HS.Flux
