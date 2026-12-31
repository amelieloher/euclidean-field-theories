module

public import SigmaModel.Proofs.Prob.Sampler.Sampling

/-!
# Measurable local kernel sampling on a compact support, P2:L4604, L4646
The projected support is compact. A measurable completion lets the sampler use only
the projected input, including at seeds and projected inputs outside the support.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalForwardStage

theorem sample_local_kernel {A B V : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (p : A → B) (hp : Continuous p) {D : Set A} (hD : IsClosed D)
    (e : A) (K : Kernel A V) [IsMarkovKernel K]
    (hK : ∀ a ∈ D, ∀ a' ∈ D, p a = p a' → K a = K a') :
    ∃ F : B × unitInterval → V, Measurable F ∧ ∀ a ∈ D,
      (volume : Measure unitInterval).map (fun u => F (p a,u)) = K a := by
  classical
  let G : Set (B × A) := {z | z.2 ∈ D ∧ p z.2 = z.1}
  have hG : IsClosed G := (hD.preimage continuous_snd).inter
    (isClosed_eq (hp.comp continuous_snd) continuous_fst)
  obtain ⟨f,hf,hfD⟩ := ProbCompactCompletion.proof B A G hG
  have hproj : Prod.fst '' G = p '' D := by
    ext b
    constructor
    · rintro ⟨⟨c,a⟩, ⟨ha,hp⟩, rfl⟩
      exact ⟨a, ha, hp⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(p a,a), ⟨ha,rfl⟩, rfl⟩
  have hprojM : MeasurableSet (Prod.fst '' G) := hproj ▸
    ((hD.isCompact.image hp).isClosed.measurableSet)
  let a (b : B) : A := if h : b ∈ Prod.fst '' G then f ⟨b,h⟩ else e
  have ha : Measurable a := by
    apply measurable_of_restrict_of_restrict_compl hprojM
    · convert hf using 1
      funext b
      exact dite_eq_left b.2
    · have he : ((Prod.fst '' G)ᶜ).domRestrict a = fun _ => e := by
        funext b
        exact dite_eq_right b.2
      rw [he]
      exact measurable_const
  obtain ⟨H,hH,hmap⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨fun z => H (a z.1) z.2, hH.comp ((ha.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro x hx
  have hx' : p x ∈ Prod.fst '' G := ⟨(p x,x),⟨hx,rfl⟩,rfl⟩
  have hspec : a (p x) ∈ D ∧ p (a (p x)) = p x := by
    unfold a
    rw [dite_eq_left hx']
    exact hfD ⟨p x,hx'⟩
  exact (hmap (a (p x))).trans (hK _ hspec.1 _ hx hspec.2)

end SigmaModel.CalForwardStage
