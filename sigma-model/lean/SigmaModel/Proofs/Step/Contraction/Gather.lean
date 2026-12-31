module

public import SigmaModel.Proofs.Step.Contraction.Geometry
public import SigmaModel.Proofs.Step.Contraction.Keys
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! Finite regrouping of the old singletons at the gathered ball, L1804 and L1883. -/

@[expose] public section

namespace SigmaModel.Contraction

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G')

/-- The exact singleton expansion on the tested graph. -/
def SinglesEq : Prop :=
  ∀ (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n),
    (∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u') →
      X.smoothSingles Y P E V = if E = X.T'.bondsIn P then
        ∑ x ∈ X.sites {Y}, ∑ Q ∈ (X.sites P).powerset.filter fun Q => X.regionOf x Q = P,
          ∑ E' ∈ (X.edges P).powerset, X.moved x Q E' (X.F x Q E') Set.univ V else 0

theorem regionKeys_eq_filter (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (x : G) {P B : Finset G'} (hP : P ⊆ B) :
    regionKeys X x P = (sourceKeys X x B).filter fun k => X.regionOf x k.1 = P := by
  ext k
  rw [regionKeys_mem, Finset.mem_filter, keys_mem]
  constructor
  · rintro ⟨hQ, hE, hv, hr⟩
    exact ⟨⟨hQ.trans (sites_mono X hP), hE.trans (bonds_mono X.T (sites_mono X hP)), hv⟩, hr⟩
  · rintro ⟨⟨_, _, hv⟩, hr⟩
    exact ⟨hr ▸ support_in_region X hg hc x k.1,
      hr ▸ graph_in_region X hg hc x k.1 k.2 hv.2.1, hv, hr⟩

noncomputable def ballKeys (x : G) (B : Finset G') : Finset (Key G) :=
  (sourceKeys X x B).filter fun k => X.regionOf x k.1 ⊆ B

theorem ballKeys_mem (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {x : G} {B : Finset G'} {k : Key G} :
    k ∈ ballKeys X x B ↔ ValidKey X.T x k ∧ X.regionOf x k.1 ⊆ B := by
  rw [ballKeys, Finset.mem_filter, keys_mem]
  constructor
  · tauto
  · rintro ⟨hv, hr⟩
    exact ⟨⟨(support_in_region X hg hc x k.1).trans (sites_mono X hr),
      (graph_in_region X hg hc x k.1 k.2 hv.2.1).trans (bonds_mono X.T (sites_mono X hr)),
      hv⟩, hr⟩

theorem transfer_ball {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hs : SinglesEq X)
    (Y : G') (V : Config G' n)
    (hV : ∀ e ∈ X.T'.bondsIn (X.T'.ball X.M' Y), ‖X.T'.diff V e‖ < 4 * X.u') :
    X.transfer Y (X.T'.ball X.M' Y) (X.T'.bondsIn (X.T'.ball X.M' Y)) V =
      ∑ x ∈ X.sites {Y}, ∑ k ∈ ballKeys X x (X.T'.ball X.M' Y), moveKey X x k V := by
  let B := X.T'.ball X.M' Y
  let D := X.T'.bondsIn B
  change X.smoothSingles.gather X.T' X.M' Y B D V = _
  simp only [TermFamily.gather, Finset.Subset.refl, and_self, ite_true, B, D]
  change (∑ P ∈ B.powerset, ∑ E ∈ D.powerset, X.smoothSingles Y P E V) = _
  calc
    _ = ∑ P ∈ B.powerset, ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x P,
        moveKey X x k V := by
      apply Finset.sum_congr rfl
      intro P hP
      have hE : X.T'.bondsIn P ∈ D.powerset :=
        Finset.mem_powerset.mpr (bonds_mono X.T' (Finset.mem_powerset.mp hP))
      calc
        _ = ∑ E ∈ D.powerset, if E = X.T'.bondsIn P then
            ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x P, moveKey X x k V else 0 := by
          apply Finset.sum_congr rfl
          intro E hE
          have he := fun e hm => hV e (Finset.mem_powerset.mp hE hm)
          exact singles_fibre X hF Y P E V he (hs Y P E V he)
        _ = _ := by rw [Finset.sum_ite_eq', ite_eq_left hE]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      have hm : ∀ k ∈ ballKeys X x B, X.regionOf x k.1 ∈ B.powerset := by
        intro k hk
        exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hk).2
      rw [← Finset.sum_fiberwise_of_maps_to hm (fun k => moveKey X x k V)]
      apply Finset.sum_congr rfl
      intro P hP
      rw [regionKeys_eq_filter X hg hc x (Finset.mem_powerset.mp hP)]
      congr 1
      ext k
      simp only [ballKeys, Finset.mem_filter]
      constructor
      · rintro ⟨hk, h⟩
        exact ⟨⟨hk, h ▸ Finset.mem_powerset.mp hP⟩, h⟩
      · tauto

end SigmaModel.Contraction
