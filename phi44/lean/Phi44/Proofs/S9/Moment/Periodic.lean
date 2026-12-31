module

public import Phi44.Proofs.S9.Moment.Resampling
public import Phi44.Proofs.S9.Moment.Sequences
import Phi44.Proofs.S9.Moment.Calculus
import Mathlib.Tactic.Ring

/-! Comparing local resampling on the torus and on the lattice. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace Phi44.Proofs.Moment

/-- The active sites and all nearest neighbours that enter their energy. -/
@[expose] def neighbourhood (V : Finset Site) : Finset Site :=
  V ∪ (Finset.univ : Finset (Fin 4)).biUnion fun k =>
    V.image (latticeStep k) ∪ V.image (latticeStep k).symm

private theorem modSite_step (N : ℕ) (k : Fin 4) (x : Site) :
    modSite N (latticeStep k x) = torusStep N k (modSite N x) := by
  funext j
  change ((x j + unitVec k j : ℤ) : ZMod N) = (x j : ZMod N) + unitSite k j
  rw [Int.cast_add]
  congr 1
  by_cases hj : j = k
  · subst j
    simp only [unitVec, unitSite, Pi.single_eq_same, Int.cast_one]
  · simp only [unitVec, unitSite, Pi.single_eq_of_ne hj, Int.cast_zero]

private theorem modSite_step_symm (N : ℕ) (k : Fin 4) (x : Site) :
    modSite N ((latticeStep k).symm x) = (torusStep N k).symm (modSite N x) := by
  apply (torusStep N k).injective
  rw [← modSite_step, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem mem_neighbourhood_of_mem {V : Finset Site} {x : Site} (hx : x ∈ V) :
    x ∈ neighbourhood V := Finset.mem_union_left _ hx

private theorem mem_neighbourhood_of_prev {V : Finset Site} {x : Site} (hx : x ∈ V)
    (k : Fin 4) : (latticeStep k).symm x ∈ neighbourhood V :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩)

private theorem mem_neighbourhood_of_next {V : Finset Site} {x : Site} (hx : x ∈ V)
    (k : Fin 4) : latticeStep k x ∈ neighbourhood V :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩)

private theorem energy_periodize (N : ℕ) (V : Finset Site)
    (hN : Set.InjOn (modSite N) (neighbourhood V : Set Site)) (g m a : ℝ)
    (ψ : TorusField N) :
    energy (torusStep N) (V.image (modSite N)) g (SiteData.uniform m a) ψ =
      energy latticeStep V g (SiteData.uniform m a) (periodize N ψ) := by
  have he (k : Fin 4) :
      V.image (modSite N) ∪ (V.image (modSite N)).image (torusStep N k).symm =
      (V ∪ V.image (latticeStep k).symm).image (modSite N) := by
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    simp only [Function.comp_def, modSite_step_symm]
  have hsub (k : Fin 4) : V ∪ V.image (latticeStep k).symm ⊆ neighbourhood V := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact mem_neighbourhood_of_mem hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact mem_neighbourhood_of_prev hy k
  unfold energy SiteData.uniform
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [he k, Finset.sum_image fun x hx y hy => hN (hsub k hx) (hsub k hy)]
    simp only [periodize, ← modSite_step]
    rfl
  · rw [Finset.sum_image fun x hx y hy => hN (mem_neighbourhood_of_mem hx)
      (mem_neighbourhood_of_mem hy)]
    rfl

private noncomputable def imageSiteEquiv (N : ℕ) (V : Finset Site)
    (hN : Set.InjOn (modSite N) (V : Set Site)) : V ≃ ↥(V.image (modSite N)) :=
  Equiv.ofBijective (fun x => ⟨modSite N x, Finset.mem_image_of_mem _ x.property⟩) <| by
    constructor
    · intro x y he
      exact Subtype.ext (hN x.property y.property (congrArg Subtype.val he))
    · intro y
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private theorem periodize_glue_agrees (N : ℕ) (V S : Finset Site)
    (hN : Set.InjOn (modSite N) ((neighbourhood V ∪ S : Finset Site) : Set Site))
    (ψ : TorusField N) (z : ↥(V.image (modSite N)) → ℝ) :
    let E := MeasurableEquiv.piCongrLeft (fun _ : V => ℝ)
      (imageSiteEquiv N V (hN.mono fun _ hx =>
        Finset.mem_union_left _ (mem_neighbourhood_of_mem hx))).symm
    ∀ x ∈ neighbourhood V ∪ S,
      periodize N (extendSpins (V.image (modSite N)) ψ z) x =
        extendSpins V (periodize N ψ) (E z) x := by
  intro E x hx
  by_cases hV : x ∈ V
  · have him := Finset.mem_image_of_mem (modSite N) hV
    change extendSpins (V.image (modSite N)) ψ z (modSite N x) = _
    simp only [extendSpins, hV, him, dite_true, E, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.symm_symm, eq_rec_constant, imageSiteEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
  · have him : modSite N x ∉ V.image (modSite N) := by
      intro hh
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hh
      exact hV ((hN (Finset.mem_union_left _ (mem_neighbourhood_of_mem hy)) hx he) ▸ hy)
    change extendSpins (V.image (modSite N)) ψ z (modSite N x) = _
    simp only [extendSpins, him, hV, dite_false]
    rfl

private theorem energy_congr_neighbourhood (V : Finset Site) (g m a : ℝ)
    {φ ξ : Field} (h : ∀ x ∈ neighbourhood V, φ x = ξ x) :
    energy latticeStep V g (SiteData.uniform m a) φ =
      energy latticeStep V g (SiteData.uniform m a) ξ := by
  unfold energy
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [h x (mem_neighbourhood_of_mem hx), h _ (mem_neighbourhood_of_next hx k)]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [Equiv.apply_symm_apply, h _ (mem_neighbourhood_of_prev hy k), h _ (mem_neighbourhood_of_mem hy)]
  · exact Finset.sum_congr rfl fun x hx => by rw [h _ (mem_neighbourhood_of_mem hx)]

theorem periodic_local_resampling (N : ℕ) [NeZero N] (V S : Finset Site)
    (hN : Set.InjOn (modSite N) ((neighbourhood V ∪ S : Finset Site) : Set Site))
    {g : ℝ} (hg : 0 < g) (m a : ℝ) (ψ : TorusField N)
    {F : Field → ℝ≥0∞} (hF : Measurable F)
    (hS : ∀ φ ξ, (∀ x ∈ S, φ x = ξ x) → F φ = F ξ) :
    ∫⁻ χ, F (periodize N χ) ∂graphLaw (torusStep N) (V.image (modSite N)) g m a ψ =
      ∫⁻ φ, F φ ∂specification g m a V (periodize N ψ) := by
  let W := V.image (modSite N)
  have hV : Set.InjOn (modSite N) (V : Set Site) := hN.mono fun _ hx =>
    Finset.mem_union_left _ (mem_neighbourhood_of_mem hx)
  let e := (imageSiteEquiv N V hV).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) e
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : V => ℝ) e
  have hh (z : W → ℝ) (x : Site) (hx : x ∈ neighbourhood V ∪ S) :
      periodize N (extendSpins W ψ z) x = extendSpins V (periodize N ψ) (E z) x :=
    periodize_glue_agrees N V S hN ψ z x hx
  have he (z : W → ℝ) : spinWeight (torusStep N) W g m a ψ z =
      spinWeight latticeStep V g m a (periodize N ψ) (E z) := by
    unfold spinWeight
    rw [energy_periodize N V (hN.mono fun _ hx => Finset.mem_union_left _ hx), energy_congr_neighbourhood]
    exact fun x hx => hh z x (Finset.mem_union_left _ hx)
  have hf (z : W → ℝ) :
      F (periodize N (extendSpins W ψ z)) = F (extendSpins V (periodize N ψ) (E z)) :=
    hS _ _ fun x hx => hh z x (Finset.mem_union_right _ hx)
  rw [specification_as_tilt hg]
  change _ = ∫⁻ φ, F φ ∂graphLaw latticeStep V g m a (periodize N ψ)
  have hF' : Measurable (fun χ => F (periodize N χ)) := hF.comp (measurable_periodize N)
  rw [graphLaw_lintegral _ _ hg _ _ _ hF',
    graphLaw_lintegral _ _ hg _ _ _ hF]
  change (∫⁻ (z : W → ℝ), ENNReal.ofReal (spinWeight (torusStep N) W g m a ψ z))⁻¹ *
    (∫⁻ (z : W → ℝ), ENNReal.ofReal (spinWeight (torusStep N) W g m a ψ z) *
      F (periodize N (extendSpins W ψ z))) = _
  simp_rw [he, hf]
  rw [hE.lintegral_map_equiv (fun z => ENNReal.ofReal (spinWeight latticeStep V g m a (periodize N ψ) z)) E,
    hE.lintegral_map_equiv (fun z => ENNReal.ofReal (spinWeight latticeStep V g m a (periodize N ψ) z) *
      F (extendSpins V (periodize N ψ) z)) E]

theorem graphLaw_torus_univ (N : ℕ) [NeZero N] {g : ℝ} (hg : 0 < g) (m a : ℝ) :
    graphLaw (torusStep N) Finset.univ g m a 0 = torusGibbsField N m g a := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : TorusSite N => ℝ) _
  have he (z : ↥(Finset.univ : Finset (TorusSite N)) → ℝ) :
      extendSpins Finset.univ 0 z = E z := by
    funext x
    simp only [extendSpins, Finset.mem_univ, dite_true, E, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.subtypeUnivEquiv_symm_apply]
  have hw (z : ↥(Finset.univ : Finset (TorusSite N)) → ℝ) :
      spinWeight (torusStep N) Finset.univ g m a 0 z =
        Real.exp (-torusFieldEnergy N m g a (E z)) := by
    rw [spinWeight, energy_torus, dataTorusEnergy_uniform, he]
  have hi : Integrable (fun z => Real.exp (-torusFieldEnergy N m g a z)) := by
    refine (hE.integrable_comp_emb E.measurableEmbedding).mp ?_
    change Integrable (fun z => Real.exp (-torusFieldEnergy N m g a (E z)))
    simp_rw [← hw]
    exact integrable_spinWeight (torusStep N) Finset.univ hg m a 0
  ext s hs
  have hs' : Measurable (s.indicator (1 : TorusField N → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    graphLaw_lintegral _ _ hg _ _ _ hs', torusGibbsField,
    tilted_eq_inv_smul hi (integral_exp_pos hi), lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul₀ hi.aemeasurable.ennreal_ofReal
      hs'.aemeasurable]
  simp only [hw, he, Pi.mul_apply]
  rw [hE.lintegral_map_equiv (fun z => ENNReal.ofReal (Real.exp (-torusFieldEnergy N m g a z))) E,
    hE.lintegral_map_equiv (fun z => ENNReal.ofReal (Real.exp (-torusFieldEnergy N m g a z)) *
      s.indicator (1 : TorusField N → ℝ≥0∞) z) E]

theorem torus_resampling (N : ℕ) [NeZero N] (V S : Finset Site)
    (hN : Set.InjOn (modSite N) ((neighbourhood V ∪ S : Finset Site) : Set Site))
    {g : ℝ} (hg : 0 < g) (m a : ℝ) {F : Field → ℝ≥0∞} (hF : Measurable F)
    (hS : ∀ φ ξ, (∀ x ∈ S, φ x = ξ x) → F φ = F ξ) :
    ∫⁻ φ, F φ ∂torusLaw N (torusGibbsField N m g a) =
      ∫⁻ φ, (∫⁻ χ, F χ ∂specification g m a V φ) ∂torusLaw N (torusGibbsField N m g a) := by
  have hJ : Measurable (fun φ => ∫⁻ χ, F χ ∂specification g m a V φ) := by
    have he (φ : Field) : specification g m a V φ = graphLaw latticeStep V g m a φ :=
      specification_as_tilt hg m a V φ
    simp_rw [he]
    exact graphLaw_lintegral_measurable latticeStep V hg m a hF
  have hF' : Measurable (fun χ => F (periodize N χ)) := hF.comp (measurable_periodize N)
  rw [torusLaw, lintegral_map hF (measurable_periodize N), lintegral_map hJ (measurable_periodize N),
    ← graphLaw_torus_univ N hg,
    graphLaw_resampling (torusStep N) (Finset.subset_univ (V.image (modSite N))) hg m a 0
      hF']
  exact lintegral_congr fun ψ => periodic_local_resampling N V S hN hg m a ψ hF hS

end Phi44.Proofs.Moment
