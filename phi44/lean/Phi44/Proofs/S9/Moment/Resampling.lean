module

public import Phi44.Proofs.S9.Moment.Kernel
import Phi44.Proofs.S9.Moment.Calculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-! Conditional resampling in a subset of a finite Gibbs system. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Moment

variable {X : Type} [DecidableEq X]

/-- The uniform-data finite-volume law on the full spin field. -/
@[expose] noncomputable def graphLaw (e : Fin 4 → X ≃ X) (U : Finset X)
    (g m a : ℝ) (η : X → ℝ) : Measure (X → ℝ) :=
  (volume.tilted fun z => -energy e U g (SiteData.uniform m a) (extendSpins U η z)).map
    (extendSpins U η)

theorem graphLaw_lintegral (e : Fin 4 → X ≃ X) (U : Finset X) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (η : X → ℝ) {F : (X → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, F φ ∂graphLaw e U g m a η =
      (∫⁻ z, ENNReal.ofReal (spinWeight e U g m a η z))⁻¹ *
        ∫⁻ z, ENNReal.ofReal (spinWeight e U g m a η z) * F (extendSpins U η z) := by
  have he : Measurable (extendSpins U η) := Measurable.of_eval fun x =>
    (continuous_extendSpins U η x).measurable
  have hi := integrable_spinWeight e U hg m a η
  rw [graphLaw, tilted_eq_inv_smul hi (integral_exp_pos hi),
    lintegral_map hF he, lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀ hi.aemeasurable.ennreal_ofReal
    (hF.comp he).aemeasurable

theorem graphLaw_lintegral_measurable [Countable X] (e : Fin 4 → X ≃ X) (U : Finset X) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) {F : (X → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun η => ∫⁻ φ, F φ ∂graphLaw e U g m a η) := by
  let w (p : (X → ℝ) × (U → ℝ)) := ENNReal.ofReal (spinWeight e U g m a p.1 p.2)
  have hc : Continuous (fun p : (X → ℝ) × (U → ℝ) => (((m, a), p.1), p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hw : Measurable w := ((continuous_spinWeight e U g).comp hc).measurable.ennreal_ofReal
  simp_rw [graphLaw_lintegral e U hg m a _ hF]
  exact hw.lintegral_prod_right'.inv.mul
    ((hw.mul (hF.comp (continuous_extendSpins_joint U).measurable)).lintegral_prod_right')

theorem graphLaw_lintegral_congr_exterior (e : Fin 4 → X ≃ X) (U : Finset X) {g : ℝ}
    (hg : 0 < g) (m a : ℝ) {η ξ : X → ℝ} (he : ∀ x ∉ U, η x = ξ x)
    {F : (X → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, F φ ∂graphLaw e U g m a η = ∫⁻ φ, F φ ∂graphLaw e U g m a ξ := by
  have h (z : U → ℝ) : extendSpins U η z = extendSpins U ξ z := by
    funext x
    by_cases hx : x ∈ U
    · simp only [extendSpins, hx, dite_true]
    · simp only [extendSpins, hx, dite_false, he x hx]
  simp only [graphLaw_lintegral e U hg m a _ hF, spinWeight, h]

private theorem residual_eq (e : Fin 4 → X ≃ X) {V U : Finset X} (hVU : V ⊆ U)
    (g : ℝ) (D : SiteData X) {φ ξ : X → ℝ} (h : ∀ x ∉ V, φ x = ξ x) :
    energy e U g D φ - energy e V g D φ = energy e U g D ξ - energy e V g D ξ := by
  let W (A : Finset X) (k : Fin 4) := A ∪ A.image (e k).symm
  let b (ψ : X → ℝ) (k : Fin 4) (y : X) :=
    (ψ y ^ 2 + ψ (e k y) ^ 2) / 2 - D.bond y k * ψ y * ψ (e k y)
  let p (ψ : X → ℝ) (y : X) := D.mass y / 2 * ψ y ^ 2 + g / 4 * ψ y ^ 4 - D.field y * ψ y
  have hW (k : Fin 4) : W V k ⊆ W U k :=
    Finset.union_subset_union hVU (Finset.image_subset_image hVU)
  have hb (ψ : X → ℝ) (k : Fin 4) :
      (∑ y ∈ W U k, b ψ k y) - (∑ y ∈ W V k, b ψ k y) =
        ∑ y ∈ W U k \ W V k, b ψ k y := by
    have hh := Finset.sum_sdiff (f := b ψ k) (hW k)
    linarith only [hh]
  have hp (ψ : X → ℝ) :
      (∑ y ∈ U, p ψ y) - (∑ y ∈ V, p ψ y) = ∑ y ∈ U \ V, p ψ y := by
    have hh := Finset.sum_sdiff (f := p ψ) hVU
    linarith only [hh]
  change ((∑ k, ∑ y ∈ W U k, b φ k y) + ∑ y ∈ U, p φ y) -
      ((∑ k, ∑ y ∈ W V k, b φ k y) + ∑ y ∈ V, p φ y) =
    ((∑ k, ∑ y ∈ W U k, b ξ k y) + ∑ y ∈ U, p ξ y) -
      ((∑ k, ∑ y ∈ W V k, b ξ k y) + ∑ y ∈ V, p ξ y)
  simp only [add_sub_add_comm, ← Finset.sum_sub_distrib, hb, hp]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => ?_
    have hW' := (Finset.mem_sdiff.mp hy).2
    have hy' : y ∉ V := fun hh => hW' (Finset.mem_union_left _ hh)
    have he' : e k y ∉ V := fun hh => hW' (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨e k y, hh, Equiv.symm_apply_apply _ _⟩))
    simp only [b, h y hy', h (e k y) he']
  · exact Finset.sum_congr rfl fun y hy => by simp only [p, h y (Finset.mem_sdiff.mp hy).2]

private theorem glue_union {V W : Finset X} (hVW : Disjoint V W) (η : X → ℝ)
    (z : V → ℝ) (w : W → ℝ) :
    extendSpins (V ∪ W) η (MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hVW (z, w)) =
      extendSpins V (extendSpins W η w) z := by
  funext x
  by_cases hx : x ∈ V
  · have hu := Finset.mem_union_left W hx
    simp only [extendSpins, hx, hu, dite_true]
    exact Equiv.piFinsetUnion_left (fun _ => ℝ) hVW hx hu
  · by_cases hw : x ∈ W
    · have hu := Finset.mem_union_right V hw
      simp only [extendSpins, hx, hw, hu, dite_true, dite_false]
      exact Equiv.piFinsetUnion_right (fun _ => ℝ) hVW hw hu
    · simp only [extendSpins, Finset.mem_union, hx, hw, or_self, dite_false]

private theorem integrate_product_normalized {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]
    {l F : A × B → ℝ≥0∞} {r : B → ℝ≥0∞} (hl : Measurable l) (hF : Measurable F)
    (hr : Measurable r)
    (hl₀ : ∀ b, (∫⁻ a, l (a, b) ∂μ) ≠ 0) (hlTop : ∀ b, (∫⁻ a, l (a, b) ∂μ) ≠ ⊤) :
    (∫⁻ z, l z * r z.2 * F z ∂μ.prod ν) =
      ∫⁻ z, l z * r z.2 *
        ((∫⁻ (a : A), l (a, z.2) ∂μ)⁻¹ * ∫⁻ (a : A), l (a, z.2) * F (a, z.2) ∂μ) ∂μ.prod ν := by
  have hJ : Measurable (fun b => (∫⁻ a, l (a, b) ∂μ)⁻¹ * ∫⁻ a, l (a, b) * F (a, b) ∂μ) :=
    hl.lintegral_prod_left'.inv.mul (hl.mul hF).lintegral_prod_left'
  let J (b : B) := (∫⁻ a, l (a, b) ∂μ)⁻¹ * ∫⁻ a, l (a, b) * F (a, b) ∂μ
  have hm₁ : Measurable (fun z => l z * r z.2 * F z) :=
    (hl.mul (hr.comp measurable_snd)).mul hF
  have hm₂ : Measurable (fun z => l z * r z.2 * J z.2) :=
    (hl.mul (hr.comp measurable_snd)).mul (hJ.comp measurable_snd)
  change (∫⁻ z, l z * r z.2 * F z ∂μ.prod ν) =
    ∫⁻ z, l z * r z.2 * J z.2 ∂μ.prod ν
  rw [lintegral_prod_symm' _ hm₁, lintegral_prod_symm' _ hm₂]
  refine lintegral_congr fun b => ?_
  have hme : Measurable fun a => l (a, b) := hl.comp measurable_prodMk_right
  have hme' : Measurable fun a => l (a, b) * F (a, b) := (hl.mul hF).comp measurable_prodMk_right
  change (∫⁻ a, l (a, b) * r b * F (a, b) ∂μ) = ∫⁻ a, l (a, b) * r b * J b ∂μ
  simp_rw [mul_right_comm _ (r b) (F _), mul_assoc _ (r b) (J b)]
  rw [lintegral_mul_const _ hme', lintegral_mul_const _ hme]
  have hZ := ENNReal.mul_inv_cancel (hl₀ b) (hlTop b)
  dsimp only [J]
  calc
    _ = ((∫⁻ a, l (a, b) ∂μ) * (∫⁻ a, l (a, b) ∂μ)⁻¹) *
        ((∫⁻ a, l (a, b) * F (a, b) ∂μ) * r b) := by rw [hZ, one_mul]
    _ = _ := by ac_rfl

private theorem graphLaw_resampling_union [Countable X] (e : Fin 4 → X ≃ X)
    (V W : Finset X) (hd : Disjoint V W)
    {g : ℝ} (hg : 0 < g) (m a : ℝ) (η : X → ℝ) {F : (X → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, F φ ∂graphLaw e (V ∪ W) g m a η =
      ∫⁻ φ, (∫⁻ ψ, F ψ ∂graphLaw e V g m a φ) ∂graphLaw e (V ∪ W) g m a η := by
  let E := MeasurableEquiv.piFinsetUnion (fun _ : X => ℝ) hd
  have hmE : MeasurePreserving E (volume.prod volume) volume :=
    volume_preserving_piFinsetUnion (fun _ : X => ℝ) hd
  let ξ (w : W → ℝ) := extendSpins W η w
  let Φ (p : (V → ℝ) × (W → ℝ)) := extendSpins V (ξ p.2) p.1
  let H₁ (p : (V → ℝ) × (W → ℝ)) :=
    energy e V g (SiteData.uniform m a) (Φ p)
  let H₂ (w : W → ℝ) := energy e (V ∪ W) g (SiteData.uniform m a) (ξ w) -
    energy e V g (SiteData.uniform m a) (ξ w)
  let L (p : (V → ℝ) × (W → ℝ)) := ENNReal.ofReal (Real.exp (-H₁ p))
  let R (w : W → ℝ) := ENNReal.ofReal (Real.exp (-H₂ w))
  have hξ : Continuous ξ := continuous_pi fun x => continuous_extendSpins W η x
  have hΦ : Continuous Φ := (continuous_extendSpins_joint V).comp
    ((hξ.comp continuous_snd).prodMk continuous_fst)
  have henergy (T : Finset X) : Continuous (energy e T g (SiteData.uniform m a)) := by
    unfold energy SiteData.uniform
    fun_prop
  have hL : Measurable L :=
    (Real.continuous_exp.comp ((henergy V).comp hΦ).neg).measurable.ennreal_ofReal
  have hR : Measurable R :=
    (Real.continuous_exp.comp (((henergy (V ∪ W)).comp hξ).sub ((henergy V).comp hξ)).neg).measurable.ennreal_ofReal
  have hprod (p : (V → ℝ) × (W → ℝ)) :
      ENNReal.ofReal (spinWeight e (V ∪ W) g m a η (E p)) = L p * R p.2 := by
    have hh := residual_eq e (V := V) (Finset.subset_union_left (s₂ := W)) g (SiteData.uniform m a)
      (φ := Φ p) (ξ := ξ p.2) (fun x hx => by simp only [Φ, extendSpins, hx, dite_false])
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, spinWeight,
      glue_union hd η p.1 p.2]
    congr 2
    dsimp only [H₁, H₂, Φ] at *
    linarith only [hh]
  let J (ψ : X → ℝ) := ∫⁻ χ, F χ ∂graphLaw e V g m a ψ
  have hJ : Measurable J := graphLaw_lintegral_measurable e V hg m a hF
  have hJ' (p : (V → ℝ) × (W → ℝ)) :
      J (Φ p) = (∫⁻ (z : V → ℝ), L (z, p.2))⁻¹ * ∫⁻ (z : V → ℝ), L (z, p.2) * F (Φ (z, p.2)) := by
    rw [show J (Φ p) = J (ξ p.2) from graphLaw_lintegral_congr_exterior e V hg m a
      (fun x hx => by simp only [Φ, extendSpins, hx, dite_false]) hF]
    exact graphLaw_lintegral e V hg m a _ hF
  rw [graphLaw_lintegral e (V ∪ W) hg m a η hF, graphLaw_lintegral e (V ∪ W) hg m a η hJ]
  congr 1
  rw [hmE.lintegral_map_equiv (fun z => ENNReal.ofReal (spinWeight e (V ∪ W) g m a η z) *
    F (extendSpins (V ∪ W) η z)) E,
    hmE.lintegral_map_equiv (fun z => ENNReal.ofReal (spinWeight e (V ∪ W) g m a η z) *
      J (extendSpins (V ∪ W) η z)) E]
  have hgl (p : (V → ℝ) × (W → ℝ)) : extendSpins (V ∪ W) η (E p) = Φ p :=
    glue_union hd η p.1 p.2
  simp only [hprod, hgl, hJ']
  exact integrate_product_normalized volume volume hL (hF.comp hΦ.measurable) hR
    (fun w => (spinWeight_ne_zero_top e V hg m a (ξ w)).1)
    (fun w => (spinWeight_ne_zero_top e V hg m a (ξ w)).2)

theorem graphLaw_resampling [Countable X] (e : Fin 4 → X ≃ X)
    {V U : Finset X} (hVU : V ⊆ U)
    {g : ℝ} (hg : 0 < g) (m a : ℝ) (η : X → ℝ) {F : (X → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, F φ ∂graphLaw e U g m a η =
      ∫⁻ φ, (∫⁻ ψ, F ψ ∂graphLaw e V g m a φ) ∂graphLaw e U g m a η := by
  simpa only [Finset.union_sdiff_of_subset hVU] using
    graphLaw_resampling_union e V (U \ V) Finset.disjoint_sdiff hg m a η hF

end Phi44.Proofs.Moment
