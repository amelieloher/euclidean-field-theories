module

public import SigmaModel.Proofs.Hist.InverseEnergy.Interaction
public import SigmaModel.Proofs.Hist.InverseEnergy.EnergyTools

/-! # Weighted inverse estimate for HistoryInverseEnergy (P2:L2104–2106) -/

public section

open MeasureTheory

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact
open HistoryInverseOscillation (insertionAllowed)

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem bounded_retained (H : Context d E r) {Z : d.Collection × d.Word → ℂ}
    (hZ : BoundedMeasurable Z) :
    BoundedMeasurable (fun z : d.Collection × d.Word =>
      retainedBirth d E r (fun η => Z (η, z.2)) z.1 z.2) := by
  have := H.finite
  let T := (d.Collection × d.Word) × d.Word
  have hγ : Measurable (fun p : T => p.1.1) := measurable_fst.comp measurable_fst
  have hg : Measurable (fun p : T => p.1.2) := measurable_snd.comp measurable_fst
  have hγh : Measurable (fun p : T => (p.1.1, p.2)) := hγ.prodMk measurable_snd
  have hi := (measurable_insert (d := d)).comp hγh
  have hZ₁ : BoundedMeasurable (fun p : T => Z (Collection.insert p.1.1 p.2, p.1.2)) :=
    hZ.comp (g := fun p : T => (Collection.insert p.1.1 p.2, p.1.2)) (hi.prodMk hg)
  have hZ₂ : BoundedMeasurable (fun p : T => Z (p.1.1, p.1.2)) := hZ.comp measurable_fst
  have hπ : Measurable (Prod.fst : T → d.Collection × d.Word) := measurable_fst
  have hγg := (measurable_insert (d := d)).comp hπ
  have hr : BoundedMeasurable (fun p : T => (d.rate E r (Collection.insert p.1.1 p.1.2) p.2 : ℂ)) :=
    H.rate.ofReal.comp (g := fun p : T => (Collection.insert p.1.1 p.1.2, p.2))
      (hγg.prodMk measurable_snd)
  exact (hr.mul (hZ₁.sub hZ₂)).integral_right _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem retained_term (H : Context d E r) {t : d.Word → ℝ} {Z : d.Collection × d.Word → ℂ}
    (ht₀ : ∀ g, 0 ≤ t g) (hZ : BoundedMeasurable Z) (ht : BoundedMeasurable t) :
    edgeIntegral d E r (fun z => edgeDensity d E r t z * pairing (Z z)
      (retainedBirth d E r (fun η => Z (η, z.2)) z.1 z.2)) ≤
    edgeIntegral d E r (fun z => edgeDensity d E r t z * pairing (Z z)
      (death (fun η => Z (η, z.2)) z.1)) := by
  have := H.finite
  have := H.probability
  let b (z : d.Collection × d.Word) := edgeDensity d E r t z * pairing (Z z)
    (retainedBirth d E r (fun η => Z (η, z.2)) z.1 z.2)
  let a (z : d.Collection × d.Word) := edgeDensity d E r t z * pairing (Z z)
    (death (fun η => Z (η, z.2)) z.1)
  have hrate : BoundedMeasurable (edgeDensity d E r t) := bounded_edgeDensity H ht
  have hb : BoundedMeasurable b := hrate.mul (hZ.pairing (bounded_retained H hZ))
  have ha : BoundedMeasurable a := hrate.mul (hZ.pairing (bounded_death hZ))
  have hs₁ := integral_integral_swap (f := fun γ g => b (γ, g))
    (hb.integrable ((d.π E r).prod (wordMeasure d)))
  have hs₂ := integral_integral_swap (f := fun γ g => a (γ, g))
    (ha.integrable ((d.π E r).prod (wordMeasure d)))
  change edgeIntegral d E r b ≤ edgeIntegral d E r a
  unfold edgeIntegral
  rw [hs₁, hs₂]
  have hb' := hb.comp (g := fun z : d.Word × d.Collection => (z.2, z.1))
    (measurable_snd.prodMk measurable_fst)
  have ha' := ha.comp (g := fun z : d.Word × d.Collection => (z.2, z.1))
    (measurable_snd.prodMk measurable_fst)
  apply integral_mono ((hb'.integral_right _).integrable _) ((ha'.integral_right _).integrable _)
  intro g
  change (∫ γ, b (γ, g) ∂d.π E r) ≤ ∫ γ, a (γ, g) ∂d.π E r
  simp only [b, a, edgeDensity, mul_assoc, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (ht₀ g)
  have hz : BoundedMeasurable (fun η => Z (η, g)) :=
    hZ.comp (g := fun η : d.Collection => (η, g)) (measurable_id.prodMk measurable_const)
  exact retained_nonneg H hz g

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem inverse_form_bound (H : Context d E r)
    (hm : ∀ j, (d.rules j).moving.Nonempty ∧ (d.rules j).moving ⊆ (d.rules j).patch)
    (x : Site R R) (u : ℝ)
    (hrow : ∀ γ g, insertionAllowed d E r γ g →
      (∫ h, |rateDiff d E r γ g h| * (wordCard h / spatialWeight d x u h) ∂wordMeasure d) ≤
        (wordCard g / spatialWeight d x u g) / 2)
    (hcol : ∀ γ g, insertionAllowed d E r γ g →
      (∫ h, |rateDiff d E r γ g h| * wordCard h ∂wordMeasure d) ≤ wordCard g / 2)
    {F G : d.Collection → ℂ} (hf : BoundedMeasurable F) (h : d.inverseEquation E r F G) :
    d.form E r (spatialWeight d x u) G ≤ 4 * d.form E r (spatialWeight d x u) F := by
  have := H.finite
  have := H.probability
  let t := spatialWeight d x u
  let ρ := edgeDensity d E r t
  let U (z : d.Collection × d.Word) := edgeDiff F z.1 z.2
  let Z (z : d.Collection × d.Word) := edgeDiff G z.1 z.2
  let b (z : d.Collection × d.Word) := ρ z * pairing (Z z)
    (retainedBirth d E r (fun η => Z (η, z.2)) z.1 z.2)
  let a (z : d.Collection × d.Word) := ρ z * pairing (Z z) (death (fun η => Z (η, z.2)) z.1)
  let i (z : d.Collection × d.Word) := ρ z * pairing (Z z) (interaction d E r G z.1 z.2)
  let e (z : d.Collection × d.Word) := ρ z * ‖Z z‖ ^ 2
  let f (z : d.Collection × d.Word) := ρ z * ‖U z‖ ^ 2
  let p (z : d.Collection × d.Word) := ρ z * pairing (Z z) (U z)
  have hg : BoundedMeasurable G := ⟨h.1, let ⟨C, _, hC⟩ := h.2.1; ⟨C, hC⟩⟩
  have hZ : BoundedMeasurable Z := bounded_edgeDiff hg
  have hU : BoundedMeasurable U := bounded_edgeDiff hf
  have ht := bounded_spatialWeight (d := d) x u
  have ht₀ (g : d.Word) : 0 ≤ t g := (Real.exp_pos _).le
  have hρ := bounded_edgeDensity H ht
  have hρ₀ (z : d.Collection × d.Word) : 0 ≤ ρ z :=
    mul_nonneg (ht₀ _) (rate_nonneg _ _)
  have he : BoundedMeasurable e := hρ.mul hZ.norm.sq
  have hp : BoundedMeasurable p := hρ.mul (hZ.pairing hU)
  have ha : BoundedMeasurable a := hρ.mul (hZ.pairing (bounded_death hZ))
  have hb : BoundedMeasurable b := hρ.mul (hZ.pairing (bounded_retained H hZ))
  have hi : BoundedMeasurable i := by
    have hD := bounded_interaction_integrand H
      (η := fun p : (d.Collection × d.Word) × d.Word => p.1.1)
      (g := fun p => p.1.2) (h := Prod.snd)
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd hg
    exact hρ.mul (hZ.pairing (hD.integral_right _))
  have hcalc : p = fun z => (e z - (b z - a z)) - i z := by
    funext ⟨γ, g⟩
    by_cases had : insertionAllowed d E r γ g
    · have hz := inverse_increment H h had
      have hpair (v w : ℂ) : pairing (Z (γ, g)) (v + w) =
          pairing (Z (γ, g)) v + pairing (Z (γ, g)) w := by
        simp [pairing, mul_add, Complex.add_re]
      dsimp only [p, U]
      rw [hz]
      simp only [pairing_sub, hpair]
      change ρ (γ, g) * (pairing (Z (γ, g)) (Z (γ, g)) +
        pairing (Z (γ, g)) (death (fun η => Z (η, g)) γ) -
        pairing (Z (γ, g)) (retainedBirth d E r (fun η => Z (η, g)) γ g) -
        pairing (Z (γ, g)) (interaction d E r G γ g)) = _
      rw [pairing_self]
      dsimp only [e, b, a, i]
      ring
    · simp [p, e, a, b, i, ρ, edgeDensity, rate_zero _ _ had]
  have hP : edgeIntegral d E r p = edgeIntegral d E r e -
      (edgeIntegral d E r b - edgeIntegral d E r a) - edgeIntegral d E r i := by
    rw [hcalc, edgeIntegral_sub H (he.sub (hb.sub ha)) hi,
      edgeIntegral_sub H he (hb.sub ha), edgeIntegral_sub H hb ha]
  have hB : edgeIntegral d E r b ≤ edgeIntegral d E r a := retained_term H ht₀ hZ ht
  have hhalf : BoundedMeasurable (fun z => e z / 2) := by
    simp only [div_eq_mul_inv]
    exact he.mul (BoundedMeasurable.const _)
  have hI : edgeIntegral d E r i ≤ edgeIntegral d E r e / 2 := by
    rw [← edgeIntegral_div]
    apply integral_mono ((hi.integral_right _).integrable _) ((hhalf.integral_right _).integrable _)
    intro γ
    change (∫ g, i (γ, g) ∂wordMeasure d) ≤ ∫ g, e (γ, g) / 2 ∂wordMeasure d
    rw [integral_div]
    exact interaction_bound H hm x u hrow hcol hg γ
  have hquarter : BoundedMeasurable (fun z => e z / 4) := by
    simp only [div_eq_mul_inv]
    exact he.mul (BoundedMeasurable.const _)
  have hY := edgeIntegral_mono H (hp.sub hquarter) (hρ.mul hU.norm.sq) (fun z => by
    dsimp only [p, e, f]
    have hy := mul_le_mul_of_nonneg_left (pairing_young (Z z) (U z)) (hρ₀ z)
    linarith only [hy])
  rw [edgeIntegral_sub H hp hquarter, edgeIntegral_div] at hY
  rw [form_eq H ht hg, form_eq H ht hf]
  change edgeIntegral d E r e ≤ 4 * edgeIntegral d E r f
  linarith only [hY, hP, hB, hI]

end

end SigmaModel.HistoryInverseEnergy
