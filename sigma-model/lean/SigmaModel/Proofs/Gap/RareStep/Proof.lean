module

public import SigmaModel.Statements.Gap.Trials
import SigmaModel.Proofs.Gap.RareStep.Tower
import SigmaModel.Proofs.Gap.GoodRing.Ring
import SigmaModel.Proofs.Gap.DirectInfluence.Influence
import SigmaModel.Proofs.Gap.ConditionalDensity.Proof

/-!
# `GapRareStep`: one pair of good rings, P2:L6012–6022

Let `π` be the prescribed law, `ρ` the law, `A` the region between the rings, `E` an event on
`Z ⊆ A` and `G` the event that no side is bad. We condition on all sites off `A`, not only on
the rings: the direct influence across `A`-`B` (GapDirectInfluence, at cost `I(A, B) ≤ 1`)
gives `π(E | off A) ≤ e ρ(E | rings)`. Then `π(E ∩ G | off A)² ≤ π(E | off A) π(G | off A)`,
Cauchy–Schwarz and the domination of the good ring law (GapGoodRing) give the claim with the
constant of GapGoodRing.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapRareStep

/-- With all sites off `A` prescribed, changing the prescriptions on `B` changes the
probability of an event inside `A` by at most the factor `exp I(A, B)`. -/
theorem given_event_le {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hinc : v.increments C c) {A B Z : v.Sites}
    (hAB : Disjoint A B) (hZ : Z ⊆ A) (q q' : v.Array)
    (hq : ∀ x ∉ B, q x = q' x) {E : Set (Z → X)} (hE : MeasurableSet E) :
    v.given (Finset.univ \ A) q {z | (fun x : Z => z x) ∈ E} ≤
      ENNReal.ofReal (Real.exp (interaction C c A B)) *
        v.given (Finset.univ \ A) q' {z | (fun x : Z => z x) ∈ E} := by
  have hr : Measurable fun (z : v.Array) (x : Z) => z x :=
    measurable_pi_iff.2 fun x => measurable_pi_apply _
  have hd : Disjoint Z (Finset.univ \ A) := Finset.disjoint_sdiff.mono_left hZ
  obtain ⟨-, hdens⟩ := (GapConditionalDensity.proof X v C c hC hc hinc).2.2 Z _ hd
  have key : ∀ p : v.Array, v.given (Finset.univ \ A) p {z | (fun x : Z => z x) ∈ E} =
      ∫⁻ z in E, ENNReal.ofReal (v.conditionalDensity Z (Finset.univ \ A)
        (fun x => if h : x ∈ Z then z ⟨x, h⟩ else p x)) ∂Measure.pi (fun _ : Z => v.base) := by
    intro p
    rw [← withDensity_apply _ hE, ← (hdens p).2.2.2, marginal, Measure.map_apply hr hE]
    rfl
  rw [key q, key q', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos := fun p => (hdens q).2.2.1 p
  have h := (abs_le.1 (GapDirectInfluence.proof X v C c hC hc hinc A B Z hAB hZ
    (fun x => if h : x ∈ Z then z ⟨x, h⟩ else q x)
    (fun x => if h : x ∈ Z then z ⟨x, h⟩ else q' x)
    fun x hx => by simp only [hq x hx])).2
  rwa [Real.log_le_iff_le_exp (div_pos (hpos _) (hpos _)), div_le_iff₀ (hpos _)] at h

end GapRareStep

open GapRareStep in
/-- `u.gap.rare-halving`, one good pair, P2:L6012–6022. -/
theorem GapRareStep.proof : GapRareStep.Stmt := by
  intro C c D hC hc hD
  obtain ⟨C₀, hC₀, good⟩ := GapGoodRing.proof C c D hC hc hD
  refine ⟨C₀, hC₀, ?_⟩
  intro X _ _ v hinc k hk Y U₀ V U Yall hYU hU₀ hfac A B hAB hAY _ hcover hI P hPU hPB q Z hZ
    E hE
  have h : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  obtain ⟨hGm, hdom⟩ := good X v hinc k hk Y U₀ V U hYU hU₀ hfac P hPU q
  set G := {z : v.Array | ∀ i, ¬v.badSide (Y i) (U₀ i) z}
  set H := {z : v.Array | (fun x : Z => z x) ∈ E}
  have hHm : MeasurableSet H :=
    (measurable_pi_iff.2 fun x : Z => measurable_pi_apply (x : Site v.w v.w)) hE
  have hgoal : {z : v.Array | (fun x : Z => z x) ∈ E ∧ ∀ i, ¬v.badSide (Y i) (U₀ i) z} =
      H ∩ G := rfl
  rw [hgoal]
  -- the sites off `A`, and the law of the event given the rings
  set T : v.Sites := Finset.univ \ A with hT
  have hPT : P ⊆ T := fun x hx =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 hAB (hPB hx)⟩
  have hYT : Yall ⊆ T := fun x hx =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 hAY hx⟩
  set f : v.Array → ℝ≥0∞ := fun y => v.given Yall y H with hf
  have hfm : Measurable f := (Measure.measurable_coe hHm).comp (h.measurable_given Yall)
  have hfdep : ∀ a b : v.Array, (∀ x ∈ Yall, a x = b x) → f a = f b := fun a b hab => by
    simp only [hf, h.given_congr hab]
  set φ : v.Array → ℝ≥0∞ := fun y => v.given T y H with hφ
  set g : v.Array → ℝ≥0∞ := fun y => v.given T y G with hg
  set a : v.Array → ℝ≥0∞ := fun y => v.given T y (H ∩ G) with ha
  have ham : Measurable a := (Measure.measurable_coe (hHm.inter hGm)).comp (h.measurable_given T)
  have hgm : Measurable g := (Measure.measurable_coe hGm).comp (h.measurable_given T)
  -- conditioning on all sites off `A` costs at most the factor `e`
  have hφf : ∀ y, φ y ≤ ENNReal.ofReal (Real.exp 1) * f y := by
    intro y
    have := h.isProbability_given Yall y
    have hft : f y = ∫⁻ w, φ w ∂v.given Yall y := (h.lintegral_given hYT y hHm).symm
    rw [hft, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt : ∀ᵐ w ∂v.given Yall y, φ y ≤ ENNReal.ofReal (Real.exp 1) * φ w := by
      filter_upwards [h.ae_given Yall y] with w hw
      set w' : v.Array := probPatch B w y with hw'
      have hww' : φ w' = φ w := by
        have : ∀ x ∈ T, w' x = w x := by
          intro x hx
          by_cases hxB : x ∈ B
          · simp [hw', probPatch, hxB]
          · have hxY : x ∈ Yall := by
              have hx' : x ∈ A ∪ B ∪ Yall := hcover ▸ Finset.mem_univ x
              have hxA : x ∉ A := (Finset.mem_sdiff.1 hx).2
              simpa [hxA, hxB] using hx'
            simp [hw', probPatch, hxB, hw x hxY]
        simp only [hφ, h.given_congr this]
      rw [← hww']
      refine (given_event_le hC hc hinc hAB hZ y w' (fun x hx => ?_) hE).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hI)) _)
      simp [hw', probPatch, hx]
    have := lintegral_mono_ae hpt
    rwa [lintegral_const, measure_univ, mul_one] at this
  have := h.isProbability_given P q
  have hsq : ∀ y, a y ^ 2 ≤ ENNReal.ofReal (Real.exp 1) * (f y * g y) := by
    intro y
    rw [sq, ← mul_assoc]
    exact mul_le_mul' ((measure_mono Set.inter_subset_left).trans (hφf y))
      (measure_mono Set.inter_subset_right)
  -- `f g` integrates to `f` on the good event
  have hfg : ∫⁻ y, f y * g y ∂v.given P q = ∫⁻ y in G, f y ∂v.given P q := by
    have hpt : ∀ y, f y * g y = ∫⁻ z, G.indicator f z ∂v.given T y := by
      intro y
      have h1 : ∀ z, G.indicator f z = f z * G.indicator 1 z := fun z => by
        by_cases hz : z ∈ G <;> simp [hz]
      simp_rw [h1]
      rw [lintegral_given_mul h T y (g := G.indicator 1) (measurable_const.indicator hGm)
        (fun a b hab => hfdep a b fun x hx => hab x (hYT hx)), lintegral_indicator_one hGm]
    simp_rw [hpt]
    rw [lintegral_tower h hPT q (hfm.indicator hGm), lintegral_indicator hGm]
  -- domination of the good ring law
  have hring : ∫⁻ y in G, f y ∂v.given P q ≤
      ENNReal.ofReal (Real.exp (C₀ * k)) * ∫⁻ y, f y ∂v.law := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
    obtain ⟨x₀⟩ : Nonempty v.Array := inferInstance
    let ext : (Yall → X) → v.Array := fun u x => if hx : x ∈ Yall then u ⟨x, hx⟩ else x₀ x
    have hext : Measurable ext := by
      refine measurable_pi_iff.2 fun x => ?_
      by_cases hx : x ∈ Yall
      · simp only [ext, dite_eq_left hx]
        exact measurable_pi_apply _
      · simp only [ext, dite_eq_right hx]
        exact measurable_const
    have hr : Measurable fun (z : v.Array) (x : Yall) => z x :=
      measurable_pi_iff.2 fun x => measurable_pi_apply _
    have hF : ∀ μ : Measure v.Array,
        ∫⁻ u, f (ext u) ∂marginal μ Yall = ∫⁻ y, f y ∂μ := by
      intro μ
      rw [marginal, lintegral_map (f := fun u => f (ext u)) (hfm.comp hext) hr]
      exact lintegral_congr fun y => hfdep _ _ fun x hx => by simp [ext, hx]
    rw [← hF, ← hF, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hdom le_rfl
  have hlaw : ∫⁻ y, f y ∂v.law = marginal v.law Z E := by
    rw [marginal, Measure.map_apply
      (measurable_pi_iff.2 fun x : Z => measurable_pi_apply (x : Site v.w v.w)) hE,
      ← GapAnnulus.given_empty v q]
    exact h.lintegral_given (Finset.empty_subset _) q hHm
  calc v.given P q (H ∩ G) ^ 2
      = (∫⁻ y, a y ∂v.given P q) ^ 2 := by
        rw [ha, h.lintegral_given hPT q (hHm.inter hGm)]
    _ ≤ ∫⁻ y, a y ^ 2 ∂v.given P q := sq_lintegral_le _ ham.aemeasurable
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp 1) * (f y * g y) ∂v.given P q := lintegral_mono hsq
    _ = ENNReal.ofReal (Real.exp 1) * ∫⁻ y in G, f y ∂v.given P q := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfg]
    _ ≤ ENNReal.ofReal (Real.exp 1) *
          (ENNReal.ofReal (Real.exp (C₀ * k)) * marginal v.law Z E) :=
        mul_le_mul_right (hlaw ▸ hring) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

end SigmaModel
