module

public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Measure.Prod

/-! # Composition of nondecreasing functions of the noise

Combine the coordinate lists using a pairing of natural numbers. For conditional
composition, independence transfers membership in the upper set to the frozen inputs.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ

private def combine {H : Type*} [Zero H] {n : ℕ} (h : Fin n → ℕ → H) (k : ℕ) : H :=
  if hi : (Nat.unpair k).1 < n then h ⟨_, hi⟩ (Nat.unpair k).2 else 0

private theorem combine_pair {H : Type*} [Zero H] {n : ℕ} (h : Fin n → ℕ → H)
    (i : Fin n) (k : ℕ) : combine h (Nat.pair i k) = h i k := by
  simp [combine, Nat.unpair_pair]

private theorem ae_freeze {Ω C : Type*} {mΩ : MeasurableSpace Ω} [mC : MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ m₁ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) (hind : Indep m₀ m₁ P)
    {A : Ω → C} (hA₀ : Measurable[m₁] A) (hA : Measurable[mΩ] A)
    {D : Set (Ω × C)} (hD : MeasurableSet[m₀.prod inferInstance] D)
    (ha : ∀ᵐ ω ∂P, (ω, A ω) ∈ D) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, (ω, A ω') ∈ D := by
  let : MeasurableSpace Ω := mΩ
  let id₀ : Ω → Ω := id
  have hid : Measurable[mΩ, m₀] id₀ := fun _ hs => hm₀ _ hs
  have hi : @IndepFun Ω Ω C mΩ m₀ mC id₀ A P := by
    change Indep (m₀.comap id₀) (mC.comap A) P
    rw [show m₀.comap id₀ = m₀ from MeasurableSpace.comap_id]
    intro s t hs ht
    exact hind s t hs (hA₀.comap_le t ht)
  have hida : @AEMeasurable Ω Ω m₀ mΩ id₀ P := ⟨_, hid, ae_eq_refl _⟩
  have hAa : @AEMeasurable Ω C mC mΩ A P := ⟨_, hA, ae_eq_refl _⟩
  have hpair : @AEMeasurable Ω (Ω × C) (m₀.prod mC) mΩ
      (fun ω => (id₀ ω, A ω)) P := ⟨_, hid.prodMk hA, ae_eq_refl _⟩
  have hp := hi.map_prod_eq_prod_map_map hida hAa
  have ha' := (@ae_map_iff Ω (Ω × C) mΩ (m₀.prod mC) P _ hpair _ hD).2 ha
  rw [hp] at ha'
  let ν : Measure C := P.map A
  let : MeasurableSpace Ω := m₀
  have hh := Measure.ae_ae_of_ae_prod ha'
  have hsection (ω : Ω) : MeasurableSet {c | (ω, c) ∈ D} :=
    measurable_prodMk_left hD
  have houter : MeasurableSet {ω | ∀ᵐ c ∂ν, (ω, c) ∈ D} :=
    (measurable_measure_prodMk_left (ν := ν) hD.compl) (measurableSet_singleton 0)
  exact ((@ae_map_iff Ω Ω mΩ m₀ P id₀ hida _ houter).1 hh).mono fun ω hω =>
      (ae_map_iff hAa (hsection ω)).1 hω

public theorem condNondecreasingInNoiseComp : CondNondecreasingInNoiseComp.Stmt := by
  classical
  intro l Ω mΩ P _ ξ hξ S 𝓗 hind n F hF D hD hupper hmem Ψ hΨ hmono
  choose h φ hs hm heq hshift using hF
  let e := combine h
  have hes (k : ℕ) : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → e k p = 0 := by
    unfold e combine
    split
    · exact hs _ _
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spaceTimeMeasure l)] with p hp
      exact fun _ => hp
  let A : Ω → (ℕ → ℝ) := fun ω k => ξ (e k) ω
  have hA₀ : Measurable[noiseSigma ξ S] A := by
    let : MeasurableSpace Ω := noiseSigma ξ S
    refine Measurable.of_eval fun k => ?_
    apply Measurable.of_comap_le
    exact le_iSup_of_le (e k) (le_iSup_of_le (hes k) le_rfl)
  have hA : Measurable A :=
    Measurable.of_eval fun k => Foundations.Noise.measurable_eval hξ.toIsWhiteNoise (e k)
  let inputs : Ω × (ℕ → ℝ) → (Fin n → ℝ) :=
    fun p i => φ i (p.1, fun k => p.2 (Nat.pair i k))
  have hinputs : Measurable[𝓗.1.prod inferInstance] inputs := by
    let : MeasurableSpace Ω := 𝓗.1
    exact Measurable.of_eval fun i =>
      (hm i).comp (measurable_fst.prodMk (Measurable.of_eval fun k =>
        (measurable_pi_apply (Nat.pair i k)).comp measurable_snd))
  have hEq : ∀ᵐ ω ∂P, (fun i => F i ω) = inputs (ω, A ω) := by
    filter_upwards [ae_all_iff.2 heq] with ω hω
    funext i
    simpa only [inputs, A, e, combine_pair] using hω i
  have hfreeze : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, inputs (ω, A ω') ∈ D :=
    ae_freeze 𝓗.2 hind hA₀ hA (hinputs hD)
      (by filter_upwards [hmem, hEq] with ω hw he
          change inputs (ω, A ω) ∈ D
          rwa [← he])
  refine ⟨e, fun p => Ψ (p.1, inputs p), hes,
    hΨ.comp (measurable_fst.prodMk hinputs), ?_, ?_⟩
  · filter_upwards [hEq] with ω hω
    rw [hω]
  · filter_upwards [hfreeze, ae_all_iff.2 hshift] with ω hw hω
    intro f hf
    filter_upwards [hw, ae_all_iff.2 fun i => hω i f hf] with ω' hw' hω'
    have hle : inputs (ω, A ω') ≤ inputs (ω, fun k => A ω' k + ⟪f, e k⟫_ℝ) := by
      intro i
      simpa only [inputs, A, e, combine_pair] using hω' i
    exact hmono ω hw' (hupper hle hw') hle

end KPZ
