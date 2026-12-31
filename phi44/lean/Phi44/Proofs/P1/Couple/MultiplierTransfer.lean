module

public import Phi44.Proofs.P1.Couple.GaussianCoordinates
public import Phi44.Proofs.P1.Couple.SpanTransfer
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Realizing the modified spectral coordinates on the original coupling
and proving their shift equivariance, as in paper line 3356. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem coupling_span_dense_in_closure {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → E) :
    let S := (Submodule.span ℝ (Set.range a)).topologicalClosure
    let a' (i : ι) : S := ⟨a i, Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_range_self i))⟩
    (Submodule.span ℝ (Set.range a')).topologicalClosure = ⊤ := by
  intro S a'
  apply top_unique
  intro x _
  change x ∈ closure (Submodule.span ℝ (Set.range a') : Set S)
  rw [closure_subtype]
  have hmap : (Submodule.span ℝ (Set.range a')).map S.subtype = Submodule.span ℝ (Set.range a) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  change (x : E) ∈ closure (((Submodule.span ℝ (Set.range a')).map S.subtype : Submodule ℝ E) : Set E)
  rw [hmap]
  exact x.property

private theorem gram_of_pairing_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Site → E) (K : Site → Site → ℝ) (hK : ∀ x y, K x y = K y x)
    (h : ∀ v : Site →₀ ℝ, ‖v.sum (fun x c => c • a x)‖ ^ 2 = gaussianQuadratic K v)
    (x y : Site) : ⟪a x, a y⟫_ℝ = K x y := by
  have hd (z : Site) : ‖a z‖ ^ 2 = K z z := by
    simpa [gaussianQuadratic, Finsupp.sum_single_index, zero_mul] using h (Finsupp.single z 1)
  have hlin : (Finsupp.single x 1 + Finsupp.single y 1 : Site →₀ ℝ).sum
      (fun z c => c • a z) = a x + a y := by
    change Finsupp.linearCombination ℝ a (Finsupp.single x 1 + Finsupp.single y 1) = _
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  have hquad : gaussianQuadratic K (Finsupp.single x 1 + Finsupp.single y 1) =
      K x x + K x y + (K y x + K y y) := by
    unfold gaussianQuadratic
    rw [Finsupp.sum_add_index']
    · rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
      · simp only [one_mul]
        rw [Finsupp.sum_add_index', Finsupp.sum_add_index']
        all_goals simp [Finsupp.sum_single_index, zero_mul, add_mul]
      · simp [zero_mul]
      · simp [zero_mul]
    · simp [zero_mul]
    · intro z c d
      simp only [add_mul]
      exact Finsupp.sum_add
  have hh := h (Finsupp.single x 1 + Finsupp.single y 1)
  rw [hlin, hquad, norm_add_sq_real, hd, hd, hK y x] at hh
  linarith only [hh]

private theorem span_shift {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → E) (L : E →L[ℝ] E) (τ : ι → ι) (h : ∀ i, L (a i) = a (τ i)) :
    ∀ x ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure,
      L x ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure := by
  let S := (Submodule.span ℝ (Set.range a)).topologicalClosure
  have hs : Submodule.span ℝ (Set.range a) ≤ S.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change L (a i) ∈ S
    rw [h]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))
  exact Submodule.topologicalClosure_minimal _ hs
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)

/-- Transfer a family of spectral vectors in the closed span to the
covariance-matched Gaussian field. Pairings and their changes retain
their spectral norms, and shifts are realized on the same coupling. -/
public theorem coupling_realize_spectral_family {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure (Field × Field × Field)) [IsProbabilityMeasure P] (hP : IsShiftInvariant P)
    (K : Site → Site → ℝ) (hG : IsCenteredGaussianField (P.map fun t => t.2.2) K)
    (a u : Site → E)
    (hGram : ∀ x y, ⟪a x, a y⟫_ℝ = K x y)
    (hu : ∀ x, u x ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure)
    (S : Site → E →L[ℝ] E)
    (hSa : ∀ y x, S y (a x) = a (x + y))
    (hSu : ∀ y x, S y (u x) = u (x + y)) :
    ∃ (Y : Field × Field × Field → Field) (z z₀ : Site → Lp ℝ 2 P),
      Measurable Y ∧
      (∀ y : Site, (Y ∘ shiftTriple y) =ᵐ[P] shiftField y ∘ Y) ∧
      (∀ x, (fun t => Y t x) =ᵐ[P] z x) ∧
      (∀ x, (fun t : Field × Field × Field => t.2.2 x) =ᵐ[P] z₀ x) ∧
      (∀ v : Site →₀ ℝ, ‖v.sum (fun x c => c • z x)‖ = ‖v.sum (fun x c => c • u x)‖) ∧
      (∀ v : Site →₀ ℝ, ‖v.sum (fun x c => c • (z₀ x - z x))‖ =
        ‖v.sum (fun x c => c • (a x - u x))‖) ∧
      (∀ K' : Site → Site → ℝ, (∀ x y, K' x y = K' y x) →
        (∀ v : Site →₀ ℝ, ‖v.sum (fun x c => c • u x)‖ ^ 2 = gaussianQuadratic K' v) →
        IsCenteredGaussianField (P.map Y) K') := by
  let Ω := Field × Field × Field
  have hY₀ : Measurable (fun t : Ω => t.2.2) := measurable_snd.comp measurable_snd
  obtain ⟨z₀, hz₀, hvar, hGaussian⟩ := coupling_gaussian_L2_coordinates P _ hY₀ K hG
  let A := (Submodule.span ℝ (Set.range a)).topologicalClosure
  let B := (Submodule.span ℝ (Set.range z₀)).topologicalClosure
  let a' (x : Site) : A := ⟨a x, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self _))⟩
  let u' (x : Site) : A := ⟨u x, hu x⟩
  obtain ⟨U, hU⟩ := coupling_closed_span_isometry a z₀
    (fun x y => (hGram x y).trans (gram_of_pairing_norm z₀ K hG.2.1 hvar x y).symm)
  let z (x : Site) : Lp ℝ 2 P := U (u' x)
  obtain ⟨Y, hY, hrep⟩ := coupling_measurable_field_of_Lp P z
  have hnorm (v : Site →₀ ℝ) :
      ‖v.sum (fun x c => c • z x)‖ = ‖v.sum (fun x c => c • u x)‖ := by
    calc
      _ = ‖B.subtypeₗᵢ (U (v.sum (fun x c => c • u' x)))‖ := by
        simp only [Finsupp.sum, map_sum, map_smul]
        rfl
      _ = ‖A.subtypeₗᵢ (v.sum (fun x c => c • u' x))‖ := by
        simp only [LinearIsometry.norm_map]
      _ = _ := by
        simp only [Finsupp.sum, map_sum, map_smul]
        rfl
  refine ⟨Y, z, z₀, hY, ?_, hrep, hz₀, hnorm, ?_, ?_⟩
  · intro y
    have hm : Measurable (shiftTriple y) := by
      unfold shiftTriple shiftField
      fun_prop
    have hpres : MeasurePreserving (shiftTriple y) P P := ⟨hm, hP y⟩
    let T : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
      (Lp.compMeasurePreservingₗᵢ ℝ (shiftTriple y) hpres).toContinuousLinearMap
    have hT (f : Lp ℝ 2 P) : T f =ᵐ[P] f ∘ shiftTriple y :=
      Lp.coeFn_compMeasurePreserving f hpres
    have hT₀ (x : Site) : T (z₀ x) = z₀ (x + y) := by
      apply Lp.ext
      filter_upwards [hT (z₀ x), hpres.quasiMeasurePreserving.tendsto_ae.eventually (hz₀ x),
        hz₀ (x + y)] with t h₁ h₂ h₃
      exact h₁.trans (h₂.symm.trans h₃)
    let S' := (S y).restrict (span_shift a (S y) (· + y) (hSa y))
    let T' := T.restrict (span_shift z₀ T (· + y) hT₀)
    have hEq : U.toContinuousLinearMap.comp S' = T'.comp U.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro q
      change U (S' q) = T' (U q)
      exact coupling_span_isometry_intertwines a' (fun x => U (a' x))
        (coupling_span_dense_in_closure a) U (fun _ => rfl) S' T' (· + y)
        (fun x => Subtype.ext (hSa y x)) (fun x => Subtype.ext (by
          change T (U (a' x) : Lp ℝ 2 P) = (U (a' (x + y)) : Lp ℝ 2 P)
          rw [hU, hT₀, hU])) q
    have hz (x : Site) : T (z x) = z (x + y) := by
      have hh := congrArg (fun L : A →L[ℝ] B => ((L (u' x) : B) : Lp ℝ 2 P)) hEq
      have hsu : S' (u' x) = u' (x + y) := Subtype.ext (hSu y x)
      change (U (S' (u' x)) : Lp ℝ 2 P) = T (z x) at hh
      rw [hsu] at hh
      exact hh.symm
    have hAll : ∀ᵐ t ∂P, ∀ x, Y (shiftTriple y t) x = Y t (x + y) := ae_all_iff.mpr fun x => by
      filter_upwards [hpres.quasiMeasurePreserving.tendsto_ae.eventually (hrep x),
        hrep (x + y), hT (z x)] with t h₁ h₂ h₃
      calc
        _ = z x (shiftTriple y t) := h₁
        _ = T (z x) t := h₃.symm
        _ = z (x + y) t := congrArg (fun f : Lp ℝ 2 P => f t) (hz x)
        _ = _ := h₂.symm
    exact hAll.mono fun _ h => funext h
  · intro v
    have he (x : Site) : z₀ x - z x = B.subtypeₗᵢ (U (a' x - u' x)) := by
      simp only [map_sub]
      change z₀ x - z x = (U (a' x) : Lp ℝ 2 P) - z x
      rw [hU]
    simp_rw [he]
    calc
      _ = ‖B.subtypeₗᵢ (U (v.sum (fun x c => c • (a' x - u' x))))‖ := by
        simp only [Finsupp.sum, map_sum, map_smul]
      _ = ‖A.subtypeₗᵢ (v.sum (fun x c => c • (a' x - u' x)))‖ := by
        simp only [LinearIsometry.norm_map]
      _ = _ := by
        simp only [Finsupp.sum, map_sum, map_smul, map_sub]
        rfl
  · intro K' hsym hK'
    exact coupling_gaussian_field_of_closed_span P _ hGaussian Y hY z
      (fun x => (U (u' x)).property) hrep K' hsym (fun v => by rw [hnorm, hK'])

end Phi44.Proofs
