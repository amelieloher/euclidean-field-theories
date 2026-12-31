module

public import SigmaModel.Proofs.Cal.Trace.Coefficient
public import SigmaModel.Proofs.Cal.Trace.Alignment
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence

/-!
# Parameters depending only on dimension and maximum degree in CalTrace,
P2:L5147–5151
-/

public section

namespace SigmaModel.CalTrace

open Cal Bg MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- A choice from the proved existence of the normalized harmonic projection. -/
@[expose] def projection (n l : ℕ) : SpinTensor n l →L[ℝ] SpinTensor n l :=
  if h : 2 ≤ n then Classical.choose (Harmonics.proof n l h) else 0

@[expose] def normalization (n l : ℕ) : ℝ :=
  if h : 2 ≤ n then Classical.choose (Classical.choose_spec (Harmonics.proof n l h)) else 0

theorem projection_spec {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    IsSpinHarmonic (projection n l) (normalization n l) := by
  simpa only [projection, normalization, dite_eq_left hn] using
    Classical.choose_spec (Classical.choose_spec (Harmonics.proof n l hn))

@[expose] def pole (n : ℕ) (hn : 0 < n) : Sph n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

/-- Choose an upper bound for all values at degrees at most d. -/
theorem exists_bounded_degrees (d : ℕ) (F : ℕ → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j ≤ d, F j ≤ K := by
  let S := (Finset.range (d+1)).image F
  obtain ⟨K, hK⟩ := S.finite_toSet.bddAbove
  exact ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), fun j hj =>
    (hK (Finset.mem_image.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, rfl⟩)).trans (le_max_left _ _)⟩

/-- Choose a positive minimum threshold for all pairs of degrees in a finite range. -/
theorem exists_common_nearness (n d : ℕ) (hn : 0 < n) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ hn' : 0 < n, ∀ l m : ℕ, l ≤ d → m ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → Amb n},
        let f := radialTensor (projection n l) (normalization n l) m
        MemLp (fun z => f (u z)) 2 μ → euclidLp μ 2 (fun z => f (u z)) ≤ K →
        MemLp (fun z => u z - (pole n hn' : Amb n)) 2 μ →
        euclidLp μ 2 (fun z => u z - (pole n hn' : Amb n)) ≤ η →
        ‖(∫ z, f (u z) ∂μ) - f (pole n hn' : Amb n)‖ ≤ 1/2 := by
  let I := Fin (d+1)
  have h (j k : I) :=
    continuous_mean_at_pole (f := radialTensor (projection n j.val) (normalization n j.val) k.val)
      (e := (pole n hn : Amb n)) (continuous_radialTensor k.val).continuousAt
      (K := K) (ε := 1/2) (by norm_num)
  choose η hη h using h
  let S := Finset.univ.image (fun p : I × I => η p.1 p.2)
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image id hS
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ht
  refine ⟨t, hp ▸ hη p.1 p.2, fun _ l m hl hm Ω hΩ μ hμ u h1 h2 h3 h4 => ?_⟩
  let j : I := ⟨l, by omega⟩
  let k : I := ⟨m, by omega⟩
  have hmemb : η j k ∈ S := Finset.mem_image.mpr ⟨(j,k), Finset.mem_univ _, rfl⟩
  exact h j k h1 h2 h3 (h4.trans (hmin _ hmemb))

/-- The Fischer polynomials and linear forms have a common bound over the
finitely many degrees used by the tests. -/
theorem uniform_fischer (n dMax : ℕ) (hn : 3 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ d ≤ dMax, ∀ a : Fin n →₀ ℕ, monomialDegree a = d →
      ∃ (B : ∀ j : Fin (d/2+1), SpinTensor n (d-2*j.val) →L[ℝ] ℝ)
        (Q : Fin (d/2+1) → MvPolynomial (Fin n) ℝ),
        (∀ j, ‖B j‖ ≤ K ∧ rotorCoeffNorm (Q j) ≤ K ∧
          (Q j).IsHomogeneous (d-2*j.val)) ∧
        (∀ j u, MvPolynomial.eval (fun h => u h) (Q j) =
          B j (spinHarmonic (projection n (d-2*j.val)) (normalization n (d-2*j.val)) u)) ∧
        ∀ u : Amb n, ‖u‖^2 * monomialValue a u =
          ∑ j : Fin (d/2+1), ‖u‖^(2*j.val+2) * MvPolynomial.eval (fun h => u h) (Q j) := by
  have h (d : ℕ) := exists_bounded_fischer (d := d) hn (projection n) (normalization n)
    (projection_spec (by omega))
  choose C _ h using h
  obtain ⟨K, hK, hb⟩ := exists_bounded_degrees dMax C
  refine ⟨K, hK, fun d hd a ha => ?_⟩
  obtain ⟨B, Q, hQ, he, hs⟩ := h d a ha
  exact ⟨B, Q, fun j => ⟨(hQ j).1.trans (hb d hd), (hQ j).2.1.trans (hb d hd), (hQ j).2.2⟩,
    he, hs⟩

end
end SigmaModel.CalTrace
