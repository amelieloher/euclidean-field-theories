module

public import SigmaModel.Proofs.Drift.MapRegularity.SquareCorrectionLimit
public import SigmaModel.Proofs.Drift.MapRegularity.PlaneLineTransfer
public import SigmaModel.Proofs.Drift.MapRegularity.FiniteUniform

/-!
# Plane correction assembly, L2302 and L2343–2348.

The pointwise square limits define the plane correction on the shared
open interval. Uniform line estimates pass to the limit at unit directions;
the arbitrary-direction estimates give smoothness at all direction vectors.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace SigmaModel.DriftMapRegularity

theorem plane_correction_assembly {d m : ℕ} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    (A A' : DriftTensors d Lattice)
    {r c M δ : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hval : ∀ u ∈ Ioo (-r) (1+r), ∀ (p : Fin 2) (I : Fin (m+1) → Lattice)
      (w : Fin (m+1) → Amb d), ∀ _hw : (∀ i, ‖w i‖ ≤ 1),
      ∃ V, Tendsto (fun q : ℕ =>
        let P := Periods.square (L*(q+3)) (L*(q+3))
        let Q := Periods.square (q+3) (q+3)
        let D := driftFiniteCorrections (driftAverageMatrix (ordinaryGrid φ L) P Q)
          ((A.fold P).mix (A'.fold P) u) (m+1)
        (if p = 0 then D.1 else D.2) (Q.proj ∘ I) w) atTop (𝓝 V))
    (hfold : ∀ u ∈ Ioo (-r) (1+r), ∀ q : ℕ,
      let P := Periods.square (L*(q+3)) (L*(q+3))
      (A.mix A' u).fold P = (A.fold P).mix (A'.fold P) u)
    (hjet : ∀ (q : ℕ) (p : Fin 2) (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d),
      let P := Periods.square (L*(q+3)) (L*(q+3))
      let Q := Periods.square (q+3) (q+3)
      let T (u : ℝ) := (A.fold P).mix (A'.fold P) u
      let D (u : ℝ) :=
        let D' := driftFiniteCorrections (driftAverageMatrix (ordinaryGrid φ L) P Q) (T u) (m+1)
        if p = 0 then D'.1 (Q.proj ∘ I) w else D'.2 (Q.proj ∘ I) w
      (∀ u ∈ Ioo (-r) (1+r), ContDiffAt ℝ 4 D u) ∧
      (∀ u ∈ Ioo (-r) (1+r), ∀ j ≤ 4,
        Real.exp (c * ⨆ i : Fin (m+1), ⨆ l : Fin (m+1), Q.dist (Q.proj (I i)) (Q.proj (I l))) *
          |iteratedDeriv j D u| ≤ directionFactor w * M * δ^j) ∧
      (∀ u ∈ Ioo (-r) (1+r), ∀ j ≤ 4, (∀ i, ‖w i‖ ≤ 1) →
        Real.exp (c * ⨆ i : Fin (m+1), ⨆ l : Fin (m+1), Q.dist (Q.proj (I i)) (Q.proj (I l))) *
          |iteratedDeriv j D u| ≤ M * δ^j)) :
    ∃ (D : ℝ → Fin 2 → DriftTensor d Lattice (m+1)),
      (∀ u ∈ Ioo (-r) (1+r), IsDriftPlaneCorrections φ L (A.mix A' u) (m+1) (D u)) ∧
      DriftCorrectionLineBound (fun x y => euclNorm (y-x)) c M (ENNReal.ofReal δ) D := by
  classical
  let f (q : ℕ) (u : ℝ) (p : Fin 2) (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :=
    let P := Periods.square (L*(q+3)) (L*(q+3))
    let Q := Periods.square (q+3) (q+3)
    let D := driftFiniteCorrections (driftAverageMatrix (ordinaryGrid φ L) P Q)
      ((A.fold P).mix (A'.fold P) u) (m+1)
    if p = 0 then D.1 (Q.proj ∘ I) w else D.2 (Q.proj ∘ I) w
  have hl (u : ℝ) (hu : u ∈ Ioo (-r) (1+r)) (p : Fin 2)
      (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
      ∃ V, Tendsto (fun q => f q u p I w) atTop (𝓝 V) := by
    obtain ⟨V,hV⟩ := hval u hu p I (normalizedDirections w) (normalizedDirections_norm w)
    refine ⟨directionFactor w * V, (hV.const_mul (directionFactor w)).congr fun q => ?_⟩
    have he := (finite_corrections_direction_normalization
      (driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L*(q+3)) (L*(q+3)))
        (Periods.square (q+3) (q+3)))
      ((A.fold (Periods.square (L*(q+3)) (L*(q+3)))).mix
        (A'.fold (Periods.square (L*(q+3)) (L*(q+3)))) u)
      ((Periods.square (q+3) (q+3)).proj ∘ I) w p).symm
    by_cases hp : p = 0 <;> simpa only [f,hp,ite_true,ite_false] using he
  let D : ℝ → Fin 2 → DriftTensor d Lattice (m+1) := fun u p I w =>
    if hu : u ∈ Ioo (-r) (1+r) then (hl u hu p I w).choose else 0
  have hlim (u : ℝ) (hu : u ∈ Ioo (-r) (1+r)) (p : Fin 2)
      (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
      Tendsto (fun q => f q u p I w) atTop (𝓝 (D u p I w)) := by
    dsimp only [D]
    rw [dite_eq_left hu]
    exact (hl u hu p I w).choose_spec
  refine ⟨D, ?_, lineBound_of_entrywise hM hδ ?_ ?_⟩
  · intro u hu p I w
    refine (hlim u hu p I w).congr fun q => ?_
    by_cases hp : p = 0
    · simp only [f, hfold u hu q, hp, ite_true]
      rfl
    · simp only [f, hfold u hu q, hp, ite_false]
      rfl
  · intro p I w u hu
    obtain ⟨hCD,_⟩ := plane_line_entry_transfer (fun q => q+3) growing_coarse_square
      I hr hc (mul_nonneg (directionFactor_pos w).le hM) hδ
      (fun q t => f q t p I w) (fun t => D t p I w)
      (fun q => (hjet q p I w).1) (fun q j hj u hu => (hjet q p I w).2.1 u hu j hj)
      (fun t ht => hlim t ht p I w)
    exact hCD.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · intro p I w hw j hj u hu
    obtain ⟨_,hb⟩ := plane_line_entry_transfer (fun q => q+3) growing_coarse_square I hr hc hM hδ
      (fun q t => f q t p I w) (fun t => D t p I w)
      (fun q => (hjet q p I w).1) (fun q j hj u hu => (hjet q p I w).2.2 u hu j hj hw)
      (fun t ht => hlim t ht p I w)
    exact hb j hj u hu

end SigmaModel.DriftMapRegularity
