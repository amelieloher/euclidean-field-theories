module

public import SigmaModel.Proofs.Drift.MapFolding.SquareProjected
public import SigmaModel.Proofs.Drift.MapFolding.GaussianActionFamily
public import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
import SigmaModel.Proofs.Drift.MapFolding.ScalarLimit

/-!
# The differentiated finite map in terms of its eight vertex sums

L2262–L2271 and L2435. The scalar term is kept separate from the
two first expectations, two second expectations and four centered pairs.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg SigmaModel.DriftVertices
open scoped Matrix

namespace SigmaModel.DriftMapFold

open Classical in
theorem square_correction_formula {d L s m : ℕ} [NeZero L] [NeZero s]
    (hd : 0 < d) (φ : ℝ → ℝ) (T : DriftTensors d Lattice) (t : ℝ)
    (C K : Lattice → Lattice → ℝ) (b₂ : (Fin 2 → DriftVertexSlot d) → ℝ)
    (b₄ b₄' : (Fin 4 → DriftVertexSlot d) → ℝ) (b₆ : (Fin 6 → DriftVertexSlot d) → ℝ)
    (hb₂ : Summable fun J => |b₂ J|) (hb₄ : Summable fun J => |b₄ J|)
    (hb₄' : Summable fun J => |b₄' J|) (hb₆ : Summable fun J => |b₆ J|)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    let g := ordinaryGrid φ L
    let P := Periods.square (L * s) (L * s)
    let Q := Periods.square s s
    let A := driftAverageMatrix g P Q
    let C' := (Matrix.of (T.fold P).K + Aᵀ * A)⁻¹
    foldKernel P.lift P.proj C = C' →
    (foldKernel P.lift Q.proj K : Matrix _ _ ℝ) = C' * Aᵀ →
    (Matrix.of (fun x y : Site (L * s) (L * s) × Fin d =>
      if x.2 = y.2 then C' x.1 y.1 else 0)).PosSemidef →
    (∀ u v, driftActionTerms A (T.fold P) u v =
      (familySum g P Q b₂ u v + familySum g P Q b₄ u v,
        familySum g P Q b₄' u v + familySum g P Q b₆ u v)) →
    driftSquareMap φ L s T t m I w =
      (if m = 2 then driftDerivative (fun v =>
        (∑ x, ∑ y, (1 - A * C' * Aᵀ : Matrix _ _ ℝ) x y * inner ℝ (v x) (v y)) / 2)
          I w else 0) +
      (if m = 2 then t else if m = 4 then 1 else 0) *
        (projectedMomentSquare (L := L) φ C K b₂ s I w +
          projectedMomentSquare (L := L) φ C K b₄ s I w) +
      t ^ (3 - m / 2) *
        (projectedMomentSquare (L := L) φ C K b₄' s I w +
          projectedMomentSquare (L := L) φ C K b₆ s I w -
          (projectedPairSquare (L := L) φ C K b₂ b₂ s I w +
            projectedPairSquare (L := L) φ C K b₂ b₄ s I w +
            (projectedPairSquare (L := L) φ C K b₄ b₂ s I w +
              projectedPairSquare (L := L) φ C K b₄ b₄ s I w)) / 2) :=
  by
  classical
  intro g P Q A C' hC hK hS hT
  let X := Site (L * s) (L * s)
  let Y := Site s s
  let V₂ : Y × (Fin 2 → (X ⊕ Y) × Fin d) → ActionMonomial d X Y := projectedVertex g P Q b₂
  let V₄ : Y × (Fin 4 → (X ⊕ Y) × Fin d) → ActionMonomial d X Y := projectedVertex g P Q b₄
  let W₄ : Y × (Fin 4 → (X ⊕ Y) × Fin d) → ActionMonomial d X Y := projectedVertex g P Q b₄'
  let W₆ : Y × (Fin 6 → (X ⊕ Y) × Fin d) → ActionMonomial d X Y := projectedVertex g P Q b₆
  let V := Sum.elim V₂ V₄
  let W := Sum.elim W₄ W₆
  have he (u : X → Amb d) (v : Y → Amb d) :
      driftActionTerms A (T.fold P) u v =
        (∑ a, (V a).eval u v, ∑ b, (W b).eval u v) := by
    rw [hT]
    unfold familySum slotProduct
    rw [vertex_sum_projected g P Q b₂ hb₂, vertex_sum_projected g P Q b₄ hb₄,
      vertex_sum_projected g P Q b₄' hb₄', vertex_sum_projected g P Q b₆ hb₆]
    simp only [Fintype.sum_sum_type, V, W, Sum.elim_inl, Sum.elim_inr, V₂, V₄, W₄, W₆]
    rfl
  let f : X × Fin d := (0, ⟨0, hd⟩)
  let R : X → Y → ℝ := C' * Aᵀ
  let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C' x.1 y.1 else 0
  have hgauss := gaussian_terms_of_action_family A (T.fold P) C' V W he f
  have hp (a) : ContDiffAt ℝ m
      (fun v => ∫ z, (V a).eval (ActionMonomial.gaussianField R z v) v ∂gaussianCoords 0 S) 0 :=
    (ActionMonomial.gaussian_mean_slot_smooth (V a) R f S hS m).contDiffAt
  have hq (a) : ContDiffAt ℝ m
      (fun v => ∫ z, (W a).eval (ActionMonomial.gaussianField R z v) v ∂gaussianCoords 0 S) 0 :=
    (ActionMonomial.gaussian_mean_slot_smooth (W a) R f S hS m).contDiffAt
  have hr (a b) : ContDiffAt ℝ m (fun v => (V a).gaussianPairCovariance (V b) R S v) 0 :=
    (ActionMonomial.gaussianPairCovariance_smooth (V a) (V b) R S hS f m).contDiffAt
  have h₁ : ContDiffAt ℝ m (fun v => (driftGaussianTerms A (T.fold P) C' v).1) 0 := by
    simp_rw [hgauss]
    exact ContDiffAt.sum fun a _ => hp a
  have h₂ : ContDiffAt ℝ m (fun v => (driftGaussianTerms A (T.fold P) C' v).2) 0 := by
    simp_rw [hgauss]
    exact (ContDiffAt.sum fun a _ => hq a).sub
      ((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => hr a b).div_const 2)
  have hD := finite_corrections_of_action_family A (T.fold P) V W he f I w hS
  have hmap := finite_map_eq_corrections A (T.fold P) t m h₁ h₂ I w
  have hD₁ : (driftFiniteCorrections A (T.fold P) m).1 I w =
      ∑ a, driftDerivative (fun v => ∫ z, (V a).eval (ActionMonomial.gaussianField R z v) v
        ∂gaussianCoords 0 S) I w := congrArg Prod.fst hD
  have hD₂ : (driftFiniteCorrections A (T.fold P) m).2 I w =
      (∑ a, driftDerivative (fun v => ∫ z, (W a).eval (ActionMonomial.gaussianField R z v) v
        ∂gaussianCoords 0 S) I w) -
      (∑ a, ∑ b, driftDerivative ((V a).gaussianPairCovariance (V b) R S) I w) / 2 :=
    congrArg Prod.snd hD
  have hK' : foldKernel P.lift Q.proj K = R := hK
  have hm₂ : projectedMomentSquare (L := L) φ C K b₂ s I w =
      ∑ a, driftDerivative (fun v => ∫ z, (V₂ a).eval (ActionMonomial.gaussianField R z v) v
        ∂gaussianCoords 0 S) I w :=
    projected_moment_folded_formula φ C K b₂ C' R I w hC hK'
  have hm₄ : projectedMomentSquare (L := L) φ C K b₄ s I w =
      ∑ a, driftDerivative (fun v => ∫ z, (V₄ a).eval (ActionMonomial.gaussianField R z v) v
        ∂gaussianCoords 0 S) I w :=
    projected_moment_folded_formula φ C K b₄ C' R I w hC hK'
  have hm₄' : projectedMomentSquare (L := L) φ C K b₄' s I w =
      ∑ a, driftDerivative (fun v => ∫ z, (W₄ a).eval (ActionMonomial.gaussianField R z v) v
        ∂gaussianCoords 0 S) I w :=
    projected_moment_folded_formula φ C K b₄' C' R I w hC hK'
  have hm₆ : projectedMomentSquare (L := L) φ C K b₆ s I w =
      ∑ a, driftDerivative (fun v => ∫ z, (W₆ a).eval (ActionMonomial.gaussianField R z v) v
        ∂gaussianCoords 0 S) I w :=
    projected_moment_folded_formula φ C K b₆ C' R I w hC hK'
  have hp₂₂ : projectedPairSquare (L := L) φ C K b₂ b₂ s I w =
      ∑ a, ∑ b, driftDerivative ((V₂ a).gaussianPairCovariance (V₂ b) R S) I w :=
    projected_pair_folded_formula φ C K b₂ b₂ C' R I w hC hK'
  have hp₂₄ : projectedPairSquare (L := L) φ C K b₂ b₄ s I w =
      ∑ a, ∑ b, driftDerivative ((V₂ a).gaussianPairCovariance (V₄ b) R S) I w :=
    projected_pair_folded_formula φ C K b₂ b₄ C' R I w hC hK'
  have hp₄₂ : projectedPairSquare (L := L) φ C K b₄ b₂ s I w =
      ∑ a, ∑ b, driftDerivative ((V₄ a).gaussianPairCovariance (V₂ b) R S) I w :=
    projected_pair_folded_formula φ C K b₄ b₂ C' R I w hC hK'
  have hp₄₄ : projectedPairSquare (L := L) φ C K b₄ b₄ s I w =
      ∑ a, ∑ b, driftDerivative ((V₄ a).gaussianPairCovariance (V₄ b) R S) I w :=
    projected_pair_folded_formula φ C K b₄ b₄ C' R I w hC hK'
  change driftFiniteMap A (T.fold P) t m I w = _
  rw [hmap, hD₁, hD₂]
  simp only [Fintype.sum_sum_type, V, W, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [← hm₂, ← hm₄, ← hm₄', ← hm₆, ← hp₂₂, ← hp₂₄, ← hp₄₂, ← hp₄₄]
  by_cases h : m = 2 <;> by_cases h' : m = 4 <;>
    simp only [h, h', ite_true, ite_false, zero_mul] <;> norm_num1 <;>
      try simp only [ite_false, zero_add, one_mul]
  all_goals ring

end SigmaModel.DriftMapFold
