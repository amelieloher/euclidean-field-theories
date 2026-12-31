module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Proofs.Drift.Schur.LaplaceEnergy
public import SigmaModel.Proofs.Drift.Schur.FourierCoercivity

/-! Finite-support tests for the reference form, P2:L2384–2404. -/

public section

open scoped Matrix
open SigmaModel.Compact SigmaModel.Pred SigmaModel.FreeStep

namespace SigmaModel.PredReference

/-- Reduction of the plane quadratic form to a finite restriction containing the support. -/
theorem planeQuadratic_eq_sum (K : Lattice → Lattice → ℝ) (f : Lattice → ℝ)
    (s : Finset Lattice) (hf : ∀ x ∉ s, f x = 0) :
    planeQuadratic K f = ∑ x : s, ∑ y : s, f x * K x y * f y := by
  unfold planeQuadratic
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [hf x hx])]
  have hrow (x : Lattice) :
      (∑' y, K x y * f y) = ∑ y ∈ s, K x y * f y :=
    tsum_eq_sum (s := s) fun y hy => by simp [hf y hy]
  simp only [hrow, Finset.mul_sum, mul_assoc]
  rw [← Finset.sum_coe_sort s (fun x => ∑ y ∈ s, f x * (K x y * f y))]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.sum_coe_sort s (fun y => f x * (K x y * f y))).symm

/-- The finite-support Laplacian energy in counting measure. -/
theorem planeLaplace_energy (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    planeQuadratic (convKer laplaceForm) f = planeDirichlet f := by
  classical
  let s := hf.toFinset
  have hs (x : Lattice) (hx : x ∉ s) : f x = 0 := by
    simpa [s, Function.mem_support] using hx
  rw [planeQuadratic_eq_sum _ _ s hs]
  have h := DriftSchur.laplaceEnergy s (fun x => (f x : ℂ))
  have hu (x : Lattice) :
      (if h : x ∈ s then (f x : ℂ) else 0) = (f x : ℂ) := by
    split
    · rfl
    · simp [hs x ‹x ∉ s›]
  simp only [hu, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h
  rw [planeDirichlet, Summable.tsum_prod]
  · simpa only [tsum_fintype, grad, convKer] using h
  · apply summable_of_ne_finset_zero (s := (s ∪
      (s.map (Equiv.subRight (unitStep 0)).toEmbedding) ∪
      (s.map (Equiv.subRight (unitStep 1)).toEmbedding)).product Finset.univ)
    rintro ⟨x, i⟩ hx
    have hxs : x ∉ s := fun h => hx (by simp [h])
    have hxi : x + unitStep i ∉ s := by
      intro h
      apply hx
      have hm : x ∈ s.map (Equiv.subRight (unitStep i)).toEmbedding :=
        Finset.mem_map.mpr ⟨x + unitStep i, h, add_sub_cancel_right _ _⟩
      fin_cases i <;> simp_all
    simp [grad, hs x hxs, hs _ hxi]

/-- Symbol order implies order of plane quadratic forms on finite-support real fields. -/
theorem plane_compare {a : ℝ} (ha : 0 < a) {κ ψ : Lattice → ℝ}
    (hκ : Summable (fun z => Real.exp (a * latticeSize z) * |κ z|))
    (hψ : Summable (fun z => Real.exp (a * latticeSize z) * |ψ z|))
    (heκ : ∀ z, κ (-z) = κ z) (heψ : ∀ z, ψ (-z) = ψ z)
    (horder : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
      formSymbol ψ p ≤ formSymbol κ p)
    (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    planeQuadratic (convKer ψ) f ≤ planeQuadratic (convKer κ) f := by
  classical
  let s := hf.toFinset
  have hs (x : Lattice) (hx : x ∉ s) : f x = 0 := by
    simpa [s, Function.mem_support] using hx
  rw [planeQuadratic_eq_sum _ _ s hs, planeQuadratic_eq_sum _ _ s hs]
  have h := DriftSchur.convolution_compare ha hκ hψ heκ heψ horder s
    (fun x => (f x : ℂ))
  simpa only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, convKer] using h

end SigmaModel.PredReference
