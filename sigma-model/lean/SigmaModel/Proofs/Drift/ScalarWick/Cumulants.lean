module

public import SigmaModel.Proofs.Drift.ScalarWick.Families
import SigmaModel.Proofs.Drift.MapFolding.Pairings

/-!
# Scalar Gaussian cumulants, L2260–2263.
Finite projected vertex families give the moment and the four connected pair sums.
-/

public section

open Finset MeasureTheory
open scoped Matrix
namespace SigmaModel.DriftScalarWick
open DriftMapFold DriftVertices Bg

noncomputable section

private theorem gaussianField_zero {d : ℕ} {X Y : Type} [Fintype Y]
    (K : X → Y → ℝ) (z : X × Fin d → ℝ) :
    ActionMonomial.gaussianField K z 0 = fun y => WithLp.toLp 2 (fun i => z (y,i)) := by
  funext x
  simp [ActionMonomial.gaussianField]

theorem projected_family {d n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (hb : Summable fun J => |b J|)
    (u : X → Amb d) (v : Y → Amb d) :
    familySum g P Q b u v = ∑ a, (projectedVertex g P Q b a).eval u v := by
  unfold familySum slotProduct
  exact vertex_sum_projected g P Q b hb u v

theorem scalarMoment_integral {d n L s : ℕ} [NeZero L] [NeZero s] (hd : 0 < d)
    (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (hb : Summable fun J => |b J|) :
    let g := ordinaryGrid φ L
    let P := Periods.square (L*s) (L*s)
    let Q := Periods.square s s
    let S : Matrix (Site (L*s) (L*s) × Fin d) (Site (L*s) (L*s) × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0
    let U (z : Site (L*s) (L*s) × Fin d → ℝ) := fun y => WithLp.toLp 2 (fun i => z (y,i))
    let f z := familySum g P Q b (U z) 0
    Integrable f (gaussianCoords 0 S) ∧
      (∫ z, f z ∂gaussianCoords 0 S) = scalarMoment (L := L) φ C b s := by
  classical
  intro g P Q S U f
  let V := projectedVertex g P Q b
  let p a z := (V a).eval (U z) 0
  have hp (a) : Integrable (p a) (gaussianCoords 0 S) := by
    have h := ActionMonomial.integrable_gaussian_eval (A := V a)
      (0 : Site (L*s) (L*s) → Site s s → ℝ)
      (0, ⟨0,hd⟩) 0 S
    simpa only [gaussianField_zero, p, U] using h
  have he (z) : f z = ∑ a, p a z := projected_family g P Q b hb (U z) 0
  have hI : Integrable (fun z => ∑ a, p a z) (gaussianCoords 0 S) :=
    integrable_finsetSum _ (fun a _ => hp a)
  have hE : (∫ z, ∑ a, p a z ∂gaussianCoords 0 S) =
      ∑ a, ∫ z, p a z ∂gaussianCoords 0 S := integral_finsetSum _ (fun a _ => hp a)
  constructor
  · exact hI.congr (ae_of_all _ fun z => (he z).symm)
  · simp_rw [he]
    exact hE

private theorem variance_of_monomials {d : ℕ} {X Y A : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [Fintype A] (fallback : X × Fin d) (V : A → ActionMonomial d X Y)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) :
    let μ := gaussianCoords 0 S
    let p (a : A) (z : X × Fin d → ℝ) :=
      (V a).eval (ActionMonomial.gaussianField (0 : X → Y → ℝ) z 0) 0
    let f z := ∑ a, p a z
    (∫ z, f z ^ 2 ∂μ) - (∫ z, f z ∂μ)^2 =
      ∑ a, ∑ b, (V a).gaussianPairCovariance (V b) 0 S 0 := by
  classical
  intro μ p f
  have hp a : Integrable (p a) μ := ActionMonomial.integrable_gaussian_eval 0 fallback 0 S
  have hprod a b : Integrable (fun z => (p a z - ∫ y, p a y ∂μ) *
      (p b z - ∫ y, p b y ∂μ)) μ :=
    ActionMonomial.integrable_centered_gaussian_pair (V a) (V b) 0 fallback 0 S
  have hf : Integrable f μ := integrable_finsetSum _ (fun a _ => hp a)
  let m := ∫ z, f z ∂μ
  let q a z := p a z - ∫ y, p a y ∂μ
  have hc (z) : f z - m = ∑ a, q a z := by
    simp only [f, m, integral_finsetSum _ (fun a _ => hp a), q, Finset.sum_sub_distrib]
  have hsq (z) : (f z - m)^2 = ∑ a, ∑ b, q a z * q b z := by
    rw [hc, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hi : Integrable (fun z => (f z - m)^2) μ := by
    simp_rw [hsq]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hprod a b)
  have hh : (∫ z, f z ^ 2 ∂μ) - m^2 = ∫ z, (f z - m)^2 ∂μ := by
    have he (z) : f z^2 = (f z - m)^2 + 2*m*f z - m^2 := by ring
    simp_rw [he]
    have hsum : Integrable (fun z => (f z-m)^2 + 2*m*f z) μ :=
      hi.add (hf.const_mul (2*m))
    rw [integral_sub hsum (integrable_const _),
      integral_add hi (hf.const_mul (2*m)), integral_const_mul, integral_const]
    have : IsProbabilityMeasure μ := Bg.WickStep.coordsProbability _ _
    rw [probReal_univ, one_smul]
    change _ + 2*m*m - m^2 - m^2 = _
    ring
  rw [hh]
  have h := variance_sum μ (fun _ : A => 1) p hp hprod
  simpa only [one_mul, f, ActionMonomial.gaussianPairCovariance] using h

theorem scalarPair_variance {d L s : ℕ} [NeZero L] [NeZero s] (hd : 0 < d)
    (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ)
    (b₂ : (Fin 2 → DriftVertexSlot d) → ℝ) (b₄ : (Fin 4 → DriftVertexSlot d) → ℝ)
    (hb₂ : Summable fun J => |b₂ J|) (hb₄ : Summable fun J => |b₄ J|) :
    let g := ordinaryGrid φ L
    let P := Periods.square (L*s) (L*s)
    let Q := Periods.square s s
    let S : Matrix (Site (L*s) (L*s) × Fin d) (Site (L*s) (L*s) × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0
    let U (z : Site (L*s) (L*s) × Fin d → ℝ) := fun y => WithLp.toLp 2 (fun i => z (y,i))
    let f z := familySum g P Q b₂ (U z) 0 + familySum g P Q b₄ (U z) 0
    (∫ z, f z ^ 2 ∂gaussianCoords 0 S) - (∫ z, f z ∂gaussianCoords 0 S)^2 =
      scalarPair (L := L) φ C b₂ b₂ s + scalarPair (L := L) φ C b₄ b₂ s +
        (scalarPair (L := L) φ C b₂ b₄ s + scalarPair (L := L) φ C b₄ b₄ s) := by
  classical
  intro g P Q S U f
  let V₂ := projectedVertex g P Q b₂
  let V₄ := projectedVertex g P Q b₄
  let V := Sum.elim V₂ V₄
  have h := variance_of_monomials (0, ⟨0,hd⟩) V S
  have he (z) : f z = ∑ a, (V a).eval (U z) 0 := by
    simp only [f, projected_family g P Q b₂ hb₂, projected_family g P Q b₄ hb₄,
      Fintype.sum_sum_type, V, Sum.elim_inl, Sum.elim_inr, V₂, V₄]
  simp_rw [he]
  simpa only [gaussianField_zero, U, Fintype.sum_sum_type, V, V₂, V₄, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_add_distrib, scalarPair] using h

end
end SigmaModel.DriftScalarWick
