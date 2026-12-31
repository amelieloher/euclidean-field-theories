module

public import SigmaModel.Proofs.Drift.PlaneMap.Chart
public import SigmaModel.Proofs.Drift.PlaneMap.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smoothness of the finite Gaussian expectations in `DriftPlaneMap` (L2257–2263). -/

public section

open MeasureTheory MvPolynomial
open scoped Matrix

namespace SigmaModel.DriftPlaneMap

private theorem tensor_diagonal_polynomial {ι : Type*} [Fintype ι] {X : Type}
    [Fintype X] {d m : ℕ} (T : DriftTensor d X m)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) (u : (ι → ℝ) →L[ℝ] (X → Amb d)) :
    ∃ p : MvPolynomial ι ℝ, ∀ z, p.eval z = T.diag (u z) := by
  classical
  choose A hA using hT
  have h (I : Fin m → X) :
      ∃ p : MvPolynomial ι ℝ, ∀ z, p.eval z = T I (fun a => u z (I a)) := by
    obtain ⟨p, hp⟩ := multilinear_eval_polynomial ((A I).compContinuousLinearMap
      (fun a => (ContinuousLinearMap.proj (I a)).comp u))
    refine ⟨p, fun z => ?_⟩
    rw [hp, hA I]
    rfl
  choose p hp using h
  exact ⟨∑ I, p I, fun z => by simp only [eval_sum, hp, DriftTensor.diag]⟩

private theorem chart_polynomial {ι : Type*} [Fintype ι] {X Y : Type} [Fintype X]
    [Fintype Y] {d : ℕ} (m : ℕ) (Q : Matrix Y X ℝ) (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (u : (ι → ℝ) →L[ℝ] (X → Amb d)) (v : (ι → ℝ) →L[ℝ] (Y → Amb d)) :
    ∃ p : MvPolynomial ι ℝ, ∀ z, p.eval z = driftChartTerm m Q (u z) (v z) := by
  let f (z : (X → Amb d) × (Y → Amb d)) := driftChartDiscrepancy Q z.1 z.2
  obtain ⟨p, hp⟩ := multilinear_eval_polynomial
    ((iteratedFDeriv ℝ m f 0).compContinuousLinearMap (fun _ => u.prod v))
  refine ⟨p * C ((m.factorial : ℝ)⁻¹), fun z => ?_⟩
  rw [eval_mul, eval_C, hp, chart_term_diagonal Q hQ, div_eq_mul_inv]
  rfl

private theorem norm_square_polynomial {ι : Type*} [Fintype ι] {d : ℕ}
    (l : (ι → ℝ) →L[ℝ] Amb d) :
    ∃ p : MvPolynomial ι ℝ, ∀ z, p.eval z = ‖l z‖ ^ 2 := by
  have h (i : Fin d) : ∃ p : MvPolynomial ι ℝ, ∀ z, p.eval z = (l z i) ^ 2 := by
    obtain ⟨p, hp⟩ := multilinear_eval_polynomial
      ((ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
        (fun _ => (EuclideanSpace.proj i).comp l))
    exact ⟨p, fun z => by
      rw [hp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_two]
      simp [pow_two]⟩
  choose p hp using h
  exact ⟨∑ i, p i, fun z => by simp only [eval_sum, hp, EuclideanSpace.real_norm_sq_eq]⟩

private theorem action_polynomial {ι : Type*} [Fintype ι] {X Y : Type} [Fintype X]
    [Fintype Y] {d : ℕ} (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, T.G I w = A w)
    (u : (ι → ℝ) →L[ℝ] (X → Amb d)) (v : (ι → ℝ) →L[ℝ] (Y → Amb d)) :
    ∃ p q : MvPolynomial ι ℝ, ∀ z,
      driftActionTerms Q T (u z) (v z) = (p.eval z, q.eval z) := by
  obtain ⟨pF, hpF⟩ := tensor_diagonal_polynomial T.F hF u
  obtain ⟨pG, hpG⟩ := tensor_diagonal_polynomial T.G hG u
  obtain ⟨p4, hp4⟩ := chart_polynomial 4 Q hQ u v
  obtain ⟨p6, hp6⟩ := chart_polynomial 6 Q hQ u v
  have hsq (x : X) : ∃ p : MvPolynomial ι ℝ, ∀ z, p.eval z = ‖u z x‖ ^ 2 :=
    norm_square_polynomial ((ContinuousLinearMap.proj x).comp u)
  choose r hr using hsq
  refine ⟨pF * C (1 / 24) + p4 - (∑ x, r x) * C (1 / 2),
    pG * C (1 / 720) + p6 - (∑ x, r x ^ 2) * C (1 / 4), fun z => ?_⟩
  simp only [eval_add, map_sub, eval_mul, eval_C, eval_sum, map_pow, hpF, hpG, hp4, hp6, hr,
    driftActionTerms, div_eq_mul_inv, one_mul, ← pow_mul, Nat.reduceMul]

theorem gaussian_terms_smooth {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {d : ℕ} {n : WithTop ℕ∞} (Q : Matrix Y X ℝ) (T : DriftTensors d X) (K : Matrix X X ℝ)
    (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, T.G I w = A w) :
    ContDiff ℝ n (fun v => (driftGaussianTerms Q T K v).1) ∧
      ContDiff ℝ n (fun v => (driftGaussianTerms Q T K v).2) := by
  classical
  let P := K * Qᵀ
  let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then K x.1 y.1 else 0
  let ι := (Y × Fin d) ⊕ (X × Fin d)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let v : (ι → ℝ) →L[ℝ] (Y → Amb d) := ContinuousLinearMap.pi fun y => e.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl (y, i)))
  let z : (ι → ℝ) →L[ℝ] (X → Amb d) := ContinuousLinearMap.pi fun x => e.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr (x, i)))
  let u : (ι → ℝ) →L[ℝ] (X → Amb d) := ContinuousLinearMap.pi fun x =>
    (∑ y, P x y • (ContinuousLinearMap.proj y).comp v) + (ContinuousLinearMap.proj x).comp z
  let coord (V : Y → Amb d) (p : Y × Fin d) := V p.1 p.2
  let a (V : Y → Amb d) (Z : X × Fin d → ℝ) :=
    driftActionTerms Q T (fun x => (∑ y, P x y • V y) + WithLp.toLp 2 (fun i => Z (x, i))) V
  obtain ⟨p, q, hp⟩ := action_polynomial Q T hQ hF hG u v
  have ha (V : Y → Amb d) (Z : X × Fin d → ℝ) :
      a V Z = (p.eval (Sum.elim (coord V) Z), q.eval (Sum.elim (coord V) Z)) := by
    let g := Sum.elim (coord V) Z
    have hv : v g = V := rfl
    have hu (x : X) : u g x = (∑ y, P x y • V y) + WithLp.toLp 2 (fun i => Z (x, i)) := by
      simp only [u, ContinuousLinearMap.pi_apply, add_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hv]
      rfl
    exact (show a V Z = driftActionTerms Q T (u g) (v g) by
      rw [hv, funext hu]).trans (hp g)
  obtain ⟨p₁, hp₁⟩ := gaussian_integral_polynomial S p
  obtain ⟨p₂, hp₂⟩ := gaussian_integral_polynomial S q
  obtain ⟨p₃, hp₃⟩ := gaussian_integral_polynomial S ((p - rename Sum.inl p₁) ^ 2)
  have h (V : Y → Amb d) :
      driftGaussianTerms Q T K V =
        (p₁.eval (coord V), p₂.eval (coord V) - p₃.eval (coord V) / 2) := by
    change ((∫ Z, (a V Z).1 ∂Bg.gaussianCoords 0 S),
      (∫ Z, (a V Z).2 ∂Bg.gaussianCoords 0 S) -
        (∫ Z, ((a V Z).1 - (∫ Z, (a V Z).1 ∂Bg.gaussianCoords 0 S)) ^ 2
          ∂Bg.gaussianCoords 0 S) / 2) = _
    simp only [ha, hp₁, hp₂]
    rw [← hp₃]
    simp [eval_rename, Function.comp_def]
  have hc (j : Y × Fin d) : ContDiff ℝ n (fun V : Y → Amb d => coord V j) := by
    let l : (Y → Amb d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj j.2).comp (ContinuousLinearMap.proj j.1)
    exact l.contDiff
  simp only [h]
  exact ⟨polynomial_contDiff p₁ coord hc,
    (polynomial_contDiff p₂ coord hc).sub ((polynomial_contDiff p₃ coord hc).div_const 2)⟩

theorem finite_map_split {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {d : ℕ} (Q : Matrix Y X ℝ) (T : DriftTensors d X) (t : ℝ)
    (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, T.G I w = A w)
    (m : ℕ) (I : Fin m → Y) (w : Fin m → Amb d) :
    let K := (Matrix.of T.K + Qᵀ * Q)⁻¹
    let S : Matrix Y Y ℝ := 1 - Q * K * Qᵀ
    let D := driftFiniteCorrections Q T m
    driftFiniteMap Q T t m I w =
      (if m = 2 then driftDerivative
        (fun v => (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2) I w else 0) +
      (if m = 2 then t else if m = 4 then 1 else 0) * D.1 I w +
      t ^ (3 - m / 2) * D.2 I w := by
  let K := (Matrix.of T.K + Qᵀ * Q)⁻¹
  let S : Matrix Y Y ℝ := 1 - Q * K * Qᵀ
  let f₂ (v : Y → Amb d) := (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2
  let f := if m = 2 then f₂ else 0
  let g (v : Y → Amb d) := (driftGaussianTerms Q T K v).1
  let h (v : Y → Amb d) := (driftGaussianTerms Q T K v).2
  let a := if m = 2 then t else if m = 4 then 1 else 0
  let b := t ^ (3 - m / 2)
  have h₂ : ContDiff ℝ m f₂ := by
    have hP (x : Y) : ContDiff ℝ m (fun v : Y → Amb d => v x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) x).contDiff
    exact (ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
      ((hP x).inner ℝ (hP y)).const_smul (S x y)).div_const 2
  have hf : ContDiff ℝ m f := by
    by_cases hm : m = 2
    · simpa only [f, ite_eq_left hm] using h₂
    · rw [show f = 0 from ite_eq_right hm]
      change ContDiff ℝ m (fun _ : Y → Amb d => (0 : ℝ))
      exact contDiff_const
  obtain ⟨hg, hh⟩ : ContDiff ℝ m g ∧ ContDiff ℝ m h :=
    gaussian_terms_smooth Q T K hQ hF hG
  have he : driftFiniteMap Q T t m I w = driftDerivative (f + a • g + b • h) I w := by
    unfold driftFiniteMap
    congr 1
    funext v
    by_cases h2 : m = 2
    · simp [f, f₂, g, h, a, b, S, K, h2]
    · by_cases h4 : m = 4 <;> simp [f, g, h, a, b, K, h2, h4]
  rw [he]
  change driftDerivative (f + a • g + b • h) I w =
    (if m = 2 then driftDerivative f₂ I w else 0) +
      a * driftDerivative g I w + b * driftDerivative h I w
  unfold driftDerivative
  have ha : ContDiffAt ℝ m (a • g) 0 := (hg.const_smul a).contDiffAt
  have hb : ContDiffAt ℝ m (b • h) 0 := (hh.const_smul b).contDiffAt
  have hfa : ContDiffAt ℝ m (f + a • g) 0 := hf.contDiffAt.add ha
  rw [iteratedFDeriv_add_apply hfa hb, iteratedFDeriv_add_apply hf.contDiffAt ha,
    iteratedFDeriv_const_smul_apply hg.contDiffAt, iteratedFDeriv_const_smul_apply hh.contDiffAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  by_cases h2 : m = 2 <;> simp [f, h2]

end SigmaModel.DriftPlaneMap
