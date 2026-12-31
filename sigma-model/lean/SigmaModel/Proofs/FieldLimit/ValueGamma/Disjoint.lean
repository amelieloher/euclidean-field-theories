module

public import SigmaModel.Defs.FieldLimit.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Disjoint-coordinate gradient products for FieldValueGamma (L7959–L7962). -/

public section

namespace SigmaModel.FieldValueGamma

open Matrix

noncomputable section

private def read {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (e : J → I) :
    (I → Amb n) →L[ℝ] (J → Amb n) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)

private theorem read_frame {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : J → I) (he : Function.Injective e) (q : Config I n) (j : J) (a : Fin n) :
    read e (FormCalc.frame q (e j, a)) =
      FormCalc.frame (fun k => q (e k)) (j, a) := by
  classical
  funext k
  by_cases h : k = j
  · subst k
    simp [read, FormCalc.frame, FormCalc.ambFrame, ambient]
  · have h' : e k ≠ e j := fun hh => h (he hh)
    simp [read, FormCalc.frame, FormCalc.ambFrame, Pi.single, h, h']

private theorem read_frame_zero {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : J → I) (q : Config I n) (i : I) (a : Fin n) (h : i ∉ Set.range e) :
    read e (FormCalc.frame q (i, a)) = 0 := by
  classical
  funext k
  have h' : e k ≠ i := fun hh => h ⟨k, hh⟩
  simp [read, FormCalc.frame, FormCalc.ambFrame, Pi.single, h']

/-- The derivative of a weighted finite sum of smooth coordinate reads. -/
private theorem derivative_sum {I J Z : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (D : Finset Z) (e : Z → J → I) (y : (J → Amb n) → Amb n) (hy : Differentiable ℝ y)
    (v : Z → ℝ) (q : Config I n) (a : I × Fin n) :
    fderiv ℝ (fun x => ∑ z ∈ D, v z • y (fun j => x (e z j)))
      (ambient q) (FormCalc.frame q a) =
      ∑ z ∈ D, v z • fderiv ℝ y (ambient (fun j => q (e z j)))
        (read (e z) (FormCalc.frame q a)) := by
  classical
  have hdiff (z : Z) : Differentiable ℝ (fun x => y (read (e z) x)) :=
    hy.comp (read (e z)).differentiable
  change fderiv ℝ (fun x => ∑ z ∈ D, v z • y (read (e z) x)) _ _ = _
  have hw (z : Z) : DifferentiableAt ℝ
      (fun x => v z • y (read (e z) x)) (ambient q) := by
    change DifferentiableAt ℝ (v z • (fun x => y (read (e z) x))) (ambient q)
    exact (hdiff z).differentiableAt.const_smul (v z)
  rw [fderiv_fun_sum (fun z _ => hw z), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [fderiv_fun_const_smul (hdiff z).differentiableAt, _root_.smul_apply]
  change v z • fderiv ℝ (y ∘ read (e z)) (ambient q) (FormCalc.frame q a) = _
  rw [fderiv_comp _ (hy _) (read (e z)).differentiableAt,
    (read (e z)).fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Products of finite weighted sums of derivatives on disjoint reads have
only the terms from the same read. -/
theorem gradient_disjoint_reads {I J Z : Type*} [Fintype I] [Fintype J]
    {n : ℕ} (D : Finset Z) (e : Z → J → I)
    (he : ∀ z ∈ D, Function.Injective (e z))
    (hd : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → Disjoint (Set.range (e z)) (Set.range (e w)))
    (y : (J → Amb n) → Amb n) (hy : Differentiable ℝ y)
    (v w : Z → ℝ) (T : ℝ) (q : Config I n) :
    fieldGamma T (fun x => ∑ z ∈ D, v z • y (fun j => x (e z j)))
      (fun x => ∑ z ∈ D, w z • y (fun j => x (e z j))) q =
      T • ∑ z ∈ D, (v z * w z) •
        (mobJacobian y (fun j => q (e z j)) *
          (mobJacobian y (fun j => q (e z j))).transpose) := by
  classical
  let d (z : Z) (a : I × Fin n) : Amb n :=
    fderiv ℝ y (ambient (fun j => q (e z j))) (read (e z) (FormCalc.frame q a))
  have hzero (z : Z) (a : I × Fin n) (h : a.1 ∉ Set.range (e z)) : d z a = 0 := by
    dsimp only [d]
    rw [read_frame_zero _ _ _ _ h, map_zero]
  have hprod (a : I × Fin n) (i j : Fin n) :
      ((∑ z ∈ D, v z • d z a) i) * ((∑ z ∈ D, w z • d z a) j) =
        ∑ z ∈ D, (v z * w z) * (d z a i * d z a j) := by
    by_cases hx : ∃ z ∈ D, a.1 ∈ Set.range (e z)
    · obtain ⟨z, hz, hza⟩ := hx
      have hz' (u : Z) (hu : u ∈ D) (h : u ≠ z) : d u a = 0 :=
        hzero u a (fun hua => Set.disjoint_left.mp (hd u hu z hz h) hua hza)
      rw [Finset.sum_eq_single z (fun u hu h => by rw [hz' u hu h, smul_zero])
        (fun h => (h hz).elim), Finset.sum_eq_single z
        (fun u hu h => by rw [hz' u hu h, smul_zero]) (fun h => (h hz).elim),
        Finset.sum_eq_single z (fun u hu h => by rw [hz' u hu h]; simp)
          (fun h => (h hz).elim)]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    · push Not at hx
      have hv : ∑ z ∈ D, v z • d z a = 0 :=
        Finset.sum_eq_zero fun z hz => by rw [hzero z a (hx z hz), smul_zero]
      rw [hv]
      simp only [PiLp.zero_apply, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      rw [hzero z a (hx z hz)]
      simp
  have hlocal (z : Z) (hz : z ∈ D) (i j : Fin n) :
      (∑ a : I × Fin n, d z a i * d z a j) =
        ∑ a : J × Fin n, mobJacobian y (fun j => q (e z j)) i a *
          mobJacobian y (fun j => q (e z j)) j a := by
    let E : J × Fin n ↪ I × Fin n :=
      ⟨fun a => (e z a.1, a.2), fun a a' h =>
        Prod.ext (he z hz (congrArg Prod.fst h))
          (congrArg (fun a : I × Fin n => a.2) h)⟩
    have hmap : (∑ a ∈ Finset.univ.map E, d z a i * d z a j) =
        ∑ a : I × Fin n, d z a i * d z a j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hh : a.1 ∉ Set.range (e z) := by
        rintro ⟨k, hk⟩
        exact ha (Finset.mem_map.mpr ⟨(k,a.2), Finset.mem_univ _, Prod.ext hk rfl⟩)
      rw [hzero z a hh]
      simp
    rw [← hmap, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    change (fderiv ℝ y (ambient (fun k => q (e z k)))
      (read (e z) (FormCalc.frame q (e z a.1, a.2)))) i *
      (fderiv ℝ y (ambient (fun k => q (e z k)))
      (read (e z) (FormCalc.frame q (e z a.1, a.2)))) j = _
    rw [read_frame _ (he z hz)]
    rfl
  ext i j
  simp only [fieldGamma, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, mobJacobian, Matrix.of_apply, derivative_sum D e y hy]
  congr 1
  change (∑ a : I × Fin n, ((∑ z ∈ D, v z • d z a) i) *
    ((∑ z ∈ D, w z • d z a) j)) = _
  simp only [hprod, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← Finset.mul_sum, hlocal z hz]
  rfl

end

end SigmaModel.FieldValueGamma
