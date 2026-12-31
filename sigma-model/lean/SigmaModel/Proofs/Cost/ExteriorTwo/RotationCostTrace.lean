module

public import SigmaModel.Proofs.Cost.ExteriorTwo.LocalTensor
public import SigmaModel.Proofs.Cost.TraceLow.Subdivision
public import SigmaModel.Proofs.Cost.Budget.PairingTools
public import SigmaModel.Proofs.Cost.Exterior.Fibre
import Mathlib.Tactic.Ring

/-! Comparing a rotation with the child trace in L4851–L4855. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace SigmaModel.CostExteriorTwo

open FormCalc Bg CostTraceLow

variable {n R : ℕ}

private theorem plane_expansion (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    A = ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
  classical
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).1 ()
  rw [Fintype.sum_prod_type] at h
  simp [unitRot, labelCoeff] at h
  have he : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      A p.val.1 p.val.2 • planeGen p.val.1 p.val.2) =
      ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
    simpa [planes] using (Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 < p.2)
      (fun p => A p.1 p.2 • planeGen p.1 p.2))
  exact h.trans he

private theorem plane_normSq (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    soNormSq A = ∑ p ∈ planes n, A p.1 p.2 ^ 2 := by
  classical
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).2
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique, labelCoeff] at h
  have he : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, A p.val.1 p.val.2 ^ 2) =
      ∑ p ∈ planes n, A p.1 p.2 ^ 2 := by
    simpa [planes] using (Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 < p.2)
      (fun p => A p.1 p.2 ^ 2))
  exact h.trans he

theorem supportedField_eq_rotationOn (E : Finset (Site R R)) (A : Matrix (Fin n) (Fin n) ℝ) :
    supportedField E A = rotationOn E A := by
  funext q I
  classical
  simp only [supportedField, rotationOn, oneArr, rotArr, RCLike.ofReal_real_eq_id,
    supportedRotation, rotField]
  by_cases h : (I 0).1 ∈ E <;> simp [h]

theorem cls_smul_of_class {ι : Type} [Fintype ι] {d : ℕ}
    {μ : Measure (Config ι n)}
    {W : Config ι n → Idx ι n d → ℝ} {V : FormSp ℝ μ d} (hV : IsClass V W)
    (c : ℝ) :
    IsClass (c • V) (fun q I => c * W q I) := by
  filter_upwards [Lp.coeFn_smul c V.val, hV] with q hq hq'
  change (c • V.val) q = _
  rw [hq]
  change c • V.val q = _
  rw [show V.val q = arr (W q) from hq']
  apply PiLp.ext
  intro I
  simp [arr, mul_left_comm]

theorem cls_of_class {ι : Type} [Fintype ι] {d : ℕ}
    {μ : Measure (Config ι n)} {W : Config ι n → Idx ι n d → ℝ}
    {V : FormSp ℝ μ d} (hV : IsClass V W) : cls μ W = V := by
  have hf : ∀ᵐ q ∂μ, arr (W q) ∈ fibre ℝ q d := by
    filter_upwards [hV, V.property] with q hq hf
    rwa [← hq]
  exact Subtype.ext (Lp.ext (((FieldClass.proof ℝ ι n d μ).1 _
    (FormCalc.Subdivision.class_memLp hV) hf).trans hV.symm))

private theorem boxArr_expansion (Q E : Finset (Site R R)) (η : Config (Site R R) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    boxArr Q (rotationOn E A) η = fun q I =>
      ∑ p ∈ planes n, A p.1 p.2 * boxArr Q (rotationOn E (planeGen p.1 p.2)) η q I := by
  classical
  funext q I
  let x := (I 0).1.val
  let v : Amb n := glue Q q η x
  let e : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    (if x ∈ E then 1 else 0 : ℝ) •
      (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (I 0).2).comp
        ((LinearMap.applyₗ v).comp Matrix.toEuclideanLin.toLinearMap)
  change e A = ∑ p ∈ planes n, A p.1 p.2 • e (planeGen p.1 p.2)
  conv_lhs => rw [plane_expansion A hA]
  simp only [map_sum, map_smul]

private theorem boxCls_expansion (hn : 0 < n) (β : ℝ) (Q E : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    boxCls β Q (rotationOn E A) η =
      ∑ p ∈ planes n, A p.1 p.2 • boxCls β Q (rotationOn E (planeGen p.1 p.2)) η := by
  classical
  let W (p : Fin n × Fin n) (q : Config Q n) (I : Idx Q n 1) :=
    A p.1 p.2 * boxArr Q (rotationOn E (planeGen p.1 p.2)) η q I
  have hc (p : Fin n × Fin n) :
      IsClass (boxCls β Q (rotationOn E (planeGen p.1 p.2)) η)
        (boxArr Q (rotationOn E (planeGen p.1 p.2)) η) := by
    rw [← supportedField_eq_rotationOn]
    exact supportedRotation_class hn β Q E _ (by
      simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]) η
  have hc' (p : Fin n × Fin n) :
      IsClass (A p.1 p.2 • boxCls β Q (rotationOn E (planeGen p.1 p.2)) η) (W p) :=
    cls_smul_of_class (hc p) _
  unfold boxCls
  rw [boxArr_expansion Q E η A hA,
    CostBudget.cls_finsetSum _ W (fun p _ => FormCalc.Subdivision.class_memLp (hc' p))]
  exact Finset.sum_congr rfl fun p _ => cls_of_class (hc' p)

private theorem boxPair_expansion (hn : 0 < n) (β h : ℝ) (Q E : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    boxPair β h Q (rotationOn E A) η =
      ∑ p ∈ planes n, A p.1 p.2 • boxPair β h Q (rotationOn E (planeGen p.1 p.2)) η := by
  classical
  let μ := condLaw β Q η
  unfold boxPair minPair
  rw [boxCls_expansion hn β Q E η A hA]
  let V (p : Fin n × Fin n) := boxCls β Q (rotationOn E (planeGen p.1 p.2)) η
  have he : WithLp.toLp 2 ((∑ p ∈ planes n, A p.1 p.2 • V p), (0 : FormSp ℝ μ 2)) =
      ∑ p ∈ planes n, A p.1 p.2 • WithLp.toLp 2 (V p, (0 : FormSp ℝ μ 2)) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.fst_sum, Prod.snd_sum]
  rw [he, map_sum]
  simp_rw [map_smul]
  rfl

/-- The squared norm of the graph pair for a unit skew matrix is at most the trace. -/
theorem rotation_pair_le_trace (hn : 0 < n) (β h : ℝ) (Q E : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hN : soNormSq A ≤ 1) :
    ‖boxPair β h Q (rotationOn E A) η‖ ^ 2 ≤ tracePart β h Q E η := by
  rw [boxPair_expansion hn β h Q E η A hA]
  let P (p : Fin n × Fin n) := boxPair β h Q (rotationOn E (planeGen p.1 p.2)) η
  let s := planes n
  change ‖∑ p ∈ s, A p.1 p.2 • P p‖ ^ 2 ≤ ∑ p ∈ s, ‖P p‖ ^ 2
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun p => |A p.1 p.2|) (fun p => ‖P p‖)
  simp_rw [sq_abs] at h
  have hnrm : ‖∑ p ∈ s, A p.1 p.2 • P p‖ ≤ Real.sqrt (∑ p ∈ s, ‖P p‖ ^ 2) := by
    calc
      _ ≤ ∑ p ∈ s, ‖A p.1 p.2 • P p‖ := norm_sum_le _ _
      _ = ∑ p ∈ s, |A p.1 p.2| * ‖P p‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := h.trans (by
        apply mul_le_of_le_one_left (Real.sqrt_nonneg _)
        rw [← plane_normSq A hA]
        exact (Real.sqrt_le_sqrt hN).trans_eq Real.sqrt_one)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnrm 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _))

end SigmaModel.CostExteriorTwo

