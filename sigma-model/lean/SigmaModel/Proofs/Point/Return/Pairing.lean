module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Bg.Forms.Complexify.Graph
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral

/-! # Projected gradient pairing (L7580, L7589–L7593). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointReturn

open FormCalc Bg.FibreFields Bg.FormComplexify

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

local instance : CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem project_inner (X D : FormSp ℝ ν 1)
    (hD : ∃ F, WithLp.toLp 2 (F, D) ∈ extGraph ℝ ν (fun _ => 1) 0) :
    |⟪X, D⟫_ℝ| ≤ ‖(pointGradientSpan ν).starProjection X‖ * ‖D‖ := by
  have hm : D ∈ pointGradientSpan ν :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span hD)
  have he := (pointGradientSpan ν).inner_starProjection_left_eq_right X D
  rw [Submodule.starProjection_eq_self_iff.mpr hm] at he
  rw [← he, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

private theorem arr_one_inner (W Z : Idx ι n 1 → ℝ) :
    ⟪arr W, arr Z⟫_ℝ = ∑ I, W I * Z I := by
  simp [PiLp.inner_apply, RCLike.inner_apply, arr, mul_comm]

private theorem arr_one_inner_complex (W : Idx ι n 1 → ℝ) (Z : Idx ι n 1 → ℂ) :
    ⟪arr (fun I => (W I : ℂ)), arr Z⟫_ℂ = ∑ I, (W I : ℂ) * Z I := by
  simp [PiLp.inner_apply, RCLike.inner_apply, arr, mul_comm]

private theorem parts_norm {D : FormSp ℂ ν 1} {Z : Config ι n → Idx ι n 1 → ℂ}
    (hZ : IsClass D Z) (hr : IsClass (mapForm Complex.reCLM D) (fun q I => (Z q I).re))
    (hi : IsClass (mapForm Complex.imCLM D) (fun q I => (Z q I).im)) :
    ‖mapForm Complex.reCLM D‖ ^ 2 + ‖mapForm Complex.imCLM D‖ ^ 2 = ‖D‖ ^ 2 := by
  rw [Subdivision.class_norm_sq hr, Subdivision.class_norm_sq hi,
    Subdivision.class_norm_sq hZ,
    ← integral_add (memLp_two_iff_integrable_sq_norm
    (Subdivision.class_memLp hr).aestronglyMeasurable |>.mp (Subdivision.class_memLp hr))
    (memLp_two_iff_integrable_sq_norm
    (Subdivision.class_memLp hi).aestronglyMeasurable |>.mp (Subdivision.class_memLp hi))]
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [PiLp.norm_sq_eq_of_L2, arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    inv_one, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ => by
    simp only [RCLike.ofReal_one, one_mul]
    ring


private theorem projected_pair_aux (W : Config ι n → Idx ι n 1 → ℝ)
    (hW : MemLp (fun q => arr (W q)) 2 ν)
    (D : FormSp ℂ ν 1) (F : FormSp ℂ ν 0)
    (hg : WithLp.toLp 2 (F, D) ∈ extGraph ℂ ν (fun _ => 1) 0)
    (Z : Config ι n → Idx ι n 1 → ℂ) (hZ : IsClass D Z) :
    ‖∫ q, ⟪arr (fun I => (W q I : ℂ)), arr (Z q)⟫_ℂ ∂ν‖ ≤
      ‖(pointGradientSpan ν).starProjection (cls ν W)‖ * ‖D‖ := by
  let Dr := mapForm Complex.reCLM D
  let Di := mapForm Complex.imCLM D
  have hr : IsClass Dr (fun q I => (Z q I).re) := by
    filter_upwards [mapForm_ae Complex.reCLM D, hZ] with q hq hq'
    apply PiLp.ext
    intro I
    rw [hq I, hq']
    simp [arr]
  have hi : IsClass Di (fun q I => (Z q I).im) := by
    filter_upwards [mapForm_ae Complex.imCLM D, hZ] with q hq hq'
    apply PiLp.ext
    intro I
    rw [hq I, hq']
    simp [arr]
  have hgr : ∃ f, WithLp.toLp 2 (f, Dr) ∈ extGraph ℝ ν (fun _ => 1) 0 :=
    ⟨mapForm Complex.reCLM F, map_graph Complex.reCLM _ _ hg⟩
  have hgi : ∃ f, WithLp.toLp 2 (f, Di) ∈ extGraph ℝ ν (fun _ => 1) 0 :=
    ⟨mapForm Complex.imCLM F, map_graph Complex.imCLM _ _ hg⟩
  have hWC : MemLp (fun q => arr (fun I => (W q I : ℂ))) 2 ν := by
    apply MemLp.of_eval_piLp
    intro I
    have h := (memLp_piLp_iff.mp hW) I
    simpa [arr] using h.ofReal (K := ℂ)
  let z := ∫ q, ⟪arr (fun I => (W q I : ℂ)), arr (Z q)⟫_ℂ ∂ν
  have hInt := Subdivision.integrable_inner_arrays hWC (Subdivision.class_memLp hZ)
  have hre : z.re = ⟪cls ν W, Dr⟫_ℝ := by
    rw [inner_cls_of_class W _ Dr hr, ite_eq_left hW]
    change Complex.reCLM z = _
    rw [show z = _ from rfl, ← Complex.reCLM.integral_comp_comm hInt]
    apply integral_congr_ae
    filter_upwards [] with q
    simp [arr_one_inner, arr_one_inner_complex, Complex.mul_re]
  have him : z.im = ⟪cls ν W, Di⟫_ℝ := by
    rw [inner_cls_of_class W _ Di hi, ite_eq_left hW]
    change Complex.imCLM z = _
    rw [show z = _ from rfl, ← Complex.imCLM.integral_comp_comm hInt]
    apply integral_congr_ae
    filter_upwards [] with q
    simp [arr_one_inner, arr_one_inner_complex, Complex.mul_im]
  have hn := parts_norm hZ hr hi
  have hh : ‖z‖ ≤ ‖(pointGradientSpan ν).starProjection (cls ν W)‖ * ‖D‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← pow_two, ← pow_two]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (project_inner (cls ν W) Dr hgr) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (project_inner (cls ν W) Di hgi) 2
    rw [sq_abs, mul_pow] at h₁ h₂
    rw [mul_pow, ← hn]
    calc
      _ ≤ _ := add_le_add h₁ h₂
      _ = ‖(pointGradientSpan ν).starProjection (cls ν W)‖ ^ 2 *
          (‖Dr‖ ^ 2 + ‖Di‖ ^ 2) := by ring
  exact hh

/-- Pair a real array with a complex gradient, projecting the real array onto gradients. -/
theorem projectedGradient_pairing [IsFiniteMeasure ν]
    (W : Config ι n → Idx ι n 1 → ℝ)
    (hW : MemLp (fun q => arr (W q)) 2 ν) (G : LocalFun ι n) :
    ‖∫ q, ∑ x, ∑ k, (W q (fun _ => (x,k)) : ℂ) * G.grad q x k ∂ν‖ ≤
      ‖(pointGradientSpan ν).starProjection (cls ν W)‖ *
        (∫ q, ∑ x, ‖G.grad q x‖ ^ 2 ∂ν).sqrt := by
  classical
  let a := Bg.Penalty.localSmooth G
  obtain ⟨_, hd, hg⟩ :=
    (Bg.SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 ν
  let D : FormSp ℂ ν 1 := cls ν (a.ext (fun _ => 1))
  let F := cls ν a.val
  let Z := fun (q : Config ι n) (I : Idx ι n 1) => G.grad q (I 0).1 (I 0).2
  have hZ : IsClass D Z := by
    filter_upwards [hd] with q hq
    apply PiLp.ext
    intro I
    rw [hq, Bg.Penalty.smoothScalar_ext, Bg.Penalty.localSmooth_scalar,
      Bg.Penalty.extendLocal_grad]
    simp [arr, Z]
  let z := ∫ q, ⟪arr (fun I => (W q I : ℂ)), arr (Z q)⟫_ℂ ∂ν
  have hh := projected_pair_aux W hW D F hg Z hZ
  have hz : z = ∫ q, ∑ x, ∑ k, (W q (fun _ => (x,k)) : ℂ) * G.grad q x k ∂ν := by
    apply integral_congr_ae
    filter_upwards [] with q
    rw [arr_one_inner_complex]
    let e : Idx ι n 1 ≃ ι × Fin n := Equiv.funUnique _ _
    rw [Fintype.sum_equiv e _ (fun j => (W q (fun _ => j) : ℂ) * G.grad q j.1 j.2) (by
      intro I
      have h : (fun _ : Fin 1 => I 0) = I := by funext k; fin_cases k; rfl
      simp [e, Equiv.funUnique, Equiv.piUnique, Z, h]), Fintype.sum_prod_type]
  have hD : ‖D‖ ^ 2 = ∫ q, ∑ x, ‖G.grad q x‖ ^ 2 ∂ν := by
    rw [Subdivision.class_norm_sq hZ]
    apply integral_congr_ae
    filter_upwards [] with q
    simp only [PiLp.norm_sq_eq_of_L2, arr, Nat.factorial_one, Nat.cast_one,
      Real.sqrt_one, inv_one]
    simp only [RCLike.ofReal_one, one_mul]
    let e : Idx ι n 1 ≃ ι × Fin n := Equiv.funUnique _ _
    rw [Fintype.sum_equiv e _ (fun j => ‖G.grad q j.1 j.2‖ ^ 2) (by
      intro I; rfl), Fintype.sum_prod_type]
  rw [← hD, Real.sqrt_sq (norm_nonneg _), ← hz]
  exact hh

end SigmaModel.PointReturn
