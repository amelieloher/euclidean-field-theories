module

public import SigmaModel.Proofs.Obs.Isometry.MapConstruction

/-!
# Exact observation maps from the corrected scalar defect (Isometry,
L1002–L1011).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold
local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

theorem correctedInv_kernel {a M lam : ℝ} (ha : 0 ≤ a) {J : EdgeCoef}
    (hJ : J.DistLe 0 a M) :
    edgeKer (correctedInv lam J) = edgeKer J + lam • correction (edgeKer J) curlKer := by
  change edgeKer J + lam • edgeKer (coefMul J (coefMul curlCoef J)) = _
  rw [edgeKer_mul, edgeKer_mul, curlCoef_gram, correction,
    kerMul_assoc curl_abs.transpose curl_abs (kernel_abs ha hJ)]

namespace DefectFamily

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : DefectFamily A p a B) (s : StepInput A p a B)

theorem W_gram : s.Wᵀ ⬝ s.W = curlKerᵀ ⬝ (convKer (d.vcoef s) ⬝ curlKer) := by
  rw [← d.factor_lift s, gram_product (d.lift_abs s) curl_abs, d.factor_v s]

theorem corrected_defect_factor (ha : 0 ≤ a) (lam : ℝ) (first : Bool) :
    let l := if first then 0 else lam
    let U := edgeKer (correctedInv lam s.J') -
      s.Tᵀ ⬝ (edgeKer (correctedInv l s.J) ⬝ s.T) -
        gradKer unitStep ⬝ (gradKer unitStep)ᵀ
    edgeKer s.β' ⬝ (U ⬝ edgeKer s.β') =
      curlKerᵀ ⬝ (convKer (d.a₂ lam first s) ⬝ curlKer) := by
  let l := if first then 0 else lam
  let U := edgeKer (correctedInv lam s.J') -
    s.Tᵀ ⬝ (edgeKer (correctedInv l s.J) ⬝ s.T) -
      gradKer unitStep ⬝ (gradKer unitStep)ᵀ
  have h := corrected_defect s.J_abs s.J'_abs s.β'_abs (s.absT ha)
    curl_abs curl_abs ObsTorus.grad_abs ((coef_symm_iff s.J).mp (p.J_symm s.form))
    ((coef_symm_iff s.β').mp (p.lift _ s.form').symm)
    (p.inverse _ s.form').2 (p.J_left s.form') l lam
  rw [← correctedInv_kernel p.c_pos.le (p.inverse _ s.form).1,
    ← correctedInv_kernel p.c_pos.le (p.inverse _ s.form').1] at h
  change edgeKer s.β' ⬝ (U ⬝ edgeKer s.β') =
    s.H + lam • (curlKerᵀ ⬝ curlKer) - l • (s.Wᵀ ⬝ s.W) at h
  change edgeKer s.β' ⬝ (U ⬝ edgeKer s.β') = _
  rw [h, d.factor_a s, d.W_gram s]
  have hcoef : convKer (d.a₂ lam first s) =
      convKer (d.acoef s) + lam • kerOne - l • convKer (d.vcoef s) := by
    rw [← delta_kernel]
    rfl
  rw [hcoef]
  have hA := d.a_abs s
  have hv := d.v_abs s
  have hI := absBound_one (X := Lattice)
  let I : Lattice → Lattice → ℝ := kerOne
  let K := convKer (d.acoef s)
  let V := convKer (d.vcoef s)
  change curlKerᵀ ⬝ (K ⬝ curlKer) + lam • (curlKerᵀ ⬝ curlKer) -
    l • (curlKerᵀ ⬝ (V ⬝ curlKer)) =
    curlKerᵀ ⬝ ((K + lam • I - l • V) ⬝ curlKer)
  have hsum : AbsBound (K + lam • I) := hA.add (abs_smul hI lam)
  have hv' : AbsBound (l • V) := abs_smul hv l
  rw [kernel_sub_mul hsum hv' curl_abs,
    kernel_mul_sub curl_abs.transpose (hsum.mul curl_abs).2
      (hv'.mul curl_abs).2,
    kernel_smul_mul, kernel_mul_smul]
  have he : (K + lam • I) ⬝ curlKer = K ⬝ curlKer + lam • curlKer := by
    rw [show K + lam • I = fun x y => K x y + (lam • I) x y from rfl,
      kerMul_add_left hA (abs_smul hI lam) curl_abs]
    change K ⬝ curlKer + (lam • I) ⬝ curlKer = _
    rw [kernel_smul_mul, kerMul_one_left]
  rw [he, show K ⬝ curlKer + lam • curlKer =
    fun x y => kerMul K curlKer x y + (lam • curlKer) x y from rfl,
    kerMul_add_right curl_abs.transpose (hA.mul curl_abs).2 (abs_smul curl_abs lam)]
  change _ = curlKerᵀ ⬝ (K ⬝ curlKer) + curlKerᵀ ⬝ (lam • curlKer) -
    l • (curlKerᵀ ⬝ (V ⬝ curlKer))
  rw [kernel_mul_smul]

end DefectFamily

/-- The literal kernels used in L1005, with the depth-zero branch. -/
structure MapData {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B : ℝ}
    (d : DefectFamily A p a B) {lam : ℝ} {q : CorrectedFamily p lam}
    (R : RootFamily q) (first : Bool) (s : StepInput A p a B) where
  Fker : Lattice → EdgeOf Lattice → ℝ
  formula : Fker = kerMul (convKer (scalarRoot (d.a₂ lam first s)))
    (kerMul curlKer (edgeKer s.J'))
  absF : AbsBound Fker
  fact : Fkerᵀ ⬝ Fker =
    edgeKer (correctedInv lam s.J') -
      s.Tᵀ ⬝ (edgeKer (correctedInv (if first then 0 else lam) s.J) ⬝ s.T) -
      gradKer unitStep ⬝ (gradKer unitStep)ᵀ
  curl : Fker ⬝ (edgeKer (q.β s.κ') ⬝ gradKer unitStep) = 0

theorem map_data {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B lam : ℝ}
    (d : DefectFamily A p a B) {q : CorrectedFamily p lam} (R : RootFamily q)
    (ha : 0 ≤ a) (first : Bool) (s : StepInput A p a B) {b M : ℝ}
    (hb : 0 < b) (hS : FormDistLe (scalarRoot (d.a₂ lam first s)) 0 b M)
    (hs : ∀ z, scalarRoot (d.a₂ lam first s) (-z) = scalarRoot (d.a₂ lam first s) z)
    (hsq : convKer (scalarRoot (d.a₂ lam first s)) ⬝
      convKer (scalarRoot (d.a₂ lam first s)) = convKer (d.a₂ lam first s)) :
    Nonempty (MapData d R first s) := by
  let S := convKer (scalarRoot (d.a₂ lam first s))
  let J := edgeKer s.J'
  let B' := edgeKer s.β'
  let C := curlKer
  let U := edgeKer (correctedInv lam s.J') -
    s.Tᵀ ⬝ (edgeKer (correctedInv (if first then 0 else lam) s.J) ⬝ s.T) -
      gradKer unitStep ⬝ (gradKer unitStep)ᵀ
  have hSabs := AbsBound.of_weighted hb.le (fun _ _ => Real.sqrt_nonneg _) (scalar_kernel_bound hS)
  have hJabs := s.J'_abs
  have hBabs := s.β'_abs
  have hCabs := curl_abs
  have hSs : Sᵀ = S := by
    funext x y
    change scalarRoot (d.a₂ lam first s) (x - y) = scalarRoot (d.a₂ lam first s) (y - x)
    rw [← neg_sub, hs]
  have hU : AbsBound U := by
    -- Only absolute summability is needed here, so no positivity of the curl
    -- correction is necessary.
    have hI := (s.J_abs.add (abs_smul (correction_abs s.J_abs curl_abs)
      (if first then 0 else lam)))
    have hI' := (s.J'_abs.add (abs_smul (correction_abs s.J'_abs curl_abs) lam))
    have hI₁ : AbsBound (edgeKer (correctedInv (if first then 0 else lam) s.J)) := by
      rw [correctedInv_kernel p.c_pos.le (p.inverse _ s.form).1]
      exact hI
    have hI₂ : AbsBound (edgeKer (correctedInv lam s.J')) := by
      rw [correctedInv_kernel p.c_pos.le (p.inverse _ s.form').1]
      exact hI'
    exact abs_sub (abs_sub hI₂ ((s.absT ha).transpose.mul
      (hI₁.mul (s.absT ha)).2).2) (ObsTorus.grad_abs.mul ObsTorus.grad_abs.transpose).2
  have hfact : B' ⬝ (U ⬝ B') = Cᵀ ⬝ ((Sᵀ ⬝ S) ⬝ C) := by
    rw [hSs, hsq]
    exact d.corrected_defect_factor s ha lam first
  refine ⟨⟨S ⬝ (C ⬝ J), rfl, (hSabs.mul (hCabs.mul hJabs).2).2, ?_, ?_⟩⟩
  · exact defect_factor hBabs hJabs hU hCabs hSabs
      ((coef_symm_iff s.J').mp (p.J_symm s.form')) (p.J_left s.form')
      (p.inverse _ s.form').2 hfact
  · let G := gradKer unitStep
    have hG := ObsTorus.grad_abs
    have h := q.gradient s.κ' s.form'
    change (S ⬝ (C ⬝ J)) ⬝ (edgeKer (q.β s.κ') ⬝ G) = 0
    rw [h, kerMul_assoc hSabs (hCabs.mul hJabs).2 (hBabs.mul hG).2,
      kerMul_assoc hCabs hJabs (hBabs.mul hG).2,
      ← kerMul_assoc hJabs hBabs hG, p.J_left s.form', kerMul_one_left,
      curl_gradient_zero, kernel_mul_zero]

end
end SigmaModel.ObsIsometry
