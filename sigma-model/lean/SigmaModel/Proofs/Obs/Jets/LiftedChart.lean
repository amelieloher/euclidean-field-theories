module

public import SigmaModel.Proofs.Obs.Jets.Chart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products

/-!
# A local coordinate change with derivative the identity

For the reverse jet bound and ambient smoothness in L1074–L1079 and L1818, the skew lift
accounts for the tangent component. A radial coordinate completes it on the ambient space.
-/

@[expose] public section

namespace SigmaModel.ObsJets

open Bg ContinuousLinearMap NormedSpace Filter
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

def siteLift (q : Config ι n) (i : ι) : (ι → Amb n) →L[ℝ] SpinEnd n :=
  (spinLift (q i)).comp (proj i)

theorem siteLift_norm (q : Config ι n) (i : ι) : ‖siteLift q i‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖spinLift (q i) (v i)‖ ≤ _
  calc
    _ ≤ ‖spinLift (q i)‖ * ‖v i‖ := (spinLift (q i)).le_opNorm _
    _ ≤ 1 * ‖v‖ := mul_le_mul (spinLift_norm _) (norm_le_pi_norm v i) (norm_nonneg _) zero_le_one
    _ = _ := rfl

def radial (q : Config ι n) (i : ι) : (ι → Amb n) →L[ℝ] ℝ :=
  (innerSL ℝ (q i : Amb n)).comp (proj i)

def liftedChart (w : ι → ℝ) (q : Config ι n) (v : ι → Amb n) (i : ι) : Amb n :=
  (1 + w i * radial q i v) • rotationChart (w i) (q i) (siteLift q i) v +
    radial q i v • (q i : Amb n)

@[simp] theorem liftedChart_zero (w : ι → ℝ) (q : Config ι n) :
    liftedChart w q 0 = 0 := by
  funext i
  simp [liftedChart]

theorem liftedChart_smooth (w : ι → ℝ) (q : Config ι n) {r : WithTop ℕ∞} :
    ContDiffAt ℝ r (liftedChart w q) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  have hr := (radial q i).contDiff.contDiffAt (n := r) (x := 0)
  exact ((contDiffAt_const.add (contDiffAt_const.mul hr)).smul
    (rotationChart_smooth _ _ _)).add (hr.smul contDiffAt_const)

private theorem rotated_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    HasFDerivAt (rotated w q B) (w • ((apply ℝ (Amb n) (q : Amb n)).comp B)) 0 := by
  let E : SpinEnd n →L[ℝ] Amb n := apply ℝ (Amb n) (q : Amb n)
  let L : V →L[ℝ] SpinEnd n := w • B
  have h : HasFDerivAt (exp : SpinEnd n → SpinEnd n) (1 : SpinEnd n →L[ℝ] SpinEnd n) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have hd := E.hasFDerivAt.comp 0 (h.comp 0 L.hasFDerivAt)
  change HasFDerivAt (E ∘ exp ∘ L) _ 0
  refine hd.congr_fderiv ?_
  ext1 v
  simp only [comp_apply, smul_apply, L, map_smul]
  rfl

private theorem displacement_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℝ} (hw : w ≠ 0) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    HasFDerivAt (displacement w q B) ((apply ℝ (Amb n) (q : Amb n)).comp B) 0 := by
  have h := ((rotated_hasFDerivAt w q B).sub (hasFDerivAt_const (q : Amb n) 0)).const_smul w⁻¹
  change HasFDerivAt (w⁻¹ • (rotated w q B - fun _ => (q : Amb n))) _ 0
  exact h.congr_fderiv (by rw [sub_zero, smul_smul, inv_mul_cancel₀ hw, one_smul])

private theorem rotationChart_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℝ} (hw : w ≠ 0) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    HasFDerivAt (rotationChart w q B)
      ((tangentPart q).comp ((apply ℝ (Amb n) (q : Amb n)).comp B)) 0 := by
  have hi : ContDiffAt ℝ 1 (fun x => (height w q B x)⁻¹) 0 :=
    (height_smooth w q B).contDiffAt.inv (by simp)
  have ht := (tangentPart q).hasFDerivAt.comp 0 (displacement_hasFDerivAt hw q B)
  have h := (hi.differentiableAt one_ne_zero).hasFDerivAt.smul ht
  refine h.congr_fderiv ?_
  simp only [height_zero, inv_one, one_smul, Function.comp_apply, displacement_zero, map_zero,
    smulRight_zero, add_zero]

theorem liftedChart_hasFDerivAt {w : ι → ℝ} (hw : ∀ i, 0 < w i) (q : Config ι n) :
    HasFDerivAt (liftedChart w q) (ContinuousLinearMap.id ℝ (ι → Amb n)) 0 := by
  have h (i : ι) : HasFDerivAt (fun v => liftedChart w q v i) (proj (R := ℝ) i) 0 := by
    have hr := (radial q i).hasFDerivAt (x := 0)
    have hR := rotationChart_hasFDerivAt (hw i).ne' (q i) (siteLift q i)
    have hC := ((hr.const_smul (w i)).const_add (1 : ℝ)).smul hR
    have hV := hr.smul (hasFDerivAt_const (q i : Amb n) 0)
    refine (hC.add hV).congr_fderiv ?_
    ext1 v
    simp only [Pi.smul_apply, map_zero, smul_zero, add_zero, one_smul, rotationChart_zero,
      smulRight_zero, zero_add, smulRight_apply, add_apply]
    symm
    change v i = tangentPart (q i) (spinLift (q i) (v i) (q i)) +
      inner ℝ (q i : Amb n) (v i) • (q i : Amb n)
    rw [spinLift_apply_spin, tangentPart_apply (q i) (tangentPart (q i) (v i)), spinProj,
      tangentPart_inner, zero_smul, sub_zero, tangentPart_apply, spinProj, sub_add_cancel]
  have hp := hasFDerivAt_pi.mpr h
  convert hp using 1
  ext1 v
  rfl

theorem liftedChart_spec {w : ι → ℝ} (hw : ∀ i, 0 < w i) (q : Config ι n) :
    moveSpins w q ∘ liftedChart w q =ᶠ[𝓝 0]
      fun v i => rotated (w i) (q i) (siteLift q i) v := by
  have hpos (i : ι) : ∀ᶠ v in 𝓝 (0 : ι → Amb n), 0 < 1 + w i * radial q i v := by
    have hcont : ContinuousAt (fun v => 1 + w i * radial q i v) 0 :=
      continuousAt_const.add (continuousAt_const.mul (radial q i).continuous.continuousAt)
    exact hcont.eventually (Ioi_mem_nhds (by simp))
  have hchart (i : ι) := rotationChart_spec (hw i) (q i) (siteLift q i)
    (fun v => spinLift_skew (q i) (v i))
  filter_upwards [Filter.eventually_all.mpr hpos, Filter.eventually_all.mpr hchart] with v hv hc
  funext i
  have he : (q i : Amb n) + w i • liftedChart w q v i =
      (1 + w i * radial q i v) • ((q i : Amb n) +
        w i • rotationChart (w i) (q i) (siteLift q i) v) := by
    rw [liftedChart, smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_smul, one_smul,
      mul_comm (w i)]
    abel
  change normalizeVector ((q i : Amb n) + w i • liftedChart w q v i) = _
  rw [he, normalize_pos_smul _ (hv i)]
  exact hc i

private theorem affine_derivatives {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (c : W)
    (hL : ‖L‖ ≤ 1) (hc : ‖c‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun v => c + L v) 0‖ ≤ 1 := by
  cases j with
  | zero => simpa [norm_iteratedFDeriv_zero] using hc
  | succ j =>
    have h : fderiv ℝ (fun v => c + L v) = fun _ => L := by
      funext v
      exact (L.hasFDerivAt.const_add c).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h]
    by_cases hj : j = 0
    · subst j
      simpa [norm_iteratedFDeriv_zero] using hL
    · rw [iteratedFDeriv_const_of_ne hj]
      simp

private theorem liftedChart_site_bound {r : ℕ} {D : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (q : Config ι n) (i : ι)
    (h : ∀ j ≤ r, ‖iteratedFDeriv ℝ j (rotationChart (w i) (q i) (siteLift q i)) 0‖ ≤ D) :
    jetNorm r (fun v => liftedChart w q v i) 0 ≤
      (r + 1 : ℕ) * ((r + 1 : ℕ) * D) + (r + 1 : ℕ) := by
  let T := rotationChart (w i) (q i) (siteLift q i)
  let L := radial q i
  let a : (ι → Amb n) → ℝ := fun v => 1 + w i * L v
  let b : (ι → Amb n) → Amb n := fun v => L v • (q i : Amb n)
  have hL : ‖L‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖inner ℝ (q i : Amb n) (v i)‖ ≤ _
    exact (by simpa using abs_real_inner_le_norm (q i : Amb n) (v i) :
      ‖inner ℝ (q i : Amb n) (v i)‖ ≤ ‖v i‖).trans (by simpa using norm_le_pi_norm v i)
  have ha : ContDiffAt ℝ r a 0 := contDiffAt_const.add (contDiffAt_const.mul L.contDiff.contDiffAt)
  have hb : ContDiffAt ℝ r b 0 := L.contDiff.contDiffAt.smul contDiffAt_const
  have hT : ContDiffAt ℝ r T 0 := rotationChart_smooth _ _ _
  have hAj : jetNorm r a 0 ≤ (r + 1 : ℕ) := by
    have hs : ‖w i • L‖ ≤ 1 :=
      (opNorm_smul_le _ _).trans (by
        rw [Real.norm_eq_abs, abs_of_pos (hw i).1]
        exact (mul_le_of_le_one_right (hw i).1.le hL).trans (hw i).2)
    rw [← mul_one ((r + 1 : ℕ) : ℝ)]
    exact jet_le_of_derivatives r a 0 1 fun j _ =>
      affine_derivatives (w i • L) 1 hs (by simp) j
  have hBj : jetNorm r b 0 ≤ (r + 1 : ℕ) := by
    have hs : ‖L.smulRight (q i : Amb n)‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun v => ?_
      simpa [norm_smul] using (L.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
    rw [← mul_one ((r + 1 : ℕ) : ℝ)]
    refine jet_le_of_derivatives r b 0 1 fun j _ => ?_
    simpa only [zero_add, b, smulRight_apply] using
      affine_derivatives (L.smulRight (q i : Amb n)) 0 hs (by simp) j
  have hTj : jetNorm r T 0 ≤ (r + 1 : ℕ) * D := jet_le_of_derivatives r _ _ _ h
  have hA := JetNormBilinear.proof (lsmul ℝ ℝ) r a T 0 ha hT
  have hAB : jetNorm r (fun v => a v • T v) 0 ≤ (r + 1 : ℕ) * ((r + 1 : ℕ) * D) :=
    hA.trans (by
      simpa only [one_mul] using mul_le_mul (norm_smul_bilinear (W := Amb n))
        (mul_le_mul hAj hTj (JetNormNonneg.proof _ _ _) (by positivity))
        (mul_nonneg (JetNormNonneg.proof _ _ _) (JetNormNonneg.proof _ _ _)) zero_le_one)
  exact (JetNormAdd.proof r (fun v => a v • T v) b 0 (ha.smul hT) hb).trans (add_le_add hAB hBj)

theorem liftedChart_bound (r : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ {ι : Type*} [Fintype ι] {n : ℕ} {w : ι → ℝ} (_hw : ∀ i, 0 < w i ∧ w i ≤ 1)
      (q : Config ι n) (j : ℕ), j ≤ r → ‖iteratedFDeriv ℝ j (liftedChart w q) 0‖ ≤ D := by
  obtain ⟨D, hD, hd⟩ := rotationChart_bound r
  let C := (r + 1 : ℕ) * ((r + 1 : ℕ) * D) + (r + 1 : ℕ)
  refine ⟨1 + (r.factorial : ℝ) * C, le_add_of_nonneg_right (by
    unfold C
    positivity), ?_⟩
  intro ι _ n w hw q j hj
  apply norm_iterated_pi_le (by unfold C; positivity) (liftedChart_smooth w q)
  intro i
  have h := liftedChart_site_bound hw q i
    (hd (hw i).1 (hw i).2 (q i) (siteLift q i) (siteLift_norm q i))
  refine (norm_iterated_le_jet hj (fun v => liftedChart w q v i) 0).trans ?_
  have hh : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
  exact (mul_le_mul hh h (JetNormNonneg.proof _ _ _) (by positivity)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Linear parameters specialize the horizontal rotation to the printed mixed-derivative paths. -/
def liftDirections {m : ℕ} (w : ι → ℝ) (q : Config ι n) (v : Fin m → ι → Amb n)
    (j : Fin m) (i : ι) : Skew n :=
  w i • matrixOfSkew (spinLift (q i) (v j i)) (spinLift_skew _ _)

theorem liftDirections_bound {m : ℕ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (q : Config ι n)
    (v : Fin m → ι → Amb n) (hv : ∀ j, ‖v j‖ ≤ 1) (j : Fin m) (i : ι) (x : Amb n) :
    ‖Matrix.toEuclideanLin (liftDirections w q v j i : Matrix (Fin n) (Fin n) ℝ) x‖ ≤
      w i * ‖x‖ := by
  rw [← matrixEnd_apply]
  have hA : matrixEnd n (liftDirections w q v j i) = w i • spinLift (q i) (v j i) := by
    simp only [liftDirections, Submodule.coe_smul, map_smul, matrixEnd_matrixOfSkew]
  have h : ‖spinLift (q i) (v j i)‖ ≤ 1 :=
    ((spinLift (q i)).le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul (spinLift_norm _) ((norm_le_pi_norm _ i).trans (hv j))
        (norm_nonneg _) zero_le_one)
  rw [hA, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hw i)]
  exact mul_le_mul_of_nonneg_left
    (((spinLift (q i) (v j i)).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h))
    (hw i).le

def directionSum {m : ℕ} (v : Fin m → ι → Amb n) : (Fin m → ℝ) →L[ℝ] (ι → Amb n) :=
  ∑ j, (proj j).smulRight (v j)

omit [Fintype ι] in
theorem directionSum_apply {m : ℕ} (v : Fin m → ι → Amb n) (z : Fin m → ℝ) :
    directionSum v z = ∑ j, z j • v j := by simp [directionSum]

omit [Fintype ι] in
theorem directionSum_single {m : ℕ} (v : Fin m → ι → Amb n) (j : Fin m) :
    directionSum v (Pi.single j 1) = v j := by
  rw [directionSum_apply]
  simp

theorem rotated_directionSum {m : ℕ} (w : ι → ℝ) (q : Config ι n) (v : Fin m → ι → Amb n)
    (z : Fin m → ℝ) (i : ι) :
    rotated (w i) (q i) (siteLift q i) (directionSum v z) =
      (rotateSpins (liftDirections w q v) z q i : Amb n) := by
  rw [rotated, rotateSpins_ambient, directionSum_apply, map_sum, Finset.smul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [liftDirections, Submodule.coe_smul, map_smul, matrixEnd_matrixOfSkew,
    siteLift, comp_apply, proj_apply, smul_smul]
  rw [mul_comm]

end

end SigmaModel.ObsJets
