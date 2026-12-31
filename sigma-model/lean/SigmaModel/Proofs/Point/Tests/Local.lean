module

public import SigmaModel.Proofs.Mass.AngleMoments.Geometry
public import SigmaModel.Proofs.Mass.AngleMoments.Gradient
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Mass.Trial.Graph
public import SigmaModel.Proofs.FormCalc.Subdivision.Dual
public import SigmaModel.Proofs.FormCalc.NormDual.Projection

/-! L7361–L7367 and L7383: local smooth cylinders of the common chord,
their rescaling and the identification of their Dirichlet energies. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.RangeTests

open FormCalc Bg

noncomputable section

variable {n R ℓ : ℕ}

private def readCell (o v : Site R R) (second : Bool) :
    (massAngleSupport o v ℓ → Amb n) →L[ℝ] (MobOffset ℓ → Amb n) :=
  ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj
    (if second then
      ⟨mobSite (o + v) d, Finset.mem_union_right _ (MassAngleMoments.mobSite_mem_square _ _)⟩
    else
      ⟨mobSite o d, Finset.mem_union_left _ (MassAngleMoments.mobSite_mem_square _ _)⟩)

/-- Smooth finite cylinder realising the literal chord, with a fixed scale and subtraction. -/
def angleLocal (y : (MobOffset ℓ → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (α k d : ℝ) (o v : Site R R) :
    LocalFun (Site R R) n where
  sites := massAngleSupport o v ℓ
  toFun q := ((k * (massChord α (y (readCell o v false q)) (y (readCell o v true q)) - d)
    : ℝ) : ℂ)
  smooth := by
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : massAngleSupport o v ℓ → Amb n =>
        massChord α (y (readCell o v false q)) (y (readCell o v true q))) :=
      MassAngleMoments.smooth_chord (hy.comp (readCell o v false).contDiff)
        (hy.comp (readCell o v true).contDiff) α
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h.sub contDiff_const))

theorem angleLocal_val (y : (MobOffset ℓ → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (α k d : ℝ) (o v : Site R R)
    (q : Config (Site R R) n) :
    (angleLocal y hy α k d o v).val q = ↑(k * (massAngleRaw y α o v (ambient q) - d)) := by
  unfold LocalFun.val angleLocal massAngleRaw readCell
  rfl

private def restrictSites {ι : Type*} [Fintype ι] (F : LocalFun ι n) :
    (ι → Amb n) →L[ℝ] (F.sites → Amb n) :=
  ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (d : ι)

open Classical in
private theorem ambGrad_eq {ι : Type*} [Fintype ι] (F : LocalFun ι n)
    (q : Config ι n) (x : ι) (i : Fin n) :
    fderiv ℝ (F.toFun ∘ restrictSites F) (ambient q) (Pi.single x (basisVec i)) =
      F.ambGrad q x i := by
  classical
  have hd := (F.smooth.differentiable (by simp) (restrictSites F (ambient q))).hasFDerivAt
  rw [(hd.comp (ambient q) (restrictSites F).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, LocalFun.ambGrad]
  split_ifs with hx
  · congr 1
    funext u
    by_cases hu : u = ⟨x, hx⟩
    · subst u
      simp [restrictSites, basisVec]
    · have hux : (u : ι) ≠ x := fun h => hu (Subtype.ext h)
      simp [restrictSites, hu, hux]
  · have hz : restrictSites F (Pi.single x (basisVec i)) = 0 := by
      funext u
      have hux : (u : ι) ≠ x := fun h => hx (h ▸ u.2)
      simp [restrictSites, hux]
    rw [hz, map_zero]

/-- The tangent derivative of the literal ambient restriction is the cylinder gradient.
The proof is adapted from Bg/Forms/Penalty/GradientTests in this repository. -/
theorem ambient_restriction_grad {ι : Type*} [Fintype ι] (F : LocalFun ι n)
    (q : Config ι n) (x : ι) (i : Fin n) :
    fderiv ℝ (fun u : ι → Amb n => F.toFun fun s => u s) (ambient q) (frame q (x,i)) =
      F.grad q x i := by
  classical
  let L := (fderiv ℝ (F.toFun ∘ restrictSites F) (ambient q)).comp
    (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x)
  have hL (j : Fin n) : L (basisVec j) = F.ambGrad q x j := ambGrad_eq F q x j
  have hsum (v : Amb n) : L v = ∑ j, (v j : ℂ) * F.ambGrad q x j := by
    conv_lhs => rw [← FormClasses.sum_smul_basisVec v]
    simp only [map_sum, map_smul, hL, Complex.real_smul]
  change L (tang (q x : Amb n) (basisVec i)) = _
  rw [tang, map_sub, map_smul, hL, hsum, FormClasses.inner_basisVec, Complex.real_smul]
  rfl

theorem angleLocal_grad [NeZero R] (y : (MobOffset ℓ → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (α k : ℝ) (o v : Site R R)
    (μ : Measure (Config (Site R R) n)) (q : Config (Site R R) n)
    (x : Site R R) (i : Fin n) :
    let F := massAngleCentred μ y α o v
    let H := angleLocal y hy α k (∫ η, massAngleRaw y α o v (ambient η) ∂μ) o v
    H.grad q x i = ↑(k * massDifferential F q (fun _ => (x,i))) := by
  dsimp only
  rw [← ambient_restriction_grad]
  let F := massAngleCentred μ y α o v
  have he : (fun u : Site R R → Amb n =>
      (angleLocal y hy α k (∫ η, massAngleRaw y α o v (ambient η) ∂μ) o v).toFun
        (fun s => u s)) = fun u => (↑(k * F u) : ℂ) := by
    unfold angleLocal F massAngleCentred massAngleRaw readCell
    rfl
  rw [he]
  have hd := ((MassAngleMoments.smooth_centred hy α o v μ).differentiable (by simp)
    (ambient q)).hasFDerivAt.const_mul k
  have hc := Complex.ofRealCLM.hasFDerivAt.comp (ambient q) hd
  rw [show fderiv ℝ (fun u => (↑(k * F u) : ℂ)) (ambient q) = _ from hc.fderiv]
  rfl

theorem angleLocal_sites (y : (MobOffset ℓ → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (α k d : ℝ) (o v : Site R R) :
    (angleLocal y hy α k d o v).sites = massAngleSupport o v ℓ := by
  unfold angleLocal
  rfl

section Norms

variable {ι : Type} [Fintype ι] {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

/-- Scaling a smooth scalar test commutes with forming its L² class. -/
theorem scalar_class_scale {H : (ι → Amb n) → ℝ} (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H)
    (k : ℝ) :
    funCls μ (fun q => (↑(k * H (ambient q)) : ℂ)) =
      (k : ℂ) • funCls μ (fun q => (↑(H (ambient q)) : ℂ)) := by
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => (↑(H u) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hH
  have hc := FiniteGap.funCls_isClass (μ := μ) hs
  have hsc := NormDualTools.class_smul (k : ℂ) hc
  apply NormDualTools.cls_eq_of_class
  change IsClass _ (fun q I => (↑(k * H (ambient q)) : ℂ))
  simp only [Complex.ofReal_mul]
  exact hsc

/-- The square of the L² norm of a smooth scalar is its integrated square. -/
theorem scalar_class_norm_sq {H : (ι → Amb n) → ℂ} (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H) :
    ‖funCls μ (H ∘ ambient)‖ ^ 2 = ∫ q, ‖H (ambient q)‖ ^ 2 ∂μ := by
  rw [Subdivision.class_norm_sq (FiniteGap.funCls_isClass (μ := μ) hH)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
    change ‖arr (funArr (ι := ι) (n := n) (H (ambient q)))‖ ^ 2 = _
    rw [MassAngleMoments.funArr_norm])

omit [IsFiniteMeasure μ] in
/-- A real constant scales both inputs of the shifted pairing quadratically. -/
theorem pairing_scale (v k : ℝ) (g f : FormSp ℂ μ 0) :
    (massPairing μ v ((k : ℂ) • g) ((k : ℂ) • f)).re =
      k ^ 2 * (massPairing μ v g f).re := by
  by_cases hv : 0 < v
  · simp only [massPairing, ite_eq_left hv]
    have hm : (minPair (extGraph ℂ μ (fun _ => (Real.sqrt v)⁻¹) 0)
        ((k : ℂ) • f)).fst =
        (k : ℂ) • (minPair (extGraph ℂ μ (fun _ => (Real.sqrt v)⁻¹) 0) f).fst := by
      unfold minPair
      rw [show WithLp.toLp 2 ((k : ℂ) • f, (0 : FormSp ℂ μ 1)) =
        (k : ℂ) • WithLp.toLp 2 (f, 0) by
          apply WithLp.ofLp_injective
          simp, map_smul]
      rfl
    rw [hm]
    have he : (k : ℂ) • f - (k : ℂ) •
        (minPair (extGraph ℂ μ (fun _ => (Real.sqrt v)⁻¹) 0) f).fst =
        (k : ℂ) • (f - (minPair (extGraph ℂ μ (fun _ => (Real.sqrt v)⁻¹) 0) f).fst) :=
      (smul_sub _ _ _).symm
    rw [he]
    change (inner ℂ ((k : ℂ) • g.val) ((k : ℂ) • (f -
      (minPair (extGraph ℂ μ (fun _ => (Real.sqrt v)⁻¹) 0) f).fst).val)).re = _
    rw [inner_smul_left, inner_smul_right]
    simp [Complex.mul_re, pow_two, mul_assoc]
  · rw [massPairing, ite_eq_right hv, massPairing, ite_eq_right hv]
    let e := funCls μ (fun _ => (1 : ℂ))
    change (inner ℂ ((k : ℂ) • g.val) ((k : ℂ) • f.val) -
      inner ℂ ((k : ℂ) • g.val) e.val * inner ℂ e.val ((k : ℂ) • f.val)).re = _
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp [e, Complex.mul_re, Complex.mul_im, Complex.sub_re, pow_two]
    ring

end Norms

theorem angle_energy [NeZero R] (y : (MobOffset ℓ → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (α k : ℝ) (o v : Site R R)
    (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ] :
    let F := massAngleCentred μ y α o v
    let H := angleLocal y hy α k (∫ η, massAngleRaw y α o v (ambient η) ∂μ) o v
    (∫ q, ∑ x, ‖H.grad q x‖ ^ 2 ∂μ) = k ^ 2 * ‖cls μ (massDifferential F)‖ ^ 2 := by
  dsimp only
  let F := massAngleCentred μ y α o v
  let H := angleLocal y hy α k (∫ η, massAngleRaw y α o v (ambient η) ∂μ) o v
  have hF := MassAngleMoments.smooth_centred hy α o v μ
  have hd := MassTrial.scalarGraph_deriv (μ := μ) F hF
  rw [MassTrial.scalarGraph_snd] at hd
  rw [Subdivision.class_norm_sq hd]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  change (∑ x, ‖H.grad q x‖ ^ 2) = k ^ 2 * ‖arr (massDifferential F q)‖ ^ 2
  simp only [EuclideanSpace.norm_sq_eq]
  dsimp [H]
  simp_rw [angleLocal_grad]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [← Finset.mul_sum]
  simp only [arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
    RCLike.ofReal_one, one_mul]
  let e : Idx (Site R R) n 1 ≃ Site R R × Fin n := Equiv.funUnique (Fin 1) _
  congr 1
  have he := e.symm.sum_comp (fun I => massDifferential F q I ^ 2)
  calc
    _ = ∑ a : Site R R × Fin n, massDifferential F q (fun _ => a) ^ 2 := by
      exact (Fintype.sum_prod_type (fun a : Site R R × Fin n =>
        massDifferential F q (fun _ => a) ^ 2)).symm
    _ = _ := he

end
end SigmaModel.RangeTests
