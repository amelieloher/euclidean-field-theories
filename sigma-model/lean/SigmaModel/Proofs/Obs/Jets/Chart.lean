module

public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# From exponential rotations to normalized spin coordinates

The chart factorization for L1074–L1078. At normalized weights, the inverse chart for a
rotation has bounded jets through each fixed order, uniformly in the dimension and sites.
-/

@[expose] public section

namespace SigmaModel.ObsJets

open Bg ContinuousLinearMap NormedSpace Filter
open scoped Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def rotated (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) (x : V) : Amb n :=
  exp (w • B x) (q : Amb n)

@[simp] theorem rotated_zero (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    rotated w q B 0 = q := by
  unfold rotated
  rw [map_zero]
  have hz : w • (0 : SpinEnd n) = 0 := by
    ext1 v
    simp only [smul_apply, zero_apply, smul_zero]
  rw [hz, exp_zero]
  rfl

private theorem exp_smooth {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {r : WithTop ℕ∞} : ContDiff ℝ r (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

private theorem norm_exp_derivative {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (hA : ‖(1 : A)‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (exp : A → A) 0‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  classical
  rw [(exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := A)).iteratedFDeriv_eq_sum_of_completeSpace]
  have hp (σ : Equiv.Perm (Fin j)) :
      ‖expSeries ℝ A j (fun i => v (σ i))‖ ≤ (j.factorial : ℝ)⁻¹ * ∏ i, ‖v i‖ := by
    refine ((expSeries ℝ A j).le_opNorm _).trans ?_
    rw [show (∏ i, ‖v (σ i)‖) = ∏ i, ‖v i‖ from Equiv.prod_comp σ (fun i => ‖v i‖)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [expSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
      (j.factorial : ℝ)⁻¹)]
    exact mul_le_of_le_one_right (by positivity)
      (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le.trans (max_le le_rfl hA))
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin j), ‖expSeries ℝ A j (fun i => v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin j), (j.factorial : ℝ)⁻¹ * ∏ i, ‖v i‖ :=
      Finset.sum_le_sum fun σ _ => hp σ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, one_mul]
      field_simp

theorem rotated_smooth (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) {r : WithTop ℕ∞} :
    ContDiff ℝ r (rotated w q B) :=
  (exp_smooth.comp (B.contDiff.const_smul w)).clm_apply contDiff_const

/-- The exponential displacement before projecting to the affine tangent hyperplane. -/
def displacement (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) (x : V) : Amb n :=
  w⁻¹ • (rotated w q B x - q)

@[simp] theorem displacement_zero (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    displacement w q B 0 = 0 := by simp [displacement]

theorem displacement_smooth (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n)
    {r : WithTop ℕ∞} : ContDiff ℝ r (displacement w q B) :=
  ((rotated_smooth w q B).sub contDiff_const).const_smul _

private theorem norm_rotated_derivative {w : ℝ} (hw : 0 ≤ w) (q : Sph n)
    (B : V →L[ℝ] SpinEnd n) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (rotated w q B) 0‖ ≤ w ^ j := by
  let L : V →L[ℝ] SpinEnd n := w • B
  let E : SpinEnd n →L[ℝ] Amb n := apply ℝ (Amb n) (q : Amb n)
  have hE : ‖E‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro A
    simpa [E] using A.le_opNorm (q : Amb n)
  have hL : ‖L‖ ≤ w := by
    change ‖w • B‖ ≤ w
    refine (ContinuousLinearMap.opNorm_smul_le w B).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw hB
  have hpow : ‖iteratedFDeriv ℝ j (exp ∘ L) 0‖ ≤ w ^ j := by
    rw [L.iteratedFDeriv_comp_right (exp_smooth (r := j)) 0 le_rfl, map_zero]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have he := norm_exp_derivative (A := SpinEnd n) (norm_id_le (𝕜 := ℝ) (E := Amb n)) j
    simpa only [one_mul] using mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hL j)
      (pow_nonneg (norm_nonneg _) _) zero_le_one
  change ‖iteratedFDeriv ℝ j (E ∘ (exp ∘ L)) 0‖ ≤ _
  rw [E.iteratedFDeriv_comp_left ((exp_smooth.comp L.contDiff).contDiffAt) (n := j) le_rfl]
  exact (E.norm_compContinuousMultilinearMap_le _).trans
    (by simpa only [one_mul] using mul_le_mul hE hpow (norm_nonneg _) zero_le_one)

theorem norm_displacement_derivative {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (q : Sph n)
    (B : V →L[ℝ] SpinEnd n) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (displacement w q B) 0‖ ≤ 1 := by
  by_cases hj : j = 0
  · subst j
    simp [norm_iteratedFDeriv_zero]
  let c : V → Amb n := fun _ => q
  have hd : ContDiffAt ℝ j (rotated w q B - c) 0 :=
    (rotated_smooth w q B).contDiffAt.sub contDiffAt_const
  change ‖iteratedFDeriv ℝ j (w⁻¹ • (rotated w q B - c)) 0‖ ≤ 1
  rw [iteratedFDeriv_const_smul_apply hd, iteratedFDeriv_sub_apply
    (f := rotated w q B) (g := c) (rotated_smooth w q B).contDiffAt contDiffAt_const]
  have hc : iteratedFDeriv ℝ j c 0 = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := V) hj (q : Amb n)) 0
  rw [hc, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ w⁻¹ * w ^ j :=
      mul_le_mul_of_nonneg_left (norm_rotated_derivative hw.le q B hB j) (by positivity)
    _ ≤ 1 := by
      rw [← inv_mul_cancel₀ hw.ne']
      exact mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one hw.le hw' (Nat.one_le_iff_ne_zero.mpr hj))
        (by positivity)

def height (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) (x : V) : ℝ :=
  inner ℝ (q : Amb n) (rotated w q B x)

@[simp] theorem height_zero (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    height w q B 0 = 1 := by simp [height]

theorem height_smooth (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) {r : WithTop ℕ∞} :
    ContDiff ℝ r (height w q B) :=
  (innerSL ℝ (q : Amb n)).contDiff.comp (rotated_smooth w q B)

/-- The inverse normalized chart evaluated on a rotation near its base spin. -/
def rotationChart (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) (x : V) : Amb n :=
  (height w q B x)⁻¹ • tangentPart q (displacement w q B x)

@[simp] theorem rotationChart_zero (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n) :
    rotationChart w q B 0 = 0 := by
  simp only [rotationChart, height_zero, inv_one, displacement_zero, map_zero, one_smul]

theorem rotationChart_smooth (w : ℝ) (q : Sph n) (B : V →L[ℝ] SpinEnd n)
    {r : WithTop ℕ∞} : ContDiffAt ℝ r (rotationChart w q B) 0 := by
  exact ((height_smooth w q B).contDiffAt.inv (by simp)).smul
    ((tangentPart q).contDiff.contDiffAt.comp 0 (displacement_smooth w q B).contDiffAt)

private theorem norm_iterated_linear_postcomp {W Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : W →L[ℝ] Z) {f : V → W} {j : ℕ} (hf : ContDiffAt ℝ j f 0) :
    ‖iteratedFDeriv ℝ j (L ∘ f) 0‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f 0‖ := by
  rw [L.iteratedFDeriv_comp_left hf le_rfl]
  exact L.norm_compContinuousMultilinearMap_le _

theorem norm_smul_bilinear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ‖(lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun a => ?_
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖a • v‖ ≤ (1 * ‖a‖) * ‖v‖
  rw [one_mul, norm_smul]

theorem rotationChart_bound (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {n : ℕ} {w : ℝ}, 0 < w → w ≤ 1 → ∀ (q : Sph n) (B : V →L[ℝ] SpinEnd n),
      ‖B‖ ≤ 1 → ∀ j ≤ r, ‖iteratedFDeriv ℝ j (rotationChart w q B) 0‖ ≤ D := by
  obtain ⟨C, hC, hc⟩ := JetNormComp.proof r
  let J := C * jetNorm r (Inv.inv : ℝ → ℝ) 1 * (1 + (r + 1 : ℕ)) ^ r
  have hJ : 0 ≤ J := by
    unfold J
    exact mul_nonneg (mul_nonneg hC.le (JetNormNonneg.proof _ _ _)) (by positivity)
  refine ⟨(r.factorial : ℝ) * (J * (r + 1 : ℕ)), by positivity, ?_⟩
  intro V _ _ n w hw hw' q B hB j hj
  let H := height w q B
  have hH : ContDiffAt ℝ r H 0 := (height_smooth w q B).contDiffAt
  have hH0 : H 0 = 1 := height_zero w q B
  have hHi : ContDiffAt ℝ r (Inv.inv : ℝ → ℝ) (H 0) := contDiffAt_inv ℝ (by simp [hH0])
  have hHj : jetNorm r (fun x => H x - H 0) 0 ≤ (r + 1 : ℕ) := by
    apply (jet_le_of_derivatives r _ _ 1 ?_).trans_eq
    · rw [mul_one]
    intro k hk
    by_cases hz : k = 0
    · subst k
      simp [norm_iteratedFDeriv_zero]
    have he : iteratedFDeriv ℝ k (fun x => H x - H 0) 0 = iteratedFDeriv ℝ k H 0 := by
      change iteratedFDeriv ℝ k (H - fun _ => H 0) 0 = _
      rw [iteratedFDeriv_sub_apply (f := H) (g := fun _ => H 0)
        (height_smooth w q B).contDiffAt contDiffAt_const]
      rw [iteratedFDeriv_const_of_ne hz]
      simp
    rw [he]
    have h := norm_iterated_linear_postcomp (innerSL ℝ (q : Amb n))
      (rotated_smooth w q B).contDiffAt (j := k)
    have hi : ‖innerSL ℝ (q : Amb n)‖ ≤ 1 := by
      exact ((innerSL ℝ).unit_le_opNorm (x := (q : Amb n)) (by simp)).trans
        (norm_innerSL_le ℝ)
    refine h.trans ?_
    simpa only [one_mul] using mul_le_mul hi
      ((norm_rotated_derivative hw.le q B hB k).trans (pow_le_one₀ hw.le hw'))
      (norm_nonneg _) zero_le_one
  have hi : jetNorm r (Inv.inv ∘ H) 0 ≤ J := by
    refine (hc H Inv.inv 0 hH hHi).trans ?_
    unfold J
    rw [hH0] at hHj ⊢
    have hz := JetNormNonneg.proof r (fun u => H u - 1) 0
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one hz) (add_le_add le_rfl hHj) _)
      (mul_nonneg hC.le (JetNormNonneg.proof _ _ _))
  let P := tangentPart q ∘ displacement w q B
  have hP : ContDiffAt ℝ r P 0 :=
    (tangentPart q).contDiff.contDiffAt.comp 0 (displacement_smooth w q B).contDiffAt
  have hPj : jetNorm r P 0 ≤ (r + 1 : ℕ) := by
    rw [← mul_one ((r + 1 : ℕ) : ℝ)]
    refine jet_le_of_derivatives r P 0 1 fun k _ => ?_
    refine (norm_iterated_linear_postcomp (tangentPart q)
      (displacement_smooth w q B).contDiffAt).trans ?_
    simpa only [mul_one] using mul_le_mul (tangentPart_norm q)
      (norm_displacement_derivative hw hw' q B hB k) (norm_nonneg _) zero_le_one
  have hjet := JetNormBilinear.proof (lsmul ℝ ℝ) r (Inv.inv ∘ H) P 0
    (hHi.comp 0 hH) hP
  refine (norm_iterated_le_jet hj (rotationChart w q B) 0).trans ?_
  have hchart : jetNorm r (rotationChart w q B) 0 ≤ J * (r + 1 : ℕ) :=
    hjet.trans (by
      simpa only [one_mul] using mul_le_mul (norm_smul_bilinear (W := Amb n))
        (mul_le_mul hi hPj (JetNormNonneg.proof _ _ _) hJ) (by
          exact mul_nonneg (JetNormNonneg.proof _ _ _) (JetNormNonneg.proof _ _ _)) zero_le_one)
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le hj) hchart (JetNormNonneg.proof _ _ _)
    (by positivity)

theorem normalize_pos_smul (a : ℝ) (ha : 0 < a) (v : Amb n) :
    normalizeVector (a • v) = normalizeVector v := by
  simp only [normalizeVector, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem chart_affine {w : ℝ} (hw : 0 < w) (q : Sph n) (B : V →L[ℝ] SpinEnd n)
    (x : V) (hx : 0 < height w q B x) :
    (q : Amb n) + w • rotationChart w q B x = (height w q B x)⁻¹ • rotated w q B x := by
  have hB : w • displacement w q B x = rotated w q B x - q := by
    rw [displacement, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  have hq : tangentPart q (q : Amb n) = 0 := by simp [spinProj]
  have hp : w • tangentPart q (displacement w q B x) =
      rotated w q B x - height w q B x • (q : Amb n) := by
    rw [← map_smul, hB, map_sub, hq, sub_zero, tangentPart_apply, spinProj, height]
  rw [rotationChart, smul_comm w, hp, smul_sub, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
  abel

theorem rotationChart_spec {w : ℝ} (hw : 0 < w) (q : Sph n) (B : V →L[ℝ] SpinEnd n)
    (hB : ∀ x, SpinSkew (B x)) :
    (fun x => normalizeVector ((q : Amb n) + w • rotationChart w q B x))
      =ᶠ[𝓝 (0 : V)] rotated w q B := by
  have hpos : ∀ᶠ x in 𝓝 (0 : V), 0 < height w q B x :=
    (height_smooth w q B (r := 0)).continuous.continuousAt.eventually
      (Ioi_mem_nhds (by simp : 0 < height w q B (0 : V)))
  filter_upwards [hpos] with x hx
  rw [chart_affine hw q B x hx, normalize_pos_smul _ (inv_pos.mpr hx)]
  have hn : ‖rotated w q B x‖ = 1 := by
    simpa only [rotated, norm_eq_of_mem_sphere] using rotationExp_norm (B x) (hB x) w q
  simp [normalizeVector, hn]

end

end SigmaModel.ObsJets
