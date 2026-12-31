module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.MeasureTheory.Integral.Prod
public import SigmaModel.Statements.Exp.ProductStages
public import SigmaModel.Proofs.Exp.ReferenceWindows.ReferenceDiagonal
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# VolumeBookkeeping
L1427–L1431 extract the repeated reference diagonal and the Gaussian normalizers per block.
-/

public section

open scoped Matrix
open Filter MeasureTheory

namespace SigmaModel

namespace ExpReferenceWindows

private theorem block_card {g : StepGrid} (hg : g.IsLawful) :
    Fintype.card g.block = g.side ^ 2 := by
  classical
  let w := ObsTorus.gridMap g
  let N := w.range
  let b := Pi.basisFun ℤ (Fin 2)
  let wₗ := Matrix.mulVecLin g.mat
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] N.toIntSubmodule :=
    LinearEquiv.ofBijective (wₗ.codRestrict N.toIntSubmodule fun x => ⟨x, rfl⟩)
      ⟨fun _ _ h => ObsTorus.gridMap_injective hg (congrArg Subtype.val h),
        by rintro ⟨z, x, rfl⟩; exact ⟨x, rfl⟩⟩
  have hdet : N.index = g.side ^ 2 := by
    have hd := (Submodule.natAbs_det_basis_change b N.toIntSubmodule (b.map e)).symm
    change N.index = ((Pi.basisFun ℤ (Fin 2)).det
      (fun i => (↑((b.map e) i) : Lattice))).natAbs at hd
    rw [Pi.basisFun_det_apply] at hd
    have hm : Matrix.of (fun i => (↑((b.map e) i) : Lattice)) = g.matᵀ := by
      ext i j
      change (g.mat *ᵥ b i) j = g.mat j i
      fin_cases i <;> simp [b, Pi.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hd, hm, Matrix.det_transpose, Matrix.det_fin_two]
    have hs : g.mat 0 0 * g.mat 1 1 - g.mat 0 1 * g.mat 1 0 = (g.side : ℤ) ^ 2 := by
      simp only [StepGrid.mat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        Matrix.cons_val_fin_one]
      rw [← hg.norm_sq]
      ring
    rw [hs, Int.natAbs_pow, Int.natAbs_natCast]
  let f (k : g.block) : Lattice ⧸ N := QuotientAddGroup.mk k.val
  have hf : Function.Bijective f := by
    constructor
    · intro k l he
      obtain ⟨a, ha⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
      change g.mat *ᵥ a = (k : Lattice) - l at ha
      have hl : (l : Lattice) + g.mat *ᵥ a = k := by rw [ha]; abel
      have hi := hg.index_add l a
      rw [hl, (ObsGrid.mem_block_iff_index hg _).mp k.property,
        (ObsGrid.mem_block_iff_index hg _).mp l.property, zero_add] at hi
      apply Subtype.ext
      rw [← hl, ← hi, Matrix.mulVec_zero, add_zero]
    · intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        let k := x - g.mat *ᵥ g.index x
        have hk : k ∈ g.block := by
          apply (ObsGrid.mem_block_iff_index hg _).mpr
          have hi := hg.index_add k (g.index x)
          have hx : k + g.mat *ᵥ g.index x = x := sub_add_cancel _ _
          rw [hx] at hi
          exact add_right_cancel (hi.symm.trans (zero_add _).symm)
        refine ⟨⟨k, hk⟩, QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
        exact ⟨-g.index x, by change g.mat *ᵥ (-g.index x) = k - x
                              rw [Matrix.mulVec_neg]; dsimp [k]; abel⟩
  rw [← hdet, AddSubgroup.index, ← Nat.card_congr (Equiv.ofBijective f hf)]
  exact Nat.card_eq_fintype_card.symm

private theorem gaussVol_pos {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    0 < gaussVol n b := by
  have hm : 0 < (volume : Measure (Amb n)).toSphere.real Set.univ :=
    ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _)
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hb) _)
    (inv_pos.mpr hm)

private theorem outNorm_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (hb : 0 ≤ b) :
    0 < outNorm n b := by
  let := isProbabilityMeasure_sphUnif hn
  let f (e v : Sph n) := Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2)
  have hf (e v : Sph n) : f e v ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)) two_pos.le)
  have hcont (e : Sph n) : Continuous (f e) := by
    dsimp [f]
    fun_prop
  have hfi (e : Sph n) : Integrable (f e) (sphUnif n) :=
    (integrable_const (1 : ℝ)).mono' (hcont e).aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hf e v)
  have hpos (e : Sph n) : 0 < ∫ v, f e v ∂sphUnif n := by
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall
      fun v => (Real.exp_pos _).le) (hfi e)]
    simp [Function.support, (Real.exp_pos _).ne']
  have hm : Measurable fun e : Sph n => ∫ v, f e v ∂sphUnif n := by
    have h : Continuous (fun p : Sph n × Sph n => f p.1 p.2) := by
      dsimp [f]
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hi : Integrable (fun e : Sph n => ∫ v, f e v ∂sphUnif n) (sphUnif n) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun e => by
        rw [Real.norm_of_nonneg (hpos e).le]
        simpa using integral_mono (hfi e) (integrable_const 1) (hf e))
  change 0 < ∫ e, (∫ v, f e v ∂sphUnif n) ∂sphUnif n
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun e => (hpos e).le) hi]
  have hs : Function.support (fun e : Sph n => ∫ v, f e v ∂sphUnif n) = Set.univ := by
    ext e
    simp [Function.mem_support, (hpos e).ne']
  simp [hs]

private theorem real_volume_factor {N C : ℕ} {a z s : ℝ}
    (ha : 0 < a) (hz : 0 < z) :
    Real.exp ((N * Real.log a + s - Real.log z) * C) =
      a ^ (N * C) * Real.exp (C * s) * z⁻¹ ^ C := by
  rw [show (N * Real.log a + s - Real.log z) * C =
    (↑(N * C) : ℝ) * Real.log a + (C * s + C * (-Real.log z)) by push_cast; ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul (-Real.log z),
    Real.exp_neg, Real.exp_log ha, Real.exp_log hz, mul_assoc]

private theorem sum_nuFree {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (X : StepOn 𝕜 n G G') (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T')
    {ε : EdgeCoef} (hroot : X.O.root = edgeKer ε) (ha : X.O.avg = X.g.avg) :
    (∑ x : G, X.nuFree n (X.T.lift x)) = Fintype.card G' * ∑ k ∈ X.g.block, X.nuFree n k := by
  classical
  let f := sitesEquiv hg hc
  rw [← f.sum_comp, Fintype.sum_prod_type]
  calc
    _ = ∑ _ : G', ∑ k : X.g.block, X.nuFree n k := by
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro k _
      change X.nuFree n (X.T.lift (X.T.proj (X.g.mat *ᵥ X.T'.lift Y + k.val))) =
        X.nuFree n k.val
      obtain ⟨Z, hZ⟩ := lift_eq_add_grid hc (X.g.mat *ᵥ X.T'.lift Y + k.val)
      rw [hZ, add_comm (X.g.mat *ᵥ X.T'.lift Y) k.val,
        nuFree_translate X.toStepData n hroot ha, nuFree_translate X.toStepData n hroot ha]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_coe_sort]

private theorem volume_at_step {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (X : StepOn 𝕜 n G G') (hn : 0 < n) (hb : 0 < X.b)
    (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T')
    {ε : EdgeCoef} (hroot : X.O.root = edgeKer ε) (ha : X.O.avg = X.g.avg) (vol : 𝕜) :
    NormedSpace.exp (X.volOut n vol * Fintype.card G') =
      NormedSpace.exp (vol * Fintype.card G) *
        ((gaussVol n X.b ^ Fintype.card G * Real.exp (∑ x : G, X.nuFree n (X.T.lift x)) *
          (outNorm n X.b)⁻¹ ^ Fintype.card G' : ℝ) : 𝕜) := by
  have hcG : Fintype.card G = X.g.side ^ 2 * Fintype.card G' := by
    rw [← Fintype.card_congr (sitesEquiv hg hc), Fintype.card_prod, block_card hg, mul_comm]
  have hsum := sum_nuFree X hg hc hroot ha
  rw [StepData.volOut, add_mul, NormedSpace.exp_add]
  congr 1
  · rw [hcG]
    push_cast
    ring
  · rw [hsum, hcG]
    rw [← map_natCast (algebraMap ℝ 𝕜) (Fintype.card G'), ← map_mul]
    rw [← NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal]
    rw [← Real.exp_eq_exp_ℝ]
    have h := real_volume_factor (N := X.g.side ^ 2)
      (C := Fintype.card G') (s := ∑ k ∈ X.g.block, X.nuFree n k)
      (gaussVol_pos hn hb) (outNorm_pos hn X.b hb.le)
    have he : ((X.g.side ^ 2 : ℕ) : ℝ) = (X.g.side : ℝ) ^ 2 := by norm_cast
    rw [he] at h
    exact congrArg (algebraMap ℝ 𝕜) h

end ExpReferenceWindows

open ExpReferenceWindows in
theorem VolumeBookkeeping.proof : VolumeBookkeeping.Stmt := by
  intro n Cl hn _
  refine ⟨0, 1, 0, fun L hL σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, fun P _ => ⟨1, ?_⟩⟩⟩⟩⟩
  intro H hH k _ X₀ h₀ 𝕜 _ G G' _ _ X r δ κ hX hR _ _ vol
  rw [← hX] at h₀
  obtain ⟨ε, _, _, _, hK, _⟩ := h₀.kernels
  have hb : 0 < X.b := by
    have hp : 0 < stepH n L H k := height_pos (gamma_nonneg hn hL) hH
    have h := h₀.strength.1
    change stepH n L H k / 2 ≤ X.b at h
    linarith
  exact volume_at_step X (by omega) hb hK.grid.lawful hR.coarse hK.step.2.2.2.1
    hK.step.2.2.1 vol

end SigmaModel
