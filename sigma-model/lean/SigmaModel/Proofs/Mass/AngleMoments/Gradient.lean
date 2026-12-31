module

public import SigmaModel.Proofs.Mass.AngleMoments.Chord
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Mass.AngleMoments.MomentsTools

/-! L6346–L6347: pull the cell differential back to an embedded torus cell. -/

public section

namespace SigmaModel.MassAngleMoments

open MeasureTheory FormCalc
open scoped ENNReal

variable {n R ℓ : ℕ} [NeZero R]

/-- Restriction to the lifted cell is a continuous linear map. -/
@[expose] def cellRead (o : Site R R) : (Site R R → Amb n) →L[ℝ] (MobOffset ℓ → Amb n) :=
  ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (mobSite o d)

omit [NeZero R] in
theorem cellRead_apply (o : Site R R) (q : Site R R → Amb n) (d : MobOffset ℓ) :
    cellRead o q d = q (mobSite o d) := rfl

theorem continuous_ambient {ι : Type*} :
    Continuous (ambient : Config ι n → ι → Amb n) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem smooth_raw {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y) (α : ℝ) (o v : Site R R) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (massAngleRaw y α o v) :=
  smooth_chord (hy.comp (cellRead o).contDiff) (hy.comp (cellRead (o + v)).contDiff) α

theorem smooth_centred {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y) (α : ℝ) (o v : Site R R)
    (μ : Measure (Config (Site R R) n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (massAngleCentred μ y α o v) :=
  (smooth_raw hy α o v).sub contDiff_const

omit [NeZero R] in
private theorem read_frame_in (o : Site R R) (hℓ : ℓ ≤ R)
    (q : Config (Site R R) n) (d : MobOffset ℓ) (i : Fin n) :
    cellRead o (frame q (mobSite o d, i)) = frame (mobCellSpins o q) (d, i) := by
  classical
  have hinj : Function.Injective (mobSite (s := ℓ) o) :=
    CostTuples.squareCorner_embedding o hℓ
  funext k
  simp only [cellRead_apply, frame, ambFrame, Pi.single_apply]
  by_cases hk : k = d
  · subst k
    simp [ambient, mobCellSpins]
  · have hne : mobSite o k ≠ mobSite o d := fun he => hk (hinj he)
    simp [hk, hne]

omit [NeZero R] in
private theorem read_frame_out (o : Site R R) (q : Config (Site R R) n)
    (a : Site R R × Fin n) (ha : a.1 ∉ Set.range (mobSite (s := ℓ) o)) :
    cellRead (ℓ := ℓ) o (frame q a) = 0 := by
  classical
  funext k
  simp only [cellRead_apply, frame, ambFrame, Pi.single_apply]
  have hn : mobSite o k ≠ a.1 := fun h => ha ⟨k, h⟩
  simp [hn]

/-- The Hilbert–Schmidt norm on the lifted cell, using the fixed tangent frame. -/
@[expose] noncomputable def cellJacNorm (y : (MobOffset ℓ → Amb n) → Amb n)
    (o : Site R R) (q : Config (Site R R) n) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n,
    (mobJacobian y (mobCellSpins o q) i d) ^ 2)

omit [NeZero R] in
theorem cellJacNorm_nonneg (y : (MobOffset ℓ → Amb n) → Amb n)
    (o : Site R R) (q : Config (Site R R) n) : 0 ≤ cellJacNorm y o q :=
  Real.sqrt_nonneg _

private theorem pullback_sum {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : Differentiable ℝ y) (hℓ : ℓ ≤ R) (o : Site R R) (q : Config (Site R R) n) :
    ∑ a : Site R R × Fin n, ‖fderiv ℝ (y ∘ cellRead o) (ambient q) (frame q a)‖ ^ 2 =
      cellJacNorm y o q ^ 2 := by
  classical
  let emb : MobOffset ℓ × Fin n → Site R R × Fin n := fun a => (mobSite o a.1, a.2)
  have hinj : Function.Injective emb := by
    intro a b h
    exact Prod.ext (CostTuples.squareCorner_embedding o hℓ (congrArg Prod.fst h))
      (congrArg (fun x : Site R R × Fin n => x.2) h)
  let f := fun a : Site R R × Fin n =>
    ‖fderiv ℝ (y ∘ cellRead o) (ambient q) (frame q a)‖ ^ 2
  change ∑ a, f a = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image hinj.injOn]
    unfold cellJacNorm
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n,
        (mobJacobian y (mobCellSpins o q) i d) ^ 2 := by positivity
    rw [Real.sq_sqrt hnonneg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [f, emb]
    rw [fderiv_comp _ (hy _) (cellRead o).differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, read_frame_in o hℓ,
      EuclideanSpace.norm_sq_eq]
    have hread : cellRead (ℓ := ℓ) o (ambient q) = ambient (mobCellSpins o q) := by
      funext d
      rw [cellRead_apply]
      rfl
    rw [hread]
    simp [mobJacobian, Real.norm_eq_abs, sq_abs]
  · intro a _ ha
    dsimp [f]
    rw [fderiv_comp _ (hy _) (cellRead o).differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, read_frame_out]
    · simp
    · rintro ⟨d, hd⟩
      exact ha (Finset.mem_image.mpr ⟨(d, a.2), Finset.mem_univ _, Prod.ext hd rfl⟩)

private theorem frame_continuous {ι : Type*} (a : ι × Fin n) :
    Continuous (fun q : Config ι n => frame q a) := by
  classical
  apply continuous_pi
  intro x
  by_cases hx : x = a.1
  · subst x
    simp only [frame, ambFrame, Pi.single_eq_same]
    unfold tang ambient
    fun_prop
  · simpa [frame, ambFrame, Pi.single_eq_of_ne hx] using
      (continuous_const : Continuous (fun _ : Config ι n => (0 : Amb n)))

omit [NeZero R] in
theorem continuous_jacNorm {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y) (o : Site R R) :
    Continuous (cellJacNorm y o) := by
  unfold cellJacNorm
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro d _
  unfold mobJacobian
  apply Continuous.pow _ _
  change Continuous (fun q => (fderiv ℝ y (ambient (mobCellSpins o q))
    (frame (mobCellSpins o q) d)) i)
  have hread : Continuous (mobCellSpins (s := ℓ) (n := n) o) :=
    continuous_pi fun k => continuous_apply (mobSite o k)
  have hc := ((hy.continuous_fderiv (by simp)).comp continuous_ambient).clm_apply
    (frame_continuous d)
  exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i).comp (hc.comp hread)

theorem continuous_differential {F : (Site R R → Amb n) → ℝ}
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) :
    Continuous (fun q => arr (massDifferential F q)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro I
  simpa [arr, massDifferential] using
    (hF.continuous_fderiv (by simp)).comp continuous_ambient |>.clm_apply
      (frame_continuous (I 0))

theorem differential_bound {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y) (hℓ : ℓ ≤ R)
    (α : ℝ) (hα : 0 ≤ α) (o v : Site R R)
    (μ : Measure (Config (Site R R) n)) (q : Config (Site R R) n) :
    ‖arr (massDifferential (massAngleCentred μ y α o v) q)‖ ≤
      2 * α * (cellJacNorm y o q + cellJacNorm y (o + v) q) := by
  let u := y ∘ cellRead o
  let w := y ∘ cellRead (o + v)
  have hu := (hy.comp (cellRead o).contDiff).differentiable (by simp)
  have hw := (hy.comp (cellRead (o + v)).contDiff).differentiable (by simp)
  let P := fun a : Site R R × Fin n => ‖fderiv ℝ u (ambient q) (frame q a)‖
  let Q := fun a : Site R R × Fin n => ‖fderiv ℝ w (ambient q) (frame q a)‖
  have hP := pullback_sum (hy.differentiable (by simp)) hℓ o q
  have hQ := pullback_sum (hy.differentiable (by simp)) hℓ (o + v) q
  have he (a : Site R R × Fin n) :
      |massDifferential (massAngleCentred μ y α o v) q (fun _ => a)| ≤
        α * (P a + Q a) := by
    unfold massDifferential massAngleCentred
    have hd := ((smooth_raw hy α o v).differentiable (by simp) (ambient q)).hasFDerivAt
    rw [(hd.sub_const _).fderiv]
    exact chord_fderiv_le (hu _) (hw _) α hα
  have hs : ‖arr (massDifferential (massAngleCentred μ y α o v) q)‖ ^ 2 ≤
      2 * α ^ 2 * (cellJacNorm y o q ^ 2 + cellJacNorm y (o + v) q ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
      RCLike.ofReal_one, one_mul]
    let e : Idx (Site R R) n 1 ≃ Site R R × Fin n :=
      Equiv.funUnique (Fin 1) (Site R R × Fin n)
    rw [← e.symm.sum_comp]
    calc
      _ ≤ ∑ a : Site R R × Fin n, 2 * α ^ 2 * (P a ^ 2 + Q a ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        have h := pow_le_pow_left₀ (abs_nonneg _) (he a) 2
        simp only [Real.norm_eq_abs]
        change |massDifferential (massAngleCentred μ y α o v) q (fun _ => a)| ^ 2 ≤ _
        nlinarith [sq_nonneg (α * (P a - Q a))]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        change 2 * α ^ 2 * ((∑ a, P a ^ 2) + ∑ a, Q a ^ 2) = _
        rw [show ∑ a, P a ^ 2 = _ from hP, show ∑ a, Q a ^ 2 = _ from hQ]
  have h₁ := cellJacNorm_nonneg y o q
  have h₂ := cellJacNorm_nonneg y (o + v) q
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_nonneg (α * cellJacNorm y o q), sq_nonneg (α * cellJacNorm y (o + v) q),
    mul_nonneg (mul_nonneg hα h₁) (mul_nonneg hα h₂)]

end SigmaModel.MassAngleMoments
