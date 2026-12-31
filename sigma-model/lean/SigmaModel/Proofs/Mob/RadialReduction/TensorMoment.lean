module

public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Mob.RadialReduction.Contraction

/-! L5233–L5240. Coordinate estimates give a tensor estimate before contraction. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- Sum the scalar estimates of all coordinates of a finite Euclidean vector. -/
theorem euclidean_lp_coordinates {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (f : Ω → EuclideanSpace ℝ I)
    (h : ∀ i : I, SpinLpLe μ p (fun q => f q i) C) :
    SpinLpLe μ p f ((Fintype.card I:ℝ)*C) := by
  classical
  let v := fun i (q : Ω) => (f q i) • EuclideanSpace.single i (1:ℝ)
  have hv (i : I) : SpinLpLe μ p (v i) C := by
    have hm : StronglyMeasurable (v i) := (h i).1.smul_const _
    refine SpinGrouped.lp_mono hm (SpinGrouped.lp_norm (h i)) fun q => ?_
    simp [v,norm_smul]
  have he : f = fun q => ∑ i : I, v i q := by
    funext q
    ext j
    simp only [v,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
      EuclideanSpace.single,PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [he]
  simpa using SpinGrouped.lp_finsetSum (s := Finset.univ) hp (fun _ _ => hC)
    (fun i _ => hv i)

/-- The contraction map preserves the Lp estimate up to its fixed operator norm. -/
theorem radial_contract_lp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {p : ℝ≥0} {C : ℝ} (_hC : 0 ≤ C)
    {f : Ω → Tensor n (2*d+1)} (h : SpinLpLe μ p f C) :
    SpinLpLe μ p (fun q => radialContract n d (f q)) (‖radialContract n d‖*C) := by
  have hnorm := SpinGrouped.lp_norm h
  let A := ‖radialContract n d‖
  have hs : SpinLpLe μ p (fun q => A*‖f q‖) (A*C) := by
    refine ⟨hnorm.1.const_mul _,?_⟩
    change eLpNorm (A • (fun q => ‖f q‖)) (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul_right hnorm.2 _
  exact SpinGrouped.lp_mono ((radialContract n d).continuous.comp_stronglyMeasurable h.1)
    hs (fun q => (radialContract n d).le_opNorm _)

end SigmaModel.MobRadialReduction
