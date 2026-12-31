module

public import SigmaModel.Proofs.Mob.RadialReduction.TensorMoment
public import SigmaModel.Proofs.Mob.RadialReduction.CombineTests

/-! L5192 and L5237–L5240. Sum the predicted tuples with their original weights. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- The total absolute weight of all tuples is the power of the total
absolute weight of the individual factors. -/
theorem tuple_weight_sum {S : Type} [Fintype S] (d : ℕ) (w : S → ℝ) :
    ∑ τ : Fin d → S, |∏ i, w (τ i)| = (∑ x, |w x|)^d := by
  simp_rw [Finset.abs_prod]
  symm
  calc
    _ = ∏ _ : Fin d, ∑ x, |w x| := by simp
    _ = _ := by rw [Fintype.prod_sum]

/-- Average and contract the predicted tuples in one odd monomial. -/
theorem weighted_tuple_reduction {Ω S W : Type} [MeasurableSpace Ω]
    [Fintype S] [Fintype W] [DecidableEq W]
    {n d : ℕ} {B : ℝ} {μ : Measure Ω} (p : ℝ≥0) (hp : 1 ≤ p) (e : ℝ) (he : 0 ≤ e)
    (w : S → ℝ) (cells : Finset Lattice)
    (f : Ω → Lattice → S → Amb n) (v : Ω → Lattice → W → Amb n)
    (G : (Fin (2*d+1) → S) → LocalTest W n (2*d+1) 1 B)
    (h : ∀ τ (J : Fin (2*d+1) → Fin n), SpinLpLe μ p
      (fun q => (cells.card:ℝ)⁻¹ * ∑ x ∈ cells,
        ((∏ a : Fin (2*d+1), f q x (τ a) (J a)) - (G τ).test (v q x) J)) e) :
    SpinLpLe μ p (fun q => (cells.card:ℝ)⁻¹ • ∑ x ∈ cells,
      (radialContract n d (tensorPow (2*d+1) (∑ a, w a • f q x a)) -
        ∑ τ : Fin (2*d+1) → S, (∏ a, w (τ a)) • radialContract n d ((G τ).test (v q x))))
      ((∑ a, |w a|)^(2*d+1) * (‖radialContract n d‖ *
        ((Fintype.card (Fin (2*d+1) → Fin n):ℝ)*e))) := by
  classical
  let N := (cells.card:ℝ)⁻¹
  let D := fun (τ : Fin (2*d+1) → S) (q : Ω) =>
    N • ∑ x ∈ cells, (tensorTuple (fun a => f q x (τ a)) - (G τ).test (v q x))
  let E := ‖radialContract n d‖*((Fintype.card (Fin (2*d+1) → Fin n):ℝ)*e)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD (τ : Fin (2*d+1) → S) : SpinLpLe μ p
      (fun q => radialContract n d (D τ q)) E := by
    apply radial_contract_lp (by positivity)
    apply euclidean_lp_coordinates hp he
    intro J
    convert h τ J using 1
    funext q
    simp only [D,N,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply,
      PiLp.sub_apply,tensorTuple_apply]
  have hh (τ : Fin (2*d+1) → S) : SpinLpLe μ p
      (fun q => (∏ a, w (τ a)) • radialContract n d (D τ q)) (|∏ a, w (τ a)| * E) := by
    refine ⟨(hD τ).1.const_smul (∏ a, w (τ a)),?_⟩
    change eLpNorm ((∏ a, w (τ a)) • (fun q => radialContract n d (D τ q))) (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right (hD τ).2 _
  have hs := SpinGrouped.lp_finsetSum (s := Finset.univ) hp (fun τ _ => by positivity)
    (fun τ _ => hh τ)
  rw [← Finset.sum_mul,tuple_weight_sum] at hs
  convert hs using 1
  funext q
  simp only [D,N,map_smul,map_sum,map_sub,Finset.smul_sum,smul_smul,tensorPow_weighted_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  simp only [smul_sub,Finset.smul_sum,smul_smul,mul_comm]

end SigmaModel.MobRadialReduction

