module

public import Phi44.Proofs.S1314.Generator.Ito.ItoGrid
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S1314.Generator.Ito.ItoAdditivePath
import Phi44.Proofs.S1314.Generator.Ito.ItoWeightedQuadratic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Additive Itô expansion from centered noise products

This combines the pathwise expansion and the quadratic-product estimates at
paper line 4993. The hypotheses on the driver are stated at the partition
times, so the result applies to additive paths on any probability space.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.Generator.Ito

variable {ι Ω G : Type*} [Fintype ι] [DecidableEq ι] [m : MeasurableSpace Ω]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The covariance-centered product of two driver increments. -/
@[expose] public noncomputable def ouItoCentered (W : ℝ → Ω → EuclideanSpace ℝ ι)
    (r t : ℝ) (N : ℕ → ℕ) (i j : ι) (q k : ℕ) (ω : Ω) : ℝ :=
  let d := W (ouItoTime r t (N q) (k + 1)) ω - W (ouItoTime r t (N q) k) ω
  d i * d j - (if i = j then 1 else 0) * ouItoMesh r t (N q)

omit [FiniteDimensional ℝ G] [DecidableEq ι] in
private theorem ou_hessian_on_driver (σ : EuclideanSpace ℝ ι →L[ℝ] G)
    (H : G →L[ℝ] G →L[ℝ] ℝ) (x : EuclideanSpace ℝ ι) :
    H (σ x) (σ x) = ∑ i, ∑ j,
      H (σ (EuclideanSpace.basisFun ι ℝ i)) (σ (EuclideanSpace.basisFun ι ℝ j)) * (x i * x j) := by
  let e := EuclideanSpace.basisFun ι ℝ
  have he : σ x = ∑ i, x i • σ (e i) := by
    conv_lhs => rw [← e.sum_repr x, map_sum]
    simp only [map_smul, EuclideanSpace.basisFun_repr, e]
  have hleft (y : G) : H (σ x) y = ∑ i, x i * H (σ (e i)) y := by
    conv_lhs => rw [he, map_sum]
    simp only [_root_.sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hright (y : G) : H y (σ x) = ∑ j, x j * H y (σ (e j)) := by
    rw [he, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hleft]
  refine sum_congr rfl fun i _ => ?_
  rw [hright, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Almost-sure additive Itô expansion at a fixed interval, given adaptedness
and the covariance estimates for the partition increments of the driver. -/
public theorem ou_ito_grid_driver [MeasurableSpace G] [BorelSpace G]
    {r t : ℝ} (hrt : r ≤ t) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ℱ : ℕ → Filtration ℕ m) (W : ℝ → Ω → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι →L[ℝ] G) (X b : ℝ → Ω → G)
    (hX : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (Icc r t))
    (hW : ∀ᵐ ω ∂P, ContinuousOn (fun u => W u ω) (Icc r t))
    (hb : ∀ᵐ ω ∂P, ContinuousOn (fun u => b u ω) (Icc r t))
    (hXm : ∀ q k, Measurable[ℱ q k] (X (ouItoTime r t (N q) k)))
    (hpath : ∀ᵐ ω ∂P, ∀ u ∈ Icc r t, ∀ v ∈ Icc r t,
      X v ω - X u ω = σ (W v ω - W u ω) + ∫ s in u..v, b s ω)
    (hYm : ∀ i j q k, Measurable[ℱ q (k + 1)] (ouItoCentered W r t N i j q k))
    (hYi : ∀ i j q k, Indep (ℱ q k) ((borel ℝ).comap (ouItoCentered W r t N i j q k)) P)
    (hY₂ : ∀ i j q k, MemLp (ouItoCentered W r t N i j q k) 2 P)
    (hY₀ : ∀ i j q k, ∫ ω, ouItoCentered W r t N i j q k ω ∂P = 0)
    (hE : ∀ i j, Summable fun q => ∑ k ∈ range (N q + 1), ∫ ω, ouItoCentered W r t N i j q k ω ^ 2 ∂P)
    {F : G → ℝ} (hF : ContDiff ℝ 2 F) :
    let A := fun u ω => ∑ i,
      fderiv ℝ (fderiv ℝ F) (X u ω) (σ (EuclideanSpace.basisFun ι ℝ i)) (σ (EuclideanSpace.basisFun ι ℝ i))
    ∀ᵐ ω ∂P, IntervalIntegrable (fun u => fderiv ℝ F (X u ω) (b u ω)) volume r t ∧
      IntervalIntegrable (fun u => A u ω) volume r t ∧
      Tendsto (fun q => ∑ k ∈ range (N q + 1),
        let u := ouItoTime r t (N q) k
        let v := ouItoTime r t (N q) (k + 1)
        fderiv ℝ F (X u ω) (σ (W v ω - W u ω))) atTop
        (𝓝 (F (X t ω) - F (X r ω) -
          (∫ u in r..t, fderiv ℝ F (X u ω) (b u ω)) - (1 / 2) * ∫ u in r..t, A u ω)) := by
  intro A
  let e := EuclideanSpace.basisFun ι ℝ
  let a := fun i j u ω => fderiv ℝ (fderiv ℝ F) (X u ω) (σ (e i)) (σ (e j))
  let U := ouItoTime r t
  let d := fun q k ω => W (U (N q) (k + 1)) ω - W (U (N q) k) ω
  have hD := ((hF.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero)
  have hc (i j : ι) : Continuous (fun x => fderiv ℝ (fderiv ℝ F) x (σ (e i)) (σ (e j))) :=
    (hD.clm_apply continuous_const).clm_apply continuous_const
  have hQ (i j : ι) := ou_ito_weighted_product hrt hN ℱ
    (fun q k ω => d q k ω i * d q k ω j) (if i = j then 1 else 0) (a i j)
    (fun q k => (hc i j).measurable.comp (hXm q k))
    (hX.mono fun ω hω => (hc i j).comp_continuousOn hω)
    (hYm i j) (hYi i j) (hY₂ i j) (hY₀ i j) (hE i j)
  have hDiag (i : ι) := ou_ito_weighted_product hrt hN ℱ
    (fun q k ω => d q k ω i * d q k ω i) (if i = i then 1 else 0) (fun _ _ => 1)
    (fun _ _ => measurable_const) (Eventually.of_forall fun _ => continuousOn_const)
    (hYm i i) (hYi i i) (hY₂ i i) (hY₀ i i) (hE i i)
  filter_upwards [hX, hW, hb, hpath, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hQ i)),
    ae_all_iff.mpr hDiag] with ω hx hw hbo hp hq hd
  let B := fun u => σ (W u ω)
  let V := fun u => X u ω - B u
  have hV (u v) (hu : u ∈ Icc r t) (hv : v ∈ Icc r t) :
      V v - V u = ∫ s in u..v, b s ω := by
    have hh := hp u hu v hv
    rw [map_sub] at hh
    change X v ω - X u ω = B v - B u + _ at hh
    dsimp only [V]
    rw [show X v ω - B v - (X u ω - B u) = (X v ω - X u ω) - (B v - B u) by abel,
      hh, add_sub_cancel_left]
  have hdiag (i : ι) : Tendsto (fun q => ∑ k ∈ range (N q + 1), d q k ω i ^ 2)
      atTop (𝓝 (t - r)) := by
    simpa only [ite_true, one_mul, ← pow_two, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      using (hd i).2
  have hdnorm : Tendsto (fun q => ∑ k ∈ range (N q + 1), ‖d q k ω‖ ^ 2)
      atTop (𝓝 ((Fintype.card ι : ℝ) * (t - r))) := by
    have hh := tendsto_finsetSum Finset.univ fun i _ => hdiag i
    have he (q : ℕ) : (∑ k ∈ range (N q + 1), ‖d q k ω‖ ^ 2) =
        ∑ i : ι, ∑ k ∈ range (N q + 1), d q k ω i ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact Finset.sum_comm
    simpa only [← he, sum_const, card_univ, nsmul_eq_mul] using hh
  let C := (Fintype.card ι : ℝ) * (t - r) + 1
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hrt)) zero_le_one
  have hEnergy : ∀ᶠ q in atTop,
      (∑ k ∈ range (N q + 1), ‖B (U (N q) (k + 1)) - B (U (N q) k)‖ ^ 2) ≤ ‖σ‖ ^ 2 * C := by
    filter_upwards [hdnorm.eventually (Iic_mem_nhds (lt_add_one _))] with q hq'
    calc
      _ ≤ ∑ k ∈ range (N q + 1), ‖σ‖ ^ 2 * ‖d q k ω‖ ^ 2 := by
        refine sum_le_sum fun k _ => ?_
        change ‖σ _ - σ _‖ ^ 2 ≤ _
        rw [← map_sub, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (σ.le_opNorm _) 2
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hq' (sq_nonneg _)
  have hAi : IntervalIntegrable (fun u => A u ω) volume r t := by
    have ha_cont (i : ι) (_ : i ∈ Finset.univ) : ContinuousOn (fun u => a i i u ω) (Icc r t) :=
      (hc i i).comp_continuousOn hx
    exact (continuousOn_finsetSum _ ha_cont).intervalIntegrable_of_Icc hrt
  have hqf (i j : ι) : Tendsto (fun q => ∑ k ∈ range (N q + 1),
      a i j (U (N q) k) ω * (d q k ω i * d q k ω j)) atTop
      (𝓝 (if i = j then ∫ u in r..t, a i j u ω else 0)) := by
    simpa only [ite_mul, one_mul, zero_mul] using (hq i j).2
  have hqfinal :
      Tendsto (fun q => ∑ k ∈ range (N q + 1),
        fderiv ℝ (fderiv ℝ F) (X (U (N q) k) ω)
          (B (U (N q) (k + 1)) - B (U (N q) k)) (B (U (N q) (k + 1)) - B (U (N q) k)))
        atTop (𝓝 (∫ u in r..t, A u ω)) := by
    have hh := tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => hqf i j))
    have he (i : ι) : (∑ j, if i = j then ∫ u in r..t, a i j u ω else 0) =
        ∫ u in r..t, a i i u ω := by simp
    simp_rw [he] at hh
    have hint : (∫ u in r..t, A u ω) = ∑ i, ∫ u in r..t, a i i u ω :=
      intervalIntegral.integral_finsetSum fun i _ => (hq i i).1
    rw [hint]
    convert hh using 1
    funext q
    have hk (k : ℕ) : B (U (N q) (k + 1)) - B (U (N q) k) = σ (d q k ω) := (map_sub σ _ _).symm
    simp_rw [hk, ou_hessian_on_driver σ]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hBc : ContinuousOn B (Icc r t) := σ.continuous.comp_continuousOn hw
  have hXV (u : ℝ) (_ : u ∈ Icc r t) : X u ω = B u + V u := by dsimp only [V]; abel
  obtain ⟨hI, hlim⟩ := ou_ito_additive_path hrt hN hx hBc hbo hXV hV hF
    ⟨_, mul_nonneg (sq_nonneg _) hC, hEnergy⟩ hqfinal
  refine ⟨hI, hAi, ?_⟩
  convert hlim using 1
  funext q
  exact sum_congr rfl fun k _ => congrArg (fderiv ℝ F (X (U (N q) k) ω)) (map_sub σ _ _)

end Phi44.Proofs.Generator.Ito
