module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsWb.Graph
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.HsBl.Range
import Phi44.Proofs.S7b.HsBl.Vector
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The weighted energy test at paper line 1267. Compact operator-graph
approximation justifies the inequality for the weak (L²) inverse. -/

open Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem cond_pair_limit {μ : Measure (X → ℝ)}
    {f g : ℕ → (X → ℝ) → ℝ} {a b : (X → ℝ) → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hfa : Tendsto (fun n => eLpNorm (fun z => f n z - a z) 2 μ) atTop (𝓝 0))
    (hgb : Tendsto (fun n => eLpNorm (fun z => g n z - b z) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f n z * g n z ∂μ) atTop (𝓝 (∫ z, a z * b z ∂μ)) := by
  have ht := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ ha).mpr hfa).inner (𝕜 := ℝ)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg _ hb).mpr hgb)
  simpa only [HsBl.l2_inner_eq_integral (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)] using ht

omit [Fintype X] [DecidableEq X] in
private theorem cond_mul_bounded {μ : Measure (X → ℝ)} {f B : (X → ℝ) → ℝ} {M : ℝ}
    (hf : MemLp f 2 μ) (hB : Measurable B) (hM : ∀ z, ‖B z‖ ≤ M) :
    MemLp (fun z => B z * f z) 2 μ :=
  hf.of_le_mul (hB.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))

omit [Fintype X] [DecidableEq X] in
private theorem cond_mul_bounded_limit {μ : Measure (X → ℝ)} {f : ℕ → (X → ℝ) → ℝ}
    {a B : (X → ℝ) → ℝ} {M : ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (ha : MemLp a 2 μ)
    (hB : Measurable B) (hM : ∀ z, ‖B z‖ ≤ M)
    (h : Tendsto (fun n => eLpNorm (fun z => f n z - a z) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => B z * f n z - B z * a z) 2 μ) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul h (a := ENNReal.ofReal M) (by simp)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) (fun n => ?_)
  simp only [← mul_sub]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hB.aestronglyMeasurable.mul ((hf n).sub ha).aestronglyMeasurable)
    (ae_of_all _ fun z => by
      change ‖B z * (f n z - a z)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)) 2

private theorem cond_compact_weighted_test {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    (hP : IsProbabilityMeasure (gibbsLaw W)) (w : X → ℝ)
    {v : (X → ℝ) → (Fin 1 → X) → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    (∫ z, ∑ i, (w i ^ 2 * v z (fun _ => i)) *
        ∑ j, sitePartial i (sitePartial j W) z * v z (fun _ => j) ∂gibbsLaw W) ≤
      ∫ z, ∑ i, (w i ^ 2 * v z (fun _ => i)) * hsOperator W v z (fun _ => i) ∂gibbsLaw W := by
  let p (z : X → ℝ) (I : Fin 1 → X) := w (I 0) ^ 2 * v z I
  have hp : ContDiff ℝ ∞ p := contDiff_pi.mpr fun I => contDiff_const.mul (smooth_component hv I)
  have he (I : Fin 1 → X) (j : X) : Function.update I 0 j = fun _ => j := by
    funext a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact Function.update_self ..
  have hpair := hs_pair_eq hP hW hp hv hc
  simp only [Fin.sum_univ_one, he, HsBl.sum_fin_one, p] at hpair
  rw [hpair]
  apply le_add_of_nonneg_left
  apply integral_nonneg
  intro z
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => ?_
  have hD (c : ℝ) : sitePartial x (fun y => c * v y (fun _ => i)) z =
      c * sitePartial x (fun y => v y (fun _ => i)) z := by
    have hd := (smooth_component hv (fun _ => i)).differentiable (by simp) z
    exact congrArg (fun D : (X → ℝ) →L[ℝ] ℝ => D (Pi.single x 1)) (hd.hasFDerivAt.const_smul c).fderiv
  rw [hD, mul_assoc, ← sq]
  positivity

private theorem cond_hessian_entry_bound {W : (X → ℝ) → ℝ}
    (hW : HasBoundedHigherDerivs W) :
    ∃ B, ∀ z i j, ‖sitePartial i (sitePartial j W) z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hW.bounded 2 (by decide)
  refine ⟨B, fun z i j => ?_⟩
  have he : iteratedFDeriv ℝ 2 W z ![Pi.single i 1, Pi.single j 1] =
      sitePartial i (sitePartial j W) z := by
    rw [gibbs_secondPartial (hW.contDiff.of_le (by simp)), iteratedFDeriv_two_apply]
    rfl
  rw [← he]
  apply le_trans ((iteratedFDeriv ℝ 2 W z).le_opNorm _)
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single,
    norm_one, mul_one] using hB z

/-- Weighted weak energy inequality for the inverse of `ℋ` on vector fields.
The field-independent multiplier can be tested after taking compact smooth
approximants converging together with their images under `ℋ` in (L²). -/
public theorem cond_inverse_energy (hInv : HSInverse.ExistsUnique.Stmt)
    {W : (X → ℝ) → ℝ} {a : ℝ} (ha : 0 < a) (hW : HasBoundedHigherDerivs W)
    (hH : HessianGE a W) (hP : IsProbabilityMeasure (gibbsLaw W)) (w : X → ℝ)
    {F u : (X → ℝ) → (Fin 1 → X) → ℝ} (hu : IsHSInverse W F u) :
    Integrable (fun z => ∑ i, (w i ^ 2 * u z (fun _ => i)) *
      ∑ j, sitePartial i (sitePartial j W) z * u z (fun _ => j)) (gibbsLaw W) ∧
    (∫ z, ∑ i, (w i ^ 2 * u z (fun _ => i)) *
        ∑ j, sitePartial i (sitePartial j W) z * u z (fun _ => j) ∂gibbsLaw W) ≤
      ∫ z, ∑ i, (w i ^ 2 * u z (fun _ => i)) * F z (fun _ => i) ∂gibbsLaw W := by
  let := hP
  let μ := gibbsLaw W
  obtain ⟨v, hv, hlim, hOlim⟩ := hsWb_graph_approx hInv ha hW.hasPolyHigherDerivs hH (by decide) hu
  obtain ⟨B, hB⟩ := cond_hessian_entry_bound hW
  let A (i j : X) (z : X → ℝ) := sitePartial i (sitePartial j W) z
  have hAm (i j) : Measurable (A i j) :=
    (contDiff_sitePartial i (contDiff_sitePartial j hW.contDiff)).continuous.measurable
  let k (i : X) (_ : X → ℝ) := w i ^ 2
  have hkm (i : X) : Measurable (k i) := measurable_const
  have hvLp (i : X) (n) := hsTest_memLp (μ := μ) (hv n).1 (hv n).2 (fun _ => i)
  have hOLp (i : X) (n) := hsTest_operator_memLp (μ := μ) hW.contDiff (hv n).1 (hv n).2 (fun _ => i)
  have hf (i : X) := hu.rhsMemLp (fun _ => i)
  have hm (i : X) := hu.memLp (fun _ => i)
  have hkv (i : X) (n) := cond_mul_bounded (hvLp i n) (hkm i) (M := ‖w i ^ 2‖) (fun _ => le_rfl)
  have hku (i : X) := cond_mul_bounded (hm i) (hkm i) (M := ‖w i ^ 2‖) (fun _ => le_rfl)
  have hkvlim (i : X) := cond_mul_bounded_limit (hvLp i) (hm i) (hkm i) (M := ‖w i ^ 2‖)
    (fun _ => le_rfl) (hlim (fun _ => i))
  have hav (i j : X) (n) := cond_mul_bounded (hvLp j n) (hAm i j) (fun z => hB z i j)
  have hau (i j : X) := cond_mul_bounded (hm j) (hAm i j) (fun z => hB z i j)
  have havlim (i j : X) := cond_mul_bounded_limit (hvLp j) (hm j) (hAm i j)
    (fun z => hB z i j) (hlim (fun _ => j))
  have hL (i j : X) := cond_pair_limit (hkv i) (hav i j) (hku i) (hau i j) (hkvlim i) (havlim i j)
  have hR (i : X) := cond_pair_limit (hkv i) (hOLp i) (hku i) (hf i) (hkvlim i) (hOlim (fun _ => i))
  have hi (i j : X) := (hku i).integrable_mul (hau i j)
  have hin (n) (i j : X) := (hkv i n).integrable_mul (hav i j n)
  refine ⟨integrable_finsetSum _ (fun i _ => by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ (fun j _ => hi i j)), ?_⟩
  have hLeft (g : (X → ℝ) → (Fin 1 → X) → ℝ)
      (hg : ∀ i j : X, Integrable (fun z => (k i z * g z (fun _ => i)) *
        (A i j z * g z (fun _ => j))) μ) :
      (∫ z, ∑ i : X, (w i ^ 2 * g z (fun _ => i)) *
          ∑ j : X, sitePartial i (sitePartial j W) z * g z (fun _ => j) ∂μ) =
        ∑ i : X, ∑ j : X, ∫ z, (k i z * g z (fun _ => i)) *
          (A i j z * g z (fun _ => j)) ∂μ := by
    simp only [Finset.mul_sum, ← integral_finsetSum _ (fun j _ => hg _ j),
      ← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j)), k, A]
  rw [hLeft u hi]
  change _ ≤ ∫ z, ∑ i : X, (k i z * u z (fun _ => i)) * F z (fun _ => i) ∂μ
  rw [integral_finsetSum _ (fun i _ => show Integrable
    (fun z => (k i z * u z (fun _ => i)) * F z (fun _ => i)) μ from
      (hku i).integrable_mul (hf i))]
  have hl := tendsto_finsetSum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hL i j
  have hr := tendsto_finsetSum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hR i
  refine le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← hLeft (v n) (hin n), ← integral_finsetSum _ (fun i _ => show Integrable
    (fun z => (k i z * v n z (fun _ => i)) * hsOperator W (v n) z (fun _ => i)) μ from
      (hkv i n).integrable_mul (hOLp i n))]
  exact cond_compact_weighted_test hW.contDiff hP w (hv n).1 (hv n).2

end Phi44.Proofs
