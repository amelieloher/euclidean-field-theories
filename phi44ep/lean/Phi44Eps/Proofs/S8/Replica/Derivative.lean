module

public import Phi44Eps.Proofs.S8.Replica.FourPoint
public import Phi44Eps.Proofs.S7.Flow.PinnedSums
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S7.Flow.Limit
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Phi44Eps.Proofs.S7.Flow.Uniform
import Phi44Eps.Proofs.S7.Series.Joins
import Phi44Eps.Proofs.S7.Series.Kernel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The derivative of the susceptibility

Paper `paper/phi44eps.tex`, lines 2399–2405: for the interaction kernels `J + sq`, `∂_s χ = ∑_i q(i) 𝒯(i)` (`hasDerivWithinAt_chi`). The flow equation for two points gives the derivative of `G(z)` for every `z`
(`FlowEquations.free_hasDerivWithinAt`); it is nonnegative and at most `½ ∑_{a,b} q(a-b) (G(0,a) G(z,b) + G(z,a) G(0,b))` with the two-point function `G` of the largest `s`, and this bound has a finite sum over `z`.
So the derivative may be taken under the sum.

`exists_top` gives an interval of `s` for the kernels of the paper.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ReplicaWords

/-! ### The derivative of a series -/

private theorem hasDerivWithinAt_tsum {f f' : Site → ℝ → ℝ} {M : Site → ℝ} (hM : Summable M) {v : ℝ} (hd : ∀ z, ∀ s ∈ Set.Icc 0 v, HasDerivWithinAt (f z) (f' z s) (Set.Icc 0 v) s)
    (hb : ∀ z, ∀ s ∈ Set.Icc 0 v, ‖f' z s‖ ≤ M z) (hf : ∀ s ∈ Set.Icc 0 v, Summable fun z => f z s) {s : ℝ} (hs : s ∈ Set.Icc 0 v) :
    HasDerivWithinAt (fun s => ∑' z, f z s) (∑' z, f' z s) (Set.Icc 0 v) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : ∀ᶠ r in 𝓝[Set.Icc 0 v \ {s}] s, r ∈ Set.Icc 0 v \ {s} := self_mem_nhdsWithin
  have h2 : Tendsto (fun r => ∑' z, slope (f z) s r) (𝓝[Set.Icc 0 v \ {s}] s) (𝓝 (∑' z, f' z s)) := by
    refine tendsto_tsum_of_dominated_convergence hM (fun z => hasDerivWithinAt_iff_tendsto_slope.1 (hd z s hs)) ?_
    filter_upwards [h1] with r hr z
    have h3 := (convex_Icc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le (hd z) (hb z) hs hr.1
    have h4 : 0 < ‖r - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hr.2)
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ h4, mul_comm]
    exact h3
  refine h2.congr' ?_
  filter_upwards [h1] with r hr
  simp only [slope_def_module, smul_eq_mul]
  rw [tsum_mul_left, (hf r hr.1).tsum_sub (hf s hs)]

/-! ### The susceptibility -/

section Chi

variable {g : ℝ≥0∞} {b : ℝ} {J J' : Site → ℝ}

theorem twoPoint_mono (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (h : ∀ x, J x ≤ J' x) (z : Site) :
    twoPoint (freeState g b J 0) z ≤ twoPoint (freeState g b J' 0) z := by
  have h1 := FlowEquations.free_mono hgb hJ hJ' h (ι := Fin 2) (by simp) (by simp) ![0, z]
  rwa [FlowEquations.free_pair hgb hJ, FlowEquations.free_pair hgb hJ'] at h1

private theorem summable_twoPoint (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (h : FlowEquations.cumulantNorm (freeState g b J 0) 1 ≠ ⊤) :
    Summable (twoPoint (freeState g b J 0)) := by
  rw [FlowEquations.cumulantNorm_one (FlowEquations.free_pair hgb hJ)] at h
  have h1 : ∑' z, ENNReal.ofReal (twoPoint (freeState g b J 0) z) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h (le_trans (le_of_eq ?_) (le_iSup _ (0 : Site)))
    refine tsum_congr fun z => ?_
    rw [Sources.pairMoment_freeState_eq hgb hJ, sub_zero]
  exact (ENNReal.summable_toReal h1).congr fun z => ENNReal.toReal_ofReal (twoPoint_free_nonneg hgb hJ z)

/-- The sum over `z` of the right side of the flow equation for `0` and `z` is `∑_i q(i) 𝒯(i)`. -/
theorem hasSum_insertion (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) {q : Site → ℝ} (hq : ∀ z, 0 ≤ q z)
    (hqs : Summable q) :
    Summable (fun i => q i * cluster (freeState g b J 0) [(true, i), (false, 0)]) ∧
    HasSum (fun t : Site × Site × Site => 1 / 2 * (q (t.2.1 - t.2.2) * (mean (freeState g b J 0) [(true, 0), (false, t.1), (true, t.2.1), (false, t.2.2)] +
      mean (freeState g b J 0) [(true, t.1), (false, 0), (true, t.2.1), (false, t.2.2)]))) (∑' i, q i * cluster (freeState g b J 0) [(true, i), (false, 0)]) := by
  obtain ⟨C, hC⟩ := exists_cluster_le hgb hJ hχ 2
  have h (i : Site) := hC [(true, i), (false, 0)] (by simp) (by simp [wordSign, sgn])
  exact hasSum_shear (H := fun k l a c => mean (freeState g b J 0) [(true, k), (false, l), (true, a), (false, c)]) (fun k l a c => mean_free_nonneg hgb hJ _)
    (fun k l a c d => by simpa [moveWord, sub_eq_add_neg] using mean_free_translate hgb hJ (-d) [(true, k), (false, l), (true, a), (false, c)])
    (fun i => (h i).1) (fun i => (h i).2) hq hqs

/-- **`∂_s χ = ∑_i q(i) 𝒯(i)`** (lines 2399–2405) for the interaction kernels `J + sq`, `0 ≤ s ≤ s₁`, if the norms of the cumulants are finite at `s₁`. -/
theorem hasDerivWithinAt_chi (hgb : IsFerroParam g b) {q : Site → ℝ} (hJ : IsInteractionKernel J) (hq : ∀ z, 0 ≤ q z) (hqe : ∀ z, q (-z) = q z) (hqs : Summable q) {s₁ : ℝ}
    (hfin : ∀ m, Odd m → FlowEquations.cumulantNorm (freeState g b (fun z => J z + s₁ * q z) 0) m ≠ ⊤) {s : ℝ} (hs : s ∈ Set.Icc 0 s₁) :
    HasDerivWithinAt (fun s => ∑' z, twoPoint (freeState g b (fun z => J z + s * q z) 0) z)
      (∑' i, q i * cluster (freeState g b (fun z => J z + s * q z) 0) [(true, i), (false, 0)]) (Set.Icc 0 s₁) s := by
  have hs₁ : 0 ≤ s₁ := hs.1.trans hs.2
  have hK := FlowEquations.isInteractionKernel_add hJ hq hqe hqs hs₁
  have hJt {t : ℝ} (ht : t ∈ Set.Icc 0 s₁) := FlowEquations.isInteractionKernel_add hJ hq hqe hqs ht.1
  have hle {t : ℝ} (ht : t ∈ Set.Icc 0 s₁) (z : Site) : J z + t * q z ≤ J z + s₁ * q z := add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (hq z)) _
  have hχK := summable_twoPoint hgb hK (hfin 1 odd_one)
  have hχ {t : ℝ} (ht : t ∈ Set.Icc 0 s₁) : Summable (twoPoint (freeState g b (fun z => J z + t * q z) 0)) :=
    .of_nonneg_of_le (twoPoint_free_nonneg hgb (hJt ht)) (twoPoint_mono hgb (hJt ht) hK (hle ht)) hχK
  -- the majorant
  set ν := freeState g b (fun z => J z + s₁ * q z) 0 with hν
  have hG0 (x y : Site) : 0 ≤ pairMoment ν x y := Sources.pairMoment_freeState_nonneg hgb hK x y
  have hGG (i : Site) := (hasSum_pairMoment hgb hK hχK i).mul (hasSum_pairMoment hgb hK hχK 0)
    ((hasSum_pairMoment hgb hK hχK i).summable.mul_of_nonneg (hasSum_pairMoment hgb hK hχK 0).summable (fun k => hG0 k i) fun k => hG0 k 0)
  have hMs := (hasSum_shear (H := fun k l a c => pairMoment ν k a * pairMoment ν l c) (fun k l a c => mul_nonneg (hG0 _ _) (hG0 _ _))
    (fun k l a c d => by simp only [hν, Sources.pairMoment_freeState_eq hgb hK, sub_sub_sub_cancel_right]) (fun i => (hGG i).summable) (fun i => (hGG i).tsum_eq.le) hq hqs).2
  -- the derivatives
  have hD {t : ℝ} (ht : t ∈ Set.Icc 0 s₁) := (hasSum_insertion hgb (hJt ht) (hχ ht) hq hqs).2
  have hsum : ∑' i, q i * cluster (freeState g b (fun z => J z + s * q z) 0) [(true, i), (false, 0)] =
      ∑' z, insertionDeriv (fun a c => q (a - c)) (freeState g b (fun z => J z + s * q z) 0) ![0, z] := by
    simp only [insertionDeriv_two hgb (hJt hs)]
    exact ((hD hs).prod_fiberwise fun z => ((hD hs).summable.prod_factor z).hasSum).tsum_eq.symm
  rw [hsum]
  refine hasDerivWithinAt_tsum (f' := fun z t => insertionDeriv (fun a c => q (a - c)) (freeState g b (fun z => J z + t * q z) 0) ![0, z]) hMs.summable.prod (fun z t ht => ?_) (fun z t ht => ?_) (fun t ht => hχ ht) hs
  · have h := FlowEquations.free_hasDerivWithinAt hgb (J := fun t z => J z + t * q z) (q := fun _ => q) (C := ∑' z, q z) (fun t ht => hJt ht)
      (fun t _ z => by simpa using ((hasDerivAt_id t).mul_const (q z)).const_add (J z)) (fun _ _ => hq) (fun _ _ z => hqs.le_tsum z fun y _ => hq y)
      (fun z => continuousOn_const) hK (fun t ht => hle ht) hfin (ι := Fin 2) (by simp) (by simp) ![0, z] ht
    exact h.congr_of_mem (fun r hr => (FlowEquations.free_pair hgb (hJt hr) ![0, z]).symm) ht
  · rw [insertionDeriv_two hgb (hJt ht), Real.norm_of_nonneg (tsum_nonneg fun p => mul_nonneg one_half_pos.le (mul_nonneg (hq _)
      (add_nonneg (mean_free_nonneg hgb (hJt ht) _) (mean_free_nonneg hgb (hJt ht) _))))]
    have hp (k l a c : Site) : mean (freeState g b (fun z => J z + t * q z) 0) [(true, k), (false, l), (true, a), (false, c)] ≤ pairMoment ν k a * pairMoment ν l c := by
      refine (mean_four_le hgb (hJt ht) k l a c).trans ?_
      simp only [hν, Sources.pairMoment_freeState_eq hgb hK, Sources.pairMoment_freeState_eq hgb (hJt ht)]
      exact mul_le_mul (twoPoint_mono hgb (hJt ht) hK (hle ht) _) (twoPoint_mono hgb (hJt ht) hK (hle ht) _) (twoPoint_free_nonneg hgb (hJt ht) _) (twoPoint_free_nonneg hgb hK _)
    exact ((hD ht).summable.prod_factor z).tsum_le_tsum
      (fun p => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (hp _ _ _ _) (hp _ _ _ _)) (hq _)) one_half_pos.le) (hMs.summable.prod_factor z)

end Chi

/-! ### The kernels of the paper -/

section Cut

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem summable_cut (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    Summable (twoPoint (cutLaw ε g lam R 0)) :=
  (ENNReal.summable_toReal hχ.ne).congr fun z => ENNReal.toReal_ofReal (twoPoint_free_nonneg hgb (FlowSeries.isInteractionKernel_cutKernel hε lam hR) z)

/-- `χ` as a sum of real numbers. -/
theorem toReal_susceptibility {D : Site → ℝ} (hgb : IsFerroParam g (-lam)) (hJ : IsInteractionKernel (interactionKernel ε lam D)) :
    (susceptibility ε g lam D).toReal = ∑' z, twoPoint (latticeLaw ε g lam D 0) z := by
  rw [susceptibility, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun z => ENNReal.toReal_ofReal (twoPoint_free_nonneg hgb hJ z)

private theorem cut_norm_ne_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {m : ℕ} (hm : Odd m) :
    FlowEquations.cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R)) 0) m ≠ ⊤ := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨c, hc, C, h⟩ := finiteSetTestDecay R (cutSusceptibility ε g lam R).toReal (k + 1) (by omega)
  have h1 := (h ε hε g lam R hgb hR le_rfl (ENNReal.ofReal_toReal hχ.ne).ge).2.1
  exact FlowSeries.cumulantNorm_ne_top hgb (FlowSeries.isInteractionKernel_cutKernel hε lam hR) hc.le (n := k + 1) (by omega) (by omega) (h1.trans_lt ENNReal.ofReal_lt_top).ne

/-- The norms of the cumulants stay finite for a small additional interaction `s₁ q`. -/
theorem exists_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {q : Site → ℝ} (hq : ∀ z, 0 ≤ q z)
    (hqe : ∀ z, q (-z) = q z) (hqs : Summable q) :
    ∃ s₁ > 0, ∀ m, Odd m → FlowEquations.cumulantNorm (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R) z + s₁ * q z) 0) m ≠ ⊤ := by
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  set A := FlowEquations.cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R)) 0) 1 with hA
  set B := ∑' z, ENNReal.ofReal (q z) with hB
  have hAB : A * B ≠ ⊤ := ENNReal.mul_ne_top (cut_norm_ne_top hε hgb hR hχ odd_one) hqs.tsum_ofReal_ne_top
  set P := (A * B).toReal with hPdef
  have hP : 0 < P + 1 := by positivity
  refine ⟨(P + 1)⁻¹, inv_pos.2 hP, fun m hm => FlowEquations.free_norm_ne_top hgb hJ hq hqe hqs (inv_pos.2 hP).le (fun m hm => cut_norm_ne_top hε hgb hR hχ hm) ?_ hm⟩
  have h : A * B = ENNReal.ofReal P := (ENNReal.ofReal_toReal hAB).symm
  rw [← hA, ← hB, mul_left_comm, h, ← ENNReal.ofReal_mul (inv_pos.2 hP).le, ENNReal.ofReal_lt_one, inv_mul_lt_iff₀ hP]
  linarith

end Cut

end Phi44Eps.Proofs.ReplicaWords
