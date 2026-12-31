module

public import Phi44Eps.Proofs.S8.BlockSpin.Rates
public import Phi44Eps.Statements.S8.BlockSpin
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows

/-!
# The fourth cumulant of a block spin

Paper `paper/phi44eps.tex`, lines 2683–2689. `-cum(S_R,S_R,S_R,S_R) = R^{-2(3+α)} ∑_{x₁,…,x₄ ∈ Q} V₂(x₁,…,x₄)`; for the law `E_r` the sum is `blockSum` with all four points in the block. It increases with
the cutoff to its value without cutoff, by Theorem 5.4 and Lemma 5.8.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BlockSpin

open Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- The fourth power of the normalisation of `S_R`. -/
@[expose] noncomputable def norm4 (ε R : ℝ) : ℝ := (R ^ (-((3 + alphaExp ε) / 2))) ^ 4

theorem norm4_nonneg (hR : 0 < R) : 0 ≤ norm4 ε R := pow_nonneg (Real.rpow_nonneg hR.le _) 4

theorem blockQuartic_eq_sum {μ : Measure Field} (hμ : HasExpMoments μ) :
    blockQuartic ε R μ = norm4 ε R * ∑ c : Fin 4 → supBall (R / 2), signedCumulant μ fun i => (c i : Site) := by
  have := hμ.1
  have h := (jointCumulantMultilinear Field μ (Fin 4) (supBall (R / 2)) (fun _ _ => R ^ (-((3 + alphaExp ε) / 2))) (fun _ k φ => φ k)
    fun c T => FreeInequalities.integrable_prod hμ T fun i => (c i : Site)).2
  have he : (fun (_ : Fin 4) (φ : Field) => ∑ k : supBall (R / 2), R ^ (-((3 + alphaExp ε) / 2)) * φ k) = fun _ => blockSpin ε R := by
    funext _ φ
    rw [blockSpin, ← mul_sum, sum_coe_sort (supBall (R / 2)) fun x => φ x]
  rw [he] at h
  have hs (c : Fin 4 → supBall (R / 2)) : signedCumulant μ (fun i => (c i : Site)) = -jointCumulant μ fun i (φ : Field) => φ (c i) := by simp [signedCumulant]
  rw [blockQuartic, h, norm4, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [hs, prod_const, card_univ, Fintype.card_fin, mul_neg]

/-- A configuration modulo translations and the position of its first point. -/
private def spread : Pin (0 : Fin (2 * 2)) × Site ≃ (Fin (2 * 2) → Site) where
  toFun p := fun i => p.1.1 i + p.2
  invFun y := (⟨fun i => y i - y 0, sub_self _⟩, y 0)
  left_inv p := by
    obtain ⟨⟨x, hx⟩, a⟩ := p
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · change x i + a - (x 0 + a) = x i
      rw [hx, zero_add, add_sub_cancel_right]
    · change x 0 + a = a
      rw [hx, zero_add]
  right_inv y := funext fun i => sub_add_cancel _ _

theorem pairing_univ {w : (Fin (2 * 2) → Site) → ℝ} (hs : Shift w) (Q : Finset Site) :
    pairing w Q univ 0 = ∑ c : Fin (2 * 2) → Q, ENNReal.ofReal (w fun i => c i) := by
  set F : (Fin (2 * 2) → Site) → ℝ≥0∞ := fun y => ENNReal.ofReal (w y) * ∏ i, if y i ∈ Q then 1 else 0 with hF
  have h1 : pairing w Q univ 0 = ∑' y, F y := by
    rw [← spread.tsum_eq, ENNReal.tsum_prod', pairing]
    refine tsum_congr fun x => ?_
    rw [cover, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    change _ = ENNReal.ofReal (w fun i => x.1 i + a) * _
    rw [hs]
    rfl
  have hinj : Function.Injective fun (c : Fin (2 * 2) → Q) i => (c i : Site) := fun c c' h => funext fun i => Subtype.ext (congrFun h i)
  have hsupp : Function.support F ⊆ Set.range fun (c : Fin (2 * 2) → Q) i => (c i : Site) := fun y hy => by
    have h2 : ∀ i, y i ∈ Q := by
      by_contra hn
      obtain ⟨i, hi⟩ := not_forall.1 hn
      have h0 : ∏ i, (if y i ∈ Q then (1 : ℝ≥0∞) else 0) = 0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
      exact hy (by simp only [hF, h0, mul_zero])
    exact ⟨fun i => ⟨y i, h2 i⟩, rfl⟩
  rw [h1, ← hinj.tsum_eq hsupp, tsum_fintype]
  exact sum_congr rfl fun c _ => by simp [hF]

/-- `B₄(r)` (line 2688). -/
theorem blockQuartic_cut (hp : IsFlowParam ε g lam) (hr : 0 < r) (hμ : HasExpMoments (cutLaw ε g lam r 0)) :
    blockQuartic ε R (cutLaw ε g lam r 0) = norm4 ε R * blockSum ε g lam (supBall (R / 2)) univ r := by
  rw [blockQuartic_eq_sum hμ, blockSum, pairing_univ (quartic_shift hp hr), ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  exact congrArg _ (sum_congr rfl fun c _ => (ENNReal.toReal_ofReal (quartic_nonneg hp hr _)).symm)

/-- `B₄(r)` increases to its value without cutoff (line 2689). -/
theorem blockQuartic_limit (hp : IsFlowParam ε g lam) (hR : 0 < R) :
    (∀ r, 0 < r → HasExpMoments (cutLaw ε g lam r 0)) ∧
    (∀ r, 0 < r → blockQuartic ε R (cutLaw ε g lam r 0) ≤ blockQuartic ε R (latticeLaw ε g lam 0 0)) ∧
    Tendsto (fun r => blockQuartic ε R (cutLaw ε g lam r 0)) atTop (𝓝 (blockQuartic ε R (latticeLaw ε g lam 0 0))) := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hexp (r : ℝ≥0∞) (hr : 0 < r) : HasExpMoments (cutLawTop ε g lam r 0) :=
    (freeStateCumulantSigns g (-lam) _ hp.2.2 (Limits.isInteractionKernel_cutInteraction hε lam hr)).2.1
  have hcut (r : ℝ) (hr : 0 < r) : HasExpMoments (cutLaw ε g lam r 0) := by
    rw [← cutLawTop_ofReal ε g lam hr]
    exact hexp _ (ENNReal.ofReal_pos.2 hr)
  have htop : HasExpMoments (latticeLaw ε g lam 0 0) := by
    rw [← cutLawTop_top]
    exact hexp ⊤ ENNReal.zero_lt_top
  refine ⟨hcut, fun r hr => ?_, ?_⟩
  · rw [blockQuartic_eq_sum (hcut r hr), blockQuartic_eq_sum htop]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (norm4_nonneg hR)
    rw [← cutLawTop_ofReal ε g lam hr, ← cutLawTop_top]
    have hr' := ENNReal.ofReal_pos.2 hr
    exact ((freeLawsIncrease g (-lam) (-lam) _ _ hp.2.2 (Limits.isInteractionKernel_cutInteraction hε lam hr') (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top)
      le_rfl fun x => (Interaction.cutInteraction_lt hε lam hr' ENNReal.ofReal_lt_top x).le).2 2 (fun i => (c i : Site)) one_le_two).2.2
  · have hlim := (freeLawLimitsMonotone ε hε g lam ⊤ hp.2.2 ENNReal.zero_lt_top).2.1
    have hq : Tendsto (fun r : ℝ => (ENNReal.ofReal r, lam)) atTop (𝓝[≤] (⊤ : ℝ≥0∞) ×ˢ 𝓝[≥] lam) :=
      (tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_ofReal_atTop, .of_forall fun _ => Set.mem_Iic.2 le_top⟩).prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ => Set.self_mem_Ici⟩)
    have hfin (m : ℕ) (x : Fin m → Site) : Tendsto (fun r => spinMoment (cutLaw ε g lam r 0) univ x) atTop (𝓝 (spinMoment (latticeLaw ε g lam 0 0) univ x)) := by
      have h := (hlim m x).2.comp hq
      rw [cutLawTop_top] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      simp only [Function.comp_apply, cutLawTop_ofReal ε g lam hr]
    have hmom {ι : Type} (T : Finset ι) (x : ι → Site) : Tendsto (fun r => spinMoment (cutLaw ε g lam r 0) T x) atTop (𝓝 (spinMoment (latticeLaw ε g lam 0 0) T x)) := by
      simp only [FreeInequalities.spinMoment_eq_fin _ T x]
      exact hfin _ _
    have hsum : Tendsto (fun r => norm4 ε R * ∑ c : Fin 4 → supBall (R / 2), signedCumulant (cutLaw ε g lam r 0) fun i => (c i : Site)) atTop
        (𝓝 (norm4 ε R * ∑ c : Fin 4 → supBall (R / 2), signedCumulant (latticeLaw ε g lam 0 0) fun i => (c i : Site))) := by
      refine (tendsto_finsetSum _ fun c _ => ?_).const_mul _
      unfold signedCumulant jointCumulant
      exact (tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun T _ => hmom T fun i => (c i : Site)).const_mul _).const_mul _
    rw [blockQuartic_eq_sum htop]
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [blockQuartic_eq_sum (hcut r hr)]

end Phi44Eps.Proofs.BlockSpin
