module

public import Phi44.Proofs.S12.Average.MartingaleChain
public import Phi44.Proofs.S12.Average.ConditionedRows
public import Phi44.Statements.S12.TransferOfGradients
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# From gradient decay to posterior decay

Summing the variances over the remaining observation levels, including
the terminal Poincaré estimate, gives Step 4 and its use in Step 7
(paper lines 4258–4261 and 4290–4293).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Average

private theorem predictedRow_mean (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) :
    let Ch := depthChain b Q M mass g
    ∀ (F : TorusField (Ch.extSide 0) → ℂ),
    (∀ e (he : e ≤ M + 1), MemLp (predictedRow Ch F e (show e ≤ Ch.M + 1 from he)) 2 (Ch.extLaw e)) →
    ∀ e (he : e ≤ M + 1),
      ∫ s, predictedRow Ch F e (show e ≤ Ch.M + 1 from he) s ∂Ch.extLaw e = ∫ s, F s ∂Ch.extLaw 0 := by
  intro Ch F hF e he
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [predictedRow_succ Ch F e (show e ≤ Ch.M from (Nat.le_of_succ_le_succ he)), ← ih (by omega)]
    obtain ⟨hm, hb⟩ := TwoGrad.backward_step_marginal hCons b Q M mass g hg e (Nat.le_of_succ_le_succ he)
    let P : Kernel (TorusField (Ch.extSide (e + 1))) (TorusField (Ch.extSide e)) :=
      ⟨Ch.stepLaw e (show e ≤ Ch.M from Nat.le_of_succ_le_succ he), hm⟩
    have hh : (P ∘ₘ Ch.extLaw (e + 1)) = Ch.extLaw e := hb
    let f := predictedRow Ch F e (show e ≤ Ch.M + 1 from (show e ≤ M + 1 by omega))
    let : IsProbabilityMeasure (Ch.extLaw e) := by
      cases e with
      | zero => exact (hD b Q M mass g hg).1.isProbabilityMeasure
      | succ e => exact ((hD b Q M mass g hg).2.2.1 e (by omega)).isProbabilityMeasure
    have hfi : Integrable f (P ∘ₘ Ch.extLaw (e + 1)) :=
      hh.symm ▸ (hF e (by omega)).integrable (by norm_num)
    change (∫ s, ∫ z, f z ∂P s ∂Ch.extLaw (e + 1)) = _
    rw [Measure.comp_eq_comp_const_apply] at hfi hh
    exact (Kernel.integral_comp hfi).symm.trans (congrArg (fun μ => ∫ z, f z ∂μ) hh)

private theorem row_norm_sq_integral (Ch : ObservationChain) (e : ℕ) (G : rowSpace Ch e) :
    cubicFieldNorm (Ch.extLaw e) G.1 ^ 2 = ∑ u, ∫ z, ‖G.1 z u‖ ^ 2 ∂Ch.extLaw e := by
  rw [cubic_fieldNorm_sq_sum G.2]
  exact Finset.sum_congr rfl fun u _ => (Real.sq_sqrt ENNReal.toReal_nonneg).trans
    (OneForm.sqNormReal (G.2 u))

private theorem geometric_variance {first last : ℕ} (W : ℕ → ℝ)
    (V : ℕ → ℝ) {a B A q : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (_hA : 0 ≤ A)
    (hq : 0 < q) (hq₁ : q < 1)
    (hW₀ : ∀ e, 0 ≤ W e)
    (hW : ∀ e, first ≤ e → e ≤ last → W e ≤ A * q ^ (e - first))
    (hstep : ∀ e, first ≤ e → e < last → V e ≤ a * W e ^ 2 + V (e + 1))
    (hterm : V last ≤ B * W last ^ 2) :
    ∀ e, first ≤ e → e ≤ last → V e ≤ ((a + B) / (1 - q ^ 2)) * (A * q ^ (e - first)) ^ 2 := by
  let C := (a + B) / (1 - q ^ 2)
  have hc : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (by decide))
  have hC : 0 ≤ C := div_nonneg (add_nonneg ha hB) hc.le
  have hcq : C * (1 - q ^ 2) = a + B := div_mul_cancel₀ _ hc.ne'
  have hcB : B ≤ C := by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [mul_nonneg hB (sq_nonneg q), ha]
  intro e he hf
  induction hf using Nat.decreasingInduction with
  | self =>
    exact hterm.trans (mul_le_mul hcB (pow_le_pow_left₀ (hW₀ _) (hW _ he le_rfl) _)
      (sq_nonneg _) hC)
  | of_succ e he' ih =>
    have hh := hstep e he he'
    have hE : e + 1 - first = (e - first) + 1 := by omega
    have hi := ih (by omega)
    rw [hE, pow_succ] at hi
    calc
      _ ≤ a * (A * q ^ (e - first)) ^ 2 + C * (A * (q ^ (e - first) * q)) ^ 2 :=
        hh.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hW₀ _) (hW _ he he'.le) _) ha) hi)
      _ = (a + C * q ^ 2) * (A * q ^ (e - first)) ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [hcq, hB]

/-- At each observation the variance is bounded by the geometric
tail of the squared gradient bounds. -/
public theorem martingale_row_decay (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (hBL : BrascampLieb.Stmt) (hTr : TransferOfGradients.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (F : TorusField (Ch.extSide 0) → ℂ) (G : ∀ e, rowSpace Ch e),
        MemLp F 2 (Ch.extLaw 0) → (∫ z, F z ∂Ch.extLaw 0) = 0 →
        (∀ e (_he : 0 < e) (hM : e ≤ M + 1),
          IsWeakGrad (Ch.extLaw e) (predictedRow Ch F e (show e ≤ Ch.M + 1 from hM)) (G e).1) →
        ∀ a > (0 : ℝ), ContDiff ℝ 2 (Ch.H M) → HessianGE a (Ch.H M) →
        ∀ j ≤ M, ∀ q : ℝ, 0 < q → q < 1 → ∀ A : ℝ, 0 ≤ A →
        (∀ n, j ≤ n → n ≤ M → cubicFieldNorm (Ch.extLaw (n + 1)) (G (n + 1)).1 ≤ A * q ^ (n - j)) →
        ∀ n, j ≤ n → ∀ hn : n ≤ M,
          cubicNorm (Ch.extLaw (n + 1)) (Ch.spinsTo n hn F) ≤
            Real.sqrt ((C + a⁻¹) / (1 - q ^ 2)) * (A * q ^ (n - j)) := by
  refine MobilityAux.tunedEventually_mono ?_ hTr
  intro D ⟨_, _, B, hB, h⟩
  let C := B * (D.b : ℝ) ^ 2
  have hC : 0 < C := mul_pos hB (pow_pos (Nat.cast_pos.mpr D.b_pos) _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with g h
  intro hg T M hM Ch J hJ F G hF hmean hG a ha hH hc j hj q hq hq₁ A hA hrate n hn hnM
  let W e := cubicFieldNorm (Ch.extLaw e) (G e).1
  let V e := if he : e ≤ M + 1 then varianceC (Ch.extLaw e)
    (predictedRow Ch F e (show e ≤ Ch.M + 1 from he)) else 0
  have hstep (e : ℕ) (he₀ : j + 1 ≤ e) (he : e < M + 1) :
      V e ≤ C * W e ^ 2 + V (e + 1) := by
    have hek : e ≤ M := by omega
    have hep : 0 < e := by omega
    let f := predictedRow Ch F e (show e ≤ M + 1 by omega)
    have hT := (h T M hM J hJ e 0 (by omega)).2.2 f (G e).1 (hG e hep (by omega))
    have hr : (Ch.extEll e / Ch.extEll (e + 1))⁻¹ = (D.b : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hep.ne'
      change ((D.b : ℝ) ^ k / (D.b : ℝ) ^ (k + 1))⁻¹ = (D.b : ℝ)
      rw [pow_succ]
      field_simp [show (D.b : ℝ) ≠ 0 by exact_mod_cast D.b_pos.ne']
    rw [hr] at hT
    have hA := variance_step_of_condVar hD hCons hDom D.b D.Q M (T.lam M) g hg e hek f (G e).1
      (hG e hep (by omega)) C hC.le hT
    rw [← predictedRow_succ Ch F e (show e ≤ Ch.M from hek), ← row_norm_sq_integral] at hA
    simp only [V, dite_eq_left (show e ≤ M + 1 by omega), dite_eq_left (show e + 1 ≤ M + 1 by omega)]
    exact hA
  have hterm : V (M + 1) ≤ a⁻¹ * W (M + 1) ^ 2 := by
    have hP := weak_poincare hBL ha hH hc (hG (M + 1) (by omega) le_rfl)
    change varianceC (Ch.extLaw (M + 1)) _ ≤ a⁻¹ *
      (∑ u, ∫ z, ‖(G (M + 1)).1 z u‖ ^ 2 ∂Ch.extLaw (M + 1)) at hP
    rw [← row_norm_sq_integral Ch (M + 1) (G (M + 1))] at hP
    simpa only [V, dite_eq_left le_rfl] using hP
  have hW (e : ℕ) (he : j + 1 ≤ e) (he' : e ≤ M + 1) : W e ≤ A * q ^ (e - (j + 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    rw [show k.succ - (j + 1) = k - j by omega]
    exact hrate k (by omega) (by omega)
  have hh := geometric_variance (first := j + 1) (last := M + 1) W V hC.le (inv_nonneg.mpr ha.le)
    hA hq hq₁ (fun _ => Real.sqrt_nonneg _) hW hstep hterm (n + 1) (by omega) (by omega)
  have hF' (e : ℕ) (he : e ≤ M + 1) :
      MemLp (predictedRow Ch F e (show e ≤ Ch.M + 1 from he)) 2 (Ch.extLaw e) := by
    cases e with
    | zero => exact hF
    | succ k => exact (hG _ (by omega) he).1
  have hm := (predictedRow_mean hD hCons D.b D.Q M (T.lam M) g hg F hF' (n + 1) (by omega)).trans hmean
  have hp := ((hD D.b D.Q M (T.lam M) g hg).2.2.1 n hnM).isProbabilityMeasure
  let : IsProbabilityMeasure (Ch.extLaw (n + 1)) := hp
  have hv : V (n + 1) = cubicNorm (Ch.extLaw (n + 1)) (Ch.spinsTo n hnM F) ^ 2 := by
    simp only [V, dite_eq_left (show n + 1 ≤ M + 1 by omega)]
    rw [varianceC_eq _ (hF' (n + 1) (by omega)), hm, norm_zero, zero_pow (by decide), sub_zero]
    change _ = (Real.sqrt (sqNorm (Ch.extLaw (n + 1)) (Ch.spinsTo n hnM F)).toReal) ^ 2
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact (OneForm.sqNormReal (hF' (n + 1) (by omega))).symm
  rw [hv, Nat.add_sub_add_right] at hh
  have hden : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (by decide))
  change cubicNorm (Ch.extLaw (n + 1)) (Ch.spinsTo n hnM F) ≤
    Real.sqrt ((C + a⁻¹) / (1 - q ^ 2)) * (A * q ^ (n - j))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg (add_nonneg hC.le (inv_nonneg.mpr ha.le)) hden.le)]
  exact hh

end Phi44.Proofs.Average
