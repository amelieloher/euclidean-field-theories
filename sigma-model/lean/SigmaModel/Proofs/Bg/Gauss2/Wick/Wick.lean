module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments
import Mathlib.Analysis.MeanInequalities

/-!
# Wick

Pairing moments at L1930–L1932, reflection at L2061, and the absolute moment
bound from the common variance bound at L2463–L2470.
-/

public section

open Classical Finset Matrix MeasureTheory MvPolynomial
open scoped MatrixOrder ENNReal

namespace SigmaModel.Bg

open WickPairings

noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem abs_entry_le {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    {K : ℝ} (hK : 0 ≤ K) (hdiag : ∀ i, S i i ≤ K) (i j : κ) : |S i j| ≤ K := by
  let R := CFC.sqrt S
  have hsym : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  have he (a b : κ) : ∑ k, R a k * R b k = S a b := by
    have hh (k : κ) : R b k = R k b := congrFun (congrFun hsym k) b
    simp_rw [hh]
    exact congrFun (congrFun (CFC.sqrt_mul_sqrt_self S hS.nonneg) a) b
  have hsq (a : κ) : ∑ k, R a k ^ 2 = S a a := by simpa only [pow_two] using he a a
  have h := sum_mul_sq_le_sq_mul_sq univ (R i) (R j)
  rw [he, hsq, hsq] at h
  have h' := h.trans (mul_le_mul (hdiag i) (hdiag j) hS.diag_nonneg hK)
  apply (sq_le_sq₀ (abs_nonneg _) hK).mp
  rwa [sq_abs, pow_two K]

private theorem sumWeights_bound {m : ℕ} (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (a : Fin (2 * m) → κ) {K : ℝ} (hK : 0 ≤ K) (hdiag : ∀ i, S i i ≤ K) :
    sumWeights (blockWeight S a) univ ≤
      ((univ : Finset (Finpartition (univ : Finset (Fin (2 * m))))).filter IsPairing).card *
        K ^ m := by
  unfold sumWeights
  calc
    _ ≤ ∑ P ∈ (univ : Finset (Finpartition (univ : Finset (Fin (2 * m))))).filter IsPairing,
          K ^ m := by
      refine sum_le_sum fun P hP => ?_
      have hpair := (mem_filter.mp hP).2
      have hc := even_card hpair
      simp only [card_univ, Fintype.card_fin] at hc
      have hm : P.parts.card = m := by omega
      have hblock (b : Finset (Fin (2 * m))) (hb : b ∈ P.parts) :
          |blockWeight S a b| ≤ K := by
        obtain ⟨i, j, _, rfl⟩ := card_eq_two.mp (hpair b hb)
        rw [blockWeight_pair _ hS.isHermitian.isSymm]
        exact abs_entry_le hS hK hdiag _ _
      calc
        _ ≤ |∏ b ∈ P.parts, blockWeight S a b| := le_abs_self _
        _ ≤ K ^ m := by
          rw [Finset.abs_prod]
          exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) hblock).trans_eq
            (by rw [prod_const, hm])
    _ = _ := by simp [nsmul_eq_mul]

private theorem abs_moment_le_sqrt (S : Matrix κ κ ℝ) (p : MvPolynomial κ ℝ) :
    (∫ x, |p.eval x| ∂gaussianCoords 0 S) ≤
      Real.sqrt (∫ x, (p.eval x) ^ 2 ∂gaussianCoords 0 S) := by
  let μ := gaussianCoords 0 S
  have hm : AEStronglyMeasurable (fun x : κ → ℝ => p.eval x) μ :=
    (WickStep.integrableEval S p).aestronglyMeasurable
  have hi : Integrable (fun x : κ → ℝ => (p.eval x) ^ 2) μ := by
    simpa only [pow_two, eval_mul] using WickStep.integrableEval S (p * p)
  have hp : MemLp (fun x : κ → ℝ => |p.eval x|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm hm).mpr (by simpa [Real.norm_eq_abs] using hi) |>.abs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => zero_le_one)
    hp (memLp_const (1 : ℝ))
  simpa only [mul_one, Real.rpow_two, sq_abs, Real.one_rpow, integral_const, probReal_univ,
    one_smul, one_pow, Real.sqrt_one, ← Real.sqrt_eq_rpow] using h

private theorem second_moment (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (m : ℕ) (a : Fin m → κ) :
    (∫ x, (∏ i, x (a i)) ^ 2 ∂gaussianCoords 0 S) =
      sumWeights (blockWeight S (Fin.addCases a a ∘ Fin.cast (two_mul m))) univ := by
  rw [← moment S hS]
  congr 1
  funext x
  symm
  calc
    _ = ∏ i : Fin (m + m), x (Fin.addCases a a i) :=
      Fintype.prod_equiv (finCongr (two_mul m)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fin.prod_univ_add, pow_two]
      congr 1
      · exact prod_congr rfl fun i _ => congrArg x (Fin.addCases_left i)
      · exact prod_congr rfl fun i _ => congrArg x (Fin.addCases_right i)

theorem Wick.proof : Wick.Stmt := by
  intro κ _ _ S hS m a μ f P
  have hm := moment S hS a univ
  refine ⟨integrable_coordProduct S a univ, hm, ?_, ?_⟩
  · intro ho
    rw [hm, sumWeights]
    refine sum_eq_zero fun π hπ => ?_
    have hc := even_card (mem_filter.mp hπ).2
    simp only [card_univ, Fintype.card_fin] at hc
    obtain ⟨k, hk⟩ := ho
    omega
  · intro K hK hdiag
    have h := abs_moment_le_sqrt S (coordProduct a univ)
    simp only [eval_coordProduct] at h
    refine h.trans ?_
    rw [second_moment S hS m a, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (sumWeights_bound S hS _ hK hdiag)

end

end SigmaModel.Bg
