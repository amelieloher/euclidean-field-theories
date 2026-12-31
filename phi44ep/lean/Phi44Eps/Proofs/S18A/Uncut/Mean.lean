module

public import Phi44Eps.Statements.S16.Dependence
import Phi44Eps.Proofs.S16.Dependence.RowAverage
import Phi44Eps.Proofs.S16.Identity.Freeze
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Slopes.Schur
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.Foundations.Kernels.Heat

/-!
# The mean response without the outer observation

Paper `l.exist.uncut`, lines 7892–7900. Average the row response from
Lemma 16.13 under the law of the outer observation at `T`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Uncut

variable {M : ObsModel}

private theorem smooth_zeroWave (M : ObsModel) (s : ℝ) :
    M.smooth s *ᵥ zeroWave M.N = zeroWave M.N := by
  funext x
  change ∑ y, M.smooth s x y * ((M.N : ℝ) ^ 3) ^ (-(1 / 2) : ℝ) = _
  have hs : ∑ y, M.smooth s x y = 1 :=
    ((Equiv.subLeft x).sum_comp (halfSmoothKernel M.N s)).trans
      (Kernels.sum_torusHeatKernel M.N (s ^ 2 / 2))
  rw [← Finset.sum_mul, hs, one_mul, zeroWave]

private theorem sum_zeroWave_sq (M : ObsModel) :
    ∑ x, zeroWave M.N x ^ 2 = 1 := by
  have hN : (0 : ℝ) < (M.N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos M.N)) 3
  have hc : (Fintype.card (TorusSite M.N) : ℝ) = (M.N : ℝ) ^ 3 := by simp [ZMod.card]
  simp only [zeroWave, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  rw [pow_two, ← Real.rpow_add hN]
  norm_num [Real.rpow_neg_one, hN.ne']

/-- The expected finer response is controlled by the length at the finite base
and the moment of the forgotten observation. -/
theorem mean_response_le (hM : M.IsAdmissible) {s T κ D B : ℝ}
    (hs : 4 * M.s₀ ≤ s) (hsT : s ≤ T) (hκ : 0 < κ)
    (hD : 0 < D)
    (hrow : ∀ (k : M.Fld) (x : TorusSite M.N),
      Integrable (fun q => M.rowResponse s q κ x) (M.obsLaw s (.ofReal T) k) ∧
      ∫ q, M.rowResponse s q κ x ∂M.obsLaw s (.ofReal T) k ≤
        M.length (.ofReal T) κ ^ M.α + D * s ^ M.α *
          ((s / T) ^ ((3 - M.α) / 2) * M.size T x k) ^ (1 / 6 : ℝ))
    (hmom : ∀ x : TorusSite M.N,
      Integrable (fun k => M.size T x k ^ (1 / 6 : ℝ)) (M.obsLaw T ⊤ 0) ∧
      ∫ k, M.size T x k ^ (1 / 6 : ℝ) ∂M.obsLaw T ⊤ 0 ≤ B) :
    ∫ q, M.response (.ofReal s) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw s ⊤ 0 ≤
      M.length (.ofReal T) κ ^ M.α + D * B * s ^ M.α * (s / T) ^ ((3 - M.α) / 12) := by
  classical
  have hs0 : 0 < s := by linarith [hM.s₀_pos]
  have hT0 := hs0.trans_le hsT
  let ν := M.obsLaw T ⊤ 0
  let f : M.Fld → ℝ := fun q => M.response (.ofReal s) q κ (zeroWave M.N) (zeroWave M.N)
  let L := M.length (.ofReal T) κ ^ M.α
  let E := D * s ^ M.α * (s / T) ^ ((3 - M.α) / 12)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbase : M.IsLongBase ⊤ 0 := ⟨ObsSlopes.isBase_zero hM le_top, le_top⟩
  have hi : Integrable f (M.obsLaw s ⊤ 0) :=
    (freezeObservation M hM ⊤ 0 hbase s hs ENNReal.ofReal_lt_top κ hκ (zeroWave M.N)).1
  have ht := NoiseLayer.obsLaw_eq_comp hM hbase.base.chain hs0 hsT (by exact le_top : ENNReal.ofReal T ≤ ⊤)
  rw [ht] at hi
  have hmean := ObsResponse.integrable_mean hi
  have h_eq := ObsResponse.integral_mean hi
  simp only [NoiseLayer.obsKernel_apply hM s hT0] at hmean h_eq
  have hP : IsProbabilityMeasure ν := NoiseLayer.isProbabilityMeasure_obsLaw hM T ⊤ 0
  have hpt (k : M.Fld) :
      ∫ q, f q ∂M.obsLaw s (.ofReal T) k ≤
        ∑ x, (L + E * M.size T x k ^ (1 / 6 : ℝ)) * zeroWave M.N x ^ 2 := by
    have hb : M.IsLongBase (.ofReal T) k :=
      ⟨⟨⟨ENNReal.ofReal_pos.2 hT0, fun h => absurd h ENNReal.ofReal_ne_top⟩,
        (ENNReal.ofReal_lt_ofReal_iff hT0).2 (by linarith [hM.s₀_pos])⟩,
        ENNReal.ofReal_le_ofReal (hs.trans hsT)⟩
    have hfi : Integrable f (M.obsLaw s (.ofReal T) k) :=
      ((obsOrderFreezing M hM _ k hb s hs (ENNReal.ofReal_le_ofReal hsT)).1 κ hκ (zeroWave M.N)).1
    have hri : ∀ x : TorusSite M.N, Integrable (fun q => M.rowResponse s q κ x * zeroWave M.N x ^ 2)
        (M.obsLaw s (.ofReal T) k) := fun x => (hrow k x).1.mul_const _
    calc _ ≤ ∫ q, ∑ x, M.rowResponse s q κ x * zeroWave M.N x ^ 2 ∂M.obsLaw s (.ofReal T) k := by
          refine integral_mono hfi (integrable_finsetSum _ fun x _ => hri x) fun q => ?_
          have h := (responseSchur M hM s q hs κ hκ).2.2 (zeroWave M.N)
          rw [smooth_zeroWave] at h
          exact h
      _ = ∑ x, (∫ q, M.rowResponse s q κ x ∂M.obsLaw s (.ofReal T) k) * zeroWave M.N x ^ 2 := by
          rw [integral_finsetSum _ fun x _ => hri x]
          exact Finset.sum_congr rfl fun x _ => integral_mul_const _ _
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
          refine mul_le_mul_of_nonneg_right ((hrow k x).2.trans_eq ?_) (sq_nonneg _)
          have hsize : 0 ≤ M.size T x k := zero_le_one.trans (one_le_obsSize hT0.le x k)
          rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hs0.le hT0.le) _) hsize, ← Real.rpow_mul (div_nonneg hs0.le hT0.le)]
          rw [show (3 - M.α) / 2 * (1 / 6 : ℝ) = (3 - M.α) / 12 by ring]
          dsimp [L, E]
          ring
  have hri (x : TorusSite M.N) : Integrable (fun k => (L + E * M.size T x k ^ (1 / 6 : ℝ)) * zeroWave M.N x ^ 2) ν :=
    ((integrable_const L).add ((hmom x).1.const_mul E)).mul_const _
  have hsum : (∫ k, ∑ x, (L + E * M.size T x k ^ (1 / 6 : ℝ)) * zeroWave M.N x ^ 2 ∂ν) ≤ L + E * B := by
    rw [integral_finsetSum _ fun x _ => hri x]
    calc _ ≤ ∑ x : TorusSite M.N, (L + E * B) * zeroWave M.N x ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [integral_mul_const, integral_add (integrable_const L) ((hmom x).1.const_mul E), integral_const_mul, integral_const, probReal_univ, one_smul]
          exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left (hmom x).2 hE) _) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, sum_zeroWave_sq, mul_one]
  change ∫ q, f q ∂M.obsLaw s ⊤ 0 ≤ _
  rw [ht, ← h_eq]
  refine (integral_mono hmean (integrable_finsetSum _ fun x _ => hri x) hpt).trans (hsum.trans_eq ?_)
  dsimp [L, E]
  ring

end Phi44Eps.Proofs.Uncut
