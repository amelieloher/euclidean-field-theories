module

public import SigmaModel.Proofs.Exp.LogTuples.Envelope

/-!
# Absolute convergence of the ungrouped background series (LogTupleBounds, L1729–L1739)
-/

public section

open scoped Classical

namespace SigmaModel.ExpLogTuples

open Finset Bg ObsJets Bg.Polymer

variable {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}
variable {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

omit [AddCommGroup G] in
private theorem normalize_directions {d : ℕ} (u : ℝ) (hu : 0 < u)
    (P : Finset G) (A : Fin d → G → Skew n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j x v, x ∈ P →
      ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * K * ‖v‖ := by
  let L := fun j x =>
    (Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap
  let H := ∑ j, ∑ x ∈ P, ‖L j x‖
  have hH : 0 ≤ H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + H / u, by linarith [div_nonneg hH hu.le], ?_⟩
  intro j x v hx
  have hL : ‖L j x‖ ≤ H :=
    (single_le_sum (fun y _ => norm_nonneg (L j y)) hx).trans
      (single_le_sum (fun i _ => sum_nonneg fun y _ => norm_nonneg (L i y)) (mem_univ j))
  have h : H ≤ u * (1 + H / u) := by
    rw [mul_add, mul_one, mul_comm u (H / u), div_mul_cancel₀ _ hu.ne']
    linarith
  exact (L j x).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (hL.trans h) (norm_nonneg _))

private theorem arbitrary_mixed_bound {d r : ℕ} {K : ℝ} (hK : 1 ≤ K) (hu : 0 < u)
    (hd : d ≤ r) (P : Finset G) (A : Fin d → G → Skew n)
    (hA : ∀ j x v, x ∈ P →
      ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * K * ‖v‖)
    (o : G) (E : Finset (EdgeOf G)) (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u)
    (f : Config G n → 𝕜) (hf : DependsOn f (P : Set G))
    (hs : ∀ B : Fin d → G → Skew n, ContDiffAt ℝ r (fun z => f (rotateSpins B z V)) 0)
    {N : ℝ} (hN : T.JetLe r u o E f N) :
    ‖iteratedFDeriv ℝ d (fun z => f (rotateSpins A z V)) 0 (fun i => Pi.single i 1)‖ ≤
      K ^ d * N := by
  have hK0 : 0 < K := by linarith
  let B : Fin d → G → Skew n := fun i x => if x ∈ P then K⁻¹ • A i x else 0
  have hB : ∀ j x v, ‖Matrix.toEuclideanLin (B j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
    intro j x v
    by_cases hx : x ∈ P
    · simp only [B, ite_eq_left hx, Submodule.coe_smul, map_smul, LinearMap.smul_apply,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK0.le)]
      calc
        _ ≤ K⁻¹ * (u * K * ‖v‖) := mul_le_mul_of_nonneg_left (hA j x v hx) (by positivity)
        _ = u * ‖v‖ := by field_simp
        _ ≤ _ := by
          have h : 1 ≤ (1 + (T.graphDist x o : ℝ)) ^ 8 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x o)])
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hu.le) (norm_nonneg v)
    · simp only [B, ite_eq_right hx, ZeroMemClass.coe_zero, map_zero,
        LinearMap.zero_apply, norm_zero]
      positivity
  let F := fun z => f (rotateSpins B z V)
  have he : (fun z => F (K • z)) = fun z => f (rotateSpins A z V) := by
    have h : (fun j x => K • B j x) = fun j x => if x ∈ P then A j x else 0 := by
      funext j x
      by_cases hx : x ∈ P <;> simp [B, hx, smul_smul, hK0.ne']
    calc
      _ = (fun z => f (rotateSpins (fun j x => K • B j x) z V)) := by
        funext z
        rw [rotate_scale]
      _ = _ := by rw [h, chart_restrict A V P f hf]
  rw [← he, iterated_smul_precomp K ((hs B).of_le (by exact_mod_cast hd)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hK0.le _)]
  exact mul_le_mul_of_nonneg_left (mixed_le hN hu V hV d hd B hB) (by positivity)

theorem summable_summands {r M m : ℕ} {Q X : ℝ} {a : Λ → ℝ} (hu : 0 < u)
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (N : G → Tuple (Finset Λ) → ℝ)
    (hsum : ∀ o, Summable (N o))
    (hj : ∀ sel o P E c, T.JetLe r u o E (S.smoothSummand T sel o P E c) (N o c)) :
    (∀ sel o P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      Summable fun c => ‖S.smoothSummand T sel o P E c V‖) ∧
    ∀ sel o P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ d ≤ r, ∀ A : Fin d → G → Skew n,
        Summable fun c => ‖iteratedFDeriv ℝ d
          (fun z => S.smoothSummand T sel o P E c (rotateSpins A z V))
            0 (fun i => Pi.single i 1)‖ := by
  constructor
  · intro sel o P E V hV
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hsum o)
    intro c
    have h := mixed_le (hj sel o P E c) hu V hV 0 (Nat.zero_le _) 0 (by
      intro j
      exact j.elim0)
    rw [iteratedFDeriv_zero_apply, rotate_zero] at h
    exact h
  · intro sel o P E V hV d hd A
    obtain ⟨K, hK, hA⟩ := normalize_directions u hu P A
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((hsum o).mul_left (K ^ d))
    intro c
    exact arbitrary_mixed_bound hK hu hd P A hA o E V hV _
      (summand_local hS sel o P E c) (fun B => summand_smooth hB sel o P E c V hV d B)
      (hj sel o P E c)

end SigmaModel.ExpLogTuples
