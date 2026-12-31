module

public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Transport of rotation jet bounds when generators become larger, including a change
of anchor (L1074–L1078). Use jetLe_mono_set and jetLe_mono_scale in Basic for restrictions;
this file handles the cost of enlarging the rotation weights. -/

public section

namespace SigmaModel.Tools

open ObsJets ExpLogTuples
open scoped Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {N : ℝ} {f : Config G n → 𝕜}

/-- A change in generator weights by a factor K costs at most K to the power r. -/
theorem jetLe_transport {u' K : ℝ} {o' : G} {E' : Finset (EdgeOf G)}
    (hu : 0 ≤ u) (hK : 1 ≤ K) (h : T.JetLe r u o E f N)
    (hs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0)
    (hq : ∀ q : Config G n, (∀ e ∈ E', ‖T.diff q e‖ < 4 * u') →
      ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (hw : ∀ x, u' * (1 + (T.graphDist x o' : ℝ)) ^ 8 ≤
      K * (u * (1 + (T.graphDist x o : ℝ)) ^ 8)) :
    T.JetLe r u' o' E' f (K ^ r * N) := by
  obtain ⟨a, ha, hd⟩ := h
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  by_cases hex : ∃ q : Config G n, ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
  · obtain ⟨q₀, hq₀⟩ := hex
    have ha0 := jetLe_coeff_nonneg hu q₀ hq₀ a hd
    refine ⟨fun m => K ^ m * a m, ?_, ?_⟩
    · calc
        _ ≤ ∑ m ∈ Finset.range (r + 1), K ^ r * a m := by
          apply Finset.sum_le_sum
          intro m hm
          have hmr : m ≤ r := by simpa using hm
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hmr) (ha0 m hmr)
        _ = K ^ r * ∑ m ∈ Finset.range (r + 1), a m := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
    · intro m hm q hq' A hA
      let B : Fin m → G → Skew n := fun j x => K⁻¹ • A j x
      have hB : ∀ j x v, ‖Matrix.toEuclideanLin (B j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
        intro j x v
        simp only [B, Submodule.coe_smul, map_smul, LinearMap.smul_apply, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK0.le)]
        calc
          _ ≤ K⁻¹ * (u' * (1 + (T.graphDist x o' : ℝ)) ^ 8 * ‖v‖) :=
            mul_le_mul_of_nonneg_left (hA j x v) (by positivity)
          _ ≤ K⁻¹ * (K * (u * (1 + (T.graphDist x o : ℝ)) ^ 8) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw x) (norm_nonneg v))
              (by positivity)
          _ = _ := by field_simp
      have he : (fun z => f (rotateSpins B (K • z) q)) =
          fun z => f (rotateSpins A z q) := by
        have hb : (fun i x => K • B i x) = A := by
          funext i x
          simp [B, smul_smul, hK0.ne']
        funext z
        rw [← rotate_scale, hb]
      rw [← he, iterated_smul_precomp K ((hs q (hq q hq') m B).of_le (by exact_mod_cast hm)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hK0.le _)]
      exact mul_le_mul_of_nonneg_left (hd m hm q (hq q hq') B hB) (by positivity)
  · refine ⟨fun m => if m = 0 then K ^ r * N else 0, by simp, ?_⟩
    intro m hm q hq'
    exact (hex ⟨q, hq q hq'⟩).elim

/-- The polynomial rotation weight at a new anchor is controlled by the anchor distance. -/
theorem jetLe_anchor_weight (T : Periods G) (u : ℝ) (hu : 0 ≤ u) (x o o' : G) :
    u * (1 + (T.graphDist x o' : ℝ)) ^ 8 ≤
      (1 + (T.graphDist o o' : ℝ)) ^ 8 * (u * (1 + (T.graphDist x o : ℝ)) ^ 8) := by
  have htri : (T.graphDist x o' : ℝ) ≤
      (T.graphDist x o : ℝ) + (T.graphDist o o' : ℝ) := by
    exact_mod_cast ObsLoads.graphDist_triangle T x o o'
  have h : 1 + (T.graphDist x o' : ℝ) ≤
      (1 + (T.graphDist o o' : ℝ)) * (1 + (T.graphDist x o : ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (T.graphDist o o'))
      (Nat.cast_nonneg (α := ℝ) (T.graphDist x o))]
  calc
    _ ≤ u * ((1 + (T.graphDist o o' : ℝ)) * (1 + (T.graphDist x o : ℝ))) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hu
    _ = _ := by rw [mul_pow]; ring

/-- Moving the anchor costs a polynomial of its graph distance, of degree 8r. -/
theorem jetLe_change_anchor (hu : 0 ≤ u) (h : T.JetLe r u o E f N) (o' : G)
    (hs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) :
    T.JetLe r u o' E f ((1 + (T.graphDist o o' : ℝ)) ^ (8 * r) * N) := by
  rw [pow_mul]
  have hK : 1 ≤ (1 + (T.graphDist o o' : ℝ)) ^ 8 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist o o')])
  exact jetLe_transport hu hK h hs (fun _ hq => hq)
    (fun x => jetLe_anchor_weight T u hu x o o')

end SigmaModel.Tools
