module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Proofs.Join.Cutoff.BoxShells
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Helpers for `CalCancelRemainder.proof` (P2:L4934–4938): radial normalization of a segment
of spins, and the coordinate path from the centre of a patch.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.CalCancelRemainder

open Compact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection outside the ball of radius `t` contracts to the sphere. -/
theorem mul_norm_normalize_sub_le (u v : E) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ ‖u‖)
    (hv : t ≤ ‖v‖) : t * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖u - v‖ := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  have hu0 : u ≠ 0 := norm_pos_iff.1 (ht'.trans_le hu)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (ht'.trans_le hv)
  have hA : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hB : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu0
  have h2 : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv0
  set c := ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫ with hc
  have hc1 : c ≤ 1 := by
    have h := real_inner_le_norm (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    rwa [h1, h2, one_mul] at h
  have huv : ⟪u, v⟫ = ‖u‖ * ‖v‖ * c := by
    rw [hc, real_inner_smul_left, real_inner_smul_right]
    field_simp
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real u v, h1, h2, ← hc, huv]
  have h3 : t ^ 2 ≤ ‖u‖ * ‖v‖ := by
    rw [sq]
    exact mul_le_mul hu hv ht (norm_nonneg _)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hc1)]

/-- The velocity of a normalized segment is tangent and at most `‖d‖ / ‖e + t • d‖`. -/
theorem exists_hasDerivAt_normalize (e d : E) (t : ℝ) (h0 : e + t • d ≠ 0) :
    ∃ v : E, HasDerivAt (fun s : ℝ => ‖e + s • d‖⁻¹ • (e + s • d)) v t ∧
      ⟪‖e + t • d‖⁻¹ • (e + t • d), v⟫ = 0 ∧ ‖v‖ ≤ ‖e + t • d‖⁻¹ * ‖d‖ := by
  have hγ : HasDerivAt (fun s : ℝ => e + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add e
  have hN : ‖e + t • d‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hc := ((hγ.differentiableAt.norm ℝ h0).fun_inv hN).hasDerivAt
  have hh := hc.fun_smul hγ
  set c := deriv (fun s : ℝ => ‖e + s • d‖⁻¹) t
  set v := ‖e + t • d‖⁻¹ • d + c • (e + t • d) with hv
  have htan : ⟪‖e + t • d‖⁻¹ • (e + t • d), v⟫ = 0 := by
    have hone : (fun s : ℝ => ‖‖e + s • d‖⁻¹ • (e + s • d)‖ ^ 2) =ᶠ[nhds t]
        fun _ => (1 : ℝ) := by
      filter_upwards [hγ.continuousAt.eventually_ne h0] with s hs
      have h : ‖‖e + s • d‖⁻¹ • (e + s • d)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hs
      rw [h, one_pow]
    have h := hh.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hone)
    linarith
  refine ⟨v, hh, htan, ?_⟩
  have hγv : ⟪e + t • d, v⟫ = 0 := by
    rw [real_inner_smul_left] at htan
    exact (mul_eq_zero.1 htan).resolve_left (inv_ne_zero hN)
  have hsq : ‖v‖ * ‖v‖ = ‖e + t • d‖⁻¹ * ⟪d, v⟫ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    nth_rw 1 [hv]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hγv, mul_zero, add_zero]
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h]
    positivity
  refine le_of_mul_le_mul_right ?_ h
  rw [hsq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (real_inner_le_norm d v) (by positivity)

/-- One of the two unit steps brings a nonzero residue closer to zero. -/
private theorem exists_step_natAbs_lt {R : ℕ} (a : ZMod R) (ha : a ≠ 0) :
    (a - 1).valMinAbs.natAbs < a.valMinAbs.natAbs ∨
      (a + 1).valMinAbs.natAbs < a.valMinAbs.natAbs := by
  have hk : a.valMinAbs ≠ 0 := fun h => ha ((ZMod.valMinAbs_eq_zero a).1 h)
  rcases lt_or_gt_of_ne hk with h | h
  · right
    have hle := CompactFold.natAbs_valMinAbs_intCast_le (R := R) (a.valMinAbs + 1)
    rw [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs] at hle
    omega
  · left
    have hle := CompactFold.natAbs_valMinAbs_intCast_le (R := R) (a.valMinAbs - 1)
    rw [Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs] at hle
    omega

variable {n R : ℕ}

/-- A site of a patch other than the centre has a neighbour in the patch nearer the centre. -/
private theorem exists_neighbour {V : Config (Site R R) n} {x z : Site R R} {m : ℕ} {δ : ℝ}
    (hV : ∀ e : Bond R, e.1 ∈ ball x m → e.tip ∈ ball x m → chord V e ≤ δ)
    (hz : z ∈ ball x m) (hzx : z ≠ x) :
    ∃ z' ∈ ball x m, siteDist z' x < siteDist z x ∧ ‖(V z : Amb n) - V z'‖ ≤ δ := by
  have hz' := (JoinCutoff.mem_ball_iff x z m).1 hz
  rw [joinRadius, max_le_iff] at hz'
  have key : ∀ i : Fin 2, ∀ w : Site R R, (w + step R R i = z ∨ z + step R R i = w) →
      (w.1 - x.1).valMinAbs.natAbs ≤ (z.1 - x.1).valMinAbs.natAbs →
      (w.2 - x.2).valMinAbs.natAbs ≤ (z.2 - x.2).valMinAbs.natAbs →
      siteDist w x < siteDist z x →
      ∃ z' ∈ ball x m, siteDist z' x < siteDist z x ∧ ‖(V z : Amb n) - V z'‖ ≤ δ := by
    intro i w hw h1 h2 hlt
    have hwm : w ∈ ball x m := by
      rw [JoinCutoff.mem_ball_iff, joinRadius, max_le_iff]
      exact ⟨h1.trans hz'.1, h2.trans hz'.2⟩
    refine ⟨w, hwm, hlt, ?_⟩
    rcases hw with hw | hw
    · have he : Bond.tip ((w, i) : Bond R) = z := hw
      have h := hV (w, i) hwm (he ▸ hz)
      rwa [chord, he, norm_sub_rev] at h
    · have he : Bond.tip ((z, i) : Bond R) = w := hw
      have h := hV (z, i) hz (he ▸ hwm)
      rwa [chord, he] at h
  have hne : z.1 - x.1 ≠ 0 ∨ z.2 - x.2 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not, sub_eq_zero, sub_eq_zero] at h
    exact hzx (Prod.ext h.1 h.2)
  rcases hne with h | h
  · rcases exists_step_natAbs_lt _ h with hlt | hlt
    · have e : (z.1 - 1) - x.1 = z.1 - x.1 - 1 := by ring
      refine key 0 (z.1 - 1, z.2) (Or.inl (by ext <;> simp [step])) ?_ le_rfl ?_
      · exact e ▸ hlt.le
      · simp only [siteDist, e]
        omega
    · have e : (z.1 + 1) - x.1 = z.1 - x.1 + 1 := by ring
      refine key 0 (z.1 + 1, z.2) (Or.inr (by ext <;> simp [step])) ?_ le_rfl ?_
      · exact e ▸ hlt.le
      · simp only [siteDist, e]
        omega
  · rcases exists_step_natAbs_lt _ h with hlt | hlt
    · have e : (z.2 - 1) - x.2 = z.2 - x.2 - 1 := by ring
      refine key 1 (z.1, z.2 - 1) (Or.inl (by ext <;> simp [step])) le_rfl ?_ ?_
      · exact e ▸ hlt.le
      · simp only [siteDist, e]
        omega
    · have e : (z.2 + 1) - x.2 = z.2 - x.2 + 1 := by ring
      refine key 1 (z.1, z.2 + 1) (Or.inr (by ext <;> simp [step])) le_rfl ?_ ?_
      · exact e ▸ hlt.le
      · simp only [siteDist, e]
        omega

/-- Bond chords inside a coordinate patch control the chord to its centre, linearly in
the graph distance. -/
theorem norm_sub_centre_le {V : Config (Site R R) n} {x z : Site R R} {m : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hV : ∀ e : Bond R, e.1 ∈ ball x m → e.tip ∈ ball x m → chord V e ≤ δ)
    (hz : z ∈ ball x m) : ‖(V z : Amb n) - V x‖ ≤ δ * siteDist z x := by
  induction h : siteDist z x using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    subst h
    by_cases hzx : z = x
    · subst hzx
      simp only [sub_self, norm_zero]
      positivity
    obtain ⟨z', hz', hlt, hstep⟩ := exists_neighbour hV hz hzx
    have h := ih _ hlt hz' rfl
    have hd : (siteDist z' x : ℝ) + 1 ≤ siteDist z x := by exact_mod_cast hlt
    calc ‖(V z : Amb n) - V x‖
        ≤ ‖(V z : Amb n) - V z'‖ + ‖(V z' : Amb n) - V x‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ δ + δ * siteDist z' x := add_le_add hstep h
      _ = δ * (siteDist z' x + 1) := by ring
      _ ≤ δ * siteDist z x := mul_le_mul_of_nonneg_left hd hδ

end SigmaModel.CalCancelRemainder
