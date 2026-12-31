module

public import SigmaModel.Defs.Obs.Class

/-! Zeroth configuration jet estimate (L1074–L1078, L1648). -/

public section

namespace SigmaModel

/-- The zeroth derivative of a configuration jet bounds the value on its short graph. -/
theorem Periods.JetLe.norm_le_of_chords {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    {G : Type} [AddCommGroup G] {T : Periods G} {u N : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    (h : T.JetLe r u o E f N) (hu : 0 ≤ u) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) : ‖f q‖ ≤ N := by
  obtain ⟨a, ha, hb⟩ := h
  have hA (m : ℕ) (j : Fin m) (x : G) (v : Amb n) :
      ‖Matrix.toEuclideanLin (((0 : Fin m → G → Skew n) j x :
        Skew n) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  have hnon (m : ℕ) (hm : m ∈ Finset.range (r + 1)) : 0 ≤ a m :=
    (norm_nonneg _).trans (hb m (by simpa using hm) q hq 0 (hA m))
  have hz := hb 0 (Nat.zero_le _) q hq 0 (hA 0)
  rw [iteratedFDeriv_zero_apply] at hz
  have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 q = q := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  change ‖f (rotateSpins (0 : Fin 0 → G → Skew n) 0 q)‖ ≤ a 0 at hz
  rw [hrot] at hz
  exact hz.trans ((Finset.single_le_sum hnon (by simp)).trans ha)

/-- Value bound on the closed short-bond domain of the mask. -/
theorem Periods.JetLe.norm_le_of_short {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    {G : Type} [AddCommGroup G] {T : Periods G} {u N : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    (h : T.JetLe r u o E f N) (hu : 0 < u) (q : Config G n)
    (hq : T.Short u E q) : ‖f q‖ ≤ N :=
  h.norm_le_of_chords hu.le q (fun e he => (hq e he).trans_lt (by linarith))

end SigmaModel
