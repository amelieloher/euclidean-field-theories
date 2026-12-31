module

public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! Calculus for rotation jet budgets (paper L1074–L1078), including monotonicity,
constants, and value bounds. Use these to transport budgets between test regions
and to read bounds on short configurations; the value proof reuses LogSmooth.jet_value. -/

public section

namespace SigmaModel.Tools

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {N M : ℝ} {f : Config G n → 𝕜}

/-- Increase the jet budget. -/
theorem jetLe_mono (h : T.JetLe r u o E f N) (hNM : N ≤ M) :
    T.JetLe r u o E f M := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, ha.trans hNM, hb⟩

/-- The zero function has zero jet budget. -/
theorem jetLe_zero : T.JetLe r u o E (fun _ : Config G n => (0 : 𝕜)) 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro m hm q hq A hA
  simp

/-- A constant function has budget given by its norm. -/
theorem jetLe_const (c : 𝕜) : T.JetLe r u o E (fun _ : Config G n => c) ‖c‖ := by
  classical
  refine ⟨fun m => if m = 0 then ‖c‖ else 0, ?_, ?_⟩
  · simp
  · intro m hm q hq A hA
    cases m with
    | zero => simp [iteratedFDeriv_zero_apply]
    | succ m => simp [iteratedFDeriv_succ_const]

/-- Restrict the configurations and the allowed rotation generators. -/
theorem jetLe_restrict {u' : ℝ} {o' : G} {E' : Finset (EdgeOf G)}
    (h : T.JetLe r u o E f N)
    (hq : ∀ q : Config G n, (∀ e ∈ E', ‖T.diff q e‖ < 4 * u') →
      ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (hw : ∀ x, u' * (1 + (T.graphDist x o' : ℝ)) ^ 8 ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8) :
    T.JetLe r u' o' E' f N := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨a, ha, fun m hm q hq' A hA => hb m hm q (hq q hq') A ?_⟩
  intro j x v
  exact (hA j x v).trans (mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _))

/-- Enlarging the edge set restricts the configurations tested. -/
theorem jetLe_mono_set {E' : Finset (EdgeOf G)} (h : T.JetLe r u o E f N)
    (he : E ⊆ E') : T.JetLe r u o E' f N :=
  jetLe_restrict h (fun _ hq e he' => hq e (he he')) (fun _ => le_rfl)

/-- Decreasing the scale restricts both configurations and rotations. -/
theorem jetLe_mono_scale {u' : ℝ} (h : T.JetLe r u o E f N) (hu : u' ≤ u) :
    T.JetLe r u' o E f N :=
  jetLe_restrict h (fun _ hq e he => (hq e he).trans_le (by linarith))
    (fun x => mul_le_mul_of_nonneg_right hu (by positivity))

/-- Every coefficient in a jet budget is nonnegative when a test configuration exists. -/
theorem jetLe_coeff_nonneg (hu : 0 ≤ u) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) :
    ∀ (a : ℕ → ℝ), (∀ m ≤ r, ∀ p : Config G n,
      (∀ e ∈ E, ‖T.diff p e‖ < 4 * u) → ∀ A : Fin m → G → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
      ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z p)) 0
        (fun j => Pi.single j 1)‖ ≤ a m) → ∀ m ≤ r, 0 ≤ a m := by
  intro a ha m hm
  refine (norm_nonneg _).trans (ha m hm q hq (fun _ _ => 0) ?_)
  intro j x v
  simp
  positivity

/-- Reduce the derivative order, at nonnegative scale. -/
theorem jetLe_mono_order {r' : ℕ} (h : T.JetLe r u o E f N) (hr : r' ≤ r)
    (hu : 0 ≤ u) : T.JetLe r' u o E f N := by
  classical
  obtain ⟨a, ha, hb⟩ := h
  by_cases hex : ∃ q : Config G n, ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
  · obtain ⟨q, hq⟩ := hex
    refine ⟨a, ?_, fun m hm => hb m (hm.trans hr)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hr))
      (fun m hm _ => jetLe_coeff_nonneg hu q hq a hb m (by simpa using hm))).trans ha
  · refine ⟨fun m => if m = 0 then N else 0, by simp, ?_⟩
    intro m hm q hq
    exact (hex ⟨q, hq⟩).elim

/-- Read a value bound on the open jet test region. -/
theorem jetLe_value (h : T.JetLe r u o E f N) (hu : 0 < u) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) : ‖f q‖ ≤ N :=
  LogSmooth.jet_value h hu q hq

/-- Read an absolute value bound on configurations whose bonds are short. -/
theorem jetLe_abs_le {f : Config G n → ℝ} (h : T.JetLe r u o E f N)
    (hu : 0 < u) {q : Config G n} (hq : T.Short u E q) : |f q| ≤ N := by
  simpa [Real.norm_eq_abs] using jetLe_value h hu q
    (fun e he => (hq e he).trans_lt (by linarith))

end SigmaModel.Tools
