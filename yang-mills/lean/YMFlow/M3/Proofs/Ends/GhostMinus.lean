module

public import YMFlow.M3.Proofs.Ends.TadMinus

/-!
# l.ends, helper: the ghost terms of the joint space at `ϑ = 0` (Step 1, B:570)

`𝒩₋ = (𝒩_f, 0)` vanishes on the coarse links, and `𝒟_i(k,φ)`, `𝒟_{ij}(k,φ)` vanish unless the labels `i`, `j` lie on the link `k`. So
in both ghost terms of the joint functional all field labels are fine, the line `𝒢₋` enters through its fine block `𝒢_f`, and the
ghost terms are those of the fine lattice for `X/b²`, with the joint cell (the fine links of a coarse cell) and positions in coarse units
(`fineCellG`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-- `𝒟_{i_1⋯i_l}(k,φ) = 0` unless every `i_r` lies on the link of `k`. -/
theorem dker_off_r (b : ℕ) (hb : 0 < b) (X : Lie N) {m : ℕ} (is : Fin m → JLab N) (k : JLab N) (φ : GLab N) (r : Fin m)
    (h : (is r).1 ≠ k.1) (n : Fin 3) : jointDker b X is n k.1 φ.1 k.2 φ.2 = 0 := by
  have e := tT_jointDker hb X is k φ
  have e' : is = fun r => ((fun r => (is r).1) r, (fun r => (is r).2) r) := rfl
  rw [e'] at e
  have z := (tT_congr (g := fun _ => 0) (Eventually.of_forall fun t =>
    (gvf_joint hb X).off_link (fun r => (is r).1) (fun r => (is r).2) k φ t (r := r) h)).trans tT_zero
  exact congrFun (e.trans z) n

/-- `𝟙·M = M` for kernels. -/
theorem one_mul_apply {S S' : Type} [DecidableEq S] (M : TKer N S S') (n : Fin 3) (s : S) (s' : S') :
    ((TKer.one : TKer N S S).mul M) n s s' = M n s s' := by
  unfold TKer.mul TKer.one
  have e : ∀ a c : Fin 3, (∑' x, (if a = 0 ∧ s = x then (1 : LieEnd N) else 0) * M c x s') = if a = 0 then M c s s' else 0 := by
    intro a c
    by_cases ha : a = 0
    · rw [if_pos ha, tsum_eq_single s fun x hx => by rw [if_neg fun q => hx q.2.symm, zero_mul]]
      rw [if_pos ⟨ha, rfl⟩, one_mul]
    · rw [if_neg ha]
      exact (tsum_congr fun x => by rw [if_neg fun q => ha q.1, zero_mul]).trans tsum_zero
  simp only [e]
  fin_cases n <;> simp [Fin.sum_univ_three]

/-- `M·𝟙* = M` for kernels. -/
theorem mul_one_adj_apply {S S' : Type} [DecidableEq S'] (M : TKer N S S') (n : Fin 3) (s : S) (s' : S') :
    (M.mul (TKer.one : TKer N S' S').adj) n s s' = M n s s' := by
  unfold TKer.mul TKer.adj TKer.one
  have e : ∀ a c : Fin 3, (∑' x, M a s x * (if c = 0 ∧ s' = x then (1 : LieEnd N) else 0).transpose) =
      if c = 0 then M a s s' else 0 := by
    intro a c
    by_cases hc : c = 0
    · rw [if_pos hc, tsum_eq_single s' fun x hx => by rw [if_neg fun q => hx q.2.symm, Matrix.transpose_zero, mul_zero]]
      rw [if_pos ⟨hc, rfl⟩, Matrix.transpose_one, mul_one]
    · rw [if_neg hc]
      exact (tsum_congr fun x => by rw [if_neg fun q => hc q.1, Matrix.transpose_zero, mul_zero]).trans tsum_zero
  simp only [e]
  fin_cases n <;> simp [Fin.sum_univ_three]

variable {ε : ℝ} {K : Construction N ε} {X : Lie N}

variable {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

end YMFlow.M3.Proofs.Ends
