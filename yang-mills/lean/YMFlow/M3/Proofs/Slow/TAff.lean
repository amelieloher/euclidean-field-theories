module

public import YMFlow.M3.Proofs.Slow.QDer

/-!
# l.slow, helper: `T̄` on the fields which are affine in each direction

`(T̄A)_{(0,i)}` for `A_{(z,j)} = a_j + Σ_k z_k u_{kj}`: the cube `[-(b-1)/2, (b-1)/2]⁴` is symmetric and `Σ_{j<b} j = b(b-1)/2`;
the sums `Σ_f ψ(f) w_{f₂}` vanish (from `K.Tbar_grad` with the quadratic `φ(z) = z_j² v`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The field `A_{(z,j)} = a_j + Σ_k z_k u_{kj}`. -/
def dAff (a : Dir → Lie N) (u : Dir → Dir → Lie N) : Field ℤ (Lie N) := fun g =>
  a g.2 + ∑ k, ((g.1 k : ℤ) : ℝ) • u k g.2

theorem cube_sum_zero (b r : ℕ) (k : Dir) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), (((∑ m, c m) k : ℤ) : ℝ) = 0 := by
  set S := ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), (((∑ m, c m) k : ℤ) : ℝ)
  have h : S = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun c => -c) (fun c => -c) ?_ ?_ (fun c _ => neg_neg c) (fun c _ => neg_neg c) ?_
    · intro c hc
      simp only [Fintype.mem_piFinset, centredCube, Finset.mem_Icc, Pi.neg_apply] at hc ⊢
      intro m d
      have := hc m d
      constructor <;> omega
    · intro c hc
      simp only [Fintype.mem_piFinset, centredCube, Finset.mem_Icc, Pi.neg_apply] at hc ⊢
      intro m d
      have := hc m d
      constructor <;> omega
    · intro c _
      simp [Finset.sum_neg_distrib]
  linarith

theorem sum_range_cast (b : ℕ) : ∑ j ∈ Finset.range b, (j : ℝ) = (b : ℝ) * (b - 1) / 2 := by
  induction b with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem centredCube_card_ne (b : ℕ) (hb : 1 ≤ b) : ((centredCube b).card : ℝ) ≠ 0 := by
  have : (0 : Pt ℤ) ∈ centredCube b := by
    simp only [centredCube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
    intro _; constructor <;> omega
  exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'

theorem Tmap_dAff (b r : ℕ) (hb : 1 ≤ b) (i : Dir) (a : Dir → Lie N) (u : Dir → Dir → Lie N) :
    Tmap b r (dAff a u) ((0 : Pt ℤ), i) = (b : ℝ) • a i + ((b : ℝ) * (b - 1) / 2) • u i i := by
  have hpt : ∀ (c : Fin r → Pt ℤ) (j : ℕ), dAff a u (coarseZ b ((0 : Pt ℤ), i).1 + ∑ k, c k + (j : ℤ) • unit i, i) =
      (a i + (j : ℝ) • u i i) + ∑ k, (((∑ m, c m) k : ℤ) : ℝ) • u k i := by
    intro c j
    simp only [dAff, coarseZ, Pi.add_apply, Pi.smul_apply, unit, Pi.single_apply, Finset.sum_apply]
    simp only [Pi.zero_apply, mul_zero, smul_eq_mul, mul_ite, mul_one, Int.cast_add, Int.cast_ite,
      Int.cast_natCast, Int.cast_zero, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, zero_add]
    abel
  simp only [Tmap, hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_smul,
    Finset.smul_sum]
  have hW : ∑ x ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ y,
      b • (((∑ k, x k) y : ℤ) : ℝ) • u y i = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by
      rw [← Finset.smul_sum, ← Finset.sum_smul, cube_sum_zero, zero_smul, smul_zero]
  rw [hW, add_zero, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_range_cast,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
    smul_smul, Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ (centredCube_card_ne b hb), one_pow, one_mul, smul_smul,
    ← mul_pow, inv_mul_cancel₀ (centredCube_card_ne b hb), one_pow, one_smul]

theorem dAff_shift_unit (b : ℕ) (i : Dir) (a : Dir → Lie N) (u : Dir → Dir → Lie N) (f : Link ℤ) :
    dAff a u (f.1 + coarseZ b (unit i), f.2) - dAff a u (f.1 + coarseZ b 0, f.2) = (b : ℝ) • u i f.2 := by
  unfold dAff
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have : ∀ k, (((f.1 + coarseZ b (unit i)) k : ℤ) : ℝ) • u k f.2 - (((f.1 + coarseZ b 0) k : ℤ) : ℝ) • u k f.2 =
      (if k = i then (b : ℝ) else 0) • u k f.2 := fun k => by
    rw [← sub_smul]
    congr 1
    simp only [coarseZ, unit, Pi.add_apply, Pi.zero_apply, Pi.single_apply, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    split_ifs <;> simp
  simp only [this, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem psi_dAff (b R : ℕ) (ψ : Link ℤ → ℝ) (i : Dir) (a : Dir → Lie N) (u : Dir → Dir → Lie N) :
    psiMap b R ψ (dAff a u) (unit i) - psiMap b R ψ (dAff a u) 0 =
      (b : ℝ) • ∑ f ∈ ballLinks (R * b), ψ f • u i f.2 := by
  simp only [psiMap, ← Finset.sum_sub_distrib, Finset.smul_sum, ← smul_sub, dAff_shift_unit]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_comm (ψ f) (b : ℝ) (u i f.2)]

theorem TL_dAff (K : Construction N ε) (i : Dir) (a : Dir → Lie N) (u : Dir → Dir → Lie N) :
    TL K i (dAff a u) = (K.b : ℝ) • a i + ((K.b : ℝ) * (K.b - 1) / 2) • u i i +
      (K.b : ℝ) • ∑ f ∈ ballLinks (K.R₀ * K.b), K.ψ f • u i f.2 := by
  rw [TL_apply, Tbar, Tmap_dAff _ _ (by linarith [K.three_le_b]), ← psi_dAff K.b K.R₀ K.ψ i a u]
  simp [Link.tgt]

/-- The quadratic `φ(z) = z_j² v`. -/
def quadPhi (j : Dir) (v : Lie N) : Pt ℤ → Lie N := fun z => (((z j : ℤ) : ℝ) ^ 2) • v

theorem grad_quadPhi (j : Dir) (v : Lie N) :
    grad (quadPhi j v) = dAff (fun j' => if j' = j then v else 0)
      (fun k j' => if j' = j then (if k = j then (2 : ℝ) • v else 0) else 0) := by
  funext g
  simp only [grad, quadPhi, dAff, Link.tgt, unit, Pi.add_apply, Pi.single_apply]
  by_cases h : g.2 = j
  · subst h
    simp only [if_true, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    push_cast
    module
  · have h' : j ≠ g.2 := fun e => h e.symm
    simp [h, h']

/-- **`Σ_f ψ(f) w_{f₂} = 0`.** -/
theorem psi_sum_zero (K : Construction N ε) (w : Dir → Lie N) :
    ∑ f ∈ ballLinks (K.R₀ * K.b), K.ψ f • w f.2 = 0 := by
  have hb : (K.b : ℝ) ≠ 0 := by have := K.three_le_b; positivity
  have hj : ∀ j v, ∑ f ∈ ballLinks (K.R₀ * K.b), K.ψ f • (if f.2 = j then v else (0 : Lie N)) = 0 := by
    intro j v
    have h1 := congrFun (K.Tbar_grad (quadPhi j v)) ((0 : Pt ℤ), j)
    rw [← TL_apply, grad_quadPhi, TL_dAff] at h1
    simp only [grad, quadPhi, Link.tgt, coarseZ, unit, Pi.add_apply, Pi.single_apply, if_true, Pi.zero_apply,
      mul_zero, zero_add, mul_one, Int.cast_zero, Int.cast_natCast] at h1
    have e2 : ∀ f : Link ℤ, K.ψ f • (if f.2 = j then (2 : ℝ) • v else 0) =
        (2 : ℝ) • (K.ψ f • if f.2 = j then v else 0) := fun f => by split_ifs <;> simp [smul_comm (K.ψ f)]
    simp only [e2, ← Finset.smul_sum] at h1
    set S := ∑ f ∈ ballLinks (K.R₀ * K.b), K.ψ f • (if f.2 = j then v else (0 : Lie N))
    have h2 : ((2 : ℝ) * K.b) • S = 0 := by linear_combination (norm := module) h1
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hb)
    · exact h
  have e : ∀ f : Link ℤ, K.ψ f • w f.2 = ∑ j, K.ψ f • (if f.2 = j then w j else 0) := fun f => by
    simp [Finset.sum_ite_eq]
  simp only [e]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hj j (w j)

end YMFlow.M3.Proofs.Slow
