module

public import YMFlow.M1.Proofs.Symbols.Wave
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# (e.alias) and the projection identity
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

/-! ## The projection identity -/

theorem That_mulVec_hvec (b r j : ℕ) (k : Dir → ℝ) :
    That b r j (realK k) *ᵥ hvec k = whatJ b r j (realK k) • hvec (((b : ℝ) ^ j) • k) := by
  funext i
  rw [That_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, hvec, realK]
  have h := pathSum_mul_sub (b ^ j) (k i : ℂ)
  rw [mul_assoc, h]
  congr 2
  push_cast
  simp [mul_assoc]

theorem proj_identity (b r j : ℕ) (k : Dir → ℝ) :
    piK (((b : ℝ) ^ j) • k) * That b r j (realK k) * piK k =
      piK (((b : ℝ) ^ j) • k) * That b r j (realK k) := by
  have h0 : (piK (((b : ℝ) ^ j) • k) * That b r j (realK k)) *ᵥ hvec k = 0 := by
    rw [← mulVec_mulVec, That_mulVec_hvec, mulVec_smul]
    unfold piK
    rw [Lib.Torus.piOf_mulVec_self, smul_zero]
  have e : piK k = 1 - projOf (hvec k) := rfl
  rw [e, Matrix.mul_sub, Matrix.mul_one, mul_projOf, h0]
  simp

/-! ## (e.alias) -/

theorem norm_That_diag (b r j : ℕ) (hb : Odd b) (κ : Dir → ℝ) (i : Dir) :
    ‖That b r j (realK κ) i i‖ = ((b : ℝ) ^ j) * ‖dirichletAvg (b ^ j) (κ i : ℂ)‖ *
      ∏ α, ‖dirichletAvg (b ^ j) (κ α : ℂ)‖ ^ r := by
  have hbj : Odd (b ^ j) := hb.pow
  rw [That_diag, norm_mul, whatJ, norm_prod]
  have : ‖Lib.Torus.pathSum (b ^ j) (realK κ i)‖ = ((b : ℝ) ^ j) * ‖dirichletAvg (b ^ j) (κ i : ℂ)‖ := by
    have h := norm_dirichletAvg hbj (κ i)
    have hpos : ((b ^ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hbj.pos.ne'
    rw [realK]
    rw [h]
    push_cast
    push_cast at hpos
    field_simp
  rw [this]
  simp only [norm_pow, realK]
  ring

theorem That_offdiag (b r j : ℕ) (κ : Dir → ℝ) {i i' : Dir} (h : i ≠ i') :
    That b r j (realK κ) i i' = 0 := by
  simp [That, Matrix.diagonal_apply_ne _ h]

theorem dirichlet_alias {ℓ : ℕ} (hℓ : Odd ℓ) {u y : ℝ} {z : ℤ} (hy : |y| ≤ Real.pi)
    (hu : |u| ≤ Real.pi) (h : (ℓ : ℝ) * u = y + 2 * Real.pi * z) :
    ‖dirichletAvg ℓ (u : ℂ)‖ ≤ 2 / (1 + |(z : ℝ)|) := by
  have hz0 : 0 ≤ |(z : ℝ)| := abs_nonneg _
  have hπ := Real.pi_pos
  by_cases hz : z = 0
  · subst hz
    have := norm_dirichletAvg_le_one hℓ u
    have h2 : (1 : ℝ) ≤ 2 / (1 + |((0 : ℤ) : ℝ)|) := by simp
    linarith
  · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      have h' : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h'
    have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
    have habs : Real.pi * (2 * |(z : ℝ)| - 1) ≤ |(ℓ : ℝ) * u| := by
      have h1 : |2 * Real.pi * (z : ℝ)| = 2 * Real.pi * |(z : ℝ)| := by
        rw [abs_mul, abs_mul, abs_two, abs_of_pos hπ]
      have h2 : |2 * Real.pi * (z : ℝ)| ≤ |y + 2 * Real.pi * z| + |y| := by
        have := abs_sub (y + 2 * Real.pi * z) y
        calc _ = |(y + 2 * Real.pi * z) - y| := by ring_nf
          _ ≤ _ := this
      rw [h]
      linarith
    have hpos' : 0 < Real.pi * (2 * |(z : ℝ)| - 1) := mul_pos hπ (by linarith)
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at habs
      linarith
    have hd := norm_dirichletAvg_le hℓ hu hu0
    have hlu : (ℓ : ℝ) * |u| = |(ℓ : ℝ) * u| := by
      rw [abs_mul, Nat.abs_cast]
    rw [hlu] at hd
    refine hd.trans ?_
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos' habs) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ |(z : ℝ)| from hz1) hπ.le]

theorem alias_entry_le (b r j : ℕ) (hb : Odd b) (k : Dir → ℝ) (hk : k ∈ kbox) (z : Pt ℤ)
    (hz : fineMom b j k z ∈ kbox) (i : Dir) :
    ‖That b r j (realK (fineMom b j k z)) i i‖ ≤
      2 ^ (4 * r) * (b : ℝ) ^ j * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < ((b ^ j : ℕ) : ℝ) := by exact_mod_cast hbj.pos
  have hk' : ∀ α, |k α| ≤ Real.pi := fun α => abs_le.2 ⟨(hk.1 α), (hk.2 α)⟩
  have hz' : ∀ α, |fineMom b j k z α| ≤ Real.pi := fun α => abs_le.2 ⟨hz.1 α, hz.2 α⟩
  have hcoord : ∀ α, ‖dirichletAvg (b ^ j) (fineMom b j k z α : ℂ)‖ ≤ 2 / (1 + |((z α : ℤ) : ℝ)|) := by
    intro α
    refine dirichlet_alias hbj (hk' α) (hz' α) (z := z α) ?_
    unfold fineMom
    field_simp
  rw [norm_That_diag b r j hb]
  have h1 := norm_dirichletAvg_le_one hbj (fineMom b j k z i)
  have hprod : ∏ α, ‖dirichletAvg (b ^ j) (fineMom b j k z α : ℂ)‖ ^ r ≤
      ∏ α : Dir, (2 / (1 + |((z α : ℤ) : ℝ)|)) ^ r := by
    refine Finset.prod_le_prod (fun α _ => by positivity) fun α _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoord α) r
  have e : ∏ α : Dir, (2 / (1 + |((z α : ℤ) : ℝ)|)) ^ r =
      2 ^ (4 * r) * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r := by
    have : ∀ α : Dir, (2 / (1 + |((z α : ℤ) : ℝ)|)) ^ r =
        2 ^ r * ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r := by
      intro α
      rw [div_eq_mul_inv, mul_pow]
    rw [Finset.prod_congr rfl fun α _ => this α, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, mul_comm 4 r, pow_mul]
    simp
  rw [e] at hprod
  have hnn : 0 ≤ (b : ℝ) ^ j := by positivity
  calc _ ≤ ((b : ℝ) ^ j) * 1 * (2 ^ (4 * r) * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r) := by
        gcongr
    _ = _ := by ring

theorem alias_norm_lower (b j : ℕ) (hb : Odd b) (k : Dir → ℝ) (hk : k ∈ kbox) (z : Pt ℤ) :
    Real.pi * Real.sqrt (Analytic.zsq z) / (b : ℝ) ^ j ≤ kEuc (fineMom b j k z) := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by exact_mod_cast hbj.pos
  have hπ := Real.pi_pos
  have hcoord : ∀ α, (Real.pi * ((z α : ℤ) : ℝ) / (b : ℝ) ^ j) ^ 2 ≤ fineMom b j k z α ^ 2 := by
    intro α
    have hkα : |k α| ≤ Real.pi := abs_le.2 ⟨(hk.1 α), (hk.2 α)⟩
    have h1 : Real.pi * |((z α : ℤ) : ℝ)| ≤ |k α + 2 * Real.pi * ((z α : ℤ) : ℝ)| := by
      by_cases hz : z α = 0
      · simp [hz]
      · have hz1 : (1 : ℝ) ≤ |((z α : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |z α| := Int.one_le_abs hz
          have h' : ((1 : ℤ) : ℝ) ≤ ((|z α| : ℤ) : ℝ) := by exact_mod_cast this
          simpa using h'
        have h1 : |2 * Real.pi * ((z α : ℤ) : ℝ)| = 2 * Real.pi * |((z α : ℤ) : ℝ)| := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hπ]
        have h2 : |2 * Real.pi * ((z α : ℤ) : ℝ)| ≤ |k α + 2 * Real.pi * ((z α : ℤ) : ℝ)| + |k α| := by
          have := abs_sub (k α + 2 * Real.pi * ((z α : ℤ) : ℝ)) (k α)
          calc _ = |(k α + 2 * Real.pi * ((z α : ℤ) : ℝ)) - k α| := by ring_nf
            _ ≤ _ := this
        nlinarith
    have h2 : |Real.pi * ((z α : ℤ) : ℝ) / (b : ℝ) ^ j| ≤ |fineMom b j k z α| := by
      unfold fineMom
      push_cast
      rw [abs_div, abs_div, abs_of_pos hLpos, abs_mul, abs_of_pos hπ]
      exact div_le_div_of_nonneg_right h1 hLpos.le
    exact sq_le_sq.2 (by simpa using h2)
  unfold kEuc
  have hs : (Real.pi / (b : ℝ) ^ j) ^ 2 * Analytic.zsq z ≤ ∑ i, fineMom b j k z i ^ 2 := by
    unfold Analytic.zsq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    calc _ = (Real.pi * ((z α : ℤ) : ℝ) / (b : ℝ) ^ j) ^ 2 := by ring
      _ ≤ _ := hcoord α
  calc Real.pi * Real.sqrt (Analytic.zsq z) / (b : ℝ) ^ j
      = Real.sqrt ((Real.pi / (b : ℝ) ^ j) ^ 2 * Analytic.zsq z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
    _ ≤ _ := Real.sqrt_le_sqrt hs

theorem alias_zero_lower (b r j : ℕ) (hb : Odd b) (k : Dir → ℝ) (hk : k ∈ kbox) (i : Dir) :
    (2 / Real.pi) ^ (4 * r + 1) * (b : ℝ) ^ j ≤ ‖That b r j (realK (fineMom b j k 0)) i i‖ := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < ((b ^ j : ℕ) : ℝ) := by exact_mod_cast hbj.pos
  have hπ := Real.pi_pos
  have hcoord : ∀ α, 2 / Real.pi ≤ ‖dirichletAvg (b ^ j) (fineMom b j k 0 α : ℂ)‖ := by
    intro α
    refine two_div_pi_le_norm_dirichletAvg hbj ?_
    have hkα : |k α| ≤ Real.pi := abs_le.2 ⟨(hk.1 α), (hk.2 α)⟩
    unfold fineMom
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    rw [abs_div, abs_of_pos hLpos]
    exact div_le_div_of_nonneg_right hkα hLpos.le
  rw [norm_That_diag b r j hb]
  have hprod : (2 / Real.pi) ^ (4 * r) ≤
      ∏ α, ‖dirichletAvg (b ^ j) (fineMom b j k 0 α : ℂ)‖ ^ r := by
    have : (2 / Real.pi) ^ (4 * r) = ∏ α : Dir, (2 / Real.pi) ^ r := by
      rw [Finset.prod_const, Finset.card_univ, mul_comm 4 r, pow_mul]
      simp
    rw [this]
    exact Finset.prod_le_prod (fun α _ => by positivity) fun α _ =>
      pow_le_pow_left₀ (by positivity) (hcoord α) r
  have hLb : (b : ℝ) ^ j = ((b ^ j : ℕ) : ℝ) := by push_cast; rfl
  calc (2 / Real.pi) ^ (4 * r + 1) * (b : ℝ) ^ j
      = (b : ℝ) ^ j * (2 / Real.pi) * (2 / Real.pi) ^ (4 * r) := by ring
    _ ≤ _ := by
      rw [hLb] at *
      have h0 : 0 ≤ (2 / Real.pi) := by positivity
      gcongr
      · exact hcoord i

theorem alias_all (b r j : ℕ) (hb : Odd b) : YMFlow.Symbols.Alias b r j := by
  intro k hk
  refine ⟨fun z hz => ?_, fun z => alias_norm_lower b j hb k hk z, fun i =>
    alias_zero_lower b r j hb k hk i⟩
  refine Lib.Misc.mnorm_le (by positivity) fun i i' => ?_
  by_cases h : i = i'
  · subst h
    exact alias_entry_le b r j hb k hk z hz i
  · rw [That_offdiag b r j _ h]
    simp only [norm_zero]
    positivity

end YMFlow.M1.Symbols
