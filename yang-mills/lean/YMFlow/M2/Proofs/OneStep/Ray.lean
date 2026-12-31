module

public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import Mathlib.Analysis.Calculus.Taylor

/-!
# p.onestep, Taylor's formula for a derivative of order `l` along a ray

For a function `f` on a normed space, vectors `h_1, …, h_l` and `b`, the function `σ ↦ D^lf(σb)[h]` has the derivatives
`D^{l+k}f(σb)[h, b, …, b]` (`hasDerivAt_rayD`), so Taylor's formula at `σ = 0` gives `D^lf(sb)[h]` up to
`s^n K ‖b‖^n Π‖h_i‖` (`taylor_rayD`), with `K` a bound of `D^{l+n}f` on the ray. This is the Taylor expansion of the terms
of the actions in Steps 1 and 3 of the proof of p.onestep (09:471, 09:495).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open Set
open scoped Nat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slots `h_1, …, h_l, b, …, b` of a derivative of order `d`. -/
@[expose] def raySlots {l : ℕ} (h : Fin l → E) (b : E) (d : ℕ) (i : Fin d) : E :=
  if hi : (i : ℕ) < l then h ⟨i, hi⟩ else b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem raySlots_self {l : ℕ} (h : Fin l → E) (b : E) : raySlots h b l = h := by
  funext i
  simp [raySlots]

omit [NormedSpace ℝ E] in
theorem prod_norm_raySlots {l : ℕ} (h : Fin l → E) (b : E) (k : ℕ) :
    ∏ i, ‖raySlots h b (l + k) i‖ = (∏ i, ‖h i‖) * ‖b‖ ^ k := by
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp [raySlots]
  · simp [raySlots]

/-- The derivative of `σ ↦ D^df(σb)[h, b, …, b]` is `D^{d+1}f(σb)[h, b, …, b]`, for `l ≤ d`. -/
theorem hasDerivAt_rayD {f : E → ℝ} {b : E} {σ : ℝ} {l d : ℕ} (hld : l ≤ d) (h : Fin l → E)
    (hf : ContDiffAt ℝ (d + 1 : ℕ) f (σ • b)) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ d f (t • b) (raySlots h b d))
      (iteratedFDeriv ℝ (d + 1) f (σ • b) (raySlots h b (d + 1))) σ := by
  have h1 := YMFlow.Lib.Taylor.hasDerivAt_iteratedFDeriv_line (by exact_mod_cast hf) (raySlots h b d)
  have h2 : (Fin.cons b (raySlots h b d) : Fin (d + 1) → E) = raySlots h b (d + 1) ∘ (finRotate (d + 1)).symm := by
    rw [Equiv.eq_comp_symm]
    funext i
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last]
      simp [raySlots, not_lt.2 hld]
    · have : finRotate (d + 1) j.castSucc = j.succ := by
        rw [finRotate_apply, Fin.coeSucc_eq_succ]
      rw [this, Fin.cons_succ]
      simp [raySlots]
  rw [h2, YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm (d + 1) f _ hf] at h1
  exact h1

/-- **Taylor's formula for `D^lf` along a ray**, with the remainder bounded by `D^{l+n}f` on the ray. -/
theorem taylor_rayD {f : E → ℝ} {b : E} {l : ℕ} (h : Fin l → E) :
    ∀ (n d : ℕ), l ≤ d → ∀ {s K : ℝ}, 0 ≤ s →
      (∀ σ ∈ Icc (0 : ℝ) s, ContDiffAt ℝ (d + n : ℕ) f (σ • b)) →
      (∀ σ ∈ Icc (0 : ℝ) s, |iteratedFDeriv ℝ (d + n) f (σ • b) (raySlots h b (d + n))| ≤ K) →
      |iteratedFDeriv ℝ d f (s • b) (raySlots h b d) - ∑ k ∈ Finset.range n,
        s ^ k / k ! * iteratedFDeriv ℝ (d + k) f 0 (raySlots h b (d + k))| ≤ s ^ n * K := by
  intro n d hld s K hs hf hK
  have hI : ∀ σ ∈ Icc (0 : ℝ) s, ∀ k ≤ n, ContDiffAt ℝ (d + k : ℕ) f (σ • b) := fun σ hσ k hk =>
    (hf σ hσ).of_le (by exact_mod_cast Nat.add_le_add_left hk d)
  set g : ℕ → ℝ → ℝ := fun k t => iteratedFDeriv ℝ (d + k) f (t • b) (raySlots h b (d + k)) with hg
  have hgd : ∀ k < n, ∀ σ ∈ Icc (0 : ℝ) s, HasDerivAt (g k) (g (k + 1) σ) σ := fun k hk σ hσ =>
    hasDerivAt_rayD (by omega) h (hI σ hσ (k + 1) (by omega))
  -- induction on the number of terms, by the mean value theorem
  have key : ∀ m, m ≤ n → ∀ σ ∈ Icc (0 : ℝ) s,
      |g (n - m) σ - ∑ k ∈ Finset.range m, σ ^ k / k ! * g (n - m + k) 0| ≤ σ ^ m * K := by
    intro m
    induction m with
    | zero =>
      intro _ σ hσ
      simpa using hK σ hσ
    | succ m ih =>
      intro hm σ hσ
      set p := n - (m + 1) with hp
      have hpm : n - m = p + 1 := by omega
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, hs⟩)
      set u : ℝ → ℝ := fun t => g p t - ∑ k ∈ Finset.range (m + 1), t ^ k / k ! * g (p + k) 0 with hu
      have hu0 : u 0 = 0 := by
        simp only [hu]
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
        simp
      have hud : ∀ t ∈ Icc (0 : ℝ) σ, HasDerivWithinAt u
          (g (p + 1) t - ∑ k ∈ Finset.range m, t ^ k / k ! * g (p + 1 + k) 0) (Icc 0 σ) t := by
        intro t ht
        have h1 := hgd p (by omega) t ⟨ht.1, ht.2.trans hσ.2⟩
        have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k / k ! * g (p + k) 0)
            (∑ k ∈ Finset.range m, t ^ k / k ! * g (p + 1 + k) 0) t := by
          have h3 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k / k ! * g (p + k) 0)
              (∑ k ∈ Finset.range (m + 1), (k * t ^ (k - 1)) / k ! * g (p + k) 0) t :=
            HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow k t).div_const _).mul_const _
          convert h3 using 1
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.factorial_succ, show p + (k + 1) = p + 1 + k by ring]
          push_cast
          have : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp
        exact (h1.sub h2).hasDerivWithinAt
      have hb : ∀ t ∈ Icc (0 : ℝ) σ,
          ‖g (p + 1) t - ∑ k ∈ Finset.range m, t ^ k / k ! * g (p + 1 + k) 0‖ ≤ σ ^ m * K := by
        intro t ht
        have := ih (by omega) t ⟨ht.1, ht.2.trans hσ.2⟩
        rw [hpm] at this
        exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 m) hK0)
      have := (convex_Icc (0 : ℝ) σ).norm_image_sub_le_of_norm_hasDerivWithin_le hud hb
        (left_mem_Icc.2 hσ.1) (right_mem_Icc.2 hσ.1)
      rw [hu0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hσ.1] at this
      refine this.trans_eq ?_
      ring
  have := key n le_rfl s ⟨hs, le_rfl⟩
  simp only [Nat.sub_self, zero_add] at this
  simpa [hg] using this

end YMFlow.M2.Proofs.OneStep
