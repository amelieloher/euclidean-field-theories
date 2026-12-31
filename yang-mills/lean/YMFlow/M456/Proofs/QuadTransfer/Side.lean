module

public import YMFlow.M1.Defs.FlowData
public import YMFlow.Paper.Defs.S13
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# l.quadtransfer: the side of the torus

`L/ℓ_m = b^{n-m}L'`, and `β_m ≤ 2h_m + 3κ log b` wherever `U_m` is defined; so `L/ℓ_m` is at least exponentially
large in `β_m`, and `20R < L/ℓ_m` for `R ≤ β_m^{θ₀}` and `β_m` large (`exists_side`).
-/

@[expose] public section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow Filter

variable {N : ℕ} {ε : ℝ}

theorem kappa_pos (K : Construction N ε) : 0 < kappa N := by
  have h : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := K.two_le_N; omega)
  unfold kappa
  positivity

theorem log_b_pos (K : Construction N ε) : 0 < Real.log K.b :=
  Real.log_pos (by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega))

/-- `β_m ≤ 2h_m + 3κ log b`. -/
theorem beta_le {K : Construction N ε} (Fl : Flow K) : ∀ (m : ℕ) (_ : Fl.Def m),
    Fl.βs m ≤ 2 * hseq N K.b K.βstar Fl.n m + 3 * (kappa N * Real.log K.b)
  | 0, _ => by
    have h := Fl.hi
    have := mul_pos (kappa_pos K) (log_b_pos K)
    linarith
  | m + 1, hm => by
    have h1 := (hm.2 m (Nat.lt_succ_self m)).2
    have h2 := (le_abs_self _).trans (Fl.rough m hm)
    have hk := mul_pos (kappa_pos K) (log_b_pos K)
    have h3 := mul_le_mul_of_nonneg_right K.ε_le hk.le
    have e : hseq N K.b K.βstar Fl.n m =
        hseq N K.b K.βstar Fl.n (m + 1) + kappa N * Real.log K.b := by
      unfold hseq; push_cast; ring
    rw [e] at h1
    linarith

/-- `20R < L/ℓ_m` for `R ≤ β_m^{θ₀}` and `β_m ≥ C`. -/
theorem exists_side (K : Construction N ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Fl : Flow K) (m : ℕ) (_ : Fl.Def m),
    C ≤ Fl.βs m → ∀ R : ℕ, (R : ℝ) ≤ Fl.βs m ^ theta0 → 20 * R < ((Fl.side m : ℕ+) : ℕ) := by
  have hκ := kappa_pos K
  have hl := log_b_pos K
  set κ := kappa N
  set c := 2 * K.βstar + 3 * (κ * Real.log K.b) with hc
  have hT : Tendsto (fun β : ℝ => (β / (2 * κ)) ^ 1 * Real.exp (-(β / (2 * κ)))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const (by positivity))
  have hδ : 0 < Real.exp (-(c / (2 * κ))) / (40 * κ) := by positivity
  obtain ⟨C, hC⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds hδ))
  refine ⟨max C 1, le_max_right _ _, fun Fl m hm hβ R hR => ?_⟩
  have h1 := hC _ ((le_max_left _ _).trans hβ)
  have h1' : 1 ≤ Fl.βs m := (le_max_right _ _).trans hβ
  have hb := beta_le Fl m hm
  set β := Fl.βs m
  have hR' : (R : ℝ) ≤ β := hR.trans (by
    conv_rhs => rw [← Real.rpow_one β]
    exact Real.rpow_le_rpow_of_exponent_le h1' (by norm_num [theta0]))
  have hx : 20 * β < Real.exp ((β - c) / (2 * κ)) := by
    rw [pow_one, Real.exp_neg, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h1
    have e : Real.exp ((β - c) / (2 * κ)) = Real.exp (-(c / (2 * κ))) * Real.exp (β / (2 * κ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (β / (2 * κ)))
    have h3 : β * (Real.exp (β / (2 * κ)))⁻¹ / (2 * κ) * (40 * κ) * Real.exp (β / (2 * κ)) = 20 * β := by
      field_simp; ring
    linarith
  have hn : m ≤ Fl.n := hm.1
  have hexp : Real.exp ((β - c) / (2 * κ)) ≤ (K.b : ℝ) ^ (Fl.n - m) := by
    have hbpos : (0 : ℝ) < K.b := by exact_mod_cast K.b_pos
    rw [← Real.exp_log (pow_pos hbpos _), Real.log_pow, Real.exp_le_exp, div_le_iff₀ (by positivity),
      Nat.cast_sub hn]
    unfold hseq at hb
    rw [hc]
    nlinarith
  have hs : (K.b : ℝ) ^ (Fl.n - m) ≤ ((Fl.side m : ℕ+) : ℕ) := by
    have : K.b ^ (Fl.n - m) ≤ K.b ^ (Fl.n - m) * Fl.L' := Nat.le_mul_of_pos_right _ Fl.L'.pos
    exact_mod_cast this
  have : (20 * R : ℝ) < ((Fl.side m : ℕ+) : ℕ) := by linarith
  exact_mod_cast this

end YMFlow.M456.Proofs.QuadTransfer
