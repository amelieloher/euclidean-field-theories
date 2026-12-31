module

public import Phi44.Proofs.S7.Coercive.Blocks
import Mathlib.Tactic.Linarith

/-! # The column estimates from multiplier coercivity, paper lines 1008–1012. -/

open Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem isUnit_of_screened {c : ℝ} (hc : 0 < c)
    (A : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (hA : ∀ f, c * coerciveEnergy b f ≤ coerciveQ A f) : IsUnit A := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy => ?_
  have hzero : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have h := hA (x - y)
  rw [coerciveQ, hzero, dotProduct_zero] at h
  have he : coerciveEnergy b (x - y) ≤ 0 := nonpos_of_mul_nonpos_right h hc
  rw [coercive_energy_eq] at he
  have hm := coercive_laplacian_nonneg (x - y)
  have hmass : coerciveMass b (x - y) ≤ 0 := by linarith only [he, hm]
  have hb : (0 : ℝ) < b := by exact_mod_cast (NeZero.pos b)
  have hs : ∑ i, (x - y) i ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hmass (by positivity)
  have hterms := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ((x - y) i)).mp
    (hs.antisymm (sum_nonneg fun i _ => sq_nonneg _))
  funext i
  exact sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by decide)).mp (hterms i (mem_univ i)))

/-- The uniform upper bound for the energy of a weighted inverse column. -/
@[expose] public noncomputable def coerciveColumnEnergy (c H : ℝ) : ℝ :=
  2 * exp 1 ^ 2 * (1 + H) / c ^ 2

/-- A common constant for the squared, fourth-power and pointwise bounds at line 976. -/
@[expose] public noncomputable def coerciveColumnConst (c H : ℝ) : ℝ :=
  1 + coerciveColumnEnergy c H + (H * coerciveColumnEnergy c H) ^ 2

public theorem coerciveColumnConst_pos {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    0 < coerciveColumnConst c H := by unfold coerciveColumnConst coerciveColumnEnergy; positivity

public theorem coercive_columns (hb : Odd b) {c c₀ ζ H : ℝ}
    (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hH : 0 < H)
    (hSH : ∀ (f : TorusField (b * n)) (o : TorusSite (b * n)),
      sqrt (∑ x, f x ^ 4) + coerciveHardy o f ≤ H * coerciveEnergy b f)
    (S D : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (hco : ∀ ρ : TorusField (b * n), IsMultiplier b c₀ ζ ρ → ∀ f : TorusField (b * n),
      c * coerciveEnergy b f ≤ (fun x => ρ x * f x) ⬝ᵥ
        ((S + (blockAvg b n)ᵀ * blockAvg b n + D) *ᵥ fun x => f x / ρ x))
    (y : TorusSite n) :
    ∑ x, (exp (c₀ * torusDist x (scaleSite b y) / b) * columnMatrix b S D x y) ^ 2 ≤
        coerciveColumnConst c H * (b : ℝ) ^ 2 ∧
    ∑ x, (exp (c₀ * torusDist x (scaleSite b y) / b) * columnMatrix b S D x y) ^ 4 ≤
        coerciveColumnConst c H ∧
    ∀ x, (b : ℝ) ^ ζ * (exp (c₀ * torusDist x (scaleSite b y) / b) *
        |columnMatrix b S D x y|) ≤ coerciveColumnConst c H := by
  let A := S + (blockAvg b n)ᵀ * blockAvg b n + D
  have hb' : (0 : ℝ) < b := by exact_mod_cast (NeZero.pos b)
  have hunit : IsUnit A := by
    refine isUnit_of_screened hc A fun f => ?_
    have hmul : IsMultiplier b c₀ ζ (fun _ : TorusSite (b * n) => 1) := by
      refine ⟨fun _ => 0, 0, 0, ?_, le_rfl, hζ, ?_⟩
      · intro x x'
        simp only [sub_self, abs_zero]
        have := coercive_dist_nonneg x x'
        positivity
      · intro x
        rw [exp_zero, rpow_zero, one_mul]
    simpa only [coerciveQ, one_mul, div_one] using hco _ hmul f
  let v : TorusField (b * n) := fun x => columnMatrix b S D x y
  have hAv (x : TorusSite (b * n)) : (A *ᵥ v) x = blockAvg b n y x := by
    have h : A * columnMatrix b S D = (blockAvg b n)ᵀ := by
      change A * (A⁻¹ * (blockAvg b n)ᵀ) = _
      rw [← Matrix.mul_assoc, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hunit), Matrix.one_mul]
    simpa only [Matrix.mul_apply, transpose_apply, v, mulVec, dotProduct] using
      congrArg (fun M : Matrix (TorusSite (b * n)) (TorusSite n) ℝ => M x y) h
  let ψ : TorusField (b * n) := fun x => c₀ * torusDist x (scaleSite b y) / b
  let C := coerciveColumnConst c H
  let B := coerciveColumnEnergy c H
  have hB : 0 ≤ B := by dsimp [B, coerciveColumnEnergy]; positivity
  have hC : B ≤ C := by dsimp [C, coerciveColumnConst, B]; nlinarith only [sq_nonneg (H * coerciveColumnEnergy c H)]
  have hC4 : (H * B) ^ 2 ≤ C := by dsimp [C, coerciveColumnConst, B] at *; linarith only [hB]
  let g : TorusField (b * n) := fun x => exp (ψ x) * v x
  have weighted (o : TorusSite (b * n)) :
      let ρ (x : TorusSite (b * n)) := exp (ψ x) * coerciveBase b o x ^ ζ
      let f (x : TorusSite (b * n)) := ρ x * v x
      coerciveEnergy b f ≤ B ∧ (∑ x, f x ^ 4) ≤ (H * B) ^ 2 := by
    intro ρ f
    have hρ (x) : 0 < ρ x :=
      mul_pos (exp_pos _) (rpow_pos_of_pos (coercive_base_pos b o x) _)
    have hmul : IsMultiplier b c₀ ζ ρ := by
      refine ⟨ψ, ζ, o, ?_, hζ, le_rfl, fun _ => rfl⟩
      intro x x'
      have hi := coercive_dist_increment x x' (scaleSite b y)
      have he : ψ x - ψ x' = c₀ / b *
          (torusDist x (scaleSite b y) - torusDist x' (scaleSite b y)) := by dsimp [ψ]; ring
      rw [he, abs_mul, abs_of_nonneg (div_nonneg hc₀ hb'.le), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi hc₀) hb'.le
    have hsolve : ∀ x, f x / ρ x = v x := fun x => mul_div_cancel_left₀ (v x) (hρ x).ne'
    have htest := hco ρ hmul f
    simp only [hsolve] at htest
    have hload : (fun x => ρ x * f x) ⬝ᵥ (A *ᵥ v) =
        (blockAvg b n *ᵥ fun x => ρ x * f x) y := by
      simp only [dotProduct, hAv]
      rw [mulVec, dotProduct]
      exact sum_congr rfl fun x _ => mul_comm _ _
    change c * coerciveEnergy b f ≤ (fun x => ρ x * f x) ⬝ᵥ (A *ᵥ v) at htest
    rw [hload] at htest
    have hpoint (x : TorusSite (b * n)) (hx : inBlock b y x) :
        (ρ x * f x) ^ 2 ≤ exp 1 ^ 2 * (coerciveBase b o x * f x) ^ 2 := by
      have hψ : ψ x ≤ 1 := by
        change c₀ * torusDist x (scaleSite b y) / b ≤ 1
        rw [div_le_iff₀ hb', one_mul]
        exact (mul_le_mul_of_nonneg_left (coercive_block_radius y x hx) hc₀).trans
          (mul_le_of_le_one_left hb'.le hc₁)
      have hpower : coerciveBase b o x ^ ζ ≤ coerciveBase b o x := by
        exact (rpow_le_rpow_of_exponent_le (coercive_base_ge_one b o x) hζ₁).trans_eq (rpow_one _)
      have hle : ρ x ≤ exp 1 * coerciveBase b o x :=
        mul_le_mul (exp_le_exp.mpr hψ) hpower (rpow_nonneg (coercive_base_pos b o x).le _) (exp_nonneg _)
      have h := pow_le_pow_left₀ (hρ x).le hle 2
      simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg (f x))
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (coercive_energy_nonneg b f)) htest 2
    have hrow := coercive_block_row_sq hb y (fun x => ρ x * f x)
      (fun x => exp 1 ^ 2 * (coerciveBase b o x * f x) ^ 2) hpoint
    have hwhole : ((b : ℝ) ^ 2)⁻¹ * (∑ x ∈ univ.filter (inBlock b y),
        exp 1 ^ 2 * (coerciveBase b o x * f x) ^ 2) ≤
          exp 1 ^ 2 * (2 * (coerciveMass b f + coerciveHardy o f)) := by
      calc
        _ ≤ ((b : ℝ) ^ 2)⁻¹ * ∑ x, exp 1 ^ 2 * (coerciveBase b o x * f x) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
            (by positivity)
        _ ≤ _ := by
          rw [← mul_sum, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (coercive_base_mass o f) (sq_nonneg _)
    have hmass : coerciveMass b f ≤ coerciveEnergy b f := by
      rw [coercive_energy_eq]
      exact le_add_of_nonneg_left (coercive_laplacian_nonneg f)
    have hhardy : coerciveHardy o f ≤ H * coerciveEnergy b f :=
      (le_add_of_nonneg_left (sqrt_nonneg _)).trans (hSH f o)
    have hsqE : c ^ 2 * coerciveEnergy b f ^ 2 ≤ 2 * exp 1 ^ 2 * (1 + H) * coerciveEnergy b f := by
      have h := hsq.trans (hrow.trans hwhole)
      rw [mul_pow] at h
      have hh := mul_le_mul_of_nonneg_left (add_le_add hmass hhardy) (sq_nonneg (exp 1))
      linarith only [h, hh]
    have hE : coerciveEnergy b f ≤ B := by
      rcases (coercive_energy_nonneg b f).eq_or_lt with he | he
      · rw [← he]; exact hB
      · rw [show B = 2 * exp 1 ^ 2 * (1 + H) / c ^ 2 from rfl, le_div_iff₀ (by positivity)]
        apply le_of_mul_le_mul_right _ he
        exact hsqE.trans_eq (by ring) |>.trans' (le_of_eq (by ring))
    have hroot : sqrt (∑ x, f x ^ 4) ≤ H * B := by
      exact ((le_add_of_nonneg_right (coercive_hardy_nonneg o f)).trans (hSH f o)).trans
        (mul_le_mul_of_nonneg_left hE hH.le)
    have hfour := pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
    rw [sq_sqrt (sum_nonneg fun _ _ => by positivity)] at hfour
    exact ⟨hE, hfour⟩
  let o := scaleSite b y
  let F (o x : TorusSite (b * n)) := (exp (ψ x) * coerciveBase b o x ^ ζ) * v x
  have habs (o x) : |F o x| = coerciveBase b o x ^ ζ * |g x| := by
    have hp := rpow_nonneg (coercive_base_pos b o x).le ζ
    simp only [F, g, abs_mul, abs_of_nonneg (exp_nonneg _), abs_of_nonneg hp]
    ring
  have hdom (o x) : |g x| ≤ |F o x| := by
    rw [habs]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_rpow (coercive_base_ge_one b o x) hζ)
  have hmass : coerciveMass b (F o) ≤ B := by
    have hE := (weighted o).1
    change coerciveEnergy b (F o) ≤ B at hE
    rw [coercive_energy_eq] at hE
    exact (le_add_of_nonneg_left (coercive_laplacian_nonneg (F o))).trans hE
  refine ⟨?_, ?_, ?_⟩
  · change ∑ x, g x ^ 2 ≤ C * (b : ℝ) ^ 2
    have h : ∑ x, (F o x) ^ 2 ≤ B * (b : ℝ) ^ 2 := by
      rwa [coerciveMass, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hmass
    refine (sum_le_sum fun x _ => ?_).trans (h.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdom o x) 2
  · change ∑ x, g x ^ 4 ≤ C
    refine (sum_le_sum fun x _ => ?_).trans ((weighted o).2.trans hC4)
    simpa only [(by decide : Even 4).pow_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdom o x) 4
  · intro x
    have hscale : (b : ℝ) ^ ζ * |g x| ≤ |F x x| := by
      rw [habs, coerciveBase, coercive_dist_self, add_zero, div_one]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hb'.le (le_add_of_nonneg_left zero_le_one) hζ)
        (abs_nonneg _)
    have hpoint : |F x x| ^ 4 ≤ (H * B) ^ 2 := by
      rw [(by decide : Even 4).pow_abs]
      exact (single_le_sum (f := fun z => F x z ^ 4) (fun _ _ => by positivity) (mem_univ x)).trans
        (weighted x).2
    have hle : |F x x| ≤ C := by
      rcases le_total |F x x| 1 with h | h
      · exact h.trans (by dsimp [C, coerciveColumnConst, B] at *; nlinarith only [hB, sq_nonneg (H * coerciveColumnEnergy c H)])
      · exact ((le_self_pow₀ h (by decide : 4 ≠ 0)).trans hpoint).trans hC4
    simpa only [g, abs_mul, abs_of_nonneg (exp_nonneg _)] using hscale.trans hle

end Phi44.Proofs
