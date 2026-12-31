module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The differential inequalities of the insertion

Paper `paper/phi44eps.tex`, lines 2339–2356. The paper divides the primed sums by `χ_R'` and compares with the equations of `χ_R'`, `V₂`, `χ_R`. Here every primed sum is compared with a constant multiple of
a product of `χ_R'`, `χ_R`, `∑ V₂` and `R²`: such a product has a logarithmic derivative, and the primed sum cannot cross it. `System` collects the equations and the inequalities; it reads real functions only.

With `q = α y_R`: `X = χ_R`, `X' = χ_R'`, `V = ∑ V₂`, `W = ∑ V₃`, `M = ∑ |x|² G_R(x)`, `D = ∑ |x₁-x₂|² V₂`, `k` the second moment of `K_R`, and `q = p X`.
-/

public section

open Set

namespace Phi44Eps.Proofs.InsertionResponse

/-- `S ∂_S f = κ f`. -/
@[expose] def LogD (f : ℝ → ℝ) (κ S : ℝ) : Prop := HasDerivAt f (S⁻¹ * (κ * f S)) S

section LogD

variable {f h : ℝ → ℝ} {κ μ S : ℝ}

theorem LogD.mul (hf : LogD f κ S) (hh : LogD h μ S) : LogD (fun t => f t * h t) (κ + μ) S :=
  (HasDerivAt.mul hf hh).congr_deriv (by ring)

theorem LogD.div (hf : LogD f κ S) (hh : LogD h μ S) (h0 : h S ≠ 0) : LogD (fun t => f t / h t) (κ - μ) S :=
  (HasDerivAt.div hf hh h0).congr_deriv (by field_simp)

theorem logD_id (hS : S ≠ 0) : LogD (fun t => t) 1 S := (hasDerivAt_id' S).congr_deriv (by field_simp)

end LogD

/-- A function whose derivative is below that of `B h` whenever the two meet stays below `B h`. -/
theorem le_barrier {a h a' κ : ℝ → ℝ} {r R₁ B : ℝ} (hr : 0 < r) (ha : ∀ S ∈ Icc r R₁, HasDerivAt a (S⁻¹ * a' S) S) (hh : ∀ S ∈ Icc r R₁, LogD h (κ S) S)
    (h0 : a r ≤ B * h r) (hb : ∀ S ∈ Icc r R₁, a S = B * h S → a' S < κ S * (B * h S)) : ∀ S ∈ Icc r R₁, a S ≤ B * h S := by
  have hB (S : ℝ) (hS : S ∈ Icc r R₁) : HasDerivAt (fun t => B * h t) (S⁻¹ * (κ S * (B * h S))) S := (HasDerivAt.const_mul B (hh S hS)).congr_deriv (by ring)
  intro S hS
  refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun S => S⁻¹ * a' S) (B := fun t => B * h t) (B' := fun S => S⁻¹ * (κ S * (B * h S)))
    (fun t ht => (ha t ht).continuousAt.continuousWithinAt) (fun t ht => (ha t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt) (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun t ht he => ?_) hS
  exact mul_lt_mul_of_pos_left (hb t (Ico_subset_Icc_self ht) he) (inv_pos.2 (hr.trans_le ht.1))

/-- Bounds of `S ∂_S F` give bounds of the increment of `F`. -/
theorem log_growth {F c : ℝ → ℝ} {r R a b : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hF : ∀ S ∈ Icc r R, HasDerivAt F (S⁻¹ * c S) S) (hc : ∀ S ∈ Icc r R, a ≤ c S ∧ c S ≤ b) :
    a * Real.log (R / r) ≤ F R - F r ∧ F R - F r ≤ b * Real.log (R / r) := by
  have hR := hr.trans_le hrR
  have key (e : ℝ) (G : ℝ → ℝ) (d : ℝ → ℝ) (hG : ∀ S ∈ Icc r R, HasDerivAt G (S⁻¹ * d S) S) (hd : ∀ S ∈ Icc r R, e ≤ d S) : e * Real.log (R / r) ≤ G R - G r := by
    have h1 (S : ℝ) (hS : S ∈ Icc r R) : HasDerivAt (fun t => G t - e * Real.log t) (S⁻¹ * d S - e * S⁻¹) S :=
      (hG S hS).sub ((Real.hasDerivAt_log (hr.trans_le hS.1).ne').const_mul e)
    have h2 : MonotoneOn (fun t => G t - e * Real.log t) (Icc r R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc r R) (fun S hS => (h1 S hS).continuousAt.continuousWithinAt)
        (fun S hS => (h1 S (interior_subset hS)).differentiableAt.differentiableWithinAt) fun S hS => ?_
      have hS' := interior_subset hS
      rw [(h1 S hS').deriv]
      have h3 := mul_le_mul_of_nonneg_left (hd S hS') (inv_pos.2 (hr.trans_le hS'.1)).le
      linarith
    have h4 := h2 ⟨le_rfl, hrR⟩ ⟨hrR, le_rfl⟩ hrR
    rw [Real.log_div hR.ne' hr.ne']
    simp only at h4
    linarith
  refine ⟨key a F c hF fun S hS => (hc S hS).1, ?_⟩
  have h := key (-b) (fun t => -F t) (fun t => -c t) (fun S hS => (hF S hS).neg.congr_deriv (by ring)) fun S hS => neg_le_neg (hc S hS).2
  linarith

/-- The equations and the inequalities on `[r,R₁]`. The terms `l ≥ 0` come from the cumulants of higher order. -/
structure System (X X' V V' W W' M M' D D' p ρ σ ι k : ℝ → ℝ) (r R₁ A : ℝ) : Prop where
  hr : 0 < r
  hA : 0 ≤ A
  pos : ∀ S ∈ Icc r R₁, 0 < X S ∧ 0 < X' S ∧ 0 < V S ∧ 0 ≤ p S
  mass : ∀ S ∈ Icc r R₁, 4 / 3 ≤ p S * X S ∧ p S * X S ≤ 17 / 10
  loops : ∀ S ∈ Icc r R₁, 0 ≤ ρ S ∧ ρ S ≤ 1 / 100 ∧ σ S ≤ 1 / 100
  iota : ∀ S ∈ Icc r R₁, ι S ≤ 1 / 32 * (V' S * X S / (X' S * V S))
  dX : ∀ S ∈ Icc r R₁, LogD X (p S * X S - ρ S) S
  dX' : ∀ S ∈ Icc r R₁, LogD X' (2 * (p S * X S) - ι S) S
  dV : ∀ S ∈ Icc r R₁, LogD V (4 * (p S * X S) - σ S) S
  dV' : ∀ S ∈ Icc r R₁, ∃ l ≥ 0, HasDerivAt V' (S⁻¹ * (4 * (p S * (X' S * V S + X S * V' S)) - l)) S
  dW' : ∀ S ∈ Icc r R₁, ∃ l ≥ 0, HasDerivAt W' (S⁻¹ * (6 * (p S * (X' S * W S + X S * W' S)) + 20 * (p S * (V S * V' S)) - l)) S
  dM' : ∀ S ∈ Icc r R₁, ∃ l ≥ 0, HasDerivAt M' (S⁻¹ * (2 * (p S * (X' S * M S + X S * M' S)) + 2 * (p S * k S * (X S * X' S)) - l)) S
  dD' : ∀ S ∈ Icc r R₁, ∃ l ≥ 0, HasDerivAt D' (S⁻¹ * (4 * (p S * (X' S * D S + X S * D' S)) +
    2 * (p S * ((M S + k S * X S) * V' S + (M' S + k S * X' S) * V S)) - l)) S
  nonneg : ∀ S ∈ Icc r R₁, 0 ≤ V' S
  bW : ∀ S ∈ Icc r R₁, W S * X S ≤ A * V S ^ 2
  bM : ∀ S ∈ Icc r R₁, M S ≤ A * (X S * S ^ 2)
  bD : ∀ S ∈ Icc r R₁, D S ≤ A * (V S * S ^ 2)
  bk : ∀ S ∈ Icc r R₁, k S ≤ A * S ^ 2
  startX : X' r = (p r * X r - ρ r) * X r
  startV : V' r ≤ 4 * (p r * X r * V r)
  startW : W' r ≤ 6 * (p r * X r * W r) + 10 * (p r * V r ^ 2)
  startM : M' r ≤ 2 * (p r * X r * M r) + p r * k r * X r ^ 2
  startD : D' r ≤ 4 * (p r * X r * D r) + 2 * ((p r * M r + p r * k r * X r) * V r)

namespace System

variable {X X' V V' W W' M M' D D' p ρ σ ι k : ℝ → ℝ} {r R₁ A : ℝ}

theorem bound_two (h : System X X' V V' W W' M M' D D' p ρ σ ι k r R₁ A) (hr : r ≤ R₁) : ∀ S ∈ Icc r R₁, V' S ≤ 8 * (X' S * V S / X S) := by
  choose! l hl hd using h.dV'
  refine le_barrier h.hr hd (fun S hS => ((h.dX' S hS).mul (h.dV S hS)).div (h.dX S hS) (h.pos S hS).1.ne') ?_ fun S hS he => ?_
  · obtain ⟨h1, h2, h3, -⟩ := h.pos r ⟨le_rfl, hr⟩
    obtain ⟨h4, -⟩ := h.mass r ⟨le_rfl, hr⟩
    obtain ⟨-, h5, -⟩ := h.loops r ⟨le_rfl, hr⟩
    refine h.startV.trans ?_
    rw [h.startX, show (p r * X r - ρ r) * X r * V r / X r = (p r * X r - ρ r) * V r by field_simp]
    have h6 : 0 ≤ (4 * (p r * X r) - 8 * ρ r) * V r := mul_nonneg (by linarith) h3.le
    linarith
  · obtain ⟨h1, h2, h3, -⟩ := h.pos S hS
    obtain ⟨h4, -⟩ := h.mass S hS
    obtain ⟨h5, h6, h7⟩ := h.loops S hS
    have h8 := h.iota S hS
    set H := X' S * V S / X S with hH
    have hH0 : 0 < H := by positivity
    have e1 : X' S * V S = H * X S := by rw [hH]; field_simp
    rw [e1, he, show 8 * H * X S / (H * X S) = 8 by field_simp] at h8
    rw [he, e1]
    have h9 := hl S hS
    have h10 : 0 < (4 * (p S * X S) + 8 * ρ S - 8 * ι S - 8 * σ S) * H := mul_pos (by linarith) hH0
    linarith

theorem iota_le (h : System X X' V V' W W' M M' D D' p ρ σ ι k r R₁ A) (hr : r ≤ R₁) : ∀ S ∈ Icc r R₁, V' S * X S / (X' S * V S) ≤ 8 ∧ ι S ≤ 1 / 4 := by
  intro S hS
  obtain ⟨h1, h2, h3, -⟩ := h.pos S hS
  have h4 : V' S * X S / (X' S * V S) ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 8 * (X' S * V S / X S) * X S := mul_le_mul_of_nonneg_right (h.bound_two hr S hS) h1.le
      _ = _ := by field_simp
  exact ⟨h4, (h.iota S hS).trans (by linarith)⟩

theorem bound_three (h : System X X' V V' W W' M M' D D' p ρ σ ι k r R₁ A) (hr : r ≤ R₁) :
    ∀ S ∈ Icc r R₁, W' S ≤ (8 * A + 100) * (X' S * (V S * V S) / (X S * X S)) := by
  have hA := h.hA
  choose! l hl hd using h.dW'
  refine le_barrier h.hr hd (fun S hS => ((h.dX' S hS).mul ((h.dV S hS).mul (h.dV S hS))).div ((h.dX S hS).mul (h.dX S hS))
    (mul_pos (h.pos S hS).1 (h.pos S hS).1).ne') ?_ fun S hS he => ?_
  · obtain ⟨h1, h2, h3, hp⟩ := h.pos r ⟨le_rfl, hr⟩
    obtain ⟨h4, h4'⟩ := h.mass r ⟨le_rfl, hr⟩
    obtain ⟨-, h5, -⟩ := h.loops r ⟨le_rfl, hr⟩
    have h6 := mul_le_mul_of_nonneg_left (h.bW r ⟨le_rfl, hr⟩) hp
    refine h.startW.trans ?_
    rw [h.startX, show (p r * X r - ρ r) * X r * (V r * V r) / (X r * X r) = (p r * X r - ρ r) * (V r ^ 2 / X r) by field_simp]
    have e : p r * V r ^ 2 = p r * X r * (V r ^ 2 / X r) := by field_simp
    have e2 : p r * (A * V r ^ 2) = A * (p r * X r * (V r ^ 2 / X r)) := by rw [← e]; ring
    rw [e2] at h6
    rw [e]
    have hY : 0 < V r ^ 2 / X r := by positivity
    set Y := V r ^ 2 / X r
    have h7 : 0 ≤ A * ((p r * X r - 4 * ρ r) * Y) := mul_nonneg hA (mul_nonneg (by linarith) hY.le)
    have h8 : 0 ≤ (90 * (p r * X r) - 100 * ρ r) * Y := mul_nonneg (by linarith) hY.le
    linarith
  · obtain ⟨h1, h2, h3, hp⟩ := h.pos S hS
    obtain ⟨h4, -⟩ := h.mass S hS
    obtain ⟨h5, h6, h7⟩ := h.loops S hS
    have h8 := (h.iota_le hr S hS).2
    have h9 := hl S hS
    have b1 := mul_le_mul_of_nonneg_left (h.bW S hS) (show 0 ≤ p S * X' S / X S by positivity)
    have b2 := mul_le_mul_of_nonneg_left (h.bound_two hr S hS) (show 0 ≤ p S * V S by positivity)
    set H := X' S * (V S * V S) / (X S * X S) with hH
    have hH0 : 0 < H := by positivity
    have e1 : p S * X' S / X S * (W S * X S) = p S * (X' S * W S) := by field_simp
    have e2 : p S * X' S / X S * (A * V S ^ 2) = A * (p S * X S * H) := by rw [hH]; field_simp
    have e3 : p S * V S * (8 * (X' S * V S / X S)) = 8 * (p S * X S * H) := by rw [hH]; field_simp
    rw [e1, e2] at b1
    rw [e3] at b2
    rw [mul_add (p S) (X' S * W S), show p S * (X S * W' S) = p S * X S * W' S by ring, he, show p S * (V S * V' S) = p S * V S * V' S by ring]
    have c1 : 0 ≤ A * ((10 * (p S * X S) - 8 * ι S - 16 * σ S) * H) := mul_nonneg hA (mul_nonneg (by linarith) hH0.le)
    have c2 : 0 < (40 * (p S * X S) - 100 * ι S - 200 * σ S) * H := mul_pos (by linarith) hH0
    have c3 : 0 ≤ (8 * A + 100) * (2 * ρ S * H) := mul_nonneg (by linarith) (by positivity)
    linarith

theorem bound_dist (h : System X X' V V' W W' M M' D D' p ρ σ ι k r R₁ A) (hr : r ≤ R₁) : ∀ S ∈ Icc r R₁, M' S ≤ (4 * A + 1) * (X' S * (S * S)) := by
  have hA := h.hA
  choose! l hl hd using h.dM'
  refine le_barrier h.hr hd (fun S hS => (h.dX' S hS).mul ((logD_id (h.hr.trans_le hS.1).ne').mul (logD_id (h.hr.trans_le hS.1).ne'))) ?_ fun S hS he => ?_
  · obtain ⟨h1, h2, h3, hp⟩ := h.pos r ⟨le_rfl, hr⟩
    obtain ⟨h4, h4'⟩ := h.mass r ⟨le_rfl, hr⟩
    obtain ⟨-, h5, -⟩ := h.loops r ⟨le_rfl, hr⟩
    have b1 := mul_le_mul_of_nonneg_left (h.bM r ⟨le_rfl, hr⟩) (show 0 ≤ p r * X r by positivity)
    have b2 := mul_le_mul_of_nonneg_left (h.bk r ⟨le_rfl, hr⟩) (show 0 ≤ p r * X r ^ 2 by positivity)
    refine h.startM.trans ?_
    rw [h.startX]
    have hY : 0 < X r * r ^ 2 := by have := h.hr; positivity
    have c1 : 0 ≤ A * ((p r * X r - 4 * ρ r) * (X r * r ^ 2)) := mul_nonneg hA (mul_nonneg (by linarith) hY.le)
    have c2 : 0 ≤ (p r * X r - ρ r) * (X r * r ^ 2) := mul_nonneg (by linarith) hY.le
    linarith
  · obtain ⟨h1, h2, h3, hp⟩ := h.pos S hS
    obtain ⟨h4, h4'⟩ := h.mass S hS
    have h8 := (h.iota_le hr S hS).2
    have h9 := hl S hS
    have b1 := mul_le_mul_of_nonneg_left (h.bM S hS) (show 0 ≤ p S * X' S by positivity)
    have b2 := mul_le_mul_of_nonneg_left (h.bk S hS) (show 0 ≤ p S * (X S * X' S) by positivity)
    have hS0 := h.hr.trans_le hS.1
    have hH0 : 0 < X' S * S ^ 2 := by positivity
    rw [mul_add (p S), show p S * (X S * M' S) = p S * X S * M' S by ring, he]
    have c1 : 0 ≤ A * ((8 - 4 * ι S - 4 * (p S * X S)) * (X' S * S ^ 2)) := mul_nonneg hA (mul_nonneg (by linarith) hH0.le)
    have c2 : 0 < (2 - ι S) * (X' S * S ^ 2) := mul_pos (by linarith) hH0
    linarith

theorem bound_two_dist (h : System X X' V V' W W' M M' D D' p ρ σ ι k r R₁ A) (hr : r ≤ R₁) :
    ∀ S ∈ Icc r R₁, D' S ≤ (46 * A + 2) * (X' S * V S / X S * (S * S)) := by
  have hA := h.hA
  choose! l hl hd using h.dD'
  refine le_barrier h.hr hd (fun S hS => (((h.dX' S hS).mul (h.dV S hS)).div (h.dX S hS) (h.pos S hS).1.ne').mul
    ((logD_id (h.hr.trans_le hS.1).ne').mul (logD_id (h.hr.trans_le hS.1).ne'))) ?_ fun S hS he => ?_
  · obtain ⟨h1, h2, h3, hp⟩ := h.pos r ⟨le_rfl, hr⟩
    obtain ⟨h4, h4'⟩ := h.mass r ⟨le_rfl, hr⟩
    obtain ⟨-, h5, -⟩ := h.loops r ⟨le_rfl, hr⟩
    have b1 := mul_le_mul_of_nonneg_left (h.bD r ⟨le_rfl, hr⟩) (show 0 ≤ p r * X r by positivity)
    have b2 := mul_le_mul_of_nonneg_left (h.bM r ⟨le_rfl, hr⟩) (show 0 ≤ p r * V r by positivity)
    have b3 := mul_le_mul_of_nonneg_left (h.bk r ⟨le_rfl, hr⟩) (show 0 ≤ p r * X r * V r by positivity)
    refine h.startD.trans ?_
    rw [h.startX, show (p r * X r - ρ r) * X r * V r / X r = (p r * X r - ρ r) * V r by field_simp]
    have hY : 0 < V r * r ^ 2 := by have := h.hr; positivity
    have c1 : 0 ≤ A * ((38 * (p r * X r) - 46 * ρ r) * (V r * r ^ 2)) := mul_nonneg hA (mul_nonneg (by linarith) hY.le)
    have c2 : 0 ≤ (2 * (p r * X r) - 2 * ρ r) * (V r * r ^ 2) := mul_nonneg (by linarith) hY.le
    linarith
  · obtain ⟨h1, h2, h3, hp⟩ := h.pos S hS
    obtain ⟨h4, h4'⟩ := h.mass S hS
    obtain ⟨h5, h6, h7⟩ := h.loops S hS
    have h8 := (h.iota_le hr S hS).2
    have h9 := hl S hS
    have hS0 := h.hr.trans_le hS.1
    have hV' := h.nonneg S hS
    set H := X' S * V S / X S with hH
    have hH0 : 0 < H := by positivity
    have e1 : X' S * V S = H * X S := by rw [hH]; field_simp
    have hU := h.bound_two hr S hS
    rw [← hH] at hU
    have b1 := mul_le_mul_of_nonneg_left (h.bD S hS) (show 0 ≤ p S * X' S by positivity)
    have b2 := mul_le_mul_of_nonneg_left (h.bM S hS) (show 0 ≤ p S * V' S by positivity)
    have b3 := mul_le_mul_of_nonneg_left (h.bk S hS) (show 0 ≤ p S * X S * V' S by positivity)
    have b4 := mul_le_mul_of_nonneg_left (h.bound_dist hr S hS) (show 0 ≤ p S * V S by positivity)
    have b5 := mul_le_mul_of_nonneg_left (h.bk S hS) (show 0 ≤ p S * (X' S * V S) by positivity)
    have b6 := mul_le_mul_of_nonneg_left hU (show 0 ≤ A * (p S * X S * S ^ 2) by positivity)
    have e2 : p S * X' S * (A * (V S * S ^ 2)) = A * (p S * X S * (H * S ^ 2)) := by linear_combination (p S * A * S ^ 2) * e1
    have e3 : p S * V S * ((4 * A + 1) * (X' S * (S * S))) = (4 * A + 1) * (p S * X S * (H * S ^ 2)) := by linear_combination (p S * (4 * A + 1) * S ^ 2) * e1
    have e4 : p S * (X' S * V S) * (A * S ^ 2) = A * (p S * X S * (H * S ^ 2)) := by linear_combination (p S * A * S ^ 2) * e1
    rw [e2] at b1
    rw [e3] at b4
    rw [e4] at b5
    have hG0 : 0 < H * S ^ 2 := by positivity
    have e5 : p S * (X S * D' S) = p S * X S * ((46 * A + 2) * (H * (S * S))) := by rw [he]; ring
    have c1 : 0 ≤ (46 * A + 2) * ((2 + ρ S - ι S - σ S) * (H * S ^ 2)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hG0.le)
    have c2 : 0 < (2 + ρ S - ι S - σ S) * (H * S ^ 2) := mul_pos (by linarith) hG0
    have c3 : 0 ≤ A * ((2 + ρ S - ι S - σ S) * (H * S ^ 2)) := mul_nonneg hA c2.le
    linarith

end System

end Phi44Eps.Proofs.InsertionResponse
