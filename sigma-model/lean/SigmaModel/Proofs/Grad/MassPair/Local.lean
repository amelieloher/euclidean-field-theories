module

public import SigmaModel.Proofs.Grad.MassPair.Geometry
public import SigmaModel.Proofs.Grad.MassPair.Quadratic
public import SigmaModel.Proofs.Grad.MassPair.Summation
import SigmaModel.Proofs.Loc.Score.Chart

/-!
# Local error estimates for GradVelocityMassPair
Path increments, replacement of the velocity in the area, and normalization of the
prediction, P2:L3333–3345 and P2:L3388–3402.
-/

public section

namespace SigmaModel.GradVelocityMassPair

open Compact Grad Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The path estimate and the scale restriction used by both quadratic forms. -/
structure LocalControl (D : ConditionalData g d) (α ε C : ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) : Prop where
  strength : 0 ≤ D.b
  alpha : 0 < α
  rate : α ≤ ε
  pathConstant : 0 ≤ C
  small : ∀ x, localScale D α V x ≤ 1
  path : ∀ x Y Z,
    |‖w Y - w Z‖ ^ 2 - (inner ℝ (w (g.index x)) ((V Y : Amb (d+1)) - V Z)) ^ 2| ≤
      C * Real.exp (ε * max (siteDist (g.index x) Y) (siteDist (g.index x) Z)) *
        gradError D α V w x

theorem scale_nonneg (D : ConditionalData g d) (hb : 0 ≤ D.b)
    (α : ℝ) (V : Config g.Y (d+1)) (x : g.X) : 0 ≤ localScale D α V x :=
  add_nonneg (Real.rpow_nonneg hb _) (edgeAverage_nonneg ..)

theorem error_nonneg {D : ConditionalData g d} {α : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (hb : 0 ≤ D.b) (x : g.X) :
    0 ≤ gradError D α V w x := by
  have := scale_nonneg D hb α V x
  unfold gradError
  positivity

private theorem B_nonneg {α : ℝ} {V : Config g.Y (d+1)}
    {w : g.Y → Amb (d+1)} (x : g.X) : 0 ≤ gradB α V w x := by
  unfold gradB
  positivity

private theorem U_nonneg {D : ConditionalData g d} {α : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (hb : 0 ≤ D.b) (x : g.X) :
    0 ≤ gradU D α V w x :=
  add_nonneg (B_nonneg x) (mul_nonneg (scale_nonneg D hb α V x) (norm_nonneg _))

private theorem exp_le {a ε : ℝ} {m r : ℕ} (ha : 0 ≤ a) (haε : a ≤ ε) (hm : m ≤ r) :
    Real.exp (a * m) ≤ Real.exp (ε * r) := by
  exact Real.exp_le_exp.mpr (mul_le_mul haε (by exact_mod_cast hm) (by positivity)
    (ha.trans haε))

private theorem norm_chord {D : ConditionalData g d} {α ε : ℝ} {V : Config g.Y (d+1)}
    (hb : 0 ≤ D.b) (hα : 0 ≤ α) (hε : α ≤ ε) (x : g.X) {Y : g.Y} {r : ℕ}
    (hr : siteDist (g.index x) Y ≤ r) :
    ‖(V Y : Amb (d+1)) - V (g.index x)‖ ≤ Real.exp (ε * r) * localScale D α V x := by
  refine (norm_sub_le_edgeAverage hα (Bg.ambientConfig V) (g.index x) Y).trans ?_
  exact mul_le_mul (exp_le hα hε hr) (le_add_of_nonneg_left (Real.rpow_nonneg hb _))
    (edgeAverage_nonneg ..) (Real.exp_nonneg _)

theorem LocalControl.velocity {D : ConditionalData g d} {α ε C : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    (x : g.X) {Y : g.Y} {r : ℕ} (hr : siteDist (g.index x) Y ≤ r) :
    ‖w Y - w (g.index x)‖ ≤ (C + 1) * Real.exp (ε * r) * gradU D α V w x := by
  let e := Real.exp (ε * r)
  let l := localScale D α V x
  let n := ‖w (g.index x)‖
  let B := gradB α V w x
  have he : 1 ≤ e := Real.one_le_exp (mul_nonneg (h.alpha.le.trans h.rate) (by positivity))
  have hU : 0 ≤ B + l * n := U_nonneg h.strength x
  have he' : 0 ≤ e := by linarith
  have hl : 0 ≤ l := scale_nonneg D h.strength α V x
  have hn : 0 ≤ n := norm_nonneg _
  have hB : 0 ≤ B := B_nonneg x
  have hCl := norm_chord (D := D) (V := V) h.strength h.alpha.le h.rate x hr
  have hi : |inner ℝ (w (g.index x)) ((V Y : Amb (d+1)) - V (g.index x))| ≤ e * (l * n) :=
    (abs_real_inner_le_norm ..).trans (by
      calc _ ≤ n * (e * l) := mul_le_mul_of_nonneg_left hCl hn
           _ = _ := by ring)
  have hErr : gradError D α V w x ≤ (B + l * n) ^ 2 := by
    dsimp [gradError, B, l, n]
    have hl3 := mul_le_mul_of_nonneg_right (h.small x) (sq_nonneg l)
    nlinarith [mul_le_mul_of_nonneg_right hl3 (sq_nonneg n), mul_nonneg hB (mul_nonneg hl hn)]
  have hp := (le_abs_self _).trans (h.path x Y (g.index x))
  rw [show siteDist (g.index x) (g.index x) = 0 by simp [siteDist], max_zero] at hp
  have hex : Real.exp (ε * siteDist (g.index x) Y) ≤ e ^ 2 :=
    (exp_le (h.alpha.le.trans h.rate) le_rfl hr).trans (by nlinarith)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  have hc := h.pathConstant
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (mul_nonneg (by linarith) he') hU)
  have hE := mul_le_mul (mul_le_mul_of_nonneg_left hex hc) hErr
    (error_nonneg h.strength x) (by positivity : 0 ≤ C * e ^ 2)
  change ‖w Y - w (g.index x)‖ ^ 2 ≤ ((C + 1) * e * (B + l * n)) ^ 2
  calc
    _ ≤ (e * (l * n)) ^ 2 + C * e ^ 2 * (B + l * n) ^ 2 := by linarith
    _ ≤ (e * (B + l * n)) ^ 2 + C * e ^ 2 * (B + l * n) ^ 2 := by
      gcongr
      exact le_add_of_nonneg_left hB
    _ ≤ _ := by
      have hh : 1 + C ≤ (C + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (e * (B + l * n)))]

/-- The scalar inequality that turns the products from the two replacements into the local error. -/
theorem local_product_le {l B n : ℝ} (hl : 0 ≤ l) (hsmall : l ≤ 1)
    (hB : 0 ≤ B) (hn : 0 ≤ n) :
    l ^ 2 * (B + l * n) * (n + (B + l * n)) ≤ 4 * (B ^ 2 + l ^ 3 * n ^ 2) := by
  have hq : l ^ 4 ≤ l ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall (pow_nonneg hl 3)]
  have h₁ : (l * (B + l * n)) ^ 2 ≤ (B + l ^ 2 * n) ^ 2 := by
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hsmall hB]
  have h₂ : (B + l ^ 2 * n) ^ 2 ≤ 2 * (B ^ 2 + l ^ 3 * n ^ 2) := by
    nlinarith [sq_nonneg (B - l ^ 2 * n), mul_le_mul_of_nonneg_right hq (sq_nonneg n)]
  have h₃ : l ^ 2 * (B + l * n) * n ≤ 2 * (B ^ 2 + l ^ 3 * n ^ 2) := by
    nlinarith [sq_nonneg (B - l ^ 2 * n), mul_le_mul_of_nonneg_right hq (sq_nonneg n)]
  linarith [h₁.trans h₂]

/-- Area replacement at three coarse labels in the ball about the parent of a fine site. -/
theorem LocalControl.area_replace {D : ConditionalData g d} {α ε C : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    (x : g.X) {A Y Z : g.Y} {r : ℕ} (hA : siteDist (g.index x) A ≤ r)
    (hY : siteDist (g.index x) Y ≤ r) (hZ : siteDist (g.index x) Z ≤ r) :
    |area (w A) ((V Y : Amb (d+1)) - V Z) -
      area (w (g.index x)) ((V Y : Amb (d+1)) - V Z)| ≤
      (64 * (C + 1) ^ 2 * gradError D α V w x) * Real.exp (4 * ε * r) := by
  let e := Real.exp (ε * r)
  let l := localScale D α V x
  let U := gradU D α V w x
  let n := ‖w (g.index x)‖
  have he : 1 ≤ e := Real.one_le_exp (mul_nonneg (h.alpha.le.trans h.rate) (by positivity))
  have hv : ‖w A - w (g.index x)‖ ≤ (C + 1) * e * U := h.velocity x hA
  have hU : 0 ≤ U := U_nonneg h.strength x
  have hC : 1 ≤ C + 1 := by linarith [h.pathConstant]
  have hn : 0 ≤ n := norm_nonneg _
  have hl : 0 ≤ l := scale_nonneg D h.strength α V x
  have hs : ‖(V Y : Amb (d+1)) - V Z‖ ≤ 2 * e * l := by
    have hY' := norm_chord (D := D) (V := V) h.strength h.alpha.le h.rate x hY
    have hZ' := norm_chord (D := D) (V := V) h.strength h.alpha.le h.rate x hZ
    have ht := norm_sub_le_norm_sub_add_norm_sub (V Y : Amb (d+1)) (V (g.index x)) (V Z)
    rw [norm_sub_rev (V (g.index x) : Amb (d+1)) (V Z : Amb (d+1))] at ht
    linarith
  have hw : ‖w A‖ + n ≤ 2 * (C + 1) * e * (n + U) := by
    have ht := norm_sub_norm_le (w A) (w (g.index x))
    have ht' : 1 ≤ (C + 1) * e := one_le_mul_of_one_le_of_one_le hC he
    nlinarith [mul_le_mul_of_nonneg_right ht' hn, mul_nonneg (by linarith : 0 ≤ (C+1)*e) hU]
  have herr : l ^ 2 * U * (n + U) ≤ 4 * gradError D α V w x :=
    local_product_le hl (h.small x) (B_nonneg x) hn
  refine (abs_area_sub_le ..).trans ?_
  calc
    _ ≤ 2 * (2 * e * l) ^ 2 * (2 * (C + 1) * e * (n + U)) * ((C + 1) * e * U) := by
      gcongr
    _ = (16 * (C + 1) ^ 2 * e ^ 4) * (l ^ 2 * U * (n + U)) := by ring
    _ ≤ (16 * (C + 1) ^ 2 * e ^ 4) * (4 * gradError D α V w x) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ = _ := by
      rw [show e ^ 4 = Real.exp (4 * ε * r) by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; ring]
      ring

end
end SigmaModel.GradVelocityMassPair



