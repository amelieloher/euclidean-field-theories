module

public import SigmaModel.Proofs.Lift.FlatCost.Graph

/-!
# Cost expansion for LiftFlatCost (L3892–L3896)

The graph height of the normalized block mean can be expressed using the norm
of the unnormalized mean and a rational height difference.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlat

noncomputable section

structure CostGraphData (n : ℕ) where
  t : ℝ
  u : Amb n
  m : Amb n
  f : ℝ
  f₂ : ℝ
  A₂ : ℝ

variable {n : ℕ}

namespace CostGraphData

def height (p : CostGraphData n) : ℝ := 1 + p.t * p.f

def length (p : CostGraphData n) : ℝ := Real.sqrt (p.height ^ 2 + p.t * ‖p.m‖ ^ 2)

def delta (p : CostGraphData n) : ℝ := ‖p.m‖ ^ 2 / (p.length + p.height)

def delta₀ (p : CostGraphData n) : ℝ := ‖p.m‖ ^ 2 / 2

def delta₁ (p : CostGraphData n) : ℝ :=
  -p.delta₀ * (2 * p.f + p.delta) / (p.length + p.height)

def invCorrection (p : CostGraphData n) : ℝ := -(p.f + p.delta) / p.length

def invCorrection₀ (p : CostGraphData n) : ℝ := p.A₂ / 2 - p.delta₀

def invCorrection₁ (p : CostGraphData n) : ℝ :=
  (p.f₂ - p.delta₁) / p.length + p.invCorrection₀ * p.invCorrection

def normal₀ (p : CostGraphData n) : ℝ := -‖p.u‖ ^ 2 / 2 + p.delta₀

def normal₁ (p : CostGraphData n) : ℝ :=
  -heightDefect p.t p.u ^ 2 / 2 + p.delta₁ / p.length + p.delta₀ * p.invCorrection

def quartic (p : CostGraphData n) : ℝ :=
  -p.invCorrection₀ * inner ℝ (p.u - p.m) p.m + p.normal₀ ^ 2 / 2

def remainder (p : CostGraphData n) : ℝ :=
  -p.invCorrection₁ * inner ℝ (p.u - p.m) p.m + p.invCorrection ^ 2 * ‖p.m‖ ^ 2 / 2 +
    p.normal₀ * p.normal₁ + p.t * p.normal₁ ^ 2 / 2

theorem length_eq (p : CostGraphData n) (hp : 0 < p.length + p.height)
    (hs : 0 ≤ p.height ^ 2 + p.t * ‖p.m‖ ^ 2) :
    p.length = p.height + p.t * p.delta := by
  have h := Real.sq_sqrt hs
  change p.length ^ 2 = _ at h
  rw [delta, ← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hp.ne']
  nlinarith only [h]

theorem inv_eq (p : CostGraphData n) (hp : 0 < p.length)
    (he : p.length = p.height + p.t * p.delta) :
    p.length⁻¹ = 1 + p.t * p.invCorrection := by
  rw [invCorrection, ← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hp.ne', sub_mul,
    inv_mul_cancel₀ hp.ne', one_mul]
  rw [he, height]
  ring

theorem delta_eq (p : CostGraphData n) (hp : 0 < p.length + p.height)
    (he : p.length = p.height + p.t * p.delta) :
    p.delta = p.delta₀ + p.t * p.delta₁ := by
  rw [delta₁, ← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hp.ne', sub_mul]
  rw [show p.delta * (p.length + p.height) = ‖p.m‖ ^ 2 by
    rw [delta, div_mul_cancel₀ _ hp.ne']]
  nth_rw 1 [he]
  simp only [height, delta₀]
  ring

theorem expansion (p : CostGraphData n)
    (hpos : 0 < p.length) (hsum : 0 < p.length + p.height)
    (hL : 0 ≤ p.height ^ 2 + p.t * ‖p.m‖ ^ 2)
    (hu : 0 ≤ 1 - p.t * ‖p.u‖ ^ 2) (hf : p.f = -p.A₂ / 2 - p.t * p.f₂) :
    ‖p.u - p.length⁻¹ • p.m‖ ^ 2 / 2 +
        p.t * (heightDefect p.t p.u + p.delta / p.length) ^ 2 / 2 =
      ‖p.u - p.m‖ ^ 2 / 2 + p.t * p.quartic + p.t ^ 2 * p.remainder := by
  have hlen := p.length_eq hsum hL
  have hinv := p.inv_eq hpos hlen
  have hdel := p.delta_eq hsum hlen
  have hnorm : heightDefect p.t p.u + p.delta / p.length = p.normal₀ + p.t * p.normal₁ := by
    unfold normal₀ normal₁
    nth_rw 1 [heightDefect_eq hu, hdel]
    rw [add_div, mul_div_assoc, div_eq_mul_inv p.delta₀, hinv]
    ring
  have hc : p.invCorrection = p.invCorrection₀ + p.t * p.invCorrection₁ := by
    unfold invCorrection₁
    conv_lhs => rw [invCorrection, hf, hdel, show -( - p.A₂ / 2 - p.t * p.f₂ +
        (p.delta₀ + p.t * p.delta₁)) = p.invCorrection₀ + p.t * (p.f₂ - p.delta₁) by
      unfold invCorrection₀
      ring, add_div, mul_div_assoc, div_eq_mul_inv p.invCorrection₀, hinv]
    ring
  have hd : p.u - p.length⁻¹ • p.m = (p.u - p.m) - (p.t * p.invCorrection) • p.m := by
    rw [hinv, add_smul, one_smul, sub_add_eq_sub_sub]
  rw [hd, hnorm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    mul_pow, sq_abs, mul_pow, quartic, remainder]
  linear_combination -p.t * inner ℝ (p.u - p.m) p.m * hc

end CostGraphData

end

end SigmaModel.LiftFlat
