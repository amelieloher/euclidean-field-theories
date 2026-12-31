module

public import SigmaModel.Proofs.Grad.PositiveForms.Fine
public import SigmaModel.Proofs.Grad.PositiveForms.Summation
public import SigmaModel.Proofs.Grad.PositiveForms.LocalCost

/-!
# Local form bounds for GradVelocityPositiveForms
P2:L3417–3445. The spin and response moments at an anchor and its neighbours
give the projected edge moment and the positive spin chord moment.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityPositiveForms

open Compact Grad Bg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R n : ℕ} [NeZero R]

/-- Local moment inputs at a fixed fine anchor and its neighbours. -/
structure AnchorBounds (μ : Measure Ω) (q v : Ω → Site R R → Amb n)
    (P : Site R R → Amb n) (H : Site R R → Amb n →L[ℝ] Amb n)
    (x : Site R R) (e : Sph n) (u : Amb n) (C t noise b F J : ℝ) : Prop where
  spin : ∀ s, siteDist x s ≤ 1 →
    MomentBound μ 5 (fun z => q z s - P s) (C * (t ^ 3 + noise))
  pole : ∀ s, siteDist x s ≤ 1 → ‖P s - (e : Amb n)‖ ≤ C * t
  generator : ∀ s, siteDist x s ≤ 1 →
    ‖H s - spinGenerator e u‖ ≤ C * (b + (noise + t) * ‖u‖)
  response : ∀ s, siteDist x s ≤ 1 →
    MomentBound μ 4 (fun z => v z s - H s (q z s)) (C * (noise + t) * (b + (noise + t) * ‖u‖))
  projected : ∀ y, siteDist x y = 1 →
    ‖projection e ((H y - H x) e)‖ ≤ F + C * t * Real.sqrt t * ‖u‖
  predicted : ∀ y, siteDist x y = 1 → ‖P y - P x‖ ≤ J

omit [NeZero R] in
theorem local_velocity {q v : Ω → Site R R → Amb n} {P H x e u C t noise b F J}
    (h : AnchorBounds μ q v P H x e u C t noise b F J)
    (hunit : ∀ z s, ‖q z s‖ = 1) (hq : ∀ s, Measurable (fun z => q z s))
    (hu : inner ℝ (e : Amb n) u = 0) (hC : 1 ≤ C)
    (ht : 0 ≤ t) (hnoise : 0 ≤ noise) (hb : 0 ≤ b) (hl : noise + t ≤ 1) :
    let l := noise + t
    let U := b + l * ‖u‖
    (∀ s, siteDist x s ≤ 1 → MomentBound μ 4 (fun z => v z s - u) (6 * C * U)) ∧
    ∀ y, siteDist x y = 1 →
      MomentBound μ 2 (fun z => projection (q z x) (v z y - v z x))
        (F + (100 * C ^ 2) * (l * U + t * Real.sqrt t * ‖u‖)) := by
  dsimp only
  let l := noise + t
  let U := b + l * ‖u‖
  have hl₀ : 0 ≤ l := add_nonneg hnoise ht
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC₀ : 0 ≤ C := by linarith
  have hQ (s : Site R R) (hs : siteDist x s ≤ 1) :
      MomentBound μ 4 (fun z => q z s - (e : Amb n)) (2 * C * l) := by
    have hQ₁ := (h.spin s hs).lower (show (4 : NNReal) ≤ 5 by norm_num)
    have hQ₂ := (MomentBound.const (μ := μ) 4 (by norm_num) (P s - (e : Amb n))).mono (h.pole s hs)
    have hQ₃ : MomentBound μ 4 (fun z => q z s - (e : Amb n))
        (C * (t ^ 3 + noise) + C * t) :=
      (hQ₁.add hQ₂ (by norm_num)).congr (ae_of_all μ fun z => by abel)
    refine hQ₃.mono ?_
    have ht₃ : t ^ 3 ≤ t := by
      have ht₁ : t ≤ 1 := by linarith
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht₁ 2) ht
      norm_num at hh
      nlinarith only [hh]
    dsimp [l]
    nlinarith only [mul_le_mul_of_nonneg_left ht₃ hC₀, mul_nonneg hnoise hC₀]
  have hV (s : Site R R) (hs : siteDist x s ≤ 1) :
      MomentBound μ 4 (fun z => v z s - u) (6 * C * U) := by
    have hh := velocity_from_rotation e u (H s) (fun z => hunit z s)
      (hq s).aestronglyMeasurable hu (hQ s hs) (h.response s hs) (h.generator s hs)
    refine hh.mono ?_
    change C * l * U + (C * U + 2 * ‖u‖ * (2 * C * l)) ≤ 6 * C * U
    have h₁ := mul_le_mul_of_nonneg_right hl (mul_nonneg hC₀ hU)
    have h₂ : l * ‖u‖ ≤ U := by dsimp [U]; linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ hC₀
    nlinarith only [h₁, h₃]
  refine ⟨hV, ?_⟩
  intro y hy
  have hx : siteDist x x ≤ 1 := by simp [siteDist]
  have hy' : siteDist x y ≤ 1 := hy.le
  have hp := projected_lift_difference e u (H x) (H y) (fun z => hunit z x) (fun z => hunit z y)
    (hq x).aestronglyMeasurable hu (hQ x hx) (hQ y hy') (h.response x hx) (h.response y hy')
    (h.generator x hx) (h.generator y hy') (hV x hx) (hV y hy') (h.projected y hy)
  refine hp.mono ?_
  change F + C * t * Real.sqrt t * ‖u‖ + 2 * (C * l * U) + 2 * (C * U) * (2 * C * l) +
    ‖u‖ * (2 * C * l) ^ 2 + 4 * (2 * C * l) * (6 * C * U) ≤
      F + 100 * C ^ 2 * (l * U + t * Real.sqrt t * ‖u‖)
  have h₁ : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hC₀]
  have h₂ : l * ‖u‖ ≤ U := by dsimp [U]; linarith
  have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hl₀ hU)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C ^ 2 * l by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ t * Real.sqrt t * ‖u‖ by positivity)
  nlinarith only [h₃, h₄, h₅, mul_nonneg (sq_nonneg C) (mul_nonneg hl₀ hU),
    show 0 ≤ C ^ 2 * (t * Real.sqrt t * ‖u‖) by positivity]

theorem local_chord {q v : Ω → Site R R → Amb n} {P H x e u C t noise b F J}
    (h : AnchorBounds μ q v P H x e u C t noise b F J)
    (hq : ∀ s, Measurable (fun z => q z s)) {N : ℝ}
    (hdegree : ((Finset.univ.filter fun y => siteDist x y = 1).card : ℝ) ≤ N)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hn : 0 ≤ noise) (hJ : 0 ≤ J) :
    MomentBound μ 5 (fun z => edgeVariation (q z) x) (N * (J + 2 * C * (t ^ 3 + noise))) := by
  apply chord_moment x hq (by positivity) hdegree
  intro y hy
  have hx : siteDist x x ≤ 1 := by simp [siteDist]
  have hP := (MomentBound.const (μ := μ) 5 (by norm_num) (P y - P x)).mono (h.predicted y hy)
  have hsum := hP.add ((h.spin y hy.le).sub (h.spin x hx) (by norm_num)) (by norm_num)
  refine (hsum.mono (by ring_nf; rfl)).congr (ae_of_all μ fun z => ?_)
  abel

end SigmaModel.GradVelocityPositiveForms
