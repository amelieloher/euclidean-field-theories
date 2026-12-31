module

public import SigmaModel.Proofs.Stiff.Inverse.Coupling

/-!
# ConditionalInverse: uniform moment constants selected before the fields
P2:L2500–2515 and P2:L2570–2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open scoped NNReal

noncomputable section

/-- The constants in the site, wall and kernel estimates, before the fields are chosen. -/
structure MomentConstants where
  d : ℕ
  A : ℝ
  S : ℝ
  T : ℝ
  S₀ : ℝ
  CE : ℝ
  Q : ℝ≥0 → ℝ
  Z : ℝ≥0 → ℝ
  wall : ℝ≥0 → ℝ
  rate : ℝ≥0 → ℝ
  hA : 0 ≤ A
  hS : 0 ≤ S
  hT : 0 ≤ T
  hS₀ : 0 < S₀
  hCE : 0 ≤ CE
  hQ : ∀ p, 0 ≤ Q p
  hZ : ∀ p, 0 ≤ Z p
  hwall : ∀ p, 0 ≤ wall p
  hrate : ∀ p, 0 < rate p

namespace MomentConstants

variable (C : MomentConstants)

@[expose] def regularJet (p : ℝ≥0) : ℝ := C.A * C.Q p

@[expose] def wallMoment (b : ℝ) (p : ℝ≥0) : ℝ := C.wall p * Real.exp (-C.rate p * b)

@[expose] def coordinate (b : ℝ) (p : ℝ≥0) : ℝ := C.S₀ * C.d * C.wallMoment b p

@[expose] def pairJet (b : ℝ) (p : ℝ≥0) : ℝ :=
  C.wallMoment b p + 4*C.regularJet p*C.d*C.S*C.coordinate b (2*p)

@[expose] def regularSource (p : ℝ≥0) : ℝ :=
  C.d*((C.d : ℝ)+1)*C.regularJet p +
    (C.d : ℝ)^2*(C.Z (2*p)*C.regularJet (2*p)*C.CE*C.T + C.CE*C.regularJet p)

@[expose] def pairSource (b : ℝ) (p : ℝ≥0) : ℝ :=
  C.d*((C.d : ℝ)+1)*C.pairJet b p +
    (C.d : ℝ)^2*((C.Z (2*p)*C.pairJet b (2*p)+C.regularJet (2*p)*C.coordinate b (2*p)) *
      C.CE*C.T + C.CE*C.pairJet b p)

@[expose] def difference (b : ℝ) (p : ℝ≥0) : ℝ :=
  C.coordinate b p + (C.d : ℝ)^2*C.pairJet b p + C.pairSource b p

@[expose] def decay (p : ℝ≥0) : ℝ := min (C.rate p) (min (C.rate (2*p)) (C.rate (2*(2*p))))

theorem decay_pos (p : ℝ≥0) : 0 < C.decay p :=
  lt_min (C.hrate p) (lt_min (C.hrate (2*p)) (C.hrate (2*(2*p))))

theorem regularJet_nonneg (p : ℝ≥0) : 0 ≤ C.regularJet p := mul_nonneg C.hA (C.hQ p)

theorem wallMoment_nonneg (b : ℝ) (p : ℝ≥0) : 0 ≤ C.wallMoment b p :=
  mul_nonneg (C.hwall p) (Real.exp_nonneg _)

theorem coordinate_nonneg (b : ℝ) (p : ℝ≥0) : 0 ≤ C.coordinate b p :=
  mul_nonneg (mul_nonneg C.hS₀.le (Nat.cast_nonneg _)) (C.wallMoment_nonneg b p)

theorem pairJet_nonneg (b : ℝ) (p : ℝ≥0) : 0 ≤ C.pairJet b p := by
  unfold pairJet
  have := C.wallMoment_nonneg b p
  have := C.regularJet_nonneg p
  have := C.coordinate_nonneg b (2*p)
  have := C.hS
  positivity

theorem regularSource_nonneg (p : ℝ≥0) : 0 ≤ C.regularSource p := by
  unfold regularSource
  have := C.regularJet_nonneg p
  have := C.regularJet_nonneg (2*p)
  have := C.hZ (2*p)
  have := C.hCE
  have := C.hT
  positivity

theorem pairSource_nonneg (b : ℝ) (p : ℝ≥0) : 0 ≤ C.pairSource b p := by
  unfold pairSource
  have := C.pairJet_nonneg b p
  have := C.pairJet_nonneg b (2*p)
  have := C.regularJet_nonneg (2*p)
  have := C.coordinate_nonneg b (2*p)
  have := C.hZ (2*p)
  have := C.hCE
  have := C.hT
  positivity

theorem difference_nonneg (b : ℝ) (p : ℝ≥0) : 0 ≤ C.difference b p := by
  unfold difference
  have := C.coordinate_nonneg b p
  have := C.pairJet_nonneg b p
  have := C.pairSource_nonneg b p
  positivity

theorem coordinate_le_difference (b : ℝ) (p : ℝ≥0) : C.coordinate b p ≤ C.difference b p := by
  unfold difference
  exact le_add_of_nonneg_right (C.pairSource_nonneg b p) |>.trans'
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (C.pairJet_nonneg b p)))

theorem pairSource_le_difference (b : ℝ) (p : ℝ≥0) : C.pairSource b p ≤ C.difference b p :=
  le_add_of_nonneg_left (add_nonneg (C.coordinate_nonneg b p)
    (mul_nonneg (sq_nonneg _) (C.pairJet_nonneg b p)))

theorem hessian_le_difference (b : ℝ) (p : ℝ≥0) :
    (C.d : ℝ)^2 * C.pairJet b p ≤ C.difference b p :=
  (le_add_of_nonneg_left (C.coordinate_nonneg b p)).trans
    (le_add_of_nonneg_right (C.pairSource_nonneg b p))

private theorem wall_scale {b α : ℝ} (hb : 0 ≤ b) {p : ℝ≥0} (hα : α ≤ C.rate p) :
    C.wallMoment b p ≤ C.wallMoment 0 p * Real.exp (-α*b) := by
  simp only [wallMoment, mul_zero, Real.exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hα) hb)) (C.hwall p)

private theorem coordinate_scale {b α : ℝ} (hb : 0 ≤ b) {p : ℝ≥0} (hα : α ≤ C.rate p) :
    C.coordinate b p ≤ C.coordinate 0 p * Real.exp (-α*b) := by
  unfold coordinate
  exact (mul_le_mul_of_nonneg_left (C.wall_scale hb hα)
    (mul_nonneg C.hS₀.le (Nat.cast_nonneg _))).trans_eq (by ring)

private theorem pairJet_scale {b α : ℝ} (hb : 0 ≤ b) {p : ℝ≥0}
    (hα : α ≤ C.rate p) (hα₂ : α ≤ C.rate (2*p)) :
    C.pairJet b p ≤ C.pairJet 0 p * Real.exp (-α*b) := by
  unfold pairJet
  have hreg := C.regularJet_nonneg p
  have hS := C.hS
  exact (add_le_add (C.wall_scale hb hα)
    (mul_le_mul_of_nonneg_left (C.coordinate_scale hb hα₂) (by positivity))).trans_eq (by ring)

theorem difference_decay {b : ℝ} (hb : 0 ≤ b) (p : ℝ≥0) :
    C.difference b p ≤ C.difference 0 p * Real.exp (-C.decay p*b) := by
  let k := C.decay p
  let e := Real.exp (-k*b)
  have h₀ : k ≤ C.rate p := min_le_left _ _
  have h₁ : k ≤ C.rate (2*p) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : k ≤ C.rate (2*(2*p)) := (min_le_right _ _).trans (min_le_right _ _)
  have hc := C.coordinate_scale hb h₀
  have hc₂ := C.coordinate_scale hb h₁
  have hj := C.pairJet_scale hb h₀ h₁
  have hj₂ := C.pairJet_scale hb h₁ h₂
  have hR := C.regularJet_nonneg (2*p)
  have hZ := C.hZ (2*p)
  have hCE := C.hCE
  have hT := C.hT
  have hS : C.pairSource b p ≤ C.pairSource 0 p * e := by
    unfold pairSource
    have ha := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (C.d : ℝ)*(C.d+1))
    have hb' := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hj₂ hZ)
        (mul_le_mul_of_nonneg_left hc₂ hR)) (show 0 ≤ C.CE by positivity)
    have hh := add_le_add (mul_le_mul_of_nonneg_right hb' hT)
      (mul_le_mul_of_nonneg_left hj hCE)
    refine (add_le_add ha (mul_le_mul_of_nonneg_left hh (sq_nonneg _))).trans_eq ?_
    dsimp only [e]
    ring
  unfold difference
  refine (add_le_add (add_le_add hc (mul_le_mul_of_nonneg_left hj (sq_nonneg _))) hS).trans_eq ?_
  dsimp only [e]
  ring

end MomentConstants

end

end SigmaModel.ConditionalInverse
