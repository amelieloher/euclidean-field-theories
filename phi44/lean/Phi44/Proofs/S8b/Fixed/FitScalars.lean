module

public import Phi44.Proofs.S8b.Fixed.PairProjections

/-! The scalar projections used in the fit, their derivatives, and their
comparison in Proposition 8.17. -/

namespace Phi44.Proofs.Fixed

/-- Scalar inputs to the fitted equation and differentiated coordinates. -/
public structure FitScalars where
  massFactor : ℝ
  stiffness : ℝ
  total : ℝ
  moment : ℝ
  massKernelMoment : ℝ
  bareTotal : ℝ
  bareMoment : ℝ
  stiffTotal : ℝ
  stiffMoment : ℝ
  stiffMassKernelMoment : ℝ
  stiffAverageTotal : ℝ
  fourthTotal : ℝ

namespace FitScalars

variable (s : FitScalars)

@[expose] public noncomputable def psi : ℝ :=
  s.moment - s.total * s.massKernelMoment * s.massFactor ^ 2

@[expose] public noncomputable def psiBare : ℝ :=
  s.bareMoment - s.bareTotal * s.massKernelMoment * s.massFactor ^ 2

@[expose] public noncomputable def psiStiff : ℝ :=
  s.stiffMoment - (s.stiffTotal * s.massKernelMoment + s.total * s.stiffMassKernelMoment) * s.massFactor ^ 2

@[expose] public noncomputable def coupling : ℝ :=
  (1 / 6) * s.fourthTotal * s.massFactor ^ 4 * (s.stiffness⁻¹) ^ 2

@[expose] public noncomputable def scaledZ : ℝ :=
  s.massFactor ^ 2 * (s.bareTotal + s.stiffAverageTotal * (-s.psiBare * s.psiStiff⁻¹))

end FitScalars

/-- The projections needed at each pair of trial parameters. -/
public structure FitScalarsBound (d B : ℝ) (s t : FitScalars) : Prop where
  massFactor : PairBound d B s.massFactor t.massFactor
  stiffness : PairBound d B s.stiffness t.stiffness
  total : PairBound d B s.total t.total
  moment : PairBound d B s.moment t.moment
  massKernelMoment : PairBound d B s.massKernelMoment t.massKernelMoment
  bareTotal : PairBound d B s.bareTotal t.bareTotal
  bareMoment : PairBound d B s.bareMoment t.bareMoment
  stiffTotal : PairBound d B s.stiffTotal t.stiffTotal
  stiffMoment : PairBound d B s.stiffMoment t.stiffMoment
  stiffMassKernelMoment : PairBound d B s.stiffMassKernelMoment t.stiffMassKernelMoment
  stiffAverageTotal : PairBound d B s.stiffAverageTotal t.stiffAverageTotal
  fourthTotal : PairBound d B s.fourthTotal t.fourthTotal

namespace PairBound

public theorem pow {d B x y : ℝ} (hd : 0 ≤ d) (h : PairBound d B x y) (n : ℕ) :
    PairBound d (2 ^ n * B ^ n) (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using const hd (by norm_num : |(1 : ℝ)| ≤ 1)
  | succ n ih =>
    rw [pow_succ x, pow_succ y]
    convert ih.mul h using 1
    ring

end PairBound

/-- Scalar bounds for the fit and the two differentiated coordinates
follow from the bounds for their input projections. -/
public theorem fit_values_comparison (B : ℝ) :
    ∃ Cψ Cg Cz : ℝ, 0 ≤ B → 0 ≤ Cψ ∧ 0 ≤ Cg ∧ 0 ≤ Cz ∧
    ∀ {d : ℝ} {s t : FitScalars}, 0 ≤ d → FitScalarsBound d B s t →
      PairBound d Cψ s.psi t.psi ∧
      (1 / 2 ≤ s.stiffness → 1 / 2 ≤ t.stiffness → PairBound d Cg s.coupling t.coupling) ∧
      (1 / 2 ≤ s.psiStiff → 1 / 2 ≤ t.psiStiff → PairBound d Cz s.scaledZ t.scaledZ) := by
  let A := 2 ^ 2 * B ^ 2
  let Cp := B + 2 * (2 * B * B) * A
  let Cs := B + 2 * (2 * B * B + 2 * B * B) * A
  let Ci := (1 / 2 : ℝ)⁻¹ + B * (1 / 2 : ℝ)⁻¹ ^ 2
  let Cg := 2 * (2 * (2 * (1 / 6 : ℝ) * B) * (2 ^ 4 * B ^ 4)) * (2 ^ 2 * Ci ^ 2)
  let Cz := 2 * A * (B + 2 * B * (2 * Cp * ((1 / 2 : ℝ)⁻¹ + Cs * (1 / 2 : ℝ)⁻¹ ^ 2)))
  refine ⟨Cp, Cg, Cz, fun hB => ⟨by dsimp [Cp, A]; positivity,
    by dsimp [Cg, Ci]; positivity, by dsimp [Cz, A, Cp, Cs]; positivity, ?_⟩⟩
  intro d s t hd h
  have hp := h.massFactor.pow hd 2
  have hm := h.massFactor.pow hd 4
  have hψ : PairBound d Cp s.psi t.psi :=
    h.moment.sub ((h.total.mul h.massKernelMoment).mul hp)
  have hψBare : PairBound d Cp s.psiBare t.psiBare :=
    h.bareMoment.sub ((h.bareTotal.mul h.massKernelMoment).mul hp)
  have hψStiff : PairBound d Cs s.psiStiff t.psiStiff :=
    h.stiffMoment.sub ((((h.stiffTotal.mul h.massKernelMoment).add
      (h.total.mul h.stiffMassKernelMoment))).mul hp)
  refine ⟨hψ, ?_, ?_⟩
  · intro hs ht
    have hc := PairBound.const hd (by norm_num : |(1 / 6 : ℝ)| ≤ 1 / 6)
    exact ((hc.mul h.fourthTotal).mul hm).mul ((h.stiffness.inv hd (by norm_num) hs ht).pow hd 2)
  · intro hs ht
    have hi := hψStiff.inv hd (by norm_num) hs ht
    exact hp.mul (h.bareTotal.add (h.stiffAverageTotal.mul (hψBare.neg.mul hi)))

end Phi44.Proofs.Fixed
