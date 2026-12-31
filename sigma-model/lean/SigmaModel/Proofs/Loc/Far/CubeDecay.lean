module

public import SigmaModel.Proofs.Loc.Far.ShiftedJet
public import SigmaModel.Proofs.Loc.Far.VertexBound
public import SigmaModel.Proofs.Loc.Far.Rates
import SigmaModel.Proofs.Bg.Lp.Moments.DividedDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential rectangular changes imply exponential ordered derivatives (L3010–L3019). -/

public section

namespace SigmaModel.LocFar

open Classical

/-- The order-dependent difference step leaves the same exponential rate in the rectangle
term and in the one-higher derivative error. -/
theorem cubeDecay {G : Type} [Fintype G] {n r : ℕ}
    (w : LocWord G n) (hw : w.IsUnit) (hlen : w.length = r)
    (q : Config G n) (j k : Fin w.length) (hne : (w.get j).1 ≠ (w.get k).1)
    (U : Config G n → ℝ) (F : (G → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hU : ∀ p, U p = F (Bg.ambientConfig p)) {B C a R b ε u : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : 1 ≤ b) (ht : (r : ℝ) * Real.exp (-(a * R)) ≤ ε * u / 8)
    (hjet : ∀ w' : LocWord G n, w'.length = w.length + 1 → w'.IsUnit →
      ∀ p, |locWordDeriv w' U p| ≤ B * b ^ (r + 1))
    (hrect : ∀ (p : Config G n) (v z : Sph n),
      let x := (w.get j).1
      let y := (w.get k).1
      LocRegionNear q p ε u → LocRegionNear q (Function.update p x v) ε u →
      LocRegionNear q (Function.update p y z) ε u →
      LocRegionNear q (Function.update (Function.update p x v) y z) ε u →
      |rectangle U p x y v z| ≤ C * b ^ 5 * Real.exp (-((r + 1 : ℕ) * a * R))) :
    |locWordDeriv w U q| ≤ (r * B + (2 : ℝ) ^ r * C) *
      b ^ max (r + 1) 5 * Real.exp (-(a * R)) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨hs, hcu⟩ := timeDerivativeBound w hw q U F hF hU _ hjet
  let τ := Real.exp (-(a * R))
  let δ := C * b ^ 5 * Real.exp (-((r + 1 : ℕ) * a * R))
  have hsum := flowCubeBound w hw q j k hne (Real.exp_pos _).le
    (show (w.length : ℝ) * τ ≤ ε * u / 8 by simpa [hlen, τ] using ht)
    (show 0 ≤ δ by unfold δ; positivity) U hrect
  have h := derivativeBound Bg.DividedDifference.proof w.length (Real.exp_pos _)
    (show 0 ≤ B * b ^ (r + 1) by positivity) (fun t => U (locSpinFlow w t q)) hs
    (fun s _ => hcu s) hsum
  change |locWordDeriv w U q| ≤ _ at h
  rw [hlen] at h
  refine h.trans ?_
  change r * (B * b ^ (r + 1)) * τ + (2 : ℝ) ^ r * δ / τ ^ r ≤ _
  have hdiv : (2 : ℝ) ^ r * δ / τ ^ r = (2 : ℝ) ^ r * C * b ^ 5 * τ := by
    unfold δ τ
    simp only [mul_assoc, mul_div_assoc]
    rw [← mul_assoc ((r + 1 : ℕ) : ℝ) a R, dividedExponential]
  rw [hdiv]
  have ha₁ := pow_le_pow_right₀ hb (le_max_left (r + 1) 5)
  have ha₂ := pow_le_pow_right₀ hb (le_max_right (r + 1) 5)
  nlinarith [mul_le_mul_of_nonneg_left ha₁ (show 0 ≤ r * B * τ by positivity),
    mul_le_mul_of_nonneg_left ha₂ (show 0 ≤ (2 : ℝ) ^ r * C * τ by positivity)]

end SigmaModel.LocFar
