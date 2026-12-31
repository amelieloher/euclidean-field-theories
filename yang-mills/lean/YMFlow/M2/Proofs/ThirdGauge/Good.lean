module

public import YMFlow.M2.Proofs.ThirdGauge.Decomp
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02

/-!
# x.thirdgauge: (e.reset) on the good events (10:298-305)

If `X_{m'} = X̃ + ∇φ` with `X̃ = A + Z̃`, `|A| ≤ (log β)^D/2`, `|Z̃| ≤ (log β)^2` on `Y_{m'}(f)`,
`|X_{m'}|_{f,D'} ≤ (log β)^{D'}` and `|X̃|_{f,D+2} ≤ (log β)^{D+2}`, then
`‖D³𝓡(X_{m'})‖_{f,0} ≤ ‖D³𝓡‖_* + (Local) + (l.gauge)`: truncate `X̃` to `Y_{m'}(f)` (l.localisation
`Local`), normalise `φ` at `f.1` and bound it by summing `∇φ = X_{m'} - X̃` along a path (l.gauge).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem rpow_mono_exp {L a b : ℝ} (hL : 1 ≤ L) (hab : a ≤ b) : L ^ a ≤ L ^ b :=
  Real.rpow_le_rpow_of_exponent_le hL hab

/-- `L^a (1+d)^a ≤ L^b (1+d)^b` for `L ≥ 1`, `a ≤ b`. -/
theorem weight_mono {L a b : ℝ} (hL : 1 ≤ L) (hab : a ≤ b) (d : ℕ) :
    L ^ a * (1 + (d : ℝ)) ^ a ≤ L ^ b * (1 + (d : ℝ)) ^ b :=
  mul_le_mul (rpow_mono_exp hL hab) (rpow_mono_exp (Lib.Misc.one_le_one_add d) hab)
    (Real.rpow_nonneg (by linarith [Lib.Misc.one_le_one_add d]) _) (Real.rpow_nonneg (by linarith) _)

/-- The potential, normalised at `f.1`, is bounded as l.gauge requires. -/
theorem phi_norm_le {L D' : ℝ} (hL : 2 ≤ L) (hD' : 0 ≤ D') (f : Link ℤ) (φ : Pt ℤ → Lie N)
    (hg : ∀ g, ‖grad φ g‖ ≤ 2 * L ^ D' * (1 + (ldist f g : ℝ)) ^ D') (y : Pt ℤ) :
    ‖φ y - φ f.1‖ ≤ L ^ (D' + 3) * (1 + (pdist f.1 y : ℝ)) ^ (D' + 3) := by
  have hL0 : 0 ≤ L ^ D' := Real.rpow_nonneg (by linarith) _
  have h := phi_bound φ f.1 (G0 := 2 * L ^ D') (by positivity) hD' (fun z i => hg (z, i)) y
  refine h.trans ?_
  set q : ℝ := 1 + (pdist f.1 y : ℝ)
  have hq : 1 ≤ q := Lib.Misc.one_le_one_add _
  have h1 : q ^ (D' + 1) ≤ q ^ (D' + 3) := rpow_mono_exp hq (by linarith)
  have h2 : L ^ (D' + 3) = L ^ D' * L ^ 3 := by
    rw [Real.rpow_add (by linarith)]; norm_cast
  have h3 : (8 : ℝ) ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3
    norm_num at this; linarith
  have hq0 : 0 ≤ q ^ (D' + 1) := Real.rpow_nonneg (by linarith) _
  rw [h2]
  calc 4 * (2 * L ^ D') * q ^ (D' + 1) = 8 * (L ^ D' * q ^ (D' + 1)) := by ring
    _ ≤ L ^ 3 * (L ^ D' * q ^ (D' + 3)) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h1 hL0) (by positivity) (by positivity)
    _ = _ := by ring

/-- The three-part split of the row norm. -/
theorem split3 {β : ℝ} (R : WeaklyLocal N β) (f : Link ℤ) (X0 Y Y' : Field ℤ (Lie N)) :
    wlRowNorm R 2 X0 f 0 ≤ wlRowNorm R 2 Y' f 0 +
      coefRowNorm (l' := 2) (fun es Xs => R.deriv Y es Xs - R.deriv Y' es Xs) f 0 +
      coefRowNorm (l' := 2) (fun es Xs => R.deriv X0 es Xs - R.deriv Y es Xs) f 0 := by
  have h := Lib.Gaussian.coefRowNorm_le_add3 (l' := 2) (d := fun es Xs => R.deriv X0 es Xs)
    (d1 := fun es Xs => R.deriv Y' es Xs)
    (d2 := fun es Xs => R.deriv Y es Xs - R.deriv Y' es Xs)
    (d3 := fun es Xs => R.deriv X0 es Xs - R.deriv Y es Xs) (a1 := 1) (a2 := 1) (a3 := 1) f 0
    fun es as => by
      simp only [one_mul]
      refine le_trans (le_of_eq ?_) ((enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _))
      congr 1; ring
  simpa [wlRowNorm] using h

/-- `L^2 ≤ L^D / 2` and `L^{D+2}` bounds for `L ≥ 2`, `D ≥ 3`. -/
theorem sq_le_half {L D : ℝ} (hL : 2 ≤ L) (hD : 3 ≤ D) : L ^ 2 ≤ L ^ D / 2 := by
  have h1 : L ^ (3 : ℝ) ≤ L ^ D := rpow_mono_exp (by linarith) hD
  have h2 : L ^ (3 : ℝ) = L * L ^ 2 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h3 : 2 * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  calc L ^ 2 = 2 * L ^ 2 / 2 := by ring
    _ ≤ L * L ^ 2 / 2 := by gcongr
    _ = L ^ (3 : ℝ) / 2 := by rw [h2]
    _ ≤ L ^ D / 2 := by gcongr

/-- **(e.reset) on the good events.** -/
theorem good_case {β' D D' : ℝ} (R : WeaklyLocal N β') (f : Link ℤ) (h2 : 2 ≤ Real.log β')
    (hD : 3 ≤ D) (hDD : D + 2 ≤ D') (X0 A Zt : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N)
    (hX0 : X0 = A + Zt + grad φ) (hA : ∀ g, ‖A g‖ ≤ Real.log β' ^ D / 2)
    (hZ : ∀ g ∈ nearLinks β' f, ‖Zt g‖ ≤ Real.log β' ^ 2)
    (hE2 : weightedSup X0 f D' ≤ ENNReal.ofReal (Real.log β' ^ D'))
    (hE3 : weightedSup (A + Zt) f (D + 2) ≤ ENNReal.ofReal (Real.log β' ^ (D + 2))) {a2 a3 : ℝ≥0∞}
    (hLc : ∀ Y Y' : Field ℤ (Lie N), (∀ g ∈ nearLinks β' f, Y g = Y' g) →
      coefRowNorm (l' := 2) (fun es Xs => R.deriv Y es Xs - R.deriv Y' es Xs) f 1 ≤ a2)
    (hGg : ∀ ψ : Pt ℤ → Lie N,
      (∀ y, ‖ψ y‖ ≤ Real.log β' ^ (D' + 3) * (1 + (pdist f.1 y : ℝ)) ^ (D' + 3)) →
      ∀ Y : Field ℤ (Lie N), weightedSup Y f (D' + 3) ≤ ENNReal.ofReal (Real.log β' ^ (D' + 3)) →
        coefRowNorm (l' := 2) (fun es Xs => R.deriv (Y + grad ψ) es Xs - R.deriv Y es Xs) f
          (D' + 3) ≤ a3) :
    wlRowNorm R 2 X0 f 0 ≤ starNorm R D + a2 + a3 := by
  set L := Real.log β'
  have hL1 : 1 ≤ L := by linarith
  have hD' : 0 ≤ D' := by linarith
  set Xtr := (nearLinks β' f).indicator (A + Zt)
  have hXtr : ∀ g, ‖Xtr g‖ ≤ L ^ D := fun g => by
    by_cases hg : g ∈ nearLinks β' f
    · simp only [Xtr]; rw [Set.indicator_of_mem hg, Pi.add_apply]
      have := sq_le_half h2 hD
      linarith [norm_add_le (A g) (Zt g), hA g, hZ g hg]
    · simp only [Xtr]; rw [Set.indicator_of_notMem hg, norm_zero]; exact Real.rpow_nonneg (by linarith) _
  have hstar : wlRowNorm R 2 Xtr f 0 ≤ starNorm R D := by
    unfold starNorm
    exact le_iSup_of_le f (le_iSup_of_le Xtr (le_iSup_of_le hXtr le_rfl))
  have hloc := (Lib.Misc.coefRowNorm_mono _ f (by norm_num : (0 : ℝ) ≤ 1)).trans
    (hLc (A + Zt) Xtr fun g hg => (Set.indicator_of_mem hg _).symm)
  have hAZ : ∀ g, ‖(A + Zt) g‖ ≤ L ^ (D + 2) * (1 + (ldist f g : ℝ)) ^ (D + 2) :=
    Lib.Misc.norm_le_of_weightedSup (Real.rpow_nonneg (by linarith) _) hE3
  have hgrad : ∀ g, ‖grad φ g‖ ≤ 2 * L ^ D' * (1 + (ldist f g : ℝ)) ^ D' := fun g => by
    have he : grad φ g = X0 g - (A + Zt) g := by rw [hX0]; simp
    rw [he]
    have h1 := Lib.Misc.norm_le_of_weightedSup (Real.rpow_nonneg (by linarith) _) hE2 g
    have h3 := (hAZ g).trans (weight_mono hL1 hDD (ldist f g))
    linarith [norm_sub_le (X0 g) ((A + Zt) g)]
  set φ' : Pt ℤ → Lie N := fun y => φ y - φ f.1
  have hφ' : grad φ' = grad φ := by
    funext e; simp only [grad, φ']; abel
  have hgauge := hGg φ' (fun y => phi_norm_le h2 hD' f φ hgrad y) (A + Zt)
    (Lib.OneStep.weightedSup_le_of fun g => (hAZ g).trans (weight_mono hL1 (by linarith) _))
  rw [hφ', ← hX0] at hgauge
  have hgauge' := (Lib.Misc.coefRowNorm_mono _ f (by linarith : (0 : ℝ) ≤ D' + 3)).trans hgauge
  exact (split3 R f X0 (A + Zt) Xtr).trans (add_le_add (add_le_add hstar hloc) hgauge')

end YMFlow.M2.Proofs.ThirdGauge
