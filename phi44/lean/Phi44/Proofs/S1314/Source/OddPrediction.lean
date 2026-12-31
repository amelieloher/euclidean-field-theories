module

public import Phi44.Defs.S8b.Waves
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The prediction of a spin wave is odd, as used in line 4613
of the paper. -/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Source

private theorem integral_gibbsLaw_neg {N : ℕ} [NeZero N] (H H' : TorusField N → ℝ)
    (hH : ∀ φ, H' (-φ) = H φ) (F : TorusField N → ℂ) :
    (∫ φ, F φ ∂gibbsLaw H') = ∫ φ, F (-φ) ∂gibbsLaw H := by
  let A : Matrix (TorusSite N) (TorusSite N) ℝ := -1
  have hA : Matrix.det A ≠ 0 := by simp [A, Matrix.det_neg]
  have he : ⇑(Matrix.toLin' A) = fun x : TorusField N => -x := by
    funext x
    change A *ᵥ x = -x
    simp only [A, Matrix.neg_mulVec, Matrix.one_mulVec]
  let : (volume : Measure (TorusField N)).IsNegInvariant := ⟨by
    change Measure.map (fun x : TorusField N => -x) volume = volume
    rw [← he, Real.map_matrix_volume_pi_eq_smul_volume_pi hA]
    simp [A, Matrix.det_neg, abs_inv, abs_pow]⟩
  have hZ : (∫ x, Real.exp (-H' x)) = ∫ x, Real.exp (-H x) := by
    calc
      _ = ∫ x, Real.exp (-H' (-x)) := (integral_neg_eq_self _ volume).symm
      _ = _ := by simp only [hH]
  simp only [gibbsLaw, integral_tilted, hZ]
  calc
    _ = ∫ x, (Real.exp (-H' (-x)) / ∫ y, Real.exp (-H y)) • F (-x) :=
      (integral_neg_eq_self _ volume).symm
    _ = _ := by simp only [hH]

private theorem wave_neg {N : ℕ} [NeZero N] (k : TorusSite N) (φ : TorusField N) :
    wave k (-φ) = -wave k φ := by
  simp only [wave, Pi.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]

/-- Reflection of every spin commutes with the posterior of each
observation. Removing a linear wave preserves oddness. -/
public theorem predictionPerp_odd (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ)
    (hEven : ∀ n ≤ M, ∀ φ, flowEnergy b Q M mass g n (-φ) = flowEnergy b Q M mass g n φ)
    (p : TorusSite (levelSide Q b M 0)) (j : ℕ) (hj : j ≤ M) :
    ∀ φ, predictionPerp b Q M mass g j p (-φ) = -predictionPerp b Q M mass g j p φ := by
  have hP (n : ℕ) (hn : n ≤ M) : ∀ φ,
      predict b Q M mass g (wave p) n (-φ) = -predict b Q M mass g (wave p) n φ := by
    induction n with
    | zero =>
      intro φ
      unfold predict spinCondExp spinConditionalLaw
      have h (x : TorusField (levelSide Q b M 0)) :
          spinPotential (levelSide Q b M 0) mass g (-φ) (-x) =
            spinPotential (levelSide Q b M 0) mass g φ x := by
        unfold spinPotential
        exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.neg_apply]; ring
      rw [integral_gibbsLaw_neg _ _ h]
      simp_rw [wave_neg, integral_neg]
    | succ n ih =>
      intro φ
      simp only [predict, dite_eq_left hn]
      let E := stepEnergy b Q M mass g n
      let F := transportFun (levelSide_succ Q b M n hn) (predict b Q M mass g (wave p) n)
      change condExpStep b E F (-φ) = -condExpStep b E F φ
      unfold condExpStep conditionalLaw
      have hE (x : TorusField (b * levelSide Q b M (n + 1))) : E (-x) = E x := by
        rw [show E = transportEnergy (levelSide_succ Q b M n hn)
          (flowEnergy b Q M mass g n) from stepEnergy_eq _ _ _ _ _ _ hn]
        exact hEven n (by omega) _
      have h (x : TorusField (b * levelSide Q b M (n + 1))) :
          conditionalPotential b E (-φ) (-x) = conditionalPotential b E φ x := by
        simp only [conditionalPotential, hE, Matrix.mulVec_neg, Pi.neg_apply, neg_sub_neg]
        congr 2
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [integral_gibbsLaw_neg _ _ h]
      have hF (x : TorusField (b * levelSide Q b M (n + 1))) : F (-x) = -F x := ih (by omega) _
      simp_rw [hF, integral_neg]
  intro φ
  simp only [predictionPerp, perpPart, hP j hj, wave_neg, mul_neg, neg_sub_neg]
  abel

end Phi44.Proofs.Source
