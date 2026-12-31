module

public import Phi44.Proofs.S1011.Cum.ReferenceDifference
public import Phi44.Proofs.S1011.Cum.MatchedAdmissibility
public import Phi44.Proofs.S1011.Cum.LevelTransport
import Phi44.Proofs.S1011.Cum.PrimeEnergy

/-!
# The perturbation of the Gaussian potential on a matched link

Transfer the derivative estimate at the native level of the smaller torus
and change the reference precision, as at paper line 3718.
-/

public section

open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

theorem matched_reference_derivBounds {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {M i : ℕ} (hM : 1 ≤ M) (hi : 1 ≤ i) (hiM : i < M)
    (ν : ℝ) {a d ρ : ℝ} (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    (hreg : ContDiff ℝ ∞ (primeEnergy T M i))
    (hSym : ((refCov D.b i (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹).IsSymm)
    (hMat : ∀ x y, |(refCov D.b i (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹ x y -
      (refCov D.b (i - 1) (D.levSide M i) ν (schedAt D.b M D.θ i))⁻¹ x y| ≤
        d * Real.exp (-ρ * torusDist x y))
    (hNative :
      let t := schedAt D.b (M - 1) D.θ (i - 1)
      let H := flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (i - 1)
      let C := (refCov D.b (i - 1) (D.levSide (M - 1) (i - 1)) ν t)⁻¹
      ∀ φ,
      (∀ x, |derivEntry 1 H φ ![x] - (C *ᵥ φ) x| ≤ a * envGrowth (ρ / 4) 1 ![x] φ) ∧
      ∀ x y, |hessian H φ x y - C x y| ≤ a * envGrowth (ρ / 4) 1 ![x, y] φ) :
    let V := refQuad D.b i (D.levSide M i) ν (schedAt D.b M D.θ i)
    let G := fun x => toStep hiM (primeEnergy T M i) x - toStep hiM V x
    DerivBound (ρ / 4) 1 G (a + d) ∧ DerivBound (ρ / 4) 2 G (a + d) := by
  let t := schedAt D.b M D.θ i
  let H := primeEnergy T M i
  let C := (refCov D.b (i - 1) (D.levSide M i) ν t)⁻¹
  let P := (refCov D.b i (D.levSide M i) ν t)⁻¹
  have move {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N')
      (F : TorusField N → ℝ)
      (h : ∀ φ,
        (∀ x, |derivEntry 1 F φ ![x] - ((refCov D.b (i - 1) N ν t)⁻¹ *ᵥ φ) x| ≤
          a * envGrowth (ρ / 4) 1 ![x] φ) ∧
        ∀ x y, |hessian F φ x y - (refCov D.b (i - 1) N ν t)⁻¹ x y| ≤
          a * envGrowth (ρ / 4) 1 ![x, y] φ) :
      ∀ φ,
        (∀ x, |derivEntry 1 (transportEnergy e F) φ ![x] -
          ((refCov D.b (i - 1) N' ν t)⁻¹ *ᵥ φ) x| ≤ a * envGrowth (ρ / 4) 1 ![x] φ) ∧
        ∀ x y, |hessian (transportEnergy e F) φ x y - (refCov D.b (i - 1) N' ν t)⁻¹ x y| ≤
          a * envGrowth (ρ / 4) 1 ![x, y] φ := by
    subst N'
    exact h
  have hN :
      ∀ φ, (∀ x, |derivEntry 1 H φ ![x] - (C *ᵥ φ) x| ≤ a * envGrowth (ρ / 4) 1 ![x] φ) ∧
      ∀ x y, |hessian H φ x y - C x y| ≤ a * envGrowth (ρ / 4) 1 ![x, y] φ := by
    dsimp only [H, C]
    rw [primeEnergy, dite_eq_left hi]
    apply move
    dsimp only at hNative
    rwa [schedAt_prime _ _ _ _ hM hi] at hNative
  obtain ⟨h₁, h₂⟩ := reference_energy_difference H hreg C P hSym
    (r := ρ) (ρ := ρ / 4) (by linarith) hd (fun x y => (abs_sub_comm _ _).trans_le (hMat x y))
    (fun φ => (hN φ).1) (fun φ => (hN φ).2)
  let e := levelSide_succ D.Q D.b M i hiM
  let V := refQuad D.b i (D.levSide M i) ν t
  let G := fun x => H x - V x
  have h₁' : DerivBound (ρ / 4) 1 G (a + d) := h₁
  have h₂' : DerivBound (ρ / 4) 2 G (a + d) := h₂
  have hh (k : ℕ) (hk : DerivBound (ρ / 4) k G (a + d)) :
      DerivBound (ρ / 4) k (fun x => toStep hiM H x - toStep hiM V x) (a + d) := by
    have hg : (fun x => toStep hiM H x - toStep hiM V x) = transportEnergy e G := by
      exact (transport_energy_difference e H V).symm
    rw [hg]
    exact transport_deriv_bound e hk
  exact ⟨hh 1 h₁', hh 2 h₂'⟩

end Phi44.Proofs.Cum
