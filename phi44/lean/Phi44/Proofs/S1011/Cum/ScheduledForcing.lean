module

public import Phi44.Proofs.S1011.Cum.GaussianForcing
public import Phi44.Proofs.S1011.Cum.ScheduledWick
public import Phi44.Proofs.S1011.Cum.LevelTransport

/-!
# Gaussian forcing on a scheduled link

The Gaussian computation at paper lines 3726–3735, with the fine
torus written on its level side and the next covariance at its
scheduled mass.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

theorem scheduled_gaussian_forcing (hRef : GaussianReference.Stmt) (hQuad : GibbsLaw.quadratic.Stmt)
    (hChain : ReferenceChain.Stmt) (hComp : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ B > (0 : ℝ), ∀ (Q M i : ℕ) [NeZero Q], Even Q → ∀ (hi : i < M) (ν θ : ℝ),
    ν ∈ Set.Icc (1 / 2 : ℝ) 2 → 0 < θ →
    schedAt b M θ i ∈ Set.Ioc (0 : ℝ) 1 → schedAt b M θ (i + 1) ≤ 1 →
    1 ≤ schedAt b M θ i * (levelSide Q b M i : ℝ) ^ 2 →
    ∀ H : TorusField (levelSide Q b M i) → ℝ, HasExpGrowthDerivs (toStep hi H) →
    ∀ (q ρ : ℝ), 0 ≤ ρ → ∀ y : Fin 4 → TorusSite (levelSide Q b M i),
    let C := refCov b i (levelSide Q b M i) ν (schedAt b M θ i)
    let D := refCov b (i + 1) (levelSide Q b M (i + 1)) ν (schedAt b M θ (i + 1))
    let J := scheduledMean b Q M i (i + 1) (Nat.le_succ _) hi ν θ
    let V := refQuad b i (levelSide Q b M i) ν (schedAt b M θ i)
    let P := quarticProfile b i (levelSide Q b M i) ν (schedAt b M θ i)
    let Θ := contract (fun _ => C) P y - contract (fun _ => J * D * Jᵀ) P y
    let cov := fun z => covariance (toStep hi (wickProduct C 4 y)) (toStep hi H)
      (conditionalLaw b (toStep hi V) z)
    let μ := refLaw b (i + 1) (levelSide Q b M (i + 1)) ν (schedAt b M θ (i + 1))
    Integrable cov μ ∧ |(∫ z, cov z ∂μ) - 6 * q * Θ| ≤
      B * norm4 ρ (fun u => refAvgDeriv b i (levelSide Q b M i) ν (schedAt b M θ i) 4 H u - 6 * q * P u) ∧
    |Θ| ≤ B * norm4 ρ P := by
  obtain ⟨B, hB, hmain⟩ := gaussian_forcing_bound hRef hQuad hChain b hb ho
  refine ⟨B, hB, fun Q M i _ hQ hi ν θ hν hθ ht ht' hsize H hH q ρ hρ y => ?_⟩
  let L := levelSide Q b M i
  let N := levelSide Q b M (i + 1)
  let t := schedAt b M θ i
  let t' := schedAt b M θ (i + 1)
  let e : L = b * N := levelSide_succ Q b M i hi
  let J := scheduledMean b Q M i (i + 1) (Nat.le_succ _) hi ν θ
  have htEq : t' = (b : ℝ) ^ 2 * t := by
    have hh := scheduled_mass_div (b := b) M i (i + 1) (Nat.le_succ _) θ
    rw [show i + 1 - i = 1 by omega, pow_one, div_eq_iff (pow_ne_zero 2 (by exact_mod_cast NeZero.ne b))] at hh
    exact hh.trans (mul_comm _ _)
  have size' : 1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 := by rw [← e]; exact hsize
  have hJ (x : TorusSite L) (u : TorusSite N) :
      J x u = refJ b i N ν t (siteCast e x) u :=
    scheduledMean_link hComp b Q M i ho hi ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1) hθ x u
  have link (L₀ : ℕ) [NeZero L₀] (e₀ : L₀ = b * N)
      (J₀ : Matrix (TorusSite L₀) (TorusSite N) ℝ)
      (hj : ∀ x u, J₀ x u = refJ b i N ν t (siteCast e₀ x) u)
      (F : TorusField L₀ → ℝ) (hF : HasExpGrowthDerivs (transportEnergy e₀ F))
      (y₀ : Fin 4 → TorusSite L₀) :
      let C := refCov b i L₀ ν t
      let D := refCov b (i + 1) N ν t'
      let V := refQuad b i L₀ ν t
      let P := quarticProfile b i L₀ ν t
      let Θ := contract (fun _ => C) P y₀ - contract (fun _ => J₀ * D * J₀ᵀ) P y₀
      let cov := fun z => covariance (transportEnergy e₀ (wickProduct C 4 y₀)) (transportEnergy e₀ F)
        (conditionalLaw b (transportEnergy e₀ V) z)
      let μ := refLaw b (i + 1) N ν t'
      Integrable cov μ ∧ |(∫ z, cov z ∂μ) - 6 * q * Θ| ≤
        B * norm4 ρ (fun u => refAvgDeriv b i L₀ ν t 4 F u - 6 * q * P u) ∧
      |Θ| ≤ B * norm4 ρ P := by
    subst L₀
    have hj' : J₀ = refJ b i N ν t := Matrix.ext (fun x u => hj x u)
    subst J₀
    dsimp only
    rw [htEq]
    exact hmain N (hQ.mul_right _) i ν hν t ht (htEq ▸ ht') size' F hF q ρ hρ y₀
  exact link L e J hJ H hH y

end Phi44.Proofs.Cum
