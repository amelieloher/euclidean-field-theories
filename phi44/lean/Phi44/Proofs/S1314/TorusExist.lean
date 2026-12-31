module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.TorusExist.Ode
import Phi44.Proofs.S1314.TorusExist.Version
import Phi44.Proofs.S1314.TorusExist.Noise

/-!
# Background: existence of the torus Langevin dynamics (paper line 4452)

`Phi44.Proofs.torusLangevinExists : Phi44.TorusLangevinExists.Stmt`, unconditional.

Proof. Write `φ = ψ + √2 W`, where `W(t, x)` is a continuous version of the Brownian motion `ξ(1_{[0,t]×{x}})`
(`exists_continuous_version`: Kolmogorov–Chentsov for the Gaussian increments of `Noise.lean`), continuous for **every** `ω`,
and `ψ` solves the random ODE `ψ' = F(ψ + √2 W)`, `ψ(0) = φ₀ − √2 W(0)`, which has a global solution for every `ω`
(`exists_global_solution`: the cubic term `−gφ³`, `g > 0`, gives the energy estimate
`⟨ψ, F(ψ + w)⟩ ≤ C (1 + ∑ w⁴)`, so there is no explosion). The structure `IsTorusLangevinSolution` asks for no measurability of
`φ(t)` for `t > 0`: the law and the independence are those of `φ 0 = φ₀`, the paths are continuous for every `ω`, and the integral
identity holds for every `ω` outside the null set where `W_x(t) ≠ ξ(1_{[0,t]×{x}})` or `ξ(1_{[0,0]×{x}}) ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Set

namespace Phi44.Proofs

open TorusExist in
private lemma ftc_coord {L : ℕ} [NeZero L] (m g : ℝ) (ψ w : ℝ → TorusField L) (hw : Continuous w)
    (hψ : ∀ t, 0 ≤ t → HasDerivWithinAt ψ (drift L m g (ψ t + w t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t)
    (x : TorusSite L) :
    ∫ s in (0 : ℝ)..t, drift L m g (ψ s + w s) x = ψ t x - ψ 0 x := by
  have hcont : ContinuousOn ψ (Ici 0) := fun s hs => (hψ s hs).continuousWithinAt
  have hcoord : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r => ψ r x) (drift L m g (ψ s + w s) x) (Ici 0) s :=
    fun s hs => hasDerivWithinAt_pi.1 (hψ s hs) x
  have hF : ContinuousOn (fun s => drift L m g (ψ s + w s) x) (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => ψ s + w s) (Icc 0 t) :=
      (hcont.mono fun s hs => hs.1).add hw.continuousOn
    exact (continuous_apply x).comp_continuousOn
      ((drift_contDiff (L := L) m g).continuous.comp_continuousOn h1)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun s hs => (hcoord s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hcoord s hs.1.le).mono fun r hr => mem_Ici.2 (hs.1.le.trans (le_of_lt hr)))
    (hF.intervalIntegrable_of_Icc ht)

open TorusExist in
/-- **Background: existence of the torus Langevin dynamics** (paper line 4452, "a finite system with smooth coefficients"). -/
public theorem torusLangevinExists : Phi44.TorusLangevinExists.Stmt := by
  intro L _ m g hg Ω _ P _ ξ φ₀ μ hξ hlaw hindep
  -- continuous versions of the Brownian motions
  have hB : ∀ x : TorusSite L, ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous fun t => B t ω) ∧
      ∀ t, 0 ≤ t → B t =ᵐ[P] fun ω => ξ (torusTimeSiteIndicator t x) ω := fun x =>
    exists_continuous_version P (fun t ω => ξ (torusTimeSiteIndicator t x) ω)
      (fun s t hs hst => site_increment_law hξ x hs hst)
  choose B hBc hBae using hB
  -- the shifted noise, continuous in `t` for every `ω`
  set w : Ω → ℝ → TorusField L := fun ω t x => √2 * B x t ω with hw
  have hwc : ∀ ω, Continuous (w ω) := fun ω => continuous_pi fun x => (hBc x ω).const_mul _
  -- the random ODE
  have hsol : ∀ ω, ∃ ψ : ℝ → TorusField L, ψ 0 = φ₀ ω - w ω 0 ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt ψ (drift L m g (ψ t + w ω t)) (Ici 0) t :=
    fun ω => exists_global_solution m g hg (w ω) (hwc ω) (φ₀ ω - w ω 0)
  choose ψ hψ0 hψ using hsol
  have hφ0 : (fun t ω => ψ ω t + w ω t) 0 = φ₀ := by
    funext ω
    simp [hψ0]
  have hφ0' : (fun ω => ψ ω 0 + w ω 0) = φ₀ := hφ0
  refine ⟨fun t ω => ψ ω t + w ω t, hφ0, ?_⟩
  refine ⟨hξ, by rw [hφ0']; exact hlaw, by rw [hφ0']; exact hindep, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun ω x => ?_
    have h1 : ContinuousOn (fun t => ψ ω t x) (Ici 0) :=
      continuousOn_pi.1 (fun t ht => (hψ ω t ht).continuousWithinAt) x
    exact h1.add ((continuous_apply x).comp (hwc ω)).continuousOn
  · intro t ht x
    filter_upwards [hBae x t ht, site_zero_ae hξ x, hBae x 0 le_rfl] with ω h1 h2 h3
    have hftc := ftc_coord m g (ψ ω) (w ω) (hwc ω) (hψ ω) ht x
    have hw0 : w ω 0 x = 0 := by
      simp only [hw]; rw [h3, h2]; simp
    have hwt : w ω t x = √2 * ξ (torusTimeSiteIndicator t x) ω := by
      simp only [hw]; rw [h1]
    have hint : (∫ s in (0 : ℝ)..t, torusLangevinDrift L m g ((fun t ω => ψ ω t + w ω t) s ω) x) =
        ψ ω t x - ψ ω 0 x := hftc
    rw [hint]
    show ψ ω t x + w ω t x = ψ ω 0 x + w ω 0 x + (ψ ω t x - ψ ω 0 x) + √2 * ξ (torusTimeSiteIndicator t x) ω
    rw [hw0, hwt]; ring

end Phi44.Proofs
