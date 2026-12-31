module

public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S7b.Shift.LinkPrep

/-! On the tuned torus the spin posterior is strictly convex, and each
subsequent posterior has the coercivity required by (e.gradient). -/

open Filter
open scoped Topology Matrix

namespace Phi44.Proofs.EChain

private theorem scheduled_mass_le {b M j : ℕ} [NeZero b] {θ : ℝ} (hθ : 0 < θ) (hj : j < M) :
    schedAt b M θ j ≤ θ / (b : ℝ) ^ 2 := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (NeZero.pos b)
  have he : (b : ℝ) ^ (2 * ((j : ℤ) - M)) ≤ (b : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hb (by omega)
  calc
    _ ≤ θ * (b : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left he hθ.le
    _ = _ := by rw [_root_.zpow_neg, zpow_ofNat]; ring

private theorem stepAdmissible_cast {b m N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {A : AdmConstants} {a : ℝ} (h : N = N') {V : TorusField N → ℝ}
    (hV : IsStepAdmissible A b m N a V) :
    IsStepAdmissible A b m N' a (fun z => V (castField h.symm z)) := by
  subst N'
  exact hV

private theorem mass_positive (D : TunedSetup) {g : ℝ} (T : TunedFlow D g) {M : ℕ}
    (hM : 1 ≤ M) (hθ : D.θ ∈ Set.Ioc 0 (1 / 2)) (hg : D.Cbar * g < 64) :
    0 < 64 + T.lam M := by
  let t := schedAt D.b M D.θ 0
  have ht : 0 ≤ t := by exact mul_nonneg hθ.1.le (zpow_nonneg (Nat.cast_nonneg _) _)
  have ht' : t ≤ 1 := by
    have hh := scheduled_mass_le (b := D.b) hθ.1 (show 0 < M by omega)
    have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    exact hh.trans (div_le_one_of_le₀ (hθ.2.trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans
      (one_le_pow₀ hb))) (by positivity))
  have hcenter : 0 ≤ bandCentre t := by
    unfold bandCentre
    exact div_nonneg ht (by linarith only [ht'])
  have hmass := T.isTunedMass M hM
  change IsStopMass D.b D.Q M D.θ g M D.θ D.Cbar D.K' (T.lam M) at hmass
  have htune : |T.lam M - bandCentre t| ≤ D.Cbar * g := hmass.1.1
  linarith only [(abs_le.mp htune).1, hcenter, hg]

/-- At sufficiently small bare coupling, all the one-step convexity hypotheses
hold simultaneously for the tuned flow. -/
public theorem tunedStepRegular (hMix : MixtureCoercivity.Stmt) (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M, 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      0 < 64 + T.lam M ∧ ∀ j (hj : j < M),
        HasBoundedHigherDerivs (Ch.stepEnergy j hj) ∧
        ∃ c > (0 : ℝ), ∀ s, HessianGE c (conditionalPotential D.b (Ch.stepEnergy j hj) s) := by
  obtain ⟨c, hc, hMix⟩ := hMix
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨c₀, hc₀, hMix⟩ := (hpos.and hMix).exists
  obtain ⟨ϱ, hMix, hTune⟩ := (hMix.and hTune).exists
  unfold TunedSetup.Eventually
  filter_upwards [hMix, hTune] with κ hMix hTune
  obtain ⟨δ, hMix, hTune⟩ := (hMix.and hTune).exists
  obtain ⟨Λ, hMix, hTune⟩ := (hMix.and hTune).exists
  obtain ⟨ζ, hζ, hMix⟩ := (hpos.and hMix).exists
  obtain ⟨ϱ', hMix, hTune⟩ := (hMix.and hTune).exists
  filter_upwards [hMix, hTune, eventually_ge_atTop (3 : ℕ)] with b hMix hTune hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨ε, hε, hMix⟩ := (hpos.and hMix).exists
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc 0 (1 / 2) :=
    hpos.and (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num)))
  filter_upwards [hTune hodd, hθ] with θ hTune hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hTune⟩ := hTune.exists
  obtain ⟨ς, hTune⟩ := hTune.exists
  obtain ⟨K, hTune⟩ := (hTune Q hratio).exists
  obtain ⟨_, _, _, _, hTune⟩ := hTune
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune] with K' hTune
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, max K 0 * Real.sqrt (2 * g) < ε := by
    apply nhdsWithin_le_nhds
    have hn : Continuous (fun x : ℝ => max K 0 * Real.sqrt (2 * x)) := by fun_prop
    exact hn.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
  have hmass : ∀ᶠ g : ℝ in 𝓝[>] 0, Cbar * g < 64 := by
    apply nhdsWithin_le_nhds
    exact (continuous_const.mul continuous_id).continuousAt.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hTune, hsmall, hmass] with g hTune hsmall hmass
  intro T M hM Ch
  refine ⟨mass_positive _ T hM hθ hmass, fun j hj => ?_⟩
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨α, β, hα, hβ, hCoords, hInfo⟩ :=
    (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hFamilies⟩ := hCoords.exists_isFlowCoords
  have h := hInfo ν rem gm hFamilies
  obtain ⟨_, hAdm, _, _, _, hcoupling, _⟩ := (h.1 j hj.le).2.2.2 (T.lam M) ⟨hα, hβ⟩
  have hbase := (h.2.2.2.2 j hj.le).1
  have ht : s.sched j ≤ θ / (b : ℝ) ^ 2 := by
    simpa only [s, Stop.sched_eq, Stop.last] using scheduled_mass_le hθ.1 hj
  have hs : K * Real.sqrt (gm j (T.lam M)) ≤ ε := by
    calc
      _ ≤ max K 0 * Real.sqrt (2 * g) := mul_le_mul (le_max_left _ _)
        (Real.sqrt_le_sqrt hcoupling) (Real.sqrt_nonneg _) (le_max_right _ _)
      _ ≤ ε := hsmall.le
  let N := levelSide Q b M (j + 1)
  have hEven : Even N := hratio.2.2.1.mul_right _
  have hadm : IsStepAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b j
      (b * N) (K * Real.sqrt (gm j (T.lam M))) (Ch.stepEnergy j hj) :=
    stepAdmissible_cast (Ch.side_step j hj) ⟨hAdm, _, _, ht, hbase⟩
  obtain ⟨hr, hh⟩ := hMix θ hθ Λ' ς hodd N hEven j _ (shift_mixture_self hs hadm)
  exact ⟨hr, c * ((b : ℝ) ^ 2)⁻¹, by positivity, shift_mixture_hessianGE hc hc₀.le hζ.le hr hh⟩

end Phi44.Proofs.EChain
