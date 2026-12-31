module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S9.TunedTori

/-!
# Tuned masses and spin moments for Lemma 13.3

The last stop of Theorem 8.15 supplies the masses used in the torus limit
at paper line 4539. The mass band and (S3) are uniform in the depth.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.KLimit

/-- Tuned masses exist before any limits of flow coordinates are taken. -/
public theorem eventually_tuned_masses (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D =>
      (3 ≤ D.b) ∧ ∀ᶠ g in 𝓝[>] (0 : ℝ), ∃ lam : ℕ → ℝ,
        ∀ M : ℕ, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M) := by
  classical
  unfold TunedMass.Stmt at hTune
  obtain ⟨_, hTune⟩ := hTune.exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune] with κ hTune
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hTune⟩ := hTune.exists
  filter_upwards [hTune, eventually_ge_atTop (3 : ℕ)] with b hTune hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hTune hodd] with θ hTune
  obtain ⟨_, hTune⟩ := hTune.exists
  obtain ⟨_, hTune⟩ := hTune.exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨_, _, _, _, _, hTune⟩ := (hTune Q hratio).exists
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune] with K' hTune
  refine ⟨hb, ?_⟩
  filter_upwards [hTune] with g hTune
  have hex (M : ℕ) : ∃ mass, 1 ≤ M → IsTunedMass b Q M θ g Cbar K' mass := by
    by_cases hM : 1 ≤ M
    · let s := Stop.last b θ M hM hb hodd hratio.1
      obtain ⟨mass, hm⟩ := (hTune M s).1.exists
      exact ⟨mass, fun _ => hm⟩
    · exact ⟨0, fun h => (hM h).elim⟩
  exact Classical.skolem.mp hex

private theorem abs_tuned_mass_le {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hθ : D.θ ∈ Set.Ioo 0 1) (hg : g ∈ Set.Ioo 0 1) (M : ℕ) (hM : 1 ≤ M) :
    |T.lam M| ≤ |D.Cbar| + 2 := by
  let t := schedAt D.b M D.θ 0
  have ht0 : 0 ≤ t := by
    unfold t schedAt
    exact mul_nonneg hθ.1.le (zpow_nonneg (Nat.cast_nonneg _) _)
  have ht1 : t ≤ 1 := by
    have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    have hz : (2 * ((0 : ℤ) - M)) ≤ 0 := by omega
    have hp : (D.b : ℝ) ^ (2 * ((0 : ℤ) - M)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hb hz
    unfold t schedAt
    exact (mul_le_mul_of_nonneg_left hp hθ.1.le).trans (by simpa using hθ.2.le)
  have hc : |bandCentre t| ≤ 2 := by
    have hden : 0 < 1 - t / 64 := by linarith
    rw [bandCentre, abs_of_nonneg (div_nonneg ht0 hden.le), div_le_iff₀ hden]
    linarith
  have hband : |T.lam M - bandCentre t| ≤ D.Cbar * g := (T.isTunedMass M hM).1.1
  calc
    |T.lam M| ≤ |T.lam M - bandCentre t| + |bandCentre t| := by
      simpa only [sub_add_cancel] using abs_add_le (T.lam M - bandCentre t) (bandCentre t)
    _ ≤ |D.Cbar| + 2 :=
      add_le_add (hband.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hg.1.le).trans
        (mul_le_of_le_one_right (abs_nonneg _) hg.2.le))) hc

private theorem secondMoment_le {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (z : TorusSite L) {B : ℝ} (hB : 0 < B)
    (h : (∫⁻ ψ, ‖(ψ : TorusField L) z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (B * Real.sqrt 2)) :
    ∫ ψ, ψ z ^ 2 ∂μ ≤ (B * Real.sqrt 2) ^ 2 := by
  have hsq := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show 1 / (2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg hB.le (Real.sqrt_nonneg _))] at hsq
  have hpoint (ψ : TorusField L) : ‖ψ z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (ψ z ^ 2) := by
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpoint] at hsq
  have hm : Measurable fun ψ : TorusField L => ψ z ^ 2 := by fun_prop
  have hnonneg : 0 ≤ᵐ[μ] fun ψ : TorusField L => ψ z ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun ψ : TorusField L => ψ z ^ 2) μ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr
      (hsq.trans_lt ENNReal.ofReal_lt_top)⟩
  calc
    ∫ ψ, ψ z ^ 2 ∂μ = (∫⁻ ψ, ENNReal.ofReal (ψ z ^ 2) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae hnonneg hi.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal ((B * Real.sqrt 2) ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
    _ = _ := ENNReal.toReal_ofReal (sq_nonneg _)

/-- The last bound of (e.Abounds) at line 4527, with the constant chosen
before the smallness threshold for the coupling. -/
public theorem eventually_mass_add_secondMoment (hF : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
      ∀ M : ℕ, 1 ≤ M → T.lam M + 3 * g * ∫ ψ, ψ 0 ^ 2 ∂T.gibbs M ≤ C := by
  obtain ⟨_, _, hF⟩ := hF
  obtain ⟨_, hF⟩ := hF.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun κ => ?_
  filter_upwards [hF, eventually_ge_atTop (3 : ℕ)] with b hF hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hF hodd, Ioo_mem_nhdsGT zero_lt_one] with θ hF hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hF Q hratio] with Cbar hF
  filter_upwards [hF] with K' hF
  obtain ⟨B, hB, hF⟩ := hF
  refine ⟨|Cbar| + 2 + 3 * (B * Real.sqrt 2) ^ 2, by positivity, ?_⟩
  filter_upwards [hF, Ioo_mem_nhdsGT zero_lt_one] with g hF hg
  intro T M hM
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  have hh := hF M s (T.lam M) (T.isTunedMass M hM) _ r _ hr 0 (Nat.zero_le _)
  have hm := secondMoment_le 0 hB ((hh.2.2.1 2 le_rfl).2 0)
  have hlam := (le_abs_self (T.lam M)).trans (abs_tuned_mass_le T hθ hg M hM)
  refine add_le_add hlam ?_
  exact (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) hg.1.le)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hg.2]) (sq_nonneg _))

end Phi44.Proofs.KLimit
