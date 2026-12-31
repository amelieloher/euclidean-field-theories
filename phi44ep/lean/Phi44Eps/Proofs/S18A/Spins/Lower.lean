module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S15.Rate.Main
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S15.Rate.Torus
import Phi44Eps.Proofs.S18A.ToSpins.Length

/-!
# Lower bound for the inverse mobility
Proof of Proposition 18.6, paper lines 7969–7976.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.SpinCost

theorem criticalCost_le_const {ε : ℝ} {g : ℝ≥0∞} {s₀ r : ℝ} {a : ℝ≥0∞}
    (h : CloseToCriticality ε g fun lam n => (ObsModel.mk ε g lam n s₀).cost r ≤ a) :
    criticalCost ε g s₀ r ≤ a := by
  have hh : ∀ᶠ lam in 𝓝[>] criticalMass ε g, ∀ᶠ n : ℕ+ in atTop,
      (ObsModel.mk ε g lam n s₀).cost r ≤ a := h
  exact limsup_le_of_le (h := hh.mono fun _ h => limsup_le_of_le (h := h))

theorem eventually_cost_lt {ε : ℝ} {g : ℝ≥0∞} {s₀ r : ℝ} {a : ℝ≥0∞}
    (h : criticalCost ε g s₀ r < a) :
    CloseToCriticality ε g fun lam n => (ObsModel.mk ε g lam n s₀).cost r < a := by
  have hh : ∀ᶠ lam in 𝓝[>] criticalMass ε g, limsup
      (fun n : ℕ+ => (ObsModel.mk ε g lam n s₀).cost r) atTop < a :=
    eventually_lt_of_limsup_lt h
  exact hh.mono fun _ hl => eventually_lt_of_limsup_lt hl

theorem eventually_gbar_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop,
      0 < JunctionConstants.gbar ⟨k, Λ, 0⟩ ∧ JunctionConstants.gbar ⟨k, Λ, 0⟩ ≤ η := by
  have hb := forJunctionConstants_small hη
  change ∀ᶠ k : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
    (0 < JunctionConstants.gbar ⟨k, Λ, s⟩ ∧ JunctionConstants.gbar ⟨k, Λ, s⟩ ≤ η) ∧ _ at hb
  exact hb.mono fun k h => h.mono fun Λ h => by
    obtain ⟨s, hs⟩ := h.exists
    exact hs.1

theorem torus_cost_le_invMob {M : ObsModel} (hM : M.IsAdmissible) (he : 0 < M.ε) (hg : M.g < ⊤)
    {κ κR R C : ℝ} (hκ : 0 < κ) (hκR : 0 < κR) (hC : 0 < C)
    (hR : M.length ⊤ κR ≤ R)
    (hL : R < responseLength M.ε (fun k => torusSpinResponse M.ε M.g M.lam M.N k (zeroWave M.N)) κ)
    (hcost : M.cost R ≤ .ofReal (C * M.invMob ⊤ κR)) :
    M.cost R ≤ .ofReal (C * responseInvMobility (fun k => torusSpinResponse M.ε M.g M.lam M.N k (zeroWave M.N)) κ) := by
  have htop : ENNReal.ofReal (4 * M.s₀) ≤ ⊤ := le_top
  obtain ⟨hb, _, hr, _, hm, _, _⟩ := lengthBijection M hM ⊤ htop
  have hlen := observationToSpinsLength M hM hg κ hκ
  have hlt : M.length ⊤ κR < M.length ⊤ κ := hR.trans_lt (hL.trans_le hlen)
  have hm' := hm (hb.mapsTo hκR) (hb.mapsTo hκ) hlt.le
  rw [ObsModel.invMobAt_eq, ObsModel.invMobAt_eq, hr _ hκR, hr _ hκ] at hm'
  have hε : M.ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨he, hM.ε_le⟩
  have hpos : 0 < torusSpinResponse M.ε M.g M.lam M.N κ (zeroWave M.N) := by
    have hnon := RateDependence.torusSpinResponse_nonneg hε hM.param.1 hg M.lam (zeroWave M.N) hκ
    refine lt_of_le_of_ne hnon fun he => ?_
    have hα := RateDependence.alphaExp_pos hε
    rw [responseLength, ← he, Real.zero_rpow (one_div_ne_zero hα.ne')] at hL
    have hp := (lengthSlopes M hM ⊤ htop κR hκR).1
    linarith only [hL, hp, hR]
  change M.invMob ⊤ κR ≤ (κ * M.zeroResponse ⊤ κ)⁻¹ at hm'
  refine hcost.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hm'.trans ?_) hC.le))
  rw [responseInvMobility]
  exact inv_anti₀ (mul_pos hκ hpos) (mul_le_mul_of_nonneg_left (ToSpins.spinResponse_le hM hg hκ) hκ.le)

theorem lower_at {ε : ℝ} {g : ℝ≥0∞} {s₀ C R κ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤)
    (hC : 0 < C) (hκ : 0 < κ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}
    (hφ : IsCriticalDynamics ε g W φ P)
    (hR : R < relaxLength ε φ P κ)
    (huncut : CloseToCriticality ε g fun lam n =>
      let M := ObsModel.mk ε g lam n s₀
      M.IsAdmissible ∧ ∃ k : ℝ, 0 < k ∧ M.length ⊤ k ≤ R ∧
        M.cost R ≤ .ofReal (C * M.invMob ⊤ k)) :
    criticalCost ε g s₀ R ≤ .ofReal (2 * C * invMobility φ P κ) := by
  obtain ⟨_, hlen, hmob, _⟩ := responseLimits ε hε g hg hg' Ω P W φ hφ κ hκ
  have ha : 0 < invMobility φ P κ :=
    inv_pos.mpr (mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ).1.pos
  have hl := hlen.eventually (Ioi_mem_nhds hR)
  have hm := hmob.eventually (Iio_mem_nhds (show invMobility φ P κ < 2 * invMobility φ P κ by linarith))
  apply criticalCost_le_const
  filter_upwards [huncut, hl, hm] with q hU hL hA
  obtain ⟨hM, k, hk, hkR, hkcost⟩ := hU
  have h := torus_cost_le_invMob hM hε.1 hg' hκ hk hC hkR hL hkcost
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C * (2 * invMobility φ P κ) := mul_le_mul_of_nonneg_left hA.le hC.le
    _ = _ := by ring

end Phi44Eps.Proofs.SpinCost
