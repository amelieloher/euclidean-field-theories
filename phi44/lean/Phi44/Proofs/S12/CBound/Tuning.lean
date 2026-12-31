module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S9.TunedFlow

/-! # Coupling and stiffness estimates for Theorem 12.10 -/

open Filter
open scoped Topology

namespace Phi44.Proofs.CBound

/-- The coupling estimates of Theorem 8.15 in the tuned notation, including
the ratio bound needed at lines 4429 and 4433. -/
public theorem tuning (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) M, 1 ≤ M → ∀ i ≤ M,
      c / (g⁻¹ + i) ≤ T.coup M i ∧ T.coup M i ≤ C / (g⁻¹ + i) ∧
      (∑ j ∈ Finset.Icc i M, T.coup M j ^ 2) ≤ C * T.coup M i ∧
      T.nu M i ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      (i < M → |T.coup M (i + 1) / T.coup M i - 1| ≤ C * T.coup M i) := by
  unfold TunedMass.Stmt at hTune
  unfold TunedSetup.Eventually
  obtain ⟨ϱ, hϱ⟩ := hTune.exists
  filter_upwards [hϱ] with κ hκ
  obtain ⟨δ, hδ⟩ := hκ.exists
  obtain ⟨Λ, hΛ⟩ := hδ.exists
  obtain ⟨ϱ', hϱ'⟩ := hΛ.exists
  filter_upwards [hϱ', Filter.eventually_ge_atTop 3] with b hb hb3
  intro hb0 hodd
  let : NeZero b := ⟨hb0.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  obtain ⟨Λ', hΛ'⟩ := hθ.exists
  obtain ⟨ς, hς⟩ := hΛ'.exists
  intro Q hQ hr
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨K, hK⟩ := (hς Q hr).exists
  obtain ⟨c, hc, C, hC, hCb⟩ := hK
  filter_upwards [hCb] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [hK'] with g hg
  intro T M hM i hi
  let s : Stop b θ M := Stop.last b θ M hM hb3 hodd hr.1
  obtain ⟨α, β, hαm, hmβ, hU, hbd⟩ := (hg M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r, gm, hflow⟩ := hU.exists_isFlowCoords
  obtain ⟨r', hr'⟩ := T.isFlowCoords M hM
  have hmem : T.lam M ∈ Set.Ioo α β := ⟨hαm, hmβ⟩
  have hid (j) (hj : j ≤ M) :
      (ν j (T.lam M), r j (T.lam M), gm j (T.lam M)) =
      (T.nu M j, r' j (T.lam M), T.coup M j) :=
    (hU j hj (T.lam M) hmem).unique (hflow j hj _ hmem) (hr' j hj _ rfl)
  have hcoup (j) (hj : j ≤ M) : gm j (T.lam M) = T.coup M j := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hid j hj)
  have hnu := congrArg (fun x : ℝ × ℝ × ℝ => x.1) (hid i hi)
  obtain ⟨ha, -, -, hlo, hup, hsum, hnext⟩ := (hbd ν r gm hflow).2.2.2.2 i hi
  change _ = T.nu M i at hnu
  change ν i (T.lam M) ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ _ at ha
  rw [hcoup i hi] at hlo hup hsum
  refine ⟨hlo, hup, ?_, hnu ▸ ha.1, fun hil => ?_⟩
  · refine le_trans (le_of_eq ?_) hsum
    exact Finset.sum_congr rfl fun j hj => by rw [hcoup j (Finset.mem_Icc.mp hj).2]
  · have hh := (hnext hil).1
    rwa [hcoup (i + 1) (by omega), hcoup i hi] at hh

end Phi44.Proofs.CBound
