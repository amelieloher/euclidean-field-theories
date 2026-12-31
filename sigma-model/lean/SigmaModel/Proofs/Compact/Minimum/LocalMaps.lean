module

public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local maps entering the joint energy, P2:L997–1002, L1053.

Their ordinary jets through order four have common bounds on fixed compact
domains, independent of the number of lattice sites.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact LiftFlatScore

noncomputable section

variable {n : ℕ}

@[expose] def localTangent (a : Amb n × Amb n) : Amb n :=
  a.2 - inner ℝ a.1 a.2 • a.1

@[expose] def localGraph (a : Amb n × Amb n) : Amb n :=
  Real.sqrt (1 - ‖localTangent a‖ ^ 2) • a.1 + localTangent a

@[expose] def localArea (a : Amb n × Amb n) : ℝ :=
  Real.log (1 - ‖localTangent a‖ ^ 2)

@[expose] def localNormal (a : Amb n × Amb n) : ℝ := (inner ℝ a.1 a.2) ^ 2 / 2

@[expose] def localObservation (a : Amb n × Amb n) : ℝ := ‖a.1 - hat a.2‖ ^ 2 / 2

theorem localTangent_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (localTangent (n := n)) := by
  unfold localTangent
  exact contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)

theorem localTangent_small (a : Amb n × Amb n) (ht : ‖a.1‖ ≤ 1) (hz : ‖a.2‖ ≤ 1 / 4) :
    ‖localTangent a‖ ≤ 1 / 2 := by
  unfold localTangent
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have h := abs_real_inner_le_norm a.1 a.2
  have ht' : ‖a.1‖ * ‖a.2‖ ≤ ‖a.2‖ := mul_le_of_le_one_left (norm_nonneg _) ht
  have hh : |inner ℝ a.1 a.2| * ‖a.1‖ ≤ ‖a.2‖ :=
    (mul_le_of_le_one_right (abs_nonneg _) ht).trans (h.trans ht')
  linarith

theorem localGraph_smooth (a : Amb n × Amb n) (h : ‖localTangent a‖ < 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) localGraph a := by
  have hp : 0 < 1 - ‖localTangent a‖ ^ 2 := by nlinarith [norm_nonneg (localTangent a)]
  have hh := localTangent_smooth (n := n) |>.contDiffAt (x := a)
  unfold localGraph
  exact (((contDiffAt_const.sub (hh.norm_sq (𝕜 := ℝ))).sqrt hp.ne').smul
    contDiff_fst.contDiffAt).add hh

theorem localArea_smooth (a : Amb n × Amb n) (h : ‖localTangent a‖ < 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) localArea a := by
  have hp : 0 < 1 - ‖localTangent a‖ ^ 2 := by nlinarith [norm_nonneg (localTangent a)]
  unfold localArea
  exact (contDiffAt_const.sub
    ((localTangent_smooth (n := n)).contDiffAt.norm_sq (𝕜 := ℝ))).log hp.ne'

theorem localNormal_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (localNormal (n := n)) := by
  unfold localNormal
  exact ((contDiff_fst.inner ℝ contDiff_snd).pow 2).div_const 2

theorem localObservation_smooth (a : Amb n × Amb n) (h : a.2 ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) localObservation a := by
  have ha : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : Amb n × Amb n => hat a.2) a :=
    ContDiffAt.comp (g := hat) a (hat_contDiffAt h) contDiff_snd.contDiffAt
  unfold localObservation
  exact ((contDiff_fst.contDiffAt.sub ha).norm_sq (𝕜 := ℝ)).div_const 2

theorem hat_jet_bound (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Amb n, 1 / 2 ≤ ‖v‖ → ‖v‖ ≤ B → JetAt 4 hat v C := by
  let K := Metric.closedBall (0 : Amb n) B ∩ {v | 1 / 2 ≤ ‖v‖}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨C, hC, h⟩ := JetAt.compact hc (f := hat) (r := 4) (fun v hv =>
    (hat_contDiffAt (by
      intro hz
      have h := hv.2
      norm_num [hz] at h)).of_le (by simp))
  exact ⟨C, hC, fun v hv hB => h v ⟨by simpa [dist_zero_right] using hB, hv⟩⟩

theorem local_maps_jet_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ a : Amb n × Amb n, ‖a.1‖ ≤ 1 → ‖a.2‖ ≤ 1 / 4 →
        JetAt 4 localGraph a C ∧ JetAt 4 localArea a C ∧ JetAt 4 localNormal a C) ∧
      ∀ a : Amb n × Amb n, ‖a.1‖ ≤ 1 → 1 / 2 ≤ ‖a.2‖ → ‖a.2‖ ≤ 1 →
        JetAt 4 localObservation a C := by
  let K := Metric.closedBall (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) (1 / 4)
  have hc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf (a : Amb n × Amb n) (ha : a ∈ K) : ‖localTangent a‖ < 1 :=
    (localTangent_small a (by simpa [dist_zero_right] using ha.1)
      (by simpa [dist_zero_right] using ha.2)).trans_lt (by norm_num)
  obtain ⟨Cg, hg, hCg⟩ := JetAt.compact hc (f := localGraph) (r := 4)
    (fun a ha => (localGraph_smooth a (hf a ha)).of_le (by simp))
  obtain ⟨Ca, ha, hCa⟩ := JetAt.compact hc (f := localArea) (r := 4)
    (fun a ha => (localArea_smooth a (hf a ha)).of_le (by simp))
  obtain ⟨Cn, hn, hCn⟩ := JetAt.compact hc (f := localNormal) (r := 4)
    (fun _ _ => (localNormal_smooth (n := n)).contDiffAt.of_le (by simp))
  let H := Metric.closedBall (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) 1 ∩ {v | 1 / 2 ≤ ‖v‖})
  have hH : IsCompact H := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  obtain ⟨Co, ho, hCo⟩ := JetAt.compact hH (f := localObservation) (r := 4)
    (fun a ha => (localObservation_smooth a (by
      intro he
      have ht := ha.2.2
      norm_num [he] at ht)).of_le (by simp))
  refine ⟨Cg + Ca + Cn + Co, by linarith, ?_, ?_⟩
  · intro a h₁ h₂
    have ha : a ∈ K := ⟨by simpa [dist_zero_right] using h₁, by simpa [dist_zero_right] using h₂⟩
    exact ⟨(hCg a ha).mono (by linarith), (hCa a ha).mono (by linarith),
      (hCn a ha).mono (by linarith)⟩
  · intro a h₁ h₂ h₃
    have ha : a ∈ H := ⟨by simpa [dist_zero_right] using h₁,
      by simpa [dist_zero_right] using h₃, h₂⟩
    exact (hCo a ha).mono (by linarith)

end

end SigmaModel.CompactMinimumTools

