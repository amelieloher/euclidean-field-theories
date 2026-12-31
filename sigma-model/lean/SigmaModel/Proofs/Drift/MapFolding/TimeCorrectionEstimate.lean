module

public import SigmaModel.Proofs.Drift.MapRegularity.FiniteCorrectionEstimate
public import SigmaModel.Proofs.Drift.MapRegularity.CorrectionExpansion
public import SigmaModel.Proofs.Drift.MapRegularity.CorrectionFamilyBounds

/-!
# Time correction regularity, L2343–L2348 and L2430

Adapted within the sigma-model repository from
`SigmaModel/Proofs/Drift/MapRegularity/FiniteCorrectionEstimate.lean`.


The maximum number of position slots is eighteen, including
outer slots. The finite correction jet bound therefore has a
rate independent of the input norm ball, block side and period.
-/

@[expose] public section

open Classical Finset Filter
open scoped ENNReal Matrix Topology

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

noncomputable section

theorem time_correction_entry_estimate {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {d m n : ℕ} (hm : m+1 ≤ 6) (T T' : DriftTensors d X)
    (V : ℝ → DriftTensors d X)
    (hVF : ∀ t, (V t).F = (T.mix T' t).F)
    (hVG : ∀ t, (V t).G = (T.mix T' t).G)
    {a h B M δ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hB : 0 ≤ B) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hscale : a * 6 ≤ h * g.side)
    (hF : driftTensorNorm P.dist h T.F ≤ ENNReal.ofReal B)
    (hF' : driftTensorNorm P.dist h T'.F ≤ ENNReal.ofReal B)
    (hG : driftTensorNorm P.dist h T.G ≤ ENNReal.ofReal B)
    (hG' : driftTensorNorm P.dist h T'.G ≤ ENNReal.ofReal B)
    (hFd : driftTensorNorm P.dist h (T'.F - T.F) ≤ ENNReal.ofReal δ)
    (hGd : driftTensorNorm P.dist h (T'.G - T.G) ≤ ENNReal.ofReal δ)
    (u : ℝ) (hu : u ∈ Set.Icc (-1) 2)
    (hFm : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (T.mix T' t).F I w = A w)
    (hGm : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (T.mix T' t).G I w = A w)
    (I : Fin (m+1) → Y) (w : Fin (m+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) (p : Fin 2) :
    let Qm := driftAverageMatrix g P Q
    let C (t : ℝ) : Matrix X X ℝ := (Matrix.of (V t).K + Qmᵀ * Qm)⁻¹
    let Pr (t : ℝ) := C t * Qmᵀ
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
    let D (t : ℝ) := if p = 0 then (driftFiniteCorrections Qm (V t) (m+1)).1 I w else
      (driftFiniteCorrections Qm (V t) (m+1)).2 I w
    (∀ᶠ t in nhds u, (C t).PosSemidef) →
    (∀ x y, ContDiffAt ℝ n (fun t => C t x y) u) →
    (∀ x y, ContDiffAt ℝ n (fun t => Pr t x y) u) →
    (∀ j ≤ n, ∀ x y k l, |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-a * Q.dist x y) * δ^j) →
    (∀ j ≤ n, ∀ x y k, |iteratedDeriv j (fun t => Pr t (site (x,k)) y) u| ≤
        M * Real.exp (-a * Q.dist x y) * δ^j) →
    ContDiffAt ℝ n D u ∧ ∀ j ≤ n,
      Real.exp (a/18/2 * ⨆ i : Fin (m+1), ⨆ l : Fin (m+1), Q.dist (I i) (I l)) *
      |iteratedDeriv j D u| ≤ correctionBudget g d (m+1) n a B M * δ^j := by
  intro Qm C Pr site D hPSD hsC hsPr hbC hbPr
  let ω (k : g.block) := g.weight k.val
  let S₁ := actionSingleShape (J := g.block) (d := d) (k := 1) (r := m+1) (by decide : 0 < 4)
  let S₂ := actionSingleShape (J := g.block) (d := d) (k := 2) (r := m+1) (by decide : 0 < 6)
  let S₃ := actionJoinedShape (J := g.block) (d := d) (k := 1) (r := m+1) (by decide : 0 < 4)
  let K₁ := fun s => actionSingleKernel (k := 1) (by decide : 0 < 4) s ω site Q.dist a
    (fun t => (T.mix T' t).F) (1/24) (-(1/2)) Pr C w
  let K₂ := fun s => actionSingleKernel (k := 2) (by decide : 0 < 6) s ω site Q.dist a
    (fun t => (T.mix T' t).G) (1/720) (-(1/4)) Pr C w
  let K₃ := fun s => actionJoinedKernel (k := 1) (by decide : 0 < 4) s ω site Q.dist a
    (fun t => (T.mix T' t).F) (1/24) (-(1/2)) Pr C w
  let B₁ := fun (s : ActionSingle g.block d 4 1 (m+1)) =>
    actionSingleBudget (by decide : 0 < 4) s a B (1/24) (-(1/2)) M
  let B₂ := fun (s : ActionSingle g.block d 6 2 (m+1)) =>
    actionSingleBudget (by decide : 0 < 6) s a B (1/720) (-(1/4)) M
  let B₃ := fun (s : ActionJoined g.block d 4 1 (m+1)) =>
    actionJoinedBudget (by decide : 0 < 4) s n a B (1/24) (-(1/2)) M
  have hscale₄ : a * 4 ≤ h*g.side := (mul_le_mul_of_nonneg_left (by norm_num) ha.le).trans hscale
  have h₁ := single_family_kernel_bounds (k := 1) hg.lawful P Q hPQ (by decide : 0 < 4)
    T.F T'.F ha hh hB hδ hM hscale₄ hF hF' hFd Pr C u hu
    (1/24) (-(1/2)) w hw hsPr hsC hbPr hbC
  have h₂ := single_family_kernel_bounds (k := 2) hg.lawful P Q hPQ (by decide : 0 < 6)
    T.G T'.G ha hh hB hδ hM hscale hG hG' hGd Pr C u hu
    (1/720) (-(1/4)) w hw hsPr hsC hbPr hbC
  have h₃ := joined_family_kernel_bounds (k := 1) hg.lawful P Q hPQ (by decide : 0 < 4)
    T.F T'.F ha hh hB hδ hM hscale₄ hF hF' hFd Pr C u hu
    (1/24) (-(1/2)) w hw hsPr hsC hbPr hbC
  have hN₁ (s : ActionSingle g.block d 4 1 (m+1)) : (S₁ s).internal + (m+1) ≤ 18 := by
    have := actionSingle_internal_le (by decide : 0 < 4) s
    change (actionSingleShape (by decide : 0 < 4) s).internal + (m+1) ≤ 18
    omega
  have hN₂ (s : ActionSingle g.block d 6 2 (m+1)) : (S₂ s).internal + (m+1) ≤ 18 := by
    have := actionSingle_internal_le (by decide : 0 < 6) s
    change (actionSingleShape (by decide : 0 < 6) s).internal + (m+1) ≤ 18
    omega
  have hN₃ (s : ActionJoined g.block d 4 1 (m+1)) : (S₃ s).internal + (m+1) ≤ 18 := by
    have := actionJoined_internal_le (by decide : 0 < 4) s
    change (actionJoinedShape (by decide : 0 < 4) s).internal + (m+1) ≤ 18
    omega
  let F (t : ℝ) := if p = 0 then ∑ s, (S₁ s).sumValue I (K₁ s) t else
    (∑ s, (S₂ s).sumValue I (K₂ s) t) - (∑ s, (S₃ s).sumValue I (K₃ s) t)/2
  have he : D =ᶠ[nhds u] F := by
    filter_upwards [hPSD] with t ht
    have h := correction_family_line_eq hg P Q hPQ V t
      (by simpa only [hVF] using hFm t) (by simpa only [hVG] using hGm t) a I w ht
    simp only [hVF, hVG] at h
    by_cases hp : p = 0
    · simpa only [D, F, hp, ite_true] using congrArg Prod.fst h
    · simpa only [D, F, hp, ite_false] using congrArg Prod.snd h
  obtain ⟨hs, hb⟩ := correction_family_combination Q I S₁ S₂ S₃ hN₁ hN₂ hN₃
    K₁ K₂ K₃ B₁ B₂ B₃ u a δ ha hδ h₁ h₂ h₃ p
  refine ⟨hs.congr_of_eventuallyEq he, fun j hj => ?_⟩
  have heq : iteratedDeriv j D u = iteratedDeriv j F u := by
    exact Filter.EventuallyEq.iteratedDeriv_eq j he
  rw [heq]
  exact hb j hj

end

end SigmaModel.DriftMapFold



