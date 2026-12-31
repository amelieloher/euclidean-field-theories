module

public import Phi44.Proofs.S8b.Fixed.Branch
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.S8b.Fixed.CloseFlow
import Phi44.Proofs.S8b.Fixed.FitInputComparison
import Phi44.Proofs.S8a.Cumbd.Factors
import Phi44.Proofs.S8b.FlowDiff.Laplace

/-! Assembling the common-window estimate and the large-displacement
bound from paper lines 2430–2444. -/

open Filter Set
open scoped Matrix Topology

namespace Phi44.Proofs.Fixed

private theorem enlarge {N k : ℕ} [NeZero N] {ρ B C : ℝ} {F : TorusField N → ℝ}
    (h : DerivBound ρ k F B) (hBC : B ≤ C) : DerivBound ρ k F C :=
  fun φ xs => (h φ xs).trans (mul_le_mul_of_nonneg_right hBC (Cumbd.envelope_nonneg _ _ _))

/-- The uniform coordinate modulus for shooting branches in the
physical flow. -/
public theorem compare_branches
    (ha : GaussianReference.alias.Stmt) (hS : ReferenceSymbols.Stmt) (hG : GaussianReference.Stmt)
    (hAvg : FlowGaussianAverages.Stmt) (hDomain : FlowDomain.Stmt) (hSite : FirstObservationPosterior.site.Stmt)
    {b Q i : ℕ} [NeZero b] [NeZero Q] {θ g ρ K W radius Z E J : ℝ} {cst : AdmConstants}
    (hb : 3 ≤ b) (ho : Odd b) (hQ : IsDepthRatio b θ Q) (hθ : θ ≤ 1 / 2)
    (hg : 0 < g) (hρ : 0 < ρ) (hradius : 0 < radius) (hZ : 0 < Z) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hwindow : ∀ (M : ℕ), i ≤ M → ∀ {l t v r G : ℝ},
      InWindow b i (levelSide Q b M i) cst t K W g 0 (flowEnergy b Q M l g i) v r G →
      (∀ k, 2 ≤ k → k ≤ 5 → DerivBound ρ k (flowEnergy b Q M l g i) E) ∧
        ∃ D : ℝ → ℝ, ∀ v ∈ Icc (1 / 2 : ℝ) 2,
          HasDerivWithinAt (coordPsi b i (levelSide Q b M i) t (flowEnergy b Q M l g i))
            (D v) (Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v)
    (hjet : ∀ (M : ℕ) (s : Stop b θ M), i ≤ s.n →
      ∀ (a z : ℝ) (ν r gm : ℕ → ℝ → ℝ), Ioo a z ⊆ Ioo (-1 : ℝ) 1 →
      (∀ m < i, ∀ l ∈ Ioo a z,
        InWindow b m (levelSide Q b M m) cst (s.sched m) K W g 0
          (flowEnergy b Q M l g m) (ν m l) (r m l) (gm m l)) →
      ∀ l ∈ Ioo a z, ∀ k, 1 ≤ k → k ≤ 5 →
        DerivBound ρ k (fun φ => deriv (fun u => flowEnergy b Q M u g i φ) l) J ∧
        DerivBound ρ k (fun φ => deriv (fun u => deriv (fun v => flowEnergy b Q M v g i φ) u) l) J) :
    ∃ ω : ℝ → ℝ, (∀ h ≥ 0, 0 ≤ ω h) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0) ∧
      ∀ (M : ℕ) (s s' : Stop b θ M), i ≤ s.n → i ≤ s'.n → ∀ {l l' : ℝ}
        (P : ShootingBranch b Q M s i g l cst K W radius Z)
        (P' : ShootingBranch b Q M s' i g l' cst K W radius Z),
        |P.stiffness i l - P'.stiffness i l'| + |P.coupling i l - P'.coupling i l'| +
          |zCoord b i (P.stiffness i) (P.remainder i) l -
            zCoord b i (P'.stiffness i) (P'.remainder i) l'| ≤
          ω (|l - l'| + |s.sched i - s'.sched i|) := by
  let L := E + J
  have hL : 0 ≤ L := add_nonneg hE hJ
  obtain ⟨B, hB, hB'⟩ := compare_fit_inputs ha hS hG hb ho i hρ hL
  obtain ⟨w, hw, hwlim, hclose⟩ :=
    close_flow_comparison (m := i) hAvg hb ho hQ.2.2.1 hg hρ.le hL hB.le
  let Bound := 4 + 4 * g + 2 * Z
  let ω (h : ℝ) := w h + (Bound / radius) * h
  have hBound : 0 < Bound := by dsimp [Bound]; positivity
  have hlin : Tendsto (fun h : ℝ => (Bound / radius) * h) (𝓝[≥] 0) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[≥] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hh.const_mul (Bound / radius)
  refine ⟨ω, fun h hh => add_nonneg (hw h hh) (mul_nonneg (by positivity) hh),
    by simpa only [ω, add_zero] using hwlim.add hlin, ?_⟩
  intro M s s' hi hi' l l' P P'
  let Δ := |l - l'| + |s.sched i - s'.sched i|
  have hΔ : 0 ≤ Δ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hl := P.near l (by rw [sub_self, abs_zero]; exact hradius.le)
  have hl' := P'.near l' (by rw [sub_self, abs_zero]; exact hradius.le)
  have hW := P.window i le_rfl l hl
  have hW' := P'.window i le_rfl l' hl'
  have hv := window_stiffness_interior hW.2.2.2.2.2.2.1
  have hv' := window_stiffness_interior hW'.2.2.2.2.2.2.1
  have hm := hi.trans s.n_le
  have hN : Even (levelSide Q b M i) := hQ.2.2.1.mul_right _
  have ht : s.sched i ∈ Ioo (0 : ℝ) 1 :=
    ⟨s.sched_pos _, ((sched_le s hi).trans hθ).trans_lt (by norm_num)⟩
  have ht' : s'.sched i ∈ Ioo (0 : ℝ) 1 :=
    ⟨s'.sched_pos _, ((sched_le s' hi').trans hθ).trans_lt (by norm_num)⟩
  by_cases hh : |l - l'| ≤ radius
  · have hl'' := P.near l' hh
    have hF := flowEnergy_mass_field_contDiff hDomain hSite b Q M hg i hm
    have hJ' := hjet M s hi P.left P.right P.stiffness P.remainder P.coupling P.within
      (fun m hm => P.window m hm.le)
    have hE' (a : ℝ) (ha : a ∈ Ioo P.left P.right) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 5) :=
      enlarge ((hwindow M hm (P.window i le_rfl a ha)).1 k hk hk') (le_add_of_nonneg_right hJ)
    have hb' (a : ℝ) (ha : a ∈ Ioo P.left P.right) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 4) :=
      enlarge (hJ' a ha k (by omega) (by omega)).1 (le_add_of_nonneg_left hE)
    have hbb' (a : ℝ) (ha : a ∈ Ioo P.left P.right) :=
      enlarge (hJ' a ha 2 (by decide) (by decide)).2 (le_add_of_nonneg_left hE)
    have hA := hwindow M hm hW
    have hA' := hwindow M hm hW'
    have hres := hclose M hm isOpen_Ioo isOpen_Ioo hl hl'
      ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ (P.coords i le_rfl) (P'.coords i le_rfl)
      hv hv' P.stiffDiff P.remDiff P'.stiffDiff P'.remDiff
      (hE' l hl 4 (by decide) (by decide))
      (enlarge (hA'.1 4 (by decide) (by decide)) (le_add_of_nonneg_right hJ)) hA.2 hA'.2
      (fun v v' hv hv' h hh => hB' (levelSide Q b M i) hN isOpen_Ioo (convex_Ioo P.left P.right)
        (F := fun u => flowEnergy b Q M u g i) hF hE' hb' hbb' hl hl'' hv hv' ht ht'
        (s.one_le_sched_mul_sq hQ hm) (s'.one_le_sched_mul_sq hQ hm) h hh)
    exact hres.trans (le_add_of_nonneg_right (show 0 ≤ (Bound / radius) * Δ by positivity))
  · have hδ : radius ≤ Δ := (le_of_not_ge hh).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hg₁ := hW.2.2.2.2.1
    have hg₂ := hW'.2.2.2.2.1
    have hνpos : 0 < P.stiffness i l := (by norm_num : (0 : ℝ) < 1 / 2).trans hv.1
    have hνpos' : 0 < P'.stiffness i l' := (by norm_num : (0 : ℝ) < 1 / 2).trans hv'.1
    have hvb : |P.stiffness i l - P'.stiffness i l'| ≤ 4 := by
      have hh := abs_sub (P.stiffness i l) (P'.stiffness i l')
      rw [abs_of_pos hνpos, abs_of_pos hνpos'] at hh
      exact hh.trans (by linarith only [hv.2, hv'.2])
    have hgb : |P.coupling i l - P'.coupling i l'| ≤ 4 * g := by
      have hh := abs_sub (P.coupling i l) (P'.coupling i l')
      rw [abs_of_pos hg₁, abs_of_pos hg₂] at hh
      exact hh.trans (by linarith only [hW.2.2.2.2.2.1, hW'.2.2.2.2.2.1])
    have hzb : |zCoord b i (P.stiffness i) (P.remainder i) l -
        zCoord b i (P'.stiffness i) (P'.remainder i) l'| ≤ 2 * Z :=
      (abs_sub ..).trans ((add_le_add P.zBound P'.zBound).trans_eq (by ring))
    have hfar : Bound ≤ (Bound / radius) * Δ := by
      have hh' := mul_le_mul_of_nonneg_left hδ (show 0 ≤ Bound / radius by positivity)
      rwa [div_mul_cancel₀ _ hradius.ne'] at hh'
    exact (add_le_add (add_le_add hvb hgb) hzb).trans
      (hfar.trans (le_add_of_nonneg_left (hw Δ hΔ)))

end Phi44.Proofs.Fixed
