module

public import SigmaModel.Proofs.Drift.TorusMatch.OuterLimit
public import SigmaModel.Proofs.Drift.TorusMatch.FramePair
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import SigmaModel.Proofs.Tools.GramNorm.Gram
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Removing the finite template cutoff in the moving-frame identity,
L2236 and L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter FormalBoundsEstimates
open scoped Topology

variable {X Y : Type} [Fintype Y]

omit [Fintype Y] in
/-- A coefficientwise limit follows from a vanishing absolute coefficient
budget. -/
theorem normLe_coeff_limit {F : ℕ → Gram X Y} {G : Gram X Y}
    {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ i, (G-F i).NormLe (fun _ => 1) (E i)) :
    ∀ m, Tendsto (fun i => MvPowerSeries.coeff m (F i)) atTop
      (𝓝 (MvPowerSeries.coeff m G)) := by
  intro m
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hE
  intro i
  rw [Real.dist_eq,abs_sub_comm]
  have ht := (h i).2 {m}
  have hletter (s : Sym2 (Leg X Y)) : letterWeight (fun _ => 1) s = 1 := by
    induction s using Sym2.ind with
    | _ a b => simp [letterWeight]
  simpa [hletter,Finsupp.prod] using ht

/-- The two frame identities pass to the coefficientwise limit. -/
theorem frame_identity_limit {F G : ℕ → Gram X Y} {F' G' : Gram X Y}
    (hF : ∀ i, (F i).IsOuterLe 2) (hG : ∀ i, (G i).IsOuterLe 3)
    (hF' : F'.IsOuterLe 2) (hG' : G'.IsOuterLe 3)
    (hlimF : ∀ m, Tendsto (fun i => MvPowerSeries.coeff m (F i)) atTop
      (𝓝 (MvPowerSeries.coeff m F')))
    (hlimG : ∀ m, Tendsto (fun i => MvPowerSeries.coeff m (G i)) atTop
      (𝓝 (MvPowerSeries.coeff m G')))
    {n : ℕ} (ψ : Leg X Y → Amb n) (φ : ℝ → Leg X Y → Amb n)
    (hφ : ∀ a, ContDiffAt ℝ 2 (fun t => φ t a) 0)
    (he : ∀ i, (F i).eval ψ = (F i).eval (φ 0) ∧
      2*(G i).eval ψ = iteratedDeriv 2 (fun g => (F i).eval (φ g)) 0 +
        2*(G i).eval (φ 0)) :
    F'.eval ψ = F'.eval (φ 0) ∧
      2*G'.eval ψ = iteratedDeriv 2 (fun g => F'.eval (φ g)) 0 + 2*G'.eval (φ 0) := by
  have hF₀ := outer_path_limit (r := 0) hF hF' hlimF (fun _ => ψ)
    (fun _ => contDiffAt_const)
  have hF₁ := outer_path_limit (r := 0) hF hF' hlimF (fun _ => φ 0)
    (fun _ => contDiffAt_const)
  have hG₀ := outer_path_limit (r := 0) hG hG' hlimG (fun _ => ψ)
    (fun _ => contDiffAt_const)
  have hG₁ := outer_path_limit (r := 0) hG hG' hlimG (fun _ => φ 0)
    (fun _ => contDiffAt_const)
  simp only [iteratedDeriv_zero] at hF₀ hF₁ hG₀ hG₁
  have hFd := outer_path_limit (r := 2) hF hF' hlimF φ hφ
  refine ⟨tendsto_nhds_unique hF₀ (hF₁.congr fun i => (he i).1.symm),?_⟩
  exact tendsto_nhds_unique (hG₀.const_mul 2)
    ((hFd.add (hG₁.const_mul 2)).congr fun i => (he i).2.symm)

end SigmaModel.DriftTorusMatch
