module

public import SigmaModel.Proofs.Grad.TaylorMinimum.Concentration
public import SigmaModel.Proofs.Grad.TaylorMinimum.Force
public import SigmaModel.Proofs.Grad.TaylorMinimum.Range

/-!
# GradTaylorMinimum
u.grad.localTaylor, the minimiser and the concentration of the coordinates, P2:L3122–3126 and
P2:L3129–3136, from `GradQuarticJets` as the one open input.

The force at the origin is cubic in the edge averages (`force_origin`). The Hessian blocks
decay (`range_of_jets`), so the displacement of the minimiser is a sum of the forces against an
exponential kernel, which is again cubic. The gradient vanishes at the minimiser, so the
weighted radius about it has moments of the size of the inverse strength.
-/

public section

namespace SigmaModel

open MeasureTheory Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped NNReal ENNReal

open GradTaylorMinimum in
/-- The minimum is cubic in the chords and the coordinates concentrate about it
(P2:L3122–3136), from the two-jets of `GradQuarticJets`. -/
theorem GradTaylorMinimum.proof_of (h₁ : GradQuarticJets.Stmt) : GradTaylorMinimum.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨s, K, τf, hs, hK, hτf, hforce⟩ :=
    force_origin d L hd hL M M' a B γ csp ha hB hcsp
  obtain ⟨a', Mr, τr, ha', hMr, hτr, hrange⟩ :=
    range_of_jets h₁ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set γ' := γ / (L : ℝ)^2 with hγ'
  have hγ'0 : 0 < γ' := by positivity
  set ρ := euclidRate γ' a' Mr with hρ
  have hρ0 : 0 < ρ := lt_min ha' (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨S, hS, hsum⟩ :=
    CompactMinimumComparison.fine_exp_mass (c := ρ / 2) (by positivity) L
  set α₀ := min s (ρ / 6) with hα₀
  have hα₀0 : 0 < α₀ := lt_min hs (by positivity)
  refine ⟨α₀, 2 / γ' * K * S, min τf τr, hα₀0, by positivity, lt_min hτf hτr,
    fun α hα hαα r hr => ?_⟩
  set k := ⌈(r : ℝ)⌉₊ with hk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrk : (r : ℝ) ≤ k := Nat.le_ceil _
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  refine ⟨Real.sqrt (4 * (d * S + 2 * k) / γ'),
    Real.sqrt_pos.mpr (by positivity), fun τ hτ hττ => ?_⟩
  refine ⟨1, le_rfl, fun g D hgL hDτ hDt hb V hV E hin => ?_⟩
  have hin' := hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpot, -⟩ := hin'
  rw [hgL, ← hγ'] at hpot
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos hb
  have hτle : D.tests.τ ≤ min τf τr := hDτ ▸ hττ
  have hVτ : V ∈ Compact.chart D.tests.τ := hDτ ▸ hV
  have hleg : g.Legal := hin.1
  obtain ⟨H, hR⟩ := hrange g D hgL (hτle.trans (min_le_right _ _)) hDt V hVτ E hin
  let := blockMetric g
  have hdist (x y : g.X) : dist x y = (siteDist (g.index x) (g.index y) : ℝ) := rfl
  have hsum' (x : g.X) : ∑ y, Real.exp (-(ρ / 2) * dist x y) ≤ S := hsum g hleg hgL (g.index x)
  have hS' (y : g.X) : ∑ x, Real.exp (-ρ * dist x y) ≤ S := by
    refine le_trans (sum_le_sum fun x _ => Real.exp_le_exp.mpr ?_) (hsum' y)
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  set Ea : g.X → ℝ := fun x => edgeAverage α (Bg.ambientConfig V) (g.index x) with hEa
  have hEa0 (x : g.X) : 0 ≤ Ea x := Grad.edgeAverage_nonneg _ _ _
  have hαs : α ≤ s := hαα.trans (min_le_left _ _)
  have hαρ : 3 * α ≤ ρ / 2 := by
    have := hαα.trans (min_le_right _ _)
    linarith
  obtain ⟨zstar, hmin, huniq, hgrad, hbound⟩ := minimum_bound (α := α) (S := S) (K := K)
    hpot hR hK.le hαρ Ea hEa0
    (fun x y => GradCoordinateMoments.edgeAverage_shift hα.le _ (g.index x) (g.index y))
    hsum' (hforce α hα.le hαs p g D hgL (hτle.trans (min_le_left _ _)) V hVτ E hin)
  obtain ⟨-, -, hprob, -⟩ := EuclidNormalize.proof d γ' D.b (D.W V E) hb0 hpot
  refine ⟨hprob, ⟨zstar, fun z _ => hmin z, huniq, hbound⟩, fun x => ?_⟩
  have hr1 : (1 : ℝ≥0) ≤ r := le_trans one_le_two hr
  obtain ⟨h1, h2⟩ := site_lp hb0 hpot hR zstar hgrad x (hS' x) k hk0 r hr1
    (hrk.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two))
  exact ⟨h1, h2.trans (add_le_add (hbound x) le_rfl)⟩

end SigmaModel
