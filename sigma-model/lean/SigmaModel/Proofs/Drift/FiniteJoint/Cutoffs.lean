module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
public import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff

/-!
# Joint chart cutoffs for DriftFiniteJointLaplace, L2217

Adapted from sigma-model, `SigmaModel/Proofs/Drift/TorusIntegrals/Integral.lean`.

-/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftTorus

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

@[expose] def jointCutoff (o : X) (e : Sph n) (f : (X → Amb n) → ℝ)
    (δ t : ℝ) (u : PinnedField o e) : ℝ :=
  let v := pinnedGraph o e (√t • u)
  f v * localCutoff o δ v

theorem jointCutoff_continuous (o : X) (e : Sph n) (f : (X → Amb n) → ℝ)
    (hf : Continuous f) (δ t : ℝ) :
    Continuous (jointCutoff o e f δ t) := by
  have h : Continuous (fun u : PinnedField o e => √t • u) :=
    (show Continuous (id : PinnedField o e → PinnedField o e) from continuous_id).const_smul (√t)
  exact (hf.mul (localCutoff_smooth o δ).continuous).comp ((continuous_pinnedGraph o e).comp h)

theorem jointCutoff_small (o : X) (e : Sph n) (f : (X → Amb n) → ℝ)
    {δ t : ℝ} (u : PinnedField o e) (hδ : 0 < δ) (ht : 0 < t)
    (h : jointCutoff o e f δ t u ≠ 0) :
    t * ‖u‖ ^ 2 < δ := by
  have hD := pinned_lt_of_localCutoff_ne_zero o hδ (pinnedGraph o e (√t • u))
    (fun hz => h (by simp only [jointCutoff, hz, mul_zero]))
  have hl := graph_pinnedSq_lower o e (√t • u)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le] at hl
  exact hl.trans_lt hD

theorem jointCutoff_range (o : X) (e : Sph n) (f : (X → Amb n) → ℝ)
    (hf : ∀ q : Config X n, 0 ≤ f (fun x => (q x : Amb n)) ∧
      f (fun x => (q x : Amb n)) ≤ 1) {δ t : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (ht : 0 < t) (u : PinnedField o e) :
    0 ≤ jointCutoff o e f δ t u ∧ jointCutoff o e f δ t u ≤ 1 := by
  by_cases h : jointCutoff o e f δ t u = 0
  · simp [h]
  have hu := jointCutoff_small o e f u hδ ht h
  let z := √t • u
  have hzsq : ‖z‖^2 = t * ‖u‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  have hz : ‖z‖ ≤ 1 := by nlinarith only [hzsq, hu, hδ', norm_nonneg z]
  let q := pinnedGraphSpin o e z hz
  have hm := hf q
  have hb := localCutoff_mem o δ (pinnedGraph o e z)
  change 0 ≤ f (fun x => (q x : Amb n)) * _ ∧ f (fun x => (q x : Amb n)) * _ ≤ 1
  exact ⟨mul_nonneg hm.1 hb.1, (mul_le_of_le_one_left hb.1 hm.2).trans hb.2⟩

theorem jointCutoff_inner (o : X) (e : Sph n) (f : (X → Amb n) → ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ∀ q : Config X n, pinnedSq o (fun x => (q x : Amb n)) < r₀ →
      f (fun x => (q x : Amb n)) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16) :
    ∃ r : ℝ, 0 < r ∧ ∀ t u, 0 < t → t * ‖u‖^2 ≤ r^2 → jointCutoff o e f δ t u = 1 := by
  let N := Fintype.card X
  let R := min δ r₀ / (8 * (1 + N : ℝ))
  have hden' : 0 < 8 * (1 + (N : ℝ)) := by positivity
  have hR : 0 < R := div_pos (lt_min hδ hr₀) hden'
  refine ⟨√R, Real.sqrt_pos_of_pos hR, fun t u ht hu => ?_⟩
  rw [Real.sq_sqrt hR.le] at hu
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hden : 1 ≤ 8 * (1 + (N : ℝ)) := by linarith only [hN]
  have hR' : R ≤ δ := (div_le_self (lt_min hδ hr₀).le hden).trans (min_le_left _ _)
  let z := √t • u
  have hzsq : ‖z‖^2 = t * ‖u‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  have hz : ‖z‖ ≤ 1 := by nlinarith only [hzsq, hu, hR', hδ', norm_nonneg z]
  let q := pinnedGraphSpin o e z hz
  have hb : 2 * (N : ℝ) * R ≤ min δ r₀ / 4 := by
    dsimp only [R]
    rw [← mul_div_assoc, div_le_div_iff₀ hden' (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [(lt_min hδ hr₀).le]
  have hD := (graph_pinnedSq_upper o e z hz).trans
    ((mul_le_mul_of_nonneg_left (hzsq.trans_le hu) (by positivity)).trans hb)
  have hχq : f (pinnedGraph o e z) = 1 := hf q (hD.trans_lt (by
    have hmin := min_le_right δ r₀
    linarith))
  have hloc := localCutoff_one o hδ (pinnedGraph o e z)
    (hD.trans (by linarith [min_le_left δ r₀]))
  change f (pinnedGraph o e z) * localCutoff o δ (pinnedGraph o e z) = 1
  rw [hχq, hloc, mul_one]

end

end SigmaModel.DriftFiniteJoint
