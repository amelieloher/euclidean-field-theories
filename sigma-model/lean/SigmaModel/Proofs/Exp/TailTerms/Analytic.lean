module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Obs.TorusStep.Grid
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate

/-!
# Exponential budgets for omitted displacement pairs (L1640)

The midpoint displacement differs from the base displacement by a bounded
amount. Exponential decay absorbs that difference and the polynomial counts.
-/

public section

namespace SigmaModel.ExpTail

open ObsLoads
open scoped Matrix

abbrev Displacements := EdgeOf Lattice × EdgeOf Lattice

/-- Total base displacement in graph units, including the root and endpoint offsets. -/
@[expose] def pairLength (d : Displacements) : ℕ :=
  stepNorm d.1.1 + stepNorm d.2.1 + 8

theorem pairLength_pos (d : Displacements) : 1 ≤ pairLength d := by
  unfold pairLength
  omega

/-- Translate a displacement edge to a root edge. -/
@[expose] def atRoot (e : EdgeOf Lattice) (d : EdgeOf Lattice) : EdgeOf Lattice :=
  (e.1 + d.1, d.2)

@[expose] def pairAt (e : EdgeOf Lattice) (d : Displacements) : Displacements :=
  (atRoot e d.1, atRoot e d.2)

@[expose] noncomputable def displacementEquiv (e : EdgeOf Lattice) :
    Displacements ≃ Displacements :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.addLeft e.1) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.addLeft e.1) (Equiv.refl _))

theorem pair_at_eq (e : EdgeOf Lattice) (d : Displacements) :
    displacementEquiv e d = pairAt e d := rfl

private theorem stepNorm_le_two_eucl (z : Lattice) : (stepNorm z : ℝ) ≤ 2 * euclNorm z := by
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith [ObsTorus.coord_abs_le z 0, ObsTorus.coord_abs_le z 1]

theorem exp_pair_summable {c : ℝ} (hc : 0 < c) :
    Summable fun d : Displacements => Real.exp (-c * pairLength d) := by
  have h : Summable fun e : EdgeOf Lattice => Real.exp (-c * euclNorm e.1) := by
    refine (summable_prod_of_nonneg (f := fun p : Lattice × Fin 2 =>
      Real.exp (-c * euclNorm p.1)) (fun _ => (Real.exp_pos _).le)).2 ?_
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (DriftMapFold.summable_lattice_exp hc).mul_left _
  have hp := h.mul_of_nonneg h (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine hp.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun d => ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have h1 := ObsLoads.euclNorm_le_stepNorm d.1.1
  have h2 := ObsLoads.euclNorm_le_stepNorm d.2.1
  simp only [pairLength, Nat.cast_add, Nat.cast_ofNat]
  nlinarith

theorem coeff_bound (R : EdgeOf Lattice → EdgeOf Lattice → ℝ) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (h : KernelLe (fun e f => euclNorm (e.1-f.1)) c R B B)
    (e : EdgeOf Lattice) (d : Displacements) :
    |R e (atRoot e d.1) * R e (atRoot e d.2)| ≤
      B^2 * Real.exp (4*c) * Real.exp (-(c/2)*pairLength d) := by
  have hb (f : EdgeOf Lattice) :
      |R e (atRoot e f)| ≤ B * Real.exp (-c * euclNorm f.1) := by
    have hh := (h.1 e).1.le_tsum (atRoot e f)
      (fun y _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    have hh' := hh.trans (h.1 e).2
    change Real.exp (c * euclNorm (e.1-(e.1+f.1))) * ‖R e (atRoot e f)‖ ≤ B at hh'
    rw [show e.1-(e.1+f.1) = -f.1 by abel, ObsLoads.euclNorm_neg,Real.norm_eq_abs] at hh'
    rw [mul_comm] at hh'
    rw [← le_div_iff₀ (Real.exp_pos (c*euclNorm f.1)), div_eq_mul_inv, ← Real.exp_neg] at hh'
    simpa [neg_mul] using hh'
  rw [abs_mul]
  refine (mul_le_mul (hb d.1) (hb d.2) (abs_nonneg _) (by positivity)).trans ?_
  rw [show B * Real.exp (-c*euclNorm d.1.1) * (B*Real.exp (-c*euclNorm d.2.1)) =
    B^2 * Real.exp (-c*euclNorm d.1.1 + -c*euclNorm d.2.1) by
      rw [Real.exp_add]; ring, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
  rw [Real.exp_le_exp]
  have h1 := stepNorm_le_two_eucl d.1.1
  have h2 := stepNorm_le_two_eucl d.2.1
  simp only [pairLength,Nat.cast_add,Nat.cast_ofNat]
  nlinarith

private theorem midpoint_dist (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace (atRoot e f)) ≤ stepNorm f.1 + 1 := by
  have he : edgePlace e - edgePlace (atRoot e f) =
      -(f.1+f.1) + (unitStep e.2 - unitStep f.2) := by
    ext i
    simp [edgePlace,atRoot]
    ring
  rw [placeDist,he]
  have h := ObsLoads.euclNorm_add_le (-(f.1+f.1)) (unitStep e.2-unitStep f.2)
  rw [ObsLoads.euclNorm_neg] at h
  have hf := ObsLoads.euclNorm_add_le f.1 f.1
  have hs := ObsLoads.euclNorm_add_le (unitStep e.2) (-unitStep f.2)
  rw [ObsLoads.euclNorm_neg, ← sub_eq_add_neg] at hs
  have hu (i : Fin 2) : euclNorm (unitStep i) ≤ 1 :=
    (ObsLoads.euclNorm_le_stepNorm _).trans (by rw [ObsLoads.stepNorm_unit]; norm_num)
  linarith [ObsLoads.euclNorm_le_stepNorm f.1, hu e.2, hu f.2]

theorem coarse_midpoint_dist (g : StepGrid) (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace (atRoot e f)) ≤
      g.side * (stepNorm f.1 + 1) := by
  have he : g.coarsePlace e - g.coarsePlace (atRoot e f) =
      g.mat *ᵥ (edgePlace e - edgePlace (atRoot e f)) := by
    rw [Matrix.mulVec_sub]
    ext i
    simp [StepGrid.coarsePlace]
  rw [placeDist, he, ObsTorus.norm_mat hg]
  have h := midpoint_dist e f
  unfold placeDist at h
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g.side)
  linarith

theorem omitted_length (g : StepGrid) (hg : g.IsLawful) (M : ℕ)
    (e : EdgeOf Lattice) (d : Displacements) (coarse : Bool)
    (h : ¬ ((if coarse then placeDist (g.coarsePlace e) (g.coarsePlace (atRoot e d.1))
      else placeDist (edgePlace e) (edgePlace (atRoot e d.1))) ≤ cutRange M ∧
      (if coarse then placeDist (g.coarsePlace e) (g.coarsePlace (atRoot e d.2))
      else placeDist (edgePlace e) (edgePlace (atRoot e d.2))) ≤ cutRange M)) :
    (M : ℝ) ≤ 2000000 * g.side * pairLength d := by
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hd (f : EdgeOf Lattice) :
      (if coarse then placeDist (g.coarsePlace e) (g.coarsePlace (atRoot e f))
        else placeDist (edgePlace e) (edgePlace (atRoot e f))) ≤
        g.side * (stepNorm f.1 + 1) := by
    cases coarse
    · simp only [Bool.false_eq_true, ite_false]
      exact (midpoint_dist e f).trans (le_mul_of_one_le_left (by positivity) hs)
    · simpa using coarse_midpoint_dist g hg e f
  have hn : (M : ℝ) ≤ 1000000 * ((cutRange M : ℝ) + 1) := by
    have hm : M ≤ 1000000 * (cutRange M + 1) := by
      unfold cutRange
      omega
    exact_mod_cast hm
  rw [not_and_or, not_le, not_le] at h
  rcases h with h | h
  all_goals
    have h' := h.trans_le (hd _)
    simp only [pairLength,Nat.cast_add,Nat.cast_ofNat]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g.side)
      (Nat.cast_nonneg (α := ℝ) (stepNorm d.1.1)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) g.side)
      (Nat.cast_nonneg (α := ℝ) (stepNorm d.2.1))]

end SigmaModel.ExpTail
