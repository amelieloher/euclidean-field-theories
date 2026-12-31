module

public import SigmaModel.Statements.Step.Formal
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Step.FormalBounds.KernelBounds
import SigmaModel.Proofs.Tools.Kernels.Folding

/-! Absolute bounds for the exact folded kernels used in L1899–L1903. -/

public section

namespace SigmaModel.ExactKernel

open ObsFold ObsTorus ObsEnergy FormalBoundsEstimates
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem avg_mass {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (Y : Lattice) :
    (∑' x, g.avg Y x) = 1 := by
  let e : Lattice ≃ Lattice := Equiv.subRight (g.mat *ᵥ Y)
  change (∑' x, g.weight (e x)) = 1
  rw [e.tsum_eq]
  rw [tsum_eq_sum (s := g.block)]
  · rw [← Finset.sum_attach]
    exact grid_weight_sum hg
  · intro x hx
    have hi : g.index x ≠ 0 := fun h => hx ((ObsFold.mem_block hg.lawful x).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]

theorem folded_average_mass {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (T : Periods G) (T' : Periods G') :
    ∀ Y, HasSum ((O.fold T T').avg Y) 1 := by
  intro Y
  have hQ := h.regular.step.2.2.1
  change HasSum (foldKernel T'.lift T.proj O.avg Y) 1
  rw [hQ]
  rw [← avg_mass h.regular.grid (T'.lift Y)]
  exact Tools.fold_row_hasSum _ _ _ _ ((avg_abs h.regular.grid).row _)

private theorem abs_fold_avg (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : T.IsCoarse g T') :
    AbsBound (foldKernel T'.lift T.proj g.avg) := by
  let P := fineSites T T' hg hT
  let Q := coarseSites T'
  have hi : Q.Invariant P g.avg := by
    intro γ Y x
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm γ.val Y, add_comm (g.mat *ᵥ γ.val) x]
    exact avg_translate g γ Y x
  obtain ⟨R, C, hR, hC, h⟩ := avg_abs_lawful hg
  exact ⟨R, C, hR, hC,
    Q.fold_bound P (d' := fun _ _ => 0) le_rfl hi (fun _ _ => le_rfl) h⟩

private theorem abs_to_zero_bound {A B : Type} {K : A → B → ℝ} (h : AbsBound K)
    (d : A → B → ℝ) : ∃ b : ℝ, 0 ≤ b ∧ KernelLe d 0 K b b := by
  obtain ⟨R, C, hR, hC, h⟩ := h
  refine ⟨R + C, by positivity, ?_, ?_⟩
  · intro x
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      And.intro (h.1 x).1 ((h.1 x).2.trans (le_add_of_nonneg_right hC))
  · intro y
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      And.intro (h.2 y).1 ((h.2 y).2.trans (le_add_of_nonneg_left hR))

theorem exact_folded_small {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (T : Periods G) (T' : Periods G')
    (hT : T.IsCoarse g T') :
    (O.fold T T').IsExact T.step T'.step 𝒞.c₀ ∧
      ∃ b : ℝ, (O.fold T T').SmallOn g T T' 0 b := by
  obtain ⟨a, K, ha, hC⟩ := h.regular.cov.decay
  have hg := h.regular.grid.lawful
  obtain ⟨hex, hc, hr, hr', hm₁, hm₂, hn⟩ := TorusStep.proof O g 𝒞.c₀ 𝒞.c 𝒞.B a K
    G G' T T' h.valid.c_pos ha hg h.regular.step.2.2.1
    h.regular.exact h.regular.bounded h.regular.covariant
    ⟨C, ε, ε', h.regular.step, hC,
      fun x y Z => cov_translate h.regular.grid h.regular.form h.regular.cov Z x y⟩ hT
  let U := O.fold T T'
  have hcA : AbsBound U.cov := AbsBound.of_weighted ha.le (dist_nonneg T) hc
  have hqA : AbsBound U.avg := by
    change AbsBound (foldKernel T'.lift T.proj O.avg)
    rw [h.regular.step.2.2.1]
    exact abs_fold_avg T T' hg hT
  have hpA : AbsBound U.pred := hex.pred_eq ▸ (hcA.mul hqA.transpose).2
  have hrA : AbsBound U.root :=
    AbsBound.of_weighted h.valid.c_pos.le (fun _ _ => dist_nonneg T _ _) hr
  have hr'A : AbsBound U.root' :=
    AbsBound.of_weighted h.valid.c_pos.le (fun _ _ => dist_nonneg T' _ _) hr'
  have hmA : AbsBound U.isoM := abs_sum_rows
    (AbsBound.of_weighted h.valid.c_pos.le
      (fun _ _ => div_nonneg (dist_nonneg T _ _) (Nat.cast_nonneg _)) hm₁)
    (AbsBound.of_weighted h.valid.c_pos.le (fun _ _ => dist_nonneg T' _ _) hm₂)
  have hnA : AbsBound U.isoN :=
    AbsBound.of_weighted h.valid.c_pos.le (fun _ _ => dist_nonneg T' _ _) hn
  obtain ⟨bc, hbc, hc⟩ := abs_to_zero_bound hcA T.dist
  obtain ⟨bp, hbp, hp⟩ := abs_to_zero_bound hpA (fun x Y => T.dist x (T.blockBase g T' Y))
  obtain ⟨bq, hbq, hq⟩ := abs_to_zero_bound hqA (fun Y x => T.dist (T.blockBase g T' Y) x)
  obtain ⟨br, hbr, hr⟩ := abs_to_zero_bound hrA (fun e f => T.dist e.1 f.1)
  obtain ⟨br', hbr', hr'⟩ := abs_to_zero_bound hr'A (fun e f => T'.dist e.1 f.1)
  obtain ⟨bm, hbm, hm⟩ := abs_to_zero_bound hmA (fun ρ r =>
    T.dist (Sum.elim rowSite (T.blockBase g T') ρ) (T.blockBase g T' (rowSite r)))
  obtain ⟨bn, hbn, hn⟩ := abs_to_zero_bound hnA (fun h r =>
    T'.dist (Sum.elim rowSite id h) (rowSite r))
  let b := bc + bp + bq + br + br' + bm + bn
  refine ⟨hex, b, ?_⟩
  have mono {A B : Type} {K : A → B → ℝ} {d : A → B → ℝ} {s : ℝ}
      (hs : KernelLe d 0 K s s) (hle : s ≤ b) : KernelLe d 0 K b b :=
    ⟨fun x => ⟨(hs.1 x).1, (hs.1 x).2.trans hle⟩,
      fun y => ⟨(hs.2 y).1, (hs.2 y).2.trans hle⟩⟩
  exact ⟨mono hc (by dsimp [b]; linarith), mono hp (by dsimp [b]; linarith),
    mono hq (by dsimp [b]; linarith), mono hr (by dsimp [b]; linarith),
    mono hr' (by dsimp [b]; linarith), mono hm (by dsimp [b]; linarith),
    mono hn (by dsimp [b]; linarith)⟩

end SigmaModel.ExactKernel
