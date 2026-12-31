module

public import SigmaModel.Proofs.Cost.FixedPrediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm
public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Tools.Place.Stencil

/-! The parent-path projection gain in L3593–L3596. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

/-- The fixed-order harmonic chord telescope on the given history. -/
theorem ancestor_path {n l k j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {μ : Measure (X.LocHistory j n)} [IsProbabilityMeasure μ]
    (hn : 3 ≤ n) (_hl : 1 ≤ l) (p : ℝ≥0) (hp : 1 ≤ p)
    (hcomp : X.IsCompatible g j) (hreg : ∀ i < j, (g i).IsLawful)
    (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hLip : ∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤
      H * ‖(e : Amb n) - q‖)
    (hch : ∀ i : Fin j, ∀ x : X.Grp i,
      eLpNorm (CostFixedPrediction.chordVector g i (.inr x)) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal C)
    (x : Lattice) (m : ℕ) (hm : k+m ≤ j) :
    SpinLpLe μ p (fun q =>
      harmonic l (q ⟨k+m, by omega⟩ ((X.per (k+m)).proj (ancestor g k x m)) : Amb n) -
      harmonic l (q ⟨j, by omega⟩ ((X.per j).proj (ancestor g k x (j-k))) : Amb n))
      (H*C*(j-(k+m) : ℕ)) := by
  let f : ℕ → X.LocHistory j n → Tensor n l := fun u q =>
    if hu : k+u ≤ j then harmonic l (q ⟨k+u, by omega⟩
      ((X.per (k+u)).proj (ancestor g k x u)) : Amb n) else 0
  have hcont (u : ℕ) : Continuous (f u) := by
    dsimp [f]
    split
    · rename_i hu
      apply continuous_iff_continuousAt.mpr
      intro q
      let v := fun q : X.LocHistory j n =>
        (q ⟨k+u, by omega⟩ ((X.per (k+u)).proj (ancestor g k x u)) : Amb n)
      have hv : Continuous v := by dsimp [v]; fun_prop
      have hne : v q ≠ 0 := norm_ne_zero_iff.mp (by simp [v])
      exact ((SpinContraction.harmonic_contDiffAt_nonzero (l := l)
        (by omega : 2 ≤ n) hne).continuousAt.comp hv.continuousAt)
    · exact continuous_const
  have hstep (u : ℕ) (hu : k+u < j) : SpinLpLe μ p (f u - f (u+1)) (H*C) := by
    let i : Fin j := ⟨k+u,hu⟩
    let v := (X.per i.val).proj (ancestor g k x u)
    have hch' := hch i v
    have hchM := CostFixedPrediction.continuous_chordVector (n := n) g i (.inr v)
    refine lp_mono ((hcont u).sub (hcont (u+1))).stronglyMeasurable
      (SpinPredictionBounds.lp_scale hH (lp_norm ⟨hchM.stronglyMeasurable, hch'⟩)) ?_
    intro q
    simp only [f, dite_eq_left hu.le, dite_eq_left (show k+(u+1) ≤ j by omega), Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    apply (hLip _ _).trans
    change H * ‖(q i.castSucc v : Amb n) -
      q i.succ ((X.per (i.val+1)).proj (ancestor g k x (u+1)))‖ ≤
        H * ‖CostFixedPrediction.chordVector g i (.inr v) q‖
    change _ ≤ H * ‖(q i.castSucc v : Amb n) -
      q i.succ ((X.per i.val).blockOf (g i.val) (X.per (i.val+1)) v)‖
    rw [Tools.blockOf_proj (hreg _ hu) (hcomp _ hu)]
    rfl
  have ht (r : ℕ) (hr : k+m+r ≤ j) :
      SpinLpLe μ p (f m - f (m+r)) (H*C*r) := by
    induction r with
    | zero =>
      simp only [Nat.add_zero, sub_self, Nat.cast_zero, mul_zero]
      exact ⟨stronglyMeasurable_zero, by simp⟩
    | succ r ih =>
      have h₁ := ih (by omega)
      have h₂ := hstep (m+r) (by omega)
      have hh := SpinPredictionBounds.lp_sub_triangle hp (by positivity) (mul_nonneg hH hC) h₁ h₂
      rw [show f m - f (m+(r+1)) = (f m-f (m+r))+(f (m+r)-f (m+r+1)) by
        rw [Nat.add_assoc]; abel]
      simpa only [Nat.cast_succ, mul_add, mul_one] using hh
  have hh := ht (j-(k+m)) (by omega)
  have he : m+(j-(k+m)) = j-k := by omega
  rw [he] at hh
  have hjk : k + (j-k) = j := by omega
  have hlast : f (j-k) = fun q =>
      harmonic l (q ⟨j, by omega⟩ ((X.per j).proj (ancestor g k x (j-k))) : Amb n) := by
    funext q
    dsimp [f]
    rw [dite_eq_left (by omega : k+(j-k) ≤ j)]
    let read (u : Fin (j+1)) := harmonic l
      (q u ((X.per u).proj (ancestor g k x (j-k))) : Amb n)
    exact congrArg read (Fin.ext hjk)
  rw [hlast] at hh
  convert hh using 1
  ext q
  simp only [f, dite_eq_left hm, Pi.sub_apply]

end SigmaModel.SpinGrouped
