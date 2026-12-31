module

public import SigmaModel.Proofs.Cost.FixedPrediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.Paths
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Parent paths and one spatial displacement in L4967–L4970. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CostFixedPrediction

variable {X : TorusChain} {J n : ℕ}

/-- Spin at a plane representative, evaluated in the finite history. -/
@[expose] def spinRead (i : ℕ) (hi : i ≤ J) (z : Lattice) (state : X.LocHistory J n) : Amb n :=
  state ⟨i, Nat.lt_succ_of_le hi⟩ ((X.per i).proj z)

theorem continuous_spinRead (i : ℕ) (hi : i ≤ J) (z : Lattice) :
    Continuous (spinRead (X := X) (n := n) i hi z) := by
  unfold spinRead
  fun_prop

private theorem chord_triangle {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u v w : Ω → Amb n) :
    eLpNorm (u - w) p μ ≤ eLpNorm (u - v) p μ + eLpNorm (v - w) p μ := by
  rw [show u-w = (u-v)+(v-w) by abel]
  exact eLpNorm_add_le hp

/-- Fixed-order bounds used by the spatial and vertical path estimates. -/
structure ChordControl (g : ℕ → StepGrid) (μ : Measure (X.LocHistory J n))
    (p : ℝ≥0) (k : ℕ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  exponent : 1 ≤ p
  compatible : X.IsCompatible g J
  lawful : ∀ i < J, (g i).IsLawful
  bound : ∀ (i : Fin J), i.val ≤ k → ∀ e : LocChord X i,
    eLpNorm (chordVector g i e) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D

namespace ChordControl

variable {g : ℕ → StepGrid} {μ : Measure (X.LocHistory J n)} {p : ℝ≥0}
  {k : ℕ} {D : ℝ} (C : ChordControl g μ p k D)

include C in
theorem parent_path (i m : ℕ) (hm : i + m ≤ k) (hk : k ≤ J) (z : Lattice) :
    eLpNorm (spinRead i (by omega) z - spinRead (i + m) (by omega) (ancestor g i z m))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (D * m) := by
  induction m with
  | zero => simp [ancestor]
  | succ m ih =>
    let a := spinRead (X := X) (n := n) i (by omega : i ≤ J) z
    let b := spinRead (X := X) (n := n) (i + m) (by omega : i + m ≤ J) (ancestor g i z m)
    let v := spinRead (X := X) (n := n) (i + (m + 1)) (by omega : i + (m + 1) ≤ J)
      (ancestor g i z (m + 1))
    have hb : eLpNorm (b - v) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
      let j : Fin J := ⟨i + m, by omega⟩
      have he : b - v = chordVector g j (.inr ((X.per (i + m)).proj (ancestor g i z m))) := by
        funext state
        dsimp only [b, v, spinRead, Pi.sub_apply, ancestor, chordVector, j]
        rw [DriftHighPrediction.blockOf_project (C.lawful j j.isLt)
          (C.compatible j j.isLt)]
        rfl
      rw [he]
      exact C.bound j (by dsimp [j]; omega) _
    refine (chord_triangle (by exact_mod_cast C.exponent) a b v).trans
      ((add_le_add (ih (by omega)) hb).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity [C.nonneg]) C.nonneg]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    ring_nf
    exact le_rfl

include C in
theorem spatial_path (i : Fin J) (hi : i.val ≤ k) (x y : X.Grp i) :
    eLpNorm (spinRead i (by omega) ((X.per i).lift x) -
        spinRead i (by omega) ((X.per i).lift y)) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (2 * D * (X.per i).dist x y) := by
  let f := spinRead (X := X) (n := n) i (by omega : i.val ≤ J)
  have hf : ∀ z, StronglyMeasurable (f z) := fun z =>
    (continuous_spinRead i (by omega) z).stronglyMeasurable
  have he (z : Lattice) (d : Fin 2) :
      eLpNorm (f (z + unitStep d) - f z) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
    have h := C.bound i hi (.inl (((X.per i).proj z), d))
    have heq : f (z + unitStep d) - f z =
        chordVector g i (.inl (((X.per i).proj z), d)) := by
      funext state
      simp only [f, spinRead, chordVector, Periods.diff, Periods.tip,
        Periods.step, map_add, Pi.sub_apply]
      rfl
    rw [heq]
    exact h
  obtain ⟨r, hr, hdist⟩ := ObsTorus.exists_shortest (X.per i) y x
  have eq : (X.per i).proj ((X.per i).lift y + r) = x := by
    rw [map_add, (X.per i).proj_lift, hr]
    abel
  have h := SpinPredictionBounds.spatial_path_moment μ p C.exponent f hf D C.nonneg
    he ((X.per i).lift y) ((X.per i).lift y + r)
  rw [show (X.per i).lift y + r - (X.per i).lift y = r by abel, hdist,
    Tools.dist_symm] at h
  have heq : f ((X.per i).lift y + r) = f ((X.per i).lift x) := by
    funext state
    dsimp only [f, spinRead]
    rw [eq, (X.per i).proj_lift]
  rw [heq] at h
  exact h

include C in
/-- The two parent paths joined at level l+1 give the chord from a fine spin
to the level-k ancestor of any displaced parent. -/
theorem endpoint_chord (l h : ℕ) (hk : l + 1 + h = k) (hkJ : k < J)
    (x : X.Grp l) (y : X.Grp (l + 1)) :
    eLpNorm (fun state => (state ⟨l, by omega⟩ x : Amb n) -
      state ⟨l + 1 + h, by omega⟩ (X.liftAncestor g (l + 1) h y)) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (D * (1 + (h : ℝ) +
        2 * ((X.per (l + 1)).graphDist (X.liftAncestor g l 1 x) y : ℝ))) := by
  let y₀ := X.liftAncestor g l 1 x
  let u : X.LocHistory J n → Amb n := fun state => state ⟨l, by omega⟩ x
  let v : X.LocHistory J n → Amb n := fun state => state ⟨l+1, by omega⟩ y₀
  let w : X.LocHistory J n → Amb n := fun state => state ⟨l+1, by omega⟩ y
  let z : X.LocHistory J n → Amb n := fun state =>
    state ⟨l+1+h, by omega⟩ (X.liftAncestor g (l+1) h y)
  have h₁ : eLpNorm (u - v) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
    have hh := C.parent_path l 1 (by omega) hkJ.le ((X.per l).lift x)
    have heq : (spinRead l (by omega) ((X.per l).lift x) -
        spinRead (l+1) (by omega) (ancestor g l ((X.per l).lift x) 1)) = u - v := by
      funext state
      simp only [spinRead, u, v, Pi.sub_apply, y₀, TorusChain.liftAncestor,
        (X.per l).proj_lift]
    rw [heq, Nat.cast_one, mul_one] at hh
    exact hh
  have h₂ : eLpNorm (v - w) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (2 * D * (X.per (l+1)).dist y₀ y) := by
    have hh := C.spatial_path ⟨l+1, by omega⟩ (by change l+1 ≤ k; omega) y₀ y
    have heq : (spinRead (l+1) (by omega) ((X.per (l+1)).lift y₀) -
        spinRead (l+1) (by omega) ((X.per (l+1)).lift y)) = v - w := by
      funext state
      simp only [spinRead, v, w, Pi.sub_apply, (X.per (l+1)).proj_lift]
    rw [heq] at hh
    exact hh
  have h₃ : eLpNorm (w - z) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (D * h) := by
    have hh := C.parent_path (l+1) h (by omega) hkJ.le ((X.per (l+1)).lift y)
    have heq : (spinRead (l+1) (by omega) ((X.per (l+1)).lift y) -
        spinRead (l+1+h) (by omega) (ancestor g (l+1) ((X.per (l+1)).lift y) h)) =
        w - z := by
      funext state
      simp only [spinRead, w, z, Pi.sub_apply, TorusChain.liftAncestor,
        (X.per (l+1)).proj_lift]
    rw [heq] at hh
    exact hh
  have hp : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast C.exponent
  change eLpNorm (u - z) (p : ℝ≥0∞) μ ≤ _
  refine (chord_triangle hp u v z).trans ((add_le_add h₁
    ((chord_triangle hp v w z).trans (add_le_add h₂ h₃))).trans ?_)
  have hd₀ := Tools.dist_nonneg (X.per (l+1)) y₀ y
  rw [← ENNReal.ofReal_add (by positivity [C.nonneg, hd₀])
    (by positivity [C.nonneg]), ← ENNReal.ofReal_add C.nonneg
      (by positivity [C.nonneg, hd₀])]
  apply ENNReal.ofReal_le_ofReal
  have hd := Tools.dist_le_graphDist (X.per (l+1)) y₀ y
  nlinarith only [mul_le_mul_of_nonneg_left hd C.nonneg]

end ChordControl

end SigmaModel.CostFixedPrediction
