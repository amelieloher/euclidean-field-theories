module

public import SigmaModel.Proofs.Loc.Chords.ChartChord
public import SigmaModel.Proofs.Loc.Chords.Moments

/-! Readout of the vector residual and the folded prediction (L3072, L3091–L3098). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocChordWindow

open Bg

theorem coordinate_measurable {n : ℕ} (j : Fin n) :
    Measurable (fun e : Sph n => spinProj e (EuclideanSpace.single j (1 : ℝ))) := by
  unfold spinProj
  fun_prop

theorem residual_measurable {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (C : Lattice → Lattice → ℝ) (i : Fin J) (x : X.Grp i)
    (y : Option (X.Grp i)) :
    Measurable (fun q : X.LocHistory J n =>
      locFreeResidual g b C (X := X) i x y (q i.castSucc) (q i.succ)) := by
  apply Continuous.measurable
  cases y <;> simp only [locFreeResidual, locRead, spinProj] <;> fun_prop

theorem residual_tangent {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (C : Lattice → Lattice → ℝ) (i : Fin J) (x : X.Grp i)
    (y : Option (X.Grp i)) (q : X.LocHistory J n) :
    inner ℝ ((q i.succ ((X.per i).blockOf (g i) (X.per (i.val + 1)) x) : Sph n) : Amb n)
      (locFreeResidual g b C (X := X) i x y (q i.castSucc) (q i.succ)) = 0 := by
  cases y <;>
    simp [locFreeResidual, locRead, inner_sub_right, real_inner_smul_right, inner_sum, proj_tangent]

theorem momentVectorResidual {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {W : Ω → ℝ} {e : Ω → Sph n} {Z : Ω → Amb n} (hW : Measurable W) (he : Measurable e)
    (hZ : Measurable Z) (hT : ∀ q, inner ℝ (e q : Amb n) (Z q) = 0) {p : ℝ} (hp : 1 ≤ p)
    {B : ℝ≥0∞}
    (h : ∀ j : Fin n,
      locMoment μ p W (fun q => inner ℝ (spinProj (e q) (EuclideanSpace.single j 1)) (Z q)) ≤ B) :
    locMoment μ p W (fun q => ‖Z q‖) ≤ (n : ℝ≥0∞) * B := by
  let f (j : Fin n) (q : Ω) := inner ℝ (spinProj (e q) (EuclideanSpace.single j 1)) (Z q)
  have hf (j : Fin n) : Measurable (fun q => |f j q|) := by
    have hi : Continuous (fun v : Amb n × Amb n => inner ℝ v.1 v.2) := by fun_prop
    exact continuous_abs.measurable.comp
      (hi.measurable.comp (((coordinate_measurable j).comp he).prodMk hZ))
  refine (moment_mono_of_abs (zero_le_one.trans hp) ?_).trans
    ((moment_sum hp hW Finset.univ (fun j q => |f j q|) hf).trans ?_)
  · intro q
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    exact spanProjectedBasis (e q) (Z q) (hT q)
  · simp_rw [moment_abs]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ => h j

theorem readPredictionBound {G H : Type*} [Fintype H] {n : ℕ}
    (P : G → H → ℝ) (z : G → Amb n) (w : H → Amb n) (x : G) (y : Option G) :
    ‖locRead x y z‖ ≤ ‖locRead x y (fun v => z v - ∑ Y, P v Y • w Y)‖ +
      ∑ Y, |locRead x y (fun v => P v Y)| * ‖w Y‖ := by
  have h : locRead x y z = locRead x y (fun v => z v - ∑ Y, P v Y • w Y) +
      ∑ Y, locRead x y (fun v => P v Y) • w Y := by
    cases y with
    | none => simp [locRead]
    | some y =>
      simp only [locRead, sub_smul, Finset.sum_sub_distrib]
      abel
  conv_lhs => rw [h]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  simpa only [norm_smul, Real.norm_eq_abs] using
    norm_sum_le Finset.univ (fun Y => locRead x y (fun v => P v Y) • w Y)

end SigmaModel.LocChordWindow
