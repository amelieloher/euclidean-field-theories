module

public import SigmaModel.Proofs.Mass.Sides.Transfer
public import SigmaModel.Proofs.Point.TailLine.PressureRatio
public import SigmaModel.Proofs.Spin.Grouped.Level
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Period transfers for the line moment of PointTailLine, L7842–L7846. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.PointTailLine

/-- Microscopic harmonic line mean. -/
@[expose] noncomputable def lineMean {n t w : ℕ} (l d : ℕ) (q : Config (Site t w) n) : Tensor n l :=
  (d : ℝ)⁻¹ • ∑ u ∈ Finset.range d, harmonic l (q ((u : ZMod t), 0) : Amb n)

theorem continuous_lineMean {n t w : ℕ} (hn : 2 ≤ n) (l d : ℕ) :
    Continuous (lineMean (n := n) (t := t) (w := w) l d) := by
  unfold lineMean
  exact (continuous_const : Continuous (fun _ : Config (Site t w) n => (d : ℝ)⁻¹)).smul
    (continuous_finsetSum _ fun u _ =>
      (SpinGrouped.harmonic_continuous_sphere (n := n) (l := l) hn).comp
        (continuous_apply ((u : ZMod t), 0)))

private noncomputable def test {n d : ℕ} (l : ℕ) (q : Config (Fin d) n) : ℝ :=
  ‖(d : ℝ)⁻¹ • ∑ u, harmonic l (q u : Amb n)‖

private theorem continuous_test {n d : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    Continuous (test (n := n) (d := d) l) := by
  unfold test
  exact ((continuous_const : Continuous (fun _ : Config (Fin d) n => (d : ℝ)⁻¹)).smul
    (continuous_finsetSum _ fun u _ =>
      (SpinGrouped.harmonic_continuous_sphere (n := n) (l := l) hn).comp
        (continuous_apply u))).norm

private theorem coordInt_nat (z : ℕ) : coordInt (z : ZMod 0) = (z : ℤ) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.cast_succ]
    change coordInt (z : ZMod 0) + 1 = _
    rw [ih]
    push_cast
    rfl

private def pos {d : ℕ} (u : Fin d) : Site 0 0 := ((u.val : ZMod 0), 0)

private theorem read_test {n t w d : ℕ} (l : ℕ) :
    massRead (t := t) (w := w) (pos (d := d)) (test (n := n) l) =
      fun q => ‖lineMean l d q‖ := by
  funext q
  have hz : coordInt (0 : ZMod 0) = 0 := coordInt_nat 0
  simp only [massRead, test, lineMean, pos, coordInt_nat, Int.cast_natCast, hz, Int.cast_zero]
  change ‖(d : ℝ)⁻¹ • ∑ u : Fin d, harmonic l (q ((u.val : ZMod t), 0) : Amb n)‖ = _
  rw [Fin.sum_univ_eq_sum_range (fun u => harmonic l (q ((u : ZMod t), 0) : Amb n))]

/-- Transfer the second moment norm from the shortened rectangle to the square. -/
theorem rectangle_norm {n t R d : ℕ} [NeZero t] [NeZero R]
    (hn : 3 ≤ n) {β p C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hwin : MassPressureWindow n β p C R)
    (hR : 12 ≤ R) (ht : 3 * R ≤ 4 * t) (htR : t ≤ R)
    (hd : 1 ≤ d) (hfit : 4 * d ≤ R) (l : ℕ) :
    eLpNorm (fun q => ‖lineMean (n := n) (t := t) (w := R) l d q‖) 2
      (torusLaw β t R n) ≤ ENNReal.ofReal (Real.exp C) *
      eLpNorm (fun q => ‖lineMean l d q‖) 4 (torusLaw β R R n) := by
  let u := 2 * t - R
  have hu : 3 ≤ u := by dsimp [u]; omega
  let _ : NeZero u := ⟨by omega⟩
  have ht' : 3 ≤ t := by omega
  have hts : (3 : ℝ) * R ≤ 4 * t := by exact_mod_cast ht
  have htR' : (t : ℝ) ≤ R := by exact_mod_cast htR
  have hR' : (12 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : R + u = 2 * t := by dsimp [u]; omega
  have hs' : (R : ℝ) + u = 2 * t := by exact_mod_cast hs
  have hrat := partition_ratio (by omega : 1 ≤ n) hwin ht' (by omega : 3 ≤ R) hu (by omega : 3 ≤ R)
    (by linarith) (by omega) (by linarith) (by omega)
    (by linarith) (by omega) (by linarith) (by omega) hs
  have h := MassSides.row_norm_le hn hβ ht' (by omega : 3 ≤ R) hu (by omega : 3 ≤ R)
    hd (by omega : d ≤ t) (by omega : 2 * d ≤ R) hs hrat
    (pos (d := d)) 0 id (fun i => by simp [pos, coordInt_nat])
    (continuous_test (by omega : 2 ≤ n) l).measurable (by norm_num : (0 : ℝ) < 2)
  rw [read_test, read_test] at h
  norm_num at h
  have hc : ENNReal.ofReal (Real.exp C) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.exp C) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos C).le (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nth_rw 2 [← Real.rpow_one (Real.exp C)]
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hC) (by norm_num)
  exact h.trans (by gcongr)

/-- Transfer the fourth moment norm of the line to the comparable dyadic square. -/
theorem square_norm (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {n R P d : ℕ} [NeZero R] [NeZero P],
    3 ≤ n → ∀ {β p : ℝ}, 0 < β →
    3 ≤ R → 3 ≤ P → IsDyadic P →
    (R : ℝ) / Real.sqrt 2 ≤ P → (P : ℝ) ≤ Real.sqrt 2 * R →
    IsPressure n β p → MassPressureWindow n β p C₀ R →
    1 ≤ d → 4 * d ≤ R → ∀ l : ℕ,
    eLpNorm (fun q => ‖lineMean (n := n) (t := R) (w := R) l d q‖) 4
      (torusLaw β R R n) ≤ ENNReal.ofReal Cs *
      eLpNorm (fun q => ‖lineMean l d q‖) 16 (torusLaw β P P n) := by
  obtain ⟨Cs, hCs, htransfer⟩ := MassSides.proof C₀ hC₀
  refine ⟨Cs, hCs, ?_⟩
  intro n R P d _ _ hn β p hβ hR hP hdy hlo hhi hp hwin hd hfit l
  let a : Site 0 0 := 0
  let S := square a d
  let i (u : Fin d) : S := ⟨pos u, CostTuples.mem_square_coords.mpr
    ⟨u.val, u.isLt, 0, by omega, by simp [a, pos, CostTuples.squareCorner]⟩⟩
  let F (q : Config S n) := test l (fun u => q (i u))
  have hF : Measurable F := (continuous_test (by omega : 2 ≤ n) l).measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hread (T : ℕ) : massRead (t := T) (w := T) Subtype.val F =
      fun q => ‖lineMean l d q‖ := by
    rw [← read_test]
    rfl
  have h := (htransfer n hn β p hβ hp R P hR hP hdy hlo hhi hwin a d hfit F hF 4
    (by norm_num)).1
  dsimp only at h
  rw [hread, hread] at h
  norm_num at h
  exact h

end SigmaModel.PointTailLine


