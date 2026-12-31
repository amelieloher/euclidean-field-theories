module

public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Compact.LocalCentres.PatchDomain

/-!
# Weighted chords from the coarse majorant (P2:L1088–1093)

The local sum over bonds bounds chords to the central spin. Exponential
summation absorbs the length of the connecting path.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

theorem majorant_nonneg {n : ℕ} (g : Grid) (a : ℝ) (V : Config g.Y n) (x : g.X) :
    0 ≤ g.majorant a V x := by
  unfold Grid.majorant chord
  positivity

theorem chord_le_weighted_majorant {n : ℕ} (g : Grid) {a : ℝ} (ha : 0 ≤ a)
    (V : Config g.Y n) (x : g.X) (Y : g.Y) :
    ‖(V Y : Amb n) - V (g.index x)‖ ≤
      siteDist (g.index x) Y * Real.exp (a * siteDist (g.index x) Y) * g.majorant a V x := by
  let T := Periods.square g.coarse g.coarse
  let o := g.index x
  let d := siteDist o Y
  have h (e : EdgeOf g.Y) (he : T.graphDist o e.1 ≤ d) :
      ‖T.diff V e‖ ≤ Real.exp (a * d) * g.majorant a V x := by
    rw [SquareTorus.diff_eq]
    have he' : siteDist o e.1 ≤ d := by simpa [T, SquareTorus.graphDist_eq] using he
    have hb : bondDistance o e ≤ d := (min_le_left _ _).trans he'
    have hs : Real.exp (-a * bondDistance o e) * chord V e ≤ g.majorant a V x :=
      Finset.single_le_sum (f := fun e : Bond g.coarse =>
        Real.exp (-a * bondDistance o e) * chord V e)
        (fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (Finset.mem_univ e)
    have hm : 1 ≤ Real.exp (a * d) * Real.exp (-a * bondDistance o e) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hh : (bondDistance o e : ℝ) ≤ d := by exact_mod_cast hb
      nlinarith
    have hc : 0 ≤ chord V e := norm_nonneg _
    calc
      ‖bondDiff V e‖ = chord V e := by simp [bondDiff, chord, norm_sub_rev]
      _ ≤ (Real.exp (a * d) * Real.exp (-a * bondDistance o e)) * chord V e := by
        simpa using mul_le_mul_of_nonneg_right hm hc
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  have ht := LocScore.chord_of_shortBonds T V (o := o) (x := o) (y := Y) (r := d) h
    (by simp [T, SquareTorus.graphDist_eq, ObsLoads.graphDist_self, d])
  simpa [T, SquareTorus.graphDist_eq, d, o, mul_assoc] using ht

theorem sum_weighted_chord {a r : ℝ} (ha : 0 ≤ a) (har : a < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (n : ℕ) (V : Config g.Y n) (x : g.X),
      (∑ Y, Real.exp (-r * siteDist (g.index x) Y) * ‖(V Y : Amb n) - V (g.index x)‖) ≤
        C * g.majorant a V x := by
  let b := (r - a) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨C, hC, hsum⟩ := exp_siteDist_sum hb
  refine ⟨C / b, by positivity, ?_⟩
  intro g n V x
  let p := g.majorant a V x
  let d (Y : g.Y) : ℝ := siteDist (g.index x) Y
  calc
    _ ≤ ∑ Y, Real.exp (-r * d Y) * (d Y * Real.exp (a * d Y) * p) :=
      Finset.sum_le_sum fun Y _ =>
        mul_le_mul_of_nonneg_left (chord_le_weighted_majorant g ha V x Y) (by positivity)
    _ = ∑ Y, (d Y * Real.exp (-(2 * b) * d Y)) * p := by
      apply Finset.sum_congr rfl
      intro Y _
      rw [show Real.exp (-r * d Y) * (d Y * Real.exp (a * d Y) * p) =
          d Y * (Real.exp (-r * d Y) * Real.exp (a * d Y)) * p by ring,
        ← Real.exp_add]
      congr 2
      dsimp [b]
      ring
    _ ≤ ∑ Y, b⁻¹ * Real.exp (-b * d Y) * p := by
      apply Finset.sum_le_sum
      intro Y _
      have h := Real.add_one_le_exp (b * d Y)
      have h' : b * d Y ≤ Real.exp (b * d Y) := by linarith
      have hh : d Y ≤ b⁻¹ * Real.exp (b * d Y) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hb]
        nlinarith
      apply mul_le_mul_of_nonneg_right _ (majorant_nonneg g a V x)
      calc
        _ ≤ (b⁻¹ * Real.exp (b * d Y)) * Real.exp (-(2 * b) * d Y) :=
          mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsum g.coarse (g.index x)) (by positivity))
        (majorant_nonneg g a V x)

end SigmaModel.CompactLocalCentres
