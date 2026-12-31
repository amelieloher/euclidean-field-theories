module
public import SigmaModel.Proofs.Pred.Supremum.Weighted
public import SigmaModel.Proofs.Pred.Supremum.EdgeSums

/-! Weighted edge-matrix row and column bounds for CutSupremum, P2:L2428–2431. -/

public section
namespace SigmaModel.PredSup

open SigmaModel.Pred

theorem edge_weighted_mass {L : ℕ} {a E r : ℝ} (hL : 0 < L)
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hr : 0 < r) (har : a / L ≤ r / 2)
    (z : Lattice) (H : ℝ) (J : Edge → Edge → ℝ)
    (hJ : ∀ e f, |J e f| ≤ E / L * Real.exp (-r * stepNorm (e.1-f.1))) :
    let R := 2 * E * (∑' x : Lattice, Real.exp (-(r/2) * stepNorm x))
    let χ := weight L a z H
    RowMass (conjugate χ Prod.fst Prod.fst J) (R / L) ∧
      RowMass (kerT (conjugate χ Prod.fst Prod.fst J)) (R / L) := by
  dsimp only
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  let F (x : Lattice) := Real.exp (-(r/2) * stepNorm x)
  have hF : Summable F := summable_step_exp (by positivity)
  have hmajor (e f : Edge) : |conjugate (weight L a z H) Prod.fst Prod.fst J e f| ≤
      E / L * F (e.1-f.1) := by
    rw [conjugate, abs_mul,
      abs_of_nonneg (div_nonneg (weight_pos _ _ _ _ _).le (weight_pos _ _ _ _ _).le)]
    calc
      _ ≤ Real.exp (a * stepNorm (e.1-f.1) / L) *
          (E / L * Real.exp (-r * stepNorm (e.1-f.1))) :=
        mul_le_mul (weight_ratio ha z H _ _) (hJ e f) (abs_nonneg _)
          (Real.exp_pos _).le
      _ = E / L * Real.exp ((a/L-r)*stepNorm (e.1-f.1)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hrow (x : Lattice) : Summable (fun e : Edge => E/L * F (x-e.1)) ∧
      (∑' e : Edge, E/L * F (x-e.1)) ≤ 2*E*(∑' x, F x)/L := by
    have h := translated_neg_sum hF x
    have hk := edge_sum_le (fun e => E/L * F (x-e.1)) (fun e => by dsimp [F]; positivity)
      (R := E/L*(∑' x, F x))
      (fun j => ⟨h.1.mul_left _, by rw [tsum_mul_left, h.2]⟩)
    rw [show 2*(E/L*(∑' x, F x)) = 2*E*(∑' x, F x)/L by ring] at hk
    exact hk
  have hcol (x : Lattice) : Summable (fun e : Edge => E/L * F (e.1-x)) ∧
      (∑' e : Edge, E/L * F (e.1-x)) ≤ 2*E*(∑' x, F x)/L := by
    have h := translate_sum hF x
    have hk := edge_sum_le (fun e => E/L * F (e.1-x)) (fun e => by dsimp [F]; positivity)
      (R := E/L*(∑' x, F x))
      (fun j => ⟨h.1.mul_left _, by rw [tsum_mul_left, h.2]⟩)
    rw [show 2*(E/L*(∑' x, F x)) = 2*E*(∑' x, F x)/L by ring] at hk
    exact hk
  constructor
  · intro e
    have hs := (hrow e.1).1.of_nonneg_of_le (fun _ => abs_nonneg _) (hmajor e)
    exact ⟨hs, (hs.tsum_le_tsum (hmajor e) (hrow e.1).1).trans (hrow e.1).2⟩
  · intro f
    have hs := (hcol f.1).1.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => hmajor e f)
    exact ⟨hs, (hs.tsum_le_tsum (fun e => hmajor e f) (hcol f.1).1).trans (hcol f.1).2⟩

end SigmaModel.PredSup

