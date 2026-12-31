module

public import SigmaModel.Proofs.Replace.Filling.CellGeometry
public import Mathlib.Analysis.MeanInequalities

/-! Cell energy estimates for the two simultaneous bounds of P2:L1393–1396. -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

theorem cell_bond_card (c : MeshCell) (hc : 1 ≤ c.side) :
    ((c.bonds.card : ℕ) : ℝ) ≤ 8*(c.side : ℝ)^2 := by
  have hs : c.sites.card ≤ (c.side+1)^2 := by
    calc
      _ ≤ ((Finset.range (c.side+1)) ×ˢ (Finset.range (c.side+1))).card :=
        Finset.card_image_le
      _ = _ := by simp [pow_two]
  have hb : c.bonds.card ≤ 2*c.sites.card := by
    unfold MeshCell.bonds insideBonds
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp [mul_comm]
  have hc' : (1:ℝ) ≤ c.side := by exact_mod_cast hc
  have hb' : (c.bonds.card : ℝ) ≤ 2*(c.sites.card : ℝ) := by exact_mod_cast hb
  have hs' : (c.sites.card : ℝ) ≤ (c.side+1)^2 := by exact_mod_cast hs
  nlinarith

/-- A uniform chord bound on one cell gives a power-sum bound. -/
theorem cell_uniform_cost (c : MeshCell) (hc : 1 ≤ c.side)
    (v : Config (Site 0 0) 3) {j H : ℝ} (hj : 0 ≤ j) (hH : 0 ≤ H)
    (hv : ∀ e ∈ c.bonds, chord v e ≤ H/c.side) :
    ∑ e ∈ c.bonds, chord v e ^ j ≤ 8 * H^j * (c.side : ℝ)^(2-j) := by
  have hn : (0:ℝ) < c.side := by exact_mod_cast (show 0 < c.side by omega)
  calc
    _ ≤ ∑ _e ∈ c.bonds, (H/c.side)^j := by
      apply Finset.sum_le_sum
      intro e he
      exact Real.rpow_le_rpow (norm_nonneg _) (hv e he) hj
    _ = (c.bonds.card : ℝ)*(H/c.side)^j := by simp
    _ ≤ (8*(c.side : ℝ)^2)*(H/c.side)^j :=
      mul_le_mul_of_nonneg_right (cell_bond_card c hc) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hH hn.le, Real.rpow_sub hn 2 j, Real.rpow_two]
      ring

/-- Hölder along the perimeter arc converts its length into a power cost. -/
theorem arc_cost {ι : Type*} (A : Finset ι) (t : ι → ℝ)
    (ht : ∀ e ∈ A, 0 ≤ t e) {j C h : ℝ} (hj : 2 ≤ j) (hj' : j ≤ 3)
    (hC : 1 ≤ C) (hh : 1 ≤ h) (hcard : (A.card : ℝ) ≤ C*h) :
    (∑ e ∈ A, t e)^j ≤ C^2 * h^(j-1) * ∑ e ∈ A, t e^j := by
  have hjensen := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg A (show 1 ≤ j by linarith) ht
  refine hjensen.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun e he => Real.rpow_nonneg (ht e he) _))
  calc
    _ ≤ (C*h)^(j-1) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
    _ = C^(j-1)*h^(j-1) := Real.mul_rpow (show 0 ≤ C by linarith) (show 0 ≤ h by linarith)
    _ ≤ C^2 * h^(j-1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hC (by linarith)

/-- The cap bound and the arc bound for one cell, with constants uniform for
all exponents in [2,3]. -/
theorem cell_two_costs (c : MeshCell) (hc : 1 ≤ c.side)
    (v q : Config (Site 0 0) 3) (A : Finset (Bond 0))
    {D C j : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C) (hj : 2 ≤ j) (hj' : j ≤ 3)
    (hcard : (A.card : ℝ) ≤ C*c.side)
    (hv : ∀ e ∈ c.bonds, chord v e ≤ D/c.side ∧
      chord v e ≤ D*(∑ b ∈ A, chord q b)/c.side) :
    (∑ e ∈ c.bonds, chord v e^j) ≤ 8*D^3 * (c.side : ℝ)^(2-j) ∧
    (∑ e ∈ c.bonds, chord v e^j) ≤
      8*D^3*C^2*c.side*(∑ b ∈ A, chord q b^j) := by
  let T := ∑ b ∈ A, chord q b
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hside : (0:ℝ) < c.side := by exact_mod_cast (show 0 < c.side by omega)
  have hside' : (1:ℝ) ≤ c.side := by exact_mod_cast hc
  have hDj : D^j ≤ D^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hD (by exact_mod_cast hj')
  constructor
  · refine (cell_uniform_cost c hc v (show 0 ≤ j by linarith) (by linarith)
      (fun e he => (hv e he).1)).trans ?_
    gcongr
  · have h := cell_uniform_cost c hc v (show 0 ≤ j by linarith)
      (show 0 ≤ D*T by positivity) (fun e he => (hv e he).2)
    have h' := arc_cost A (chord q) (fun _ _ => norm_nonneg _) hj hj' hC hside' hcard
    refine h.trans ?_
    rw [Real.mul_rpow (by linarith : 0 ≤ D) hT]
    calc
      _ ≤ 8 * (D^3 * (C^2 * (c.side : ℝ)^(j-1) * (∑ b ∈ A, chord q b^j))) *
          (c.side : ℝ)^(2-j) := by
        gcongr
      _ = _ := by
        have he : (c.side : ℝ)^(j-1)*(c.side : ℝ)^(2-j) = c.side := by
          rw [← Real.rpow_add hside]
          rw [show j-1+(2-j)=1 by ring,Real.rpow_one]
        calc
          _ = 8*D^3*C^2*((c.side : ℝ)^(j-1)*(c.side : ℝ)^(2-j)) *
              (∑ b ∈ A, chord q b^j) := by ring
          _ = _ := by rw [he]

end SigmaModel.ReplaceFilling
