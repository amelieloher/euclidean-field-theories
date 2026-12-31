module

public import SigmaModel.Defs.Replace.Energy
public import SigmaModel.Proofs.Compact.Increment.Geometry

/-! Local energy bounds for the annular comparison and inward iteration,
P2:L1437 and P2:L1452. -/

public section

namespace SigmaModel.Replace

open Compact

theorem lambda_nonneg {d : Tests} (hd : d.Valid) : 0 ≤ Replace.lambda d := by
  unfold Tests.Valid at hd
  unfold Replace.lambda
  have hz : 0 < d.ζ := by tauto
  have hd' : 0 < d.δ := by tauto
  positivity

theorem delta_pos {d : Tests} (hd : d.Valid) : 0 < d.δ := by
  unfold Tests.Valid at hd
  tauto

theorem annular_F_nonneg {R : ℕ} [NeZero R] (P : Problem R) (h : P.Local) (l : ℝ) :
    0 ≤ P.F l := by
  have hlam := lambda_nonneg h.1
  unfold Problem.F Replace.F E energy W scale
  positivity

theorem inside_card {R : ℕ} (x : Site R R) (m : ℕ) :
    (insideBonds (ball x m)).card ≤ 2*(2*m+1)^2 := by
  unfold insideBonds
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left _ (ball_card_le_square x m)

theorem diff_norm {R : ℕ} (q : Config (Site R R) 3) (e : Bond R) :
    ‖diff (Replace.ambient q) e‖ = chord q e := by
  exact norm_sub_rev _ _

theorem W_bound {lam u t : ℝ} (hlam : 0 ≤ lam) (hu : 0 < u)
    (ht : 0 ≤ t) (ht' : t ≤ 2*u) :
    W lam t ≤ 8*u^2*scale lam u := by
  have hsq : t^2 ≤ 4*u^2 := by nlinarith
  have hp : t^p ≤ (2*u)^p := Real.rpow_le_rpow ht ht' (by norm_num [p])
  have hs : Real.sqrt (2*u) ≤ 2*Real.sqrt u := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    gcongr
  have he : (2*u)^p = (2*u)^2 * Real.sqrt (2*u) := by
    rw [p, show (5/2:ℝ) = 2+1/2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [he] at hp
  unfold W scale
  have hpu : t^p ≤ 8*u^2*Real.sqrt u := by
    calc
      _ ≤ _ := hp
      _ ≤ (2*u)^2*(2*Real.sqrt u) := by gcongr
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left hpu hlam]

theorem F_bound {R : ℕ} [NeZero R] (P : Problem R) (h : P.Local)
    {l : ℝ} (hl : 1 ≤ l) (hl' : l ≤ 50*P.u^(-5/4:ℝ)) :
    P.F l ≤ 144*l^2*P.u^2 := by
  have hu := (delta_pos h.1).trans_le h.2.2.1
  have hlam := lambda_nonneg h.1
  have hs : 0 < scale (Replace.lambda P.d) P.u := by unfold scale; positivity
  have hr : (radius l : ℝ) ≤ l := Nat.floor_le (by linarith)
  have hcard : ((insideBonds (ball P.x (radius l))).card : ℝ) ≤ 18*l^2 := by
    have hc := inside_card P.x (radius l)
    have hc' : ((insideBonds (ball P.x (radius l))).card : ℝ) ≤
        2*(2*(radius l : ℝ)+1)^2 := by exact_mod_cast hc
    calc
      _ ≤ _ := hc'
      _ ≤ 2*(3*l)^2 := by gcongr; linarith
      _ = _ := by ring
  have hch (e : Bond R) (he : e ∈ insideBonds (ball P.x (radius l))) :
      W (Replace.lambda P.d) ‖diff (Replace.ambient P.q) e‖ ≤
        8*P.u^2*scale (Replace.lambda P.d) P.u := by
    rw [diff_norm]
    apply W_bound hlam hu (norm_nonneg _)
    apply h.2.2.2.2 e
    simp only [insideBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he ⊢
    exact ⟨ball_mono_radius P.x (Nat.floor_mono hl') he.1,
      ball_mono_radius P.x (Nat.floor_mono hl') he.2⟩
  unfold Problem.F Replace.F E energy
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ ((insideBonds (ball P.x (radius l))).card : ℝ) *
        (8*P.u^2*scale (Replace.lambda P.d) P.u) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hch
    _ ≤ (18*l^2)*(8*P.u^2*scale (Replace.lambda P.d) P.u) := by gcongr
    _ = _ := by ring

end SigmaModel.Replace
