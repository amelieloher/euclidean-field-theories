module

public import SigmaModel.Proofs.Screen.Amplitude.Geometry
public import SigmaModel.Proofs.Cost.Separation.Partition
import Mathlib.Tactic.Linarith

/-!
# Nested score centres (L6044–L6049)
The forward chart calculation adapts Cost/Separation/Partition.lean
and Screen/Amplitude/Geometry.lean. The displacement estimate uses the periodic lift.
-/

public section

namespace SigmaModel.ScreenCommOne

private def chart {t w : ℕ} (a : Site t w) (i j : ℕ) : Site t w :=
  a + ((i : ZMod t), (j : ZMod w))

private theorem mem_chart {t w S : ℕ} {a x : Site t w} :
    x ∈ square a S ↔ ∃ i < S, ∃ j < S, x = chart a i j := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem chart_val {p S i : ℕ} (hp : p = 0 ∨ max 3 (S + 2) ≤ p) (hi : i < S) :
    ((i : ZMod p)).val = i := by
  rcases hp with rfl | hp
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (by omega)

private theorem offset_lt {S s i r : ℕ} (hd : s ∣ S) (hi : i < S) (hr : r < s) :
    i / s * s + r < S := by
  obtain ⟨m, rfl⟩ := hd
  calc
    _ < i / s * s + s := Nat.add_lt_add_left hr _
    _ = s * (i / s + 1) := by rw [Nat.mul_succ, Nat.mul_comm s (i / s)]
    _ ≤ s * m := Nat.mul_le_mul_left s (Nat.div_lt_of_lt_mul hi)

/-- A finer forward cell fixes the coarser cell of each of its sites. -/
theorem cell_parent_eq {t w S s m : ℕ} (hb : IsScreenBox t w S)
    {a x y : Site t w} (hs : 0 < s) (hd : s ∣ S) (hm : s ∣ m)
    (hx : x ∈ square a S) (hy : y ∈ costCell a s x) :
    costCell a m y = costCell a m x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  have hcell : costCell a s (chart a i j) = square (chart a (i / s * s) (j / s * s)) s := by
    simp [costCell, chart, chart_val hb.2.1 hi, chart_val hb.2.2 hj]
  rw [hcell] at hy
  obtain ⟨r, hr, u, hu, rfl⟩ := mem_chart.mp hy
  have he : chart (chart a (i / s * s) (j / s * s)) r u =
      chart a (i / s * s + r) (j / s * s + u) := by
    simp [chart, Nat.cast_add, add_assoc, Prod.mk_add_mk]
  rw [he]
  have hir := offset_lt hd hi hr
  have hju := offset_lt hd hj hu
  obtain ⟨c, rfl⟩ := hm
  have h₁ : (i / s * s + r) / s = i / s := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, add_zero]
  have h₂ : (j / s * s + u) / s = j / s := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hu, add_zero]
  simp only [costCell, chart, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    chart_val hb.2.1 hi, chart_val hb.2.2 hj, chart_val hb.2.1 hir, chart_val hb.2.2 hju,
    ← Nat.div_div_eq_div_mul, h₁, h₂]

private theorem natAbs_cast_le (p : ℕ) (z : ℤ) :
    ((z : ZMod p)).valMinAbs.natAbs ≤ z.natAbs := by
  cases p with
  | zero => exact le_rfl
  | succ p =>
    exact ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)

/-- Two sites in a square have centered Euclidean displacement at most twice its side. -/
theorem square_profile_dist_le {t w s : ℕ} {a x y : Site t w}
    (hx : x ∈ square a s) (hy : y ∈ square a s) :
    screenProfileAt (fun z => ‖z‖) x y ≤ 2 * (s : ℝ) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_chart.mp hy
  have h₁ := natAbs_cast_le t ((u : ℤ) - i)
  have h₂ := natAbs_cast_le w ((v : ℤ) - j)
  have h₁' : ((u : ℤ) - i).natAbs ≤ s := by omega
  have h₂' : ((v : ℤ) - j).natAbs ≤ s := by omega
  have hc₁ : (|(((chart a u v).1 - (chart a i j).1).valMinAbs : ℝ)|) ≤ s := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast (show _ ≤ s from by
      simpa [chart, Int.cast_sub] using h₁.trans h₁')
  have hc₂ : (|(((chart a u v).2 - (chart a i j).2).valMinAbs : ℝ)|) ≤ s := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast (show _ ≤ s from by
      simpa [chart, Int.cast_sub] using h₂.trans h₂')
  unfold screenProfileAt
  dsimp only
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  have hsq₁ := pow_le_pow_left₀ (abs_nonneg _) hc₁ 2
  have hsq₂ := pow_le_pow_left₀ (abs_nonneg _) hc₂ 2
  constructor
  · positivity
  · nlinarith [sq_nonneg (s : ℝ)]

/-- Side-one cells consist of their unique site. -/
theorem cell_one {t w S : ℕ} (hb : IsScreenBox t w S) {a x : Site t w}
    (hx : x ∈ square a S) : costCell a 1 x = {x} := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  simp [costCell, chart, chart_val hb.2.1 hi, chart_val hb.2.2 hj, square,
    Finset.range_one]

end SigmaModel.ScreenCommOne
