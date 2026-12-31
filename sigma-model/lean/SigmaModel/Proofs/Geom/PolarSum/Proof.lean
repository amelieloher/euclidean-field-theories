module

public import SigmaModel.Statements.Geom.PolarSum
import SigmaModel.Proofs.Geom.PolarSum.CenteredEmbedding
import SigmaModel.Proofs.Bg.Kernels.LogSum.LatticeLogSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CutoffPolarSum

P2:L5455–5463. Subtract the normalized inverse-square sum on a smaller
centered grid of side `m / L`, using the two-sided Paper 1 estimate
of L919–L924 at both periods. The cutoff contribution on the smaller grid
is bounded using its cardinality.
-/

public section

open Finset
open SigmaModel.Bg

namespace SigmaModel.GeomPolarSum

private theorem cutoff_le_const {D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) :
    min 1 (D * r) / r ≤ D := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hD
  · exact (div_le_iff₀ h).mpr (min_le_right _ _)

private theorem cutoff_le_inv {D r : ℝ} (hr : 0 ≤ r) :
    min 1 (D * r) / r ≤ r⁻¹ := by
  rw [div_eq_mul_inv]
  calc
    _ ≤ 1 * r⁻¹ := mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hr)
    _ = _ := one_mul _


private theorem cutoff_subtract_grid (q m : ℕ) [NeZero q] [NeZero m] (hqm : q ≤ m)
    {D : ℝ} (hD : 0 ≤ D) :
    (∑ k ∈ univ.erase (0 : RectTorus m m),
      let r := ∑ i, (torusMomentum k i) ^ 2
      min 1 (D * r) / r) / (m : ℝ) ^ 2 ≤
    (∑ k ∈ univ.erase (0 : RectTorus m m),
      (∑ i, (torusMomentum k i) ^ 2)⁻¹) / (m : ℝ) ^ 2 -
    (∑ k ∈ univ.erase (0 : RectTorus q q),
      (∑ i, (torusMomentum k i) ^ 2)⁻¹) / (q : ℝ) ^ 2 +
    (D / (m : ℝ) ^ 2) * (q : ℝ) ^ 2 := by
  classical
  obtain ⟨e, he0, he⟩ := centered_momentum_embedding hqm
  let t := univ.erase (0 : RectTorus m m)
  let s := (univ.erase (0 : RectTorus q q)).map e
  let r (k : RectTorus m m) := ∑ i, (torusMomentum k i) ^ 2
  let p (k : RectTorus m m) := (r k)⁻¹ / (m : ℝ) ^ 2
  let f (k : RectTorus m m) := min 1 (D * r k) / r k / (m : ℝ) ^ 2
  have hsub : s ⊆ t := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hk
    exact mem_erase.mpr ⟨fun h => ne_of_mem_erase hx (e.injective (h.trans he0.symm)),
      mem_univ _⟩
  have hp : ∑ k ∈ s, p k =
      (∑ k ∈ univ.erase (0 : RectTorus q q),
        (∑ i, (torusMomentum k i) ^ 2)⁻¹) / (q : ℝ) ^ 2 := by
    rw [sum_div]
    simp only [s, sum_map, p, r, he]
  have hcard : (s.card : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hc := card_le_univ (univ.erase (0 : RectTorus q q))
    simp only [Fintype.card_prod, ZMod.card, ← pow_two] at hc
    rw [show s.card = (univ.erase (0 : RectTorus q q)).card from card_map e]
    exact_mod_cast hc
  have hr (k : RectTorus m m) : 0 ≤ r k := sum_nonneg fun _ _ => sq_nonneg _
  have hsmall : ∑ k ∈ s, f k ≤ (D / (m : ℝ) ^ 2) * (q : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ s, D / (m : ℝ) ^ 2 := sum_le_sum fun k _ =>
        div_le_div_of_nonneg_right (cutoff_le_const hD (hr k)) (sq_nonneg _)
      _ = (D / (m : ℝ) ^ 2) * s.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
  have hlarge : ∑ k ∈ t \ s, f k ≤ ∑ k ∈ t \ s, p k :=
    sum_le_sum fun k _ =>
      div_le_div_of_nonneg_right (cutoff_le_inv (hr k)) (sq_nonneg _)
  rw [sum_div, sum_div]
  change ∑ k ∈ t, f k ≤ (∑ k ∈ t, p k) - _ + _
  rw [← hp, ← sum_sdiff hsub (f := f), ← sum_sdiff hsub (f := p)]
  linarith


end SigmaModel.GeomPolarSum

namespace SigmaModel

open GeomPolarSum

/-- The cutoff polar sum with the exact logarithmic coefficient (P2:L5463). -/
theorem CutoffPolarSum.proof : CutoffPolarSum.Stmt := by
  intro A hA
  obtain ⟨B, hB, hlog⟩ := Bg.LatticeLogSum.proof
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨A + 2 * B + Real.log 2 / (2 * Real.pi), by positivity, ?_⟩
  intro L m _ hL hm
  let q := m / L
  have hq : 0 < q := Nat.div_pos (by omega) (by omega)
  let _ : NeZero q := ⟨hq.ne'⟩
  have hqm : q ≤ m := Nat.div_le_self _ _
  have hqL : q * L ≤ m := Nat.div_mul_le_self _ _
  have hLq : L ≤ q * L := by
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ q by omega)
  have hmL : m ≤ 2 * (q * L) := by
    have h := Nat.div_add_mod m L
    change L * q + m % L = m at h
    rw [Nat.mul_comm L q] at h
    have hrem := Nat.mod_lt m (show 0 < L by omega)
    omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hLR : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hratio : (m : ℝ) / q ≤ 2 * L := by
    apply (div_le_iff₀ hqR).mpr
    have hr : (m : ℝ) ≤ 2 * ((q : ℝ) * L) := by exact_mod_cast hmL
    linarith
  have hd := Real.log_le_log (by positivity : 0 < (m : ℝ) / q) hratio
  rw [Real.log_div hmR.ne' hqR.ne', Real.log_mul (by norm_num) hLR.ne'] at hd
  have hscale : (A * (L : ℝ) ^ 2 / (m : ℝ) ^ 2) * (q : ℝ) ^ 2 ≤ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hmR)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℝ) * L)
      (show (q : ℝ) * L ≤ m by exact_mod_cast hqL) 2
    calc
      _ = A * ((q : ℝ) * L) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hA.le
  have hup := (abs_le.mp (hlog m)).2
  have hlo := (abs_le.mp (hlog q)).1
  have hcut := cutoff_subtract_grid q m hqm (D := A * (L : ℝ) ^ 2) (by positivity)
  have hcoeff : (Real.log m - Real.log q) / (2 * Real.pi) ≤
      (Real.log 2 + Real.log L) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hd (by positivity)
  rw [sub_div, add_div] at hcoeff
  linarith

end SigmaModel
