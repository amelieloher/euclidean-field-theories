module

public import SigmaModel.Proofs.Cost.TraceGeometry.Strip
public import SigmaModel.Proofs.Cost.TraceLow.Geometry
public import SigmaModel.Proofs.Cost.TraceLow.Subdivision

/-! The aligned interior and the size of its strip, L5115–L5118. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

theorem strip_inside {R u h w : ℕ} (hw : w ≤ h) :
    square (((h : ZMod R), (h : ZMod R)) : Site R R) (u - 2 * h) ⊆
      square (((w : ZMod R), (w : ZMod R)) : Site R R) (u - 2 * w) := by
  intro x hx
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at hx ⊢
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hx
  refine ⟨h - w + i, h - w + j, ⟨by omega, by omega⟩, ?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, ← Nat.cast_add,
    Nat.add_sub_of_le hw, ← Nat.add_assoc]

/-- The interior leaves at most twelve times the inverse squared stiffness of the area. -/
theorem strip_geometry {R u v : ℕ} [NeZero R] (hR : 3 ≤ R) (hv : 0 < v)
    (hvu : v ∣ u) (huR : u ∣ R) {B : ℝ} (hB : 1 ≤ B)
    (hscale : (v : ℝ) * B ^ 3 ≤ u) :
    let Q := square (0 : Site R R) u
    let w := ⌈2 * B⌉₊ * v
    let S := square (((w : ZMod R), (w : ZMod R)) : Site R R) (u - 2 * w)
    S ⊆ Q ∧
      (∀ x ∈ S, costCellOf 0 v x ⊆ S) ∧
      (∀ x ∈ Q \ S, costCellOf 0 v x ⊆ Q \ S) ∧
      S ⊆ square (((⌈(v : ℝ) * B⌉₊ : ℕ) : ZMod R),
        ((⌈(v : ℝ) * B⌉₊ : ℕ) : ZMod R)) (u - 2 * ⌈(v : ℝ) * B⌉₊) ∧
      ((Q \ S).card : ℝ) ≤ 12 * (u : ℝ) ^ 2 / B ^ 2 := by
  dsimp only
  let w := ⌈2 * B⌉₊ * v
  let Q := square (0 : Site R R) u
  let S := square (((w : ZMod R), (w : ZMod R)) : Site R R) (u - 2 * w)
  have hs := CostTraceStrip.proof R u v ⌈2 * B⌉₊ hR hv hvu huR (0 : Site R R)
  dsimp only at hs
  simp only [zero_add] at hs
  change S ⊆ Q ∧ (∀ x ∈ S, costCellOf 0 v x ⊆ S) ∧
    (∀ x ∈ Q \ S, costCellOf 0 v x ⊆ Q \ S) ∧ (Q \ S).card ≤ 4 * w * u at hs
  have hw : ⌈(v : ℝ) * B⌉₊ ≤ w := by
    apply Nat.ceil_le.mpr
    unfold w
    rw [Nat.cast_mul, mul_comm]
    gcongr
    exact (by linarith : B ≤ 2 * B).trans (Nat.le_ceil _)
  refine ⟨hs.1, hs.2.1, hs.2.2.1, strip_inside hw, ?_⟩
  have hw' : (w : ℝ) ≤ 3 * B * v := by
    unfold w
    rw [Nat.cast_mul]
    gcongr
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B by positivity)]
  have hB0 : 0 < B := by linarith
  have hc : ((Q \ S).card : ℝ) ≤ 4 * (w : ℝ) * u := by exact_mod_cast hs.2.2.2
  apply (le_div_iff₀ (sq_pos_of_pos hB0)).2
  calc
    _ ≤ (4 * (w : ℝ) * u) * B ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ (4 * (3 * B * v) * u) * B ^ 2 := by gcongr
    _ = 12 * u * ((v : ℝ) * B ^ 3) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 12 * (u : ℝ) by positivity)
      nlinarith only [h]

/-- A set saturated by level-k cells has the area times the past trace moment. -/
theorem saturated_moment (costSub : CostSub.Stmt) (bounds : TraceRatioBounds.Stmt)
    {n R L k : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 2 ≤ L) (hR : 3 ≤ R)
    (hd : L ^ k ∣ R) {β h r p A : ℝ} (hβ : 0 < β) (hr : 0 < r) (hh : r ≤ h)
    (hp : 1 ≤ p) (hA : 0 ≤ A)
    (Q S : Finset (Site R R)) (hSQ : S ⊆ Q)
    (hS : ∀ x ∈ S, costCellOf 0 (L ^ k) x ⊆ S)
    (hmom : ∀ a : Site R R, eLpNorm (traceRatio (n := n) β r a (L ^ k))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal A) :
    eLpNorm (tracePart (n := n) β h Q S) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (((n : ℝ) - 1) * S.card * A) := by
  obtain ⟨I, _, c, hdisj, hsub, hcover, hcard⟩ := partition_cells hL hd 0 S hS
  exact tracePart_moment costSub bounds hn (pow_pos (by omega) _)
    (Nat.le_of_dvd (by omega) hd) hβ hr hh hp hA Q S I c hdisj
    (fun i => ⟨(hsub i).trans hSQ, hsub i⟩) hcover hcard (fun i => hmom _)

end SigmaModel.CostTraceLow
