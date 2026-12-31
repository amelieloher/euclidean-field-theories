module

public import KPZ.Defs.Heights
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! A finite collection of deterministic disks controls the oscillation at
the last admissible scale in Step 1 of the proof of Proposition 10.4. -/

noncomputable section

open Set Metric
open scoped ENNReal

namespace KPZ.StationaryProof

/-- After rescaling, the cover and the number of short steps depend only on
the upper bound on the ratio between the period and the radius. -/
public theorem periodic_disk_cover (D : ℝ) :
    ∃ (n : ℕ) (c : Fin n → Plane) (N : ℕ), ∀ {l : ℝ≥0∞}
      (_hl : 0 < l) (_hlt : l < ⊤) {r : ℝ} (_hr : 0 < r) (_hside : l.toReal ≤ D * r)
      (g : Plane → ℝ) (_hg : IsPeriodic l g) (M : ℝ)
      (_hb : ∀ i : Fin n, ∀ x : Plane, ‖x - r • c i‖ ≤ r → |g x - g (r • c i)| ≤ M),
      ∀ x, |g x - g 0| ≤ (N + 1 : ℝ) * M := by
  classical
  let K := closedBall (0 : Plane) D
  let U (z : K) := ball (z : Plane) 1
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : Plane) D).elim_finite_subcover U
    (fun _ => isOpen_ball) (by
      intro z hz
      exact mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self zero_lt_one⟩)
  let N := ⌈max 0 D⌉₊ + 1
  have hNpos : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hDN : D ≤ N := by
    have h := (le_max_right 0 D).trans (Nat.le_ceil (max 0 D))
    dsimp only [N]
    push_cast
    linarith
  let a : S × Fin (N + 1) → Plane := fun zi =>
    (((zi.2 : ℕ) : ℝ) / N) • ((zi.1 : K) : Plane)
  let n := Fintype.card (S × Fin (N + 1))
  let e := Fintype.equivFin (S × Fin (N + 1))
  let c : Fin n → Plane := a ∘ e.symm
  refine ⟨n, c, N, ?_⟩
  intro l hl hlt r hr hside g hg M hb x
  have hb' (j : S × Fin (N + 1)) (v : Plane) (hv : ‖v - r • a j‖ ≤ r) :
      |g v - g (r • a j)| ≤ M := by
    simpa only [c, Function.comp_apply, Equiv.symm_apply_apply] using hb (e j) v (by
      simpa only [c, Function.comp_apply, Equiv.symm_apply_apply] using hv)
  let z := r⁻¹ • torusRep l x
  have hz : z ∈ K := by
    change dist z 0 ≤ D
    rw [dist_zero_right, show ‖z‖ = r⁻¹ * ‖torusRep l x‖ by
      dsimp only [z]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]]
    calc
      _ ≤ r⁻¹ * (D * r) := mul_le_mul_of_nonneg_left
        ((Foundations.Tools.norm_torusRep_le hl hlt x).trans hside) (inv_nonneg.mpr hr.le)
      _ = _ := by field_simp
  have hrep : r • z = torusRep l x := by dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hx : g (r • z) = g x := by
    rw [hrep]
    have he := hg _ (WeightAux.torusRep_sub_mem l x) x
    rwa [add_sub_cancel] at he
  obtain ⟨b, hbmem⟩ := mem_iUnion.mp (hS hz)
  obtain ⟨hbS, hbz⟩ := mem_iUnion.mp hbmem
  let w : S := ⟨b, hbS⟩
  let f : ℕ → Plane := fun j => r • (((j : ℝ) / N) • (b : Plane))
  have hstep {j : ℕ} (hj : j < N) : dist (g (f j)) (g (f (j + 1))) ≤ M := by
    let i : Fin (N + 1) := ⟨j, by omega⟩
    have hv : ‖f (j + 1) - r • a (w, i)‖ ≤ r := by
      change ‖r • ((((j + 1 : ℕ) : ℝ) / N) • (b : Plane)) -
        r • (((j : ℝ) / N) • (b : Plane))‖ ≤ r
      rw [← smul_sub, ← sub_smul, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
        norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
      have hbn : ‖(b : Plane)‖ ≤ N := (by simpa only [K, mem_closedBall, dist_zero_right]
        using b.property : ‖(b : Plane)‖ ≤ D).trans hDN
      apply mul_le_of_le_one_right hr.le
      exact (div_mul_eq_mul_div (1 : ℝ) (N : ℝ) ‖(b : Plane)‖).le.trans
        ((div_le_one hNpos).2 (by simpa only [one_mul] using hbn))
    rw [Real.dist_eq, abs_sub_comm]
    exact hb' (w, i) (f (j + 1)) hv
  have hchain := dist_le_range_sum_of_dist_le (f := g ∘ f) N (d := fun _ => M)
    (fun hj => hstep hj)
  have he₀ : f 0 = 0 := by simp [f]
  have heN : f N = r • (b : Plane) := by simp [f, hNpos.ne']
  simp only [Function.comp_apply, he₀, heN, Real.dist_eq, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hchain
  have hend : |g (r • z) - g (r • (b : Plane))| ≤ M := by
    let i : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have he : r • a (w, i) = r • (b : Plane) := by
      change r • (((N : ℝ) / N) • (b : Plane)) = _
      rw [div_self hNpos.ne', one_smul]
    have hz' : ‖z - (b : Plane)‖ ≤ 1 := by
      have hh : dist z (b : Plane) < 1 := hbz
      rw [dist_eq_norm] at hh
      exact hh.le
    have hdist : ‖r • z - r • a (w, i)‖ ≤ r := by
      rw [he, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz'
    simpa only [he] using hb' (w, i) (r • z) hdist
  rw [← hx]
  calc
    _ ≤ |g (r • z) - g (r • (b : Plane))| + |g (r • (b : Plane)) - g 0| := abs_sub_le ..
    _ ≤ M + (N : ℝ) * M := add_le_add hend (by simpa only [abs_sub_comm] using hchain)
    _ = _ := by ring

end KPZ.StationaryProof
