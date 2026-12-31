module

public import SigmaModel.Proofs.Compact.LocalCentres.MajorantGeometry
public import SigmaModel.Statements.Compact.Geometry

/-!
# Folding and the ambient Taylor segment (P2:L1088–1093)

A folded field is in a common cap. Its straight ambient segment from the
constant field has normalized chords less than twice the folded chords.
-/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactLocalCentres

variable {n R : ℕ}

private theorem norm_unit (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
  have h := q.property
  rwa [Metric.mem_sphere, dist_zero_right] at h

theorem hat_lipschitz_half (u v : Amb n)
    (hu : (1 / 2 : ℝ) ≤ ‖u‖) (hv : (1 / 2 : ℝ) ≤ ‖v‖) :
    ‖hat u - hat v‖ ≤ 2 * ‖u - v‖ := by
  have hu' : 0 < ‖u‖ := by linarith
  have hv' : 0 < ‖v‖ := by linarith
  have hn (w : Amb n) (hw : 0 < ‖w‖) : ‖hat w‖ = 1 := by
    rw [hat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne']
  have hinner : inner ℝ (hat u) (hat v) = ‖u‖⁻¹ * ‖v‖⁻¹ * inner ℝ u v := by
    simp [hat, real_inner_smul_left, inner_smul_right, mul_assoc]
    ring
  have hsq : ‖u‖ * ‖v‖ * ‖hat u - hat v‖ ^ 2 =
      ‖u - v‖ ^ 2 - (‖u‖ - ‖v‖) ^ 2 := by
    rw [norm_sub_sq_real (hat u) (hat v), norm_sub_sq_real u v, hn u hu', hn v hv', hinner]
    field_simp [hu'.ne', hv'.ne']
    ring
  have hp : (1 / 4 : ℝ) ≤ ‖u‖ * ‖v‖ := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖hat u - hat v‖)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (hat u - hat v), norm_nonneg (u - v)]

theorem fold_cap (e q : Sph n) :
    (1 / 2 : ℝ) ≤ inner ℝ (e : Amb n) (compactFoldContract e q 1) := by
  let a := min (min (Real.arccos (inner ℝ (e : Amb n) (q : Amb n)))
    (Real.pi - Real.arccos (inner ℝ (e : Amb n) (q : Amb n)))) (Real.pi / 4)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact le_min (le_min (Real.arccos_nonneg _) (sub_nonneg.mpr (Real.arccos_le_pi _)))
      (by positivity)
  have ha' : a ≤ Real.pi / 4 := min_le_right _ _
  have hcos : (1 / 2 : ℝ) ≤ Real.cos a := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) ha'
    rw [Real.cos_pi_div_four] at h
    have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have ht : inner ℝ (e : Amb n)
      ((q : Amb n) - inner ℝ (e : Amb n) (q : Amb n) • (e : Amb n)) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unit]
    ring
  unfold compactFoldContract
  change (1 / 2 : ℝ) ≤ inner ℝ (e : Amb n)
    (Real.cos (1 * a) • (e : Amb n) + Real.sin (1 * a) •
      hat ((q : Amb n) - inner ℝ (e : Amb n) (q : Amb n) • (e : Amb n)))
  rw [one_mul, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unit]
  simp [hat, inner_smul_right, ht]
  simpa [one_div] using hcos

theorem fold_fixes_near (hfold : CompactFoldContract.Stmt) (hn : 3 ≤ n)
    (e q : Sph n) (h : ‖(q : Amb n) - e‖ ≤ 1 / 2) :
    compactFoldContract e q 1 = (q : Amb n) := by
  obtain ⟨C, -, hC⟩ := hfold n hn
  apply (hC e q q).2.2
  rw [Real.arccos_le_pi_div_four]
  have hs := norm_sub_sq_real (q : Amb n) (e : Amb n)
  rw [norm_unit, norm_unit, real_inner_comm] at hs
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₀ := Real.sqrt_nonneg 2
  have hh := pow_le_pow_left₀ (norm_nonneg ((q : Amb n) - e)) h 2
  have hsr : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  nlinarith

theorem ambient_cap_segment {n R : ℕ} (e : Sph n) (V : Config (Site R R) n)
    {τ : ℝ} (_hτ : 0 < τ) (hV : V ∈ chart (4 * τ))
    (hcap : ∀ Y, (1 / 2 : ℝ) ≤ inner ℝ (e : Amb n) (V Y : Amb n))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let w : Site R R → Amb n := fun Y => (e : Amb n) + t • ((V Y : Amb n) - e)
    w ∈ ambientChart (chart (8 * τ)) ∧ ∀ Y, (1 / 2 : ℝ) ≤ ‖w Y‖ := by
  dsimp only
  let w : Site R R → Amb n := fun Y => (e : Amb n) + t • ((V Y : Amb n) - e)
  have hhalf (Y : Site R R) : (1 / 2 : ℝ) ≤ ‖w Y‖ := by
    have hi : (1 / 2 : ℝ) ≤ inner ℝ (e : Amb n) (w Y) := by
      dsimp [w]
      rw [inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        norm_unit]
      have hh := hcap Y
      nlinarith [mul_le_mul_of_nonneg_left hh ht.1, ht.2]
    have hc := real_inner_le_norm (e : Amb n) (w Y)
    rw [norm_unit, one_mul] at hc
    exact hi.trans hc
  have hnz (Y : Site R R) : w Y ≠ 0 := norm_ne_zero_iff.mp (by linarith [hhalf Y])
  refine ⟨⟨hnz, ?_⟩, hhalf⟩
  intro b
  change ‖hat (w b.1) - hat (w b.tip)‖ < 8 * τ
  have he : w b.1 - w b.tip = t • ((V b.1 : Amb n) - V b.tip) := by
    dsimp [w]
    module
  have h := hat_lipschitz_half (w b.1) (w b.tip) (hhalf _) (hhalf _)
  rw [he, norm_smul, Real.norm_of_nonneg ht.1] at h
  have hc := hV b
  change ‖(V b.1 : Amb n) - V b.tip‖ < 4 * τ at hc
  have h' : t * ‖(V b.1 : Amb n) - V b.tip‖ ≤ ‖(V b.1 : Amb n) - V b.tip‖ :=
    mul_le_of_le_one_left (norm_nonneg _) ht.2
  linarith

end SigmaModel.CompactLocalCentres
