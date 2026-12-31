module

public import SigmaModel.Proofs.Del.SampleMollification.Interpolant
public import SigmaModel.Proofs.Del.SampleJoin.SampleGeometry

/-!
# Common bond readout of the affine gradient

For DelSampleJoin the same oriented bond must be used for each read of a coordinate
derivative, independently of the spin values. This is the affine stencil in
P2:L4482–4485 and P2:L4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set Filter DelSampleMollification

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem affine_derivative {h : ℝ} {z : E2} {f : JoinContField}
    {c G H : Amb 3}
    (he : ∀ᶠ y in nhds z, f y = c + (y 0 / h) • G + (y 1 / h) • H)
    (a : Fin 2) :
    fderiv ℝ f z (EuclideanSpace.single a 1) = h⁻¹ • (![G, H] : Fin 2 → Amb 3) a := by
  have de (i : Fin 2) : HasFDerivAt (fun y : E2 => y i / h)
      (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
    have hd' := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)).const_mul h⁻¹
    refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [div_eq_inv_mul]
  have hd := (((de 0).smul_const G).const_add c).add ((de 1).smul_const H)
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  fin_cases a <;> simp

/-- Simultaneously read all affine fields on the same cell edges at a generic point. -/
theorem exists_affine_gradient_bond {h : ℝ} (hh : 0 < h) (o : Site R R)
    {z : E2} (hz : Generic h z) (a : Fin 2) :
    ∃ i j : ℤ, (i = ⌊z 0 / h⌋ ∨ i = ⌊z 0 / h⌋ + 1) ∧
      (j = ⌊z 1 / h⌋ ∨ j = ⌊z 1 / h⌋ + 1) ∧
      ∀ q : Spins R 3,
        fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1) =
          h⁻¹ • diff q a (node o i j) := by
  let m := ⌊z 0 / h⌋
  let n := ⌊z 1 / h⌋
  have hstrict (k : Fin 2) (hk : ∀ i : ℤ, z k ≠ h * i) :
      (⌊z k / h⌋ : ℝ) < z k / h := by
    refine lt_of_le_of_ne (Int.floor_le _) (fun he => hk ⌊z k / h⌋ ?_)
    rw [he, mul_div_cancel₀ _ hh.ne']
  have hm : z 0 / h ∈ Ioo (m : ℝ) (m + 1) :=
    ⟨hstrict 0 (fun i => (hz i).1), Int.lt_floor_add_one _⟩
  have hn : z 1 / h ∈ Ioo (n : ℝ) (n + 1) :=
    ⟨hstrict 1 (fun i => (hz i).2.1), Int.lt_floor_add_one _⟩
  have hdiag : z 0 / h - m + (z 1 / h - n) ≠ 1 := by
    intro he
    apply (hz (m + n + 1)).2.2
    have he' : z 0 / h + z 1 / h = ((m + n + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [← he', ← add_div, mul_div_cancel₀ _ hh.ne']
  have c (i : Fin 2) : Continuous (fun y : E2 => y i / h) :=
    (PiLp.continuous_apply 2 _ i).div_const _
  have hcell : ∀ᶠ y in nhds z, y 0 / h ∈ Ioo (m : ℝ) (m + 1) ∧
      y 1 / h ∈ Ioo (n : ℝ) (n + 1) :=
    Filter.inter_mem ((c 0).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hm.1 hm.2))
      ((c 1).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hn.1 hn.2))
  have cdiag : Continuous (fun y : E2 => y 0 / h - m + (y 1 / h - n)) :=
    ((c 0).sub continuous_const).add ((c 1).sub continuous_const)
  let p := node o m n
  have cellRead (q : Spins R 3) (y : E2) (h0 : y 0 / h ∈ Ioo (m : ℝ) (m + 1))
      (h1 : y 1 / h ∈ Ioo (n : ℝ) (n + 1)) :
      affineField h o q y = cell q p (y 0 / h - m) (y 1 / h - n) :=
    affineField_cell o q m n ⟨by linarith [h0.1], by linarith [h0.2]⟩
      ⟨by linarith [h1.1], by linarith [h1.2]⟩ (by ring) (by ring)
  rcases lt_or_gt_of_ne hdiag with hlow | hupp
  · refine ⟨m, n, Or.inl rfl, Or.inl rfl, fun q => ?_⟩
    have he : ∀ᶠ y in nhds z, y 0 / h - m + (y 1 / h - n) < 1 :=
      (isOpen_lt cdiag continuous_const).mem_nhds hlow
    have hread : ∀ᶠ y in nhds z, affineField h o q y =
        ((q p : Amb 3) - (m : ℝ) • diff q 0 p - (n : ℝ) • diff q 1 p) +
          (y 0 / h) • diff q 0 p + (y 1 / h) • diff q 1 p := by
      filter_upwards [hcell, he] with y hy he'
      rw [cellRead q y hy.1 hy.2, cell, max_eq_right (by linarith), zero_smul, add_zero]
      module
    rw [affine_derivative hread]
    fin_cases a <;> rfl
  · have he : ∀ᶠ y in nhds z, 1 < y 0 / h - m + (y 1 / h - n) :=
      (isOpen_lt continuous_const cdiag).mem_nhds hupp
    have hread (q : Spins R 3) : ∀ᶠ y in nhds z,
        affineField h o q y =
        ((q (p + latticeStep 0 + latticeStep 1) : Amb 3) -
            ((m : ℝ) + 1) • diff q 0 (p + latticeStep 1) -
            ((n : ℝ) + 1) • diff q 1 (p + latticeStep 0)) +
          (y 0 / h) • diff q 0 (p + latticeStep 1) + (y 1 / h) • diff q 1 (p + latticeStep 0) := by
      filter_upwards [hcell, he] with y hy he'
      rw [cellRead q y hy.1 hy.2, cell_upper q p (not_le.mpr he')]
      simp only [diff, add_right_comm p (latticeStep 1)]
      module
    fin_cases a
    · refine ⟨m, n + 1, Or.inl rfl, Or.inr rfl, fun q => ?_⟩
      rw [affine_derivative (hread q), node_top]
      rfl
    · refine ⟨m + 1, n, Or.inr rfl, Or.inl rfl, fun q => ?_⟩
      rw [affine_derivative (hread q), node_right]
      rfl

private theorem nodePoint_node {h : ℝ} {i j : ℤ} (o : Site R R)
    (hi : 2 * i.natAbs < R) (hj : 2 * j.natAbs < R) :
    nodePoint h o (node o i j) = h • WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] := by
  simp [nodePoint, node, MovesMixture.valMinAbs_cast_of_small hi,
    MovesMixture.valMinAbs_cast_of_small hj]

private theorem norm_le_abs_coord_sum (x : E2) : ‖x‖ ≤ |x 0| + |x 1| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [sq_abs (x 0), sq_abs (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

private theorem floor_offset_abs_le {h z : ℝ} (hh : 0 < h) {i : ℤ}
    (hi : i = ⌊z / h⌋ ∨ i = ⌊z / h⌋ + 1) : |h * i - z| ≤ h := by
  have hl := (le_div_iff₀ hh).mp (Int.floor_le (z / h))
  have hu := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z / h))
  rcases hi with rfl | rfl
  · exact abs_le.mpr ⟨by linarith only [hu], by nlinarith only [hl, hh]⟩
  · push_cast
    exact abs_le.mpr ⟨by nlinarith only [hu, hh], by nlinarith only [hl]⟩

/-- The readout edge has the given direction and both of its nodes are within a
fixed number of mesh units of the evaluation point. -/
structure GradientEdge (h : ℝ) (o : Site R R) (z : E2) (a : Fin 2) where
  x : Site R R
  y : Site R R
  displacement : nodePoint h o y - nodePoint h o x = h • EuclideanSpace.single a 1
  near_left : ‖nodePoint h o x - z‖ ≤ 2 * h
  near_right : ‖nodePoint h o y - z‖ ≤ 3 * h
  read : ∀ q : Spins R 3,
    fderiv ℝ (affineField h o q) z (EuclideanSpace.single a 1) =
      h⁻¹ • ((q y : Amb 3) - q x)

theorem exists_gradientEdge {h radius : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hR : 10 * (radius + 1) / h < R) (o : Site R R)
    {z : E2} (hz : Generic h z) (hzr : ‖z‖ ≤ radius) (a : Fin 2) :
    Nonempty (GradientEdge h o z a) := by
  obtain ⟨i, j, hi, hj, hread⟩ := exists_affine_gradient_bond hh o hz a
  have hb (k : Fin 2) : |z k| ≤ radius := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans hzr
  have hi' := floor_offset_abs_le hh hi
  have hj' := floor_offset_abs_le hh hj
  have hsmall (u : ℤ) {v : ℝ} (hv : |v| ≤ radius) (hu : |h * u - v| ≤ h) :
      2 * (u.natAbs + 1) < R := by
    have h₁ : h * |(u : ℝ)| ≤ h + radius := by
      calc
        _ = |h * (u : ℝ)| := by rw [abs_mul, abs_of_pos hh]
        _ ≤ |h * u - v| + |v| := by simpa only [sub_add_cancel] using abs_add_le (h * u - v) v
        _ ≤ _ := add_le_add hu hv
    have h₂ := (div_lt_iff₀ hh).mp hR
    have h₃ : (2 : ℝ) * (|(u : ℝ)| + 1) < R := by
      apply (mul_lt_mul_iff_left₀ hh).mp
      nlinarith only [h₁, h₂, hh₁, hzr, norm_nonneg z]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h₃
    exact_mod_cast h₃
  have hi'' := hsmall i (hb 0) hi'
  have hj'' := hsmall j (hb 1) hj'
  let x := node o i j
  let y := x + latticeStep a
  have hx : nodePoint h o x = h • WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] :=
    nodePoint_node o (by omega) (by omega)
  have him : 2 * (i + 1).natAbs < R := by omega
  have hjm : 2 * (j + 1).natAbs < R := by omega
  have hd : nodePoint h o y - nodePoint h o x = h • EuclideanSpace.single a 1 := by
    rw [hx]
    fin_cases a
    · rw [show y = node o (i+1) j from (node_right o i j).symm,
        nodePoint_node o him (by omega)]
      ext k
      fin_cases k <;> simp
      ring
    · rw [show y = node o i (j+1) from (node_top o i j).symm,
        nodePoint_node o (by omega) hjm]
      ext k
      fin_cases k <;> simp
      ring
  have hnear : ‖nodePoint h o x - z‖ ≤ 2 * h := by
    rw [hx]
    refine (norm_le_abs_coord_sum _).trans ?_
    simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, two_mul]
    exact add_le_add hi' hj'
  refine ⟨⟨x, y, hd, hnear, ?_, hread⟩⟩
  calc
    ‖nodePoint h o y - z‖ ≤ ‖nodePoint h o y - nodePoint h o x‖ + ‖nodePoint h o x - z‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ 3 * h := by
      rw [hd, norm_smul, Real.norm_of_nonneg hh.le]
      rw [show ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 by simp, mul_one]
      linarith

end
end SigmaModel.DelSampleJoin





