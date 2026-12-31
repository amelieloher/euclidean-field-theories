module

public import SigmaModel.Proofs.Del.SampleJoin.Blend
public import SigmaModel.Proofs.Del.SampleJoin.SampleGeometry

/-!
# Spatial cutoff of the endpoint bridge in DelSampleJoin

Keep the exact readout near the template changes and the original field outside
the joining region, as at P2:L4500–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

noncomputable section

@[expose] def radialWeight (a : ℝ) (z : E2) : ℝ := max 0 (min 1 (a - ‖z‖))

theorem radialWeight_mem (a : ℝ) (z : E2) : radialWeight a z ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem radialWeight_zero {a : ℝ} {z : E2} (hz : a ≤ ‖z‖) : radialWeight a z = 0 := by
  unfold radialWeight
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hz))]

theorem radialWeight_one {a : ℝ} {z : E2} (hz : ‖z‖ ≤ a - 1) : radialWeight a z = 1 := by
  unfold radialWeight
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem radialWeight_lip (a : ℝ) (x y : E2) :
    |radialWeight a x - radialWeight a y| ≤ ‖x - y‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  rw [show a - ‖x‖ - (a - ‖y‖) = ‖y‖ - ‖x‖ by ring, abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

variable {R : ℕ} [NeZero R]

@[expose] def radialBlend (h a : ℝ) (o : Site R R) (q : Spins R 3) (v : JoinContField)
    (hnear : ∀ x, ‖nodePoint h o x‖ ≤ a → ‖v (nodePoint h o x) - q x‖ ≤ 1 / 2) :
    Blend (Site R R) 3 where
  start := q
  template x := v (nodePoint h o x)
  weight x := radialWeight a (nodePoint h o x)
  weight_mem x := radialWeight_mem a (nodePoint h o x)
  close x hx := hnear x (le_of_not_ge fun hn => hx (radialWeight_zero hn))

theorem radialBlend_weight_off {h a : ℝ} (hh : 0 < h) (o : Site R R) (q : Spins R 3)
    (v : JoinContField) {hnear} {x : Site R R} (hx : x ∉ ball o (Nat.ceil (a / h))) :
    (radialBlend h a o q v hnear).weight x = 0 := by
  change radialWeight a (nodePoint h o x) = 0
  exact radialWeight_zero (le_of_not_ge fun h => hx (mem_ball_of_norm_nodePoint_le hh h))

omit [NeZero R] in
/-- The local chord bound of the normalized bridge. The extra term comes from
multiplying the displacement toward the template by the spatial cutoff. -/
theorem Blend.chord_bound (b : Blend (Site R R) 3) {s Bq Bv c η : ℝ}
    (hs : s ∈ Set.Icc 0 1) (hc : 0 ≤ c)
    (e : Bond R) (hq : chord b.start e ≤ Bq)
    (hv : ‖b.template e.1 - b.template e.tip‖ ≤ Bv)
    (hnear : ‖b.template e.tip - b.start e.tip‖ ≤ η)
    (hweight : |b.weight e.1 - b.weight e.tip| ≤ c) :
    chord (b.path s) e ≤ 2 * (Bq + Bv + c * η) := by
  let x := e.1
  let y := e.tip
  let k := s * b.weight x
  have hcoef (z : Site R R) : 0 ≤ s * b.weight z ∧ s * b.weight z ≤ 1 :=
    ⟨mul_nonneg hs.1 (b.weight_mem z).1,
      (mul_le_mul hs.2 (b.weight_mem z).2 (b.weight_mem z).1 zero_le_one).trans_eq (one_mul _)⟩
  change ‖(b.path s x : Amb 3) - b.path s y‖ ≤ _
  rw [b.coe_path hs, b.coe_path hs]
  refine (CompactLocalCentres.hat_lipschitz_half _ _ (b.raw_norm_le hs x)
    (b.raw_norm_le hs y)).trans ?_
  have hraw : b.raw s x - b.raw s y =
      (1 - k) • ((b.start x : Amb 3) - b.start y) +
        k • (b.template x - b.template y) +
        (s * (b.weight x - b.weight y)) • (b.template y - b.start y) := by
    simp only [Blend.raw, Blend.perturbation, k, smul_sub, sub_smul, mul_sub, one_smul]
    module
  rw [hraw]
  have hq' : ‖(1 - k) • ((b.start x : Amb 3) - b.start y)‖ ≤ Bq := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hcoef x).2)]
    exact (mul_le_mul (by linarith [(hcoef x).1]) hq (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hv' : ‖k • (b.template x - b.template y)‖ ≤ Bv := by
    rw [norm_smul, Real.norm_of_nonneg (hcoef x).1]
    exact (mul_le_mul (hcoef x).2 hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hw' : ‖(s * (b.weight x - b.weight y)) • (b.template y - b.start y)‖ ≤ c * η := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul ((mul_le_mul hs.2 hweight (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      hnear (norm_nonneg _) hc
  gcongr
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hq' hv')) hw')

theorem radialBlend_chordWindow {h a rad B η U : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hU : 0 ≤ U) (hrad : a + h < rad + 2)
    {n : ℕ} (hside : 2 * (n + 1) < R) (o : Site R R) (q : Spins R 3) (v : JoinContField)
    (hv : JoinContRegular rad v) (hv' : DerivativeBound rad B v)
    (hnear : ∀ x, ‖nodePoint h o x‖ ≤ a → ‖v (nodePoint h o x) - q x‖ ≤ 1 / 2)
    (hnear' : ∀ x, ‖nodePoint h o x‖ ≤ a + h → ‖v (nodePoint h o x) - q x‖ ≤ η)
    (hq : chordWindow o n U q)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    chordWindow o n (2 * (U + B * h + h * η)) ((radialBlend h a o q v hnear).path t) := by
  intro e he
  let b := radialBlend h a o q v hnear
  change chord (b.path t) e ≤ _
  by_cases hweights : b.weight e.1 = 0 ∧ b.weight e.tip = 0
  · rw [chord, b.path_of_weight_zero ht hweights.1, b.path_of_weight_zero ht hweights.2]
    exact (hq e he).trans (by nlinarith only [hU, mul_nonneg hB hh.le, mul_nonneg hh.le hη])
  have hstep : ‖nodePoint h o e.tip - nodePoint h o e.1‖ = h := by
    change ‖nodePoint h o (e.1 + step R R e.2) - nodePoint h o e.1‖ = h
    rw [nodePoint_step he hside, norm_smul, Real.norm_of_nonneg hh.le]
    simp
  have hactive (x : Site R R) (hx : b.weight x ≠ 0) : ‖nodePoint h o x‖ ≤ a :=
    le_of_not_ge (fun hx' => hx (radialWeight_zero hx'))
  have hyz : ‖nodePoint h o e.1‖ ≤ a + h ∧ ‖nodePoint h o e.tip‖ ≤ a + h := by
    have hstep' : ‖nodePoint h o e.1 - nodePoint h o e.tip‖ = h := by
      rw [norm_sub_rev, hstep]
    rcases not_and_or.mp hweights with hleft | hright
    · have hx := hactive e.1 hleft
      have hy := norm_sub_le (nodePoint h o e.tip - nodePoint h o e.1) (-nodePoint h o e.1)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hstep] at hy
      exact ⟨by linarith, by linarith⟩
    · have hy := hactive e.tip hright
      have hx := norm_sub_le (nodePoint h o e.1 - nodePoint h o e.tip) (-nodePoint h o e.tip)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hstep'] at hx
      exact ⟨by linarith, by linarith⟩
  have hd (x : E2) (hx : x ∈ joinContRegion rad) : DifferentiableAt ℝ v x :=
    ((hv.1 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hz (x : E2) (hx : ‖x‖ ≤ a + h) : x ∈ joinContRegion rad := by
    rw [joinContRegion, Metric.mem_ball, dist_zero_right]
    exact hx.trans_lt hrad
  have hstep' : ‖nodePoint h o e.1 - nodePoint h o e.tip‖ = h :=
    (norm_sub_rev _ _).trans hstep
  refine b.chord_bound (Bq := U) (Bv := B * h) (c := h) ht hh.le e
    (hq e he) ?_ (hnear' e.tip hyz.2) ?_
  · change ‖v (nodePoint h o e.1) - v (nodePoint h o e.tip)‖ ≤ B * h
    have hmean := (convex_ball (0 : E2) (rad + 2)).norm_image_sub_le_of_norm_fderiv_le
      hd hv'.1 (hz _ hyz.2) (hz _ hyz.1)
    exact hmean.trans_eq (by rw [hstep'])
  · change |radialWeight a (nodePoint h o e.1) - radialWeight a (nodePoint h o e.tip)| ≤ h
    exact (radialWeight_lip _ _ _).trans_eq hstep'

end
end SigmaModel.DelSampleJoin





