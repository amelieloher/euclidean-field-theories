module

public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Output continuation in SpinCentredContraction

L3343 and L3422–L3426. The output cutoff is flat on a neighbourhood of
the good set, so taking the derivative there keeps the raw differential.
-/

public section

namespace SigmaModel.SpinContraction

open Filter Set
open scoped Topology

private theorem chord_scale_pos {b : ℝ} (hb : 1 < b) :
    0 < spinNoise b * Real.log b ^ 2 := by
  have hlog := Real.log_pos hb
  unfold spinNoise
  positivity

/-- The output cutoff has a plateau on an open neighbourhood of the good set. -/
theorem output_cutoff_eventually_one {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (hb : 1 < b) {q : Config S n} (hq : spinGood b 3 q) :
    spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b
      =ᶠ[𝓝 (Bg.ambientConfig q)] fun _ => 1 := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  have hone := (hc (7 / 2) 4 (by norm_num)).2.2.1
  let d := spinNoise b * Real.log b ^ 2
  have hd : 0 < d := chord_scale_pos hb
  have he (e : S × S) (he : e ∈ spinBonds S) :
      ∀ᶠ v : S → Amb n in 𝓝 (Bg.ambientConfig q), ‖v e.2 - v e.1‖ < (7 / 2) * d := by
    have hcont : Continuous fun v : S → Amb n => ‖v e.2 - v e.1‖ :=
      ((continuous_apply e.2).sub (continuous_apply e.1)).norm
    have h : ‖(q e.2 : Amb n) - q e.1‖ < (7 / 2) * d :=
      (hq e he).trans_lt (by linarith)
    exact hcont.continuousAt.eventually_lt continuousAt_const h
  filter_upwards [(Finset.eventually_all (spinBonds S)).2 he] with v hv
  unfold spinChordCutoff
  exact Finset.prod_eq_one fun e he => hone _ ((div_le_iff₀ hd).2 (hv e he).le)

private theorem output_cutoff_smooth {S : Finset Lattice} {n : ℕ} (b : ℝ) :
    ContDiff ℝ 1 (spinChordCutoff (n := n) (S := S) (Bg.descendingCutoff (7 / 2) 4) b) := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  obtain ⟨hc, _, hone, _, _⟩ := hc (7 / 2) 4 (by norm_num)
  have hχ : ContDiff ℝ 1 (Bg.descendingCutoff (7 / 2) 4) :=
    hc.of_le (by exact_mod_cast le_top)
  unfold spinChordCutoff
  refine contDiff_prod fun e _ => contDiff_iff_contDiffAt.mpr fun v => ?_
  let f : (S → Amb n) → Amb n := fun w => w e.2 - w e.1
  have hf : ContDiff ℝ 1 f := (contDiff_apply ℝ _ e.2).sub (contDiff_apply ℝ _ e.1)
  by_cases h0 : f v = 0
  · let d := spinNoise b * Real.log b ^ 2
    have hlt : ‖f v‖ / d < (7 / 2 : ℝ) := by simp [h0]
    have ht := (hf.continuous.norm.div_const d).continuousAt.eventually_lt
      continuousAt_const hlt
    exact contDiffAt_const.congr_of_eventuallyEq (ht.mono fun w hw => hone _ hw.le)
  · exact hχ.contDiffAt.comp v ((hf.contDiffAt.norm ℝ h0).div_const _)

private theorem output_cutoff_zero_near_bad {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (hb : 1 < b) {q : Config S n} (hq : ¬ spinGood b 4 q) :
    spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b
      =ᶠ[𝓝 (Bg.ambientConfig q)] (fun _ => 0) := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  have hzero := (hc (7 / 2) 4 (by norm_num)).2.2.2.1
  let d := spinNoise b * Real.log b ^ 2
  have hd : 0 < d := chord_scale_pos hb
  simp only [spinGood, not_forall, not_le] at hq
  obtain ⟨e, he, hbnd⟩ := hq
  have hcont : Continuous fun v : S → Amb n => ‖v e.2 - v e.1‖ :=
    ((continuous_apply e.2).sub (continuous_apply e.1)).norm
  have h : 4 * d < ‖(q e.2 : Amb n) - q e.1‖ := by
    simpa only [d, mul_assoc] using hbnd
  filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt h] with v hv
  unfold spinChordCutoff
  exact Finset.prod_eq_zero he (hzero _ ((le_div_iff₀ hd).2 hv.le))

/-- Cut off a raw extension defined near the support through multiplier four. -/
theorem output_continuation {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ} (hb : 1 < b)
    {F : (S → Amb n) → E} {U : Set (S → Amb n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hmem : ∀ q : Config S n, spinGood b 4 q →
      Bg.ambientConfig q ∈ U) :
    let out := fun v => spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b v • F v
    SpinTestNear b out ∧ ∀ q : Config S n, spinGood b 3 q →
      out =ᶠ[𝓝 (Bg.ambientConfig q)] F := by
  dsimp only
  refine ⟨⟨U, hU, (output_cutoff_smooth b).contDiffOn.smul hF, fun q hq => ?_⟩,
    fun q hq => ?_⟩
  · apply hmem q
    intro e he
    exact (hq e he).trans (by nlinarith only [(chord_scale_pos hb).le])
  · exact (output_cutoff_eventually_one hb hq).mono fun v hv => by
      change spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b v • F v = F v
      rw [hv, one_smul]

private theorem tensor_rotation_smul {n l : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (a : ℝ) (v : Tensor n l) : Bg.tensorRot R (a • v) = a • Bg.tensorRot R v := by
  ext i
  change (∑ j, (a * v j) * (∏ k, R (EuclideanSpace.single (j k) 1) (i k))) =
    a * ∑ j, v j * (∏ k, R (EuclideanSpace.single (j k) 1) (i k))
  simp only [Finset.mul_sum, mul_assoc]

/-- The cutoff carries the tensor range and rotational symmetry off its plateau as well. -/
theorem output_continuation_equivariant {S : Finset Lattice} {n l : ℕ} {b : ℝ}
    (hb : 1 < b) (F : (S → Amb n) → Tensor n l)
    (hF : ∀ q : Config S n, spinGood b 4 q → F (Bg.ambientConfig q) ∈ symTraceless n l)
    (hR : ∀ (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n), spinGood b 4 q →
      F (Bg.ambientConfig (rotConfig R q)) = Bg.tensorRot R (F (Bg.ambientConfig q))) :
    SpinEquivariant (fun v => spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b v • F v) := by
  let χ := Bg.descendingCutoff (7 / 2) 4
  have chord (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n) (e : S × S) :
      ‖(rotConfig R q e.2 : Amb n) - rotConfig R q e.1‖ = ‖(q e.2 : Amb n) - q e.1‖ := by
    change ‖R (q e.2) - R (q e.1)‖ = _
    rw [← map_sub, R.norm_map]
  have zeros (q : Config S n) (hq : ¬ spinGood b 4 q) :
      spinChordCutoff χ b (Bg.ambientConfig q) = 0 :=
    (output_cutoff_zero_near_bad hb hq).eq_of_nhds
  constructor
  · intro q
    change spinChordCutoff χ b (Bg.ambientConfig q) • F (Bg.ambientConfig q) ∈ _
    by_cases hq : spinGood b 4 q
    · exact (symTraceless n l).smul_mem _ (hF q hq)
    · rw [zeros q hq, zero_smul]
      exact (symTraceless n l).zero_mem
  · intro R q
    have hχ : spinChordCutoff χ b (Bg.ambientConfig (rotConfig R q)) =
        spinChordCutoff χ b (Bg.ambientConfig q) := by
      unfold spinChordCutoff
      exact Finset.prod_congr rfl fun e _ =>
        congrArg (fun t => χ (t / (spinNoise b * Real.log b ^ 2))) (chord R q e)
    change spinChordCutoff χ b (Bg.ambientConfig (rotConfig R q)) •
      F (Bg.ambientConfig (rotConfig R q)) =
      Bg.tensorRot R (spinChordCutoff χ b (Bg.ambientConfig q) • F (Bg.ambientConfig q))
    rw [hχ, tensor_rotation_smul]
    by_cases hq : spinGood b 4 q
    · rw [hR R q hq]
    · rw [zeros q hq, zero_smul, zero_smul]

private theorem seminorm_congr_near_good {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o : S) (b J : ℝ) (m : ℕ)
    {F G : (S → Amb n) → E}
    (h : ∀ q : Config S n, spinGood b 3 q → F =ᶠ[𝓝 (Bg.ambientConfig q)] G) :
    spinSemi o b J m F = spinSemi o b J m G := by
  unfold spinSemi
  apply iSup_congr
  intro q
  apply iSup_congr
  intro hq
  simp only [(h q hq).fderiv_eq (𝕜 := ℝ)]

/-- The output cutoff preserves both seminorms, including at the boundary of the good set. -/
theorem output_cutoff_preserves_seminorms {S : Finset Lattice} {n l : ℕ}
    (o : S) {b : ℝ} (hb : 1 < b) (J : ℝ) (F : (S → Amb n) → Tensor n l) :
    let out := fun v => spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b v • F v
    spinSemi o b J 6 out = spinSemi o b J 6 F ∧
      spinSemi o b J 10 (spinParallel o out) = spinSemi o b J 10 (spinParallel o F) := by
  intro out
  have h (q : Config S n) (hq : spinGood b 3 q) :
      out =ᶠ[𝓝 (Bg.ambientConfig q)] F :=
    (output_cutoff_eventually_one hb hq).mono fun v hv => by
      change spinChordCutoff (Bg.descendingCutoff (7 / 2) 4) b v • F v = F v
      rw [hv, one_smul]
  refine ⟨seminorm_congr_near_good o b J 6 h, seminorm_congr_near_good o b J 10 ?_⟩
  intro q hq
  filter_upwards [h q hq] with v hv
  unfold spinParallel
  rw [hv]

end SigmaModel.SpinContraction
