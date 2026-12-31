module

public import SigmaModel.Proofs.Obs.Covariance.PredictionSymbol
public import SigmaModel.Proofs.Obs.Covariance.WaveDerivative
public import SigmaModel.Proofs.Spin.Planar.Step

/-! Constant and affine reproduction for Prediction, L795 and L867. -/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.ObsPrediction

open FreeStep

variable {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
  {κ : Lattice → ℝ} {D : Finset Lattice}

private theorem weight_zero {g : StepGrid} (hg : g.IsLawful) (x : Lattice)
    (hx : x ∉ g.block) : g.weight x = 0 := by
  have hi : g.index x ≠ 0 := fun h => hx ((ObsGrid.mem_block_iff_index hg x).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hi]

private theorem amplitude_series (hg : g.IsLawful) (p : Fin 2 → ℂ) :
    amplitude g p = waveSymbol g.weight p := by
  rw [amplitude, Bg.blockAmplitude, waveSymbol, tsum_eq_sum (s := g.block)]
  · exact Finset.sum_coe_sort g.block (fun x => (g.weight x : ℂ) * Bg.latticeWave p x)
  · intro x hx
    rw [weight_zero hg x hx, Complex.ofReal_zero, zero_mul]

private theorem amplitude_zero (hg : g.IsRegular A) : amplitude g 0 = 1 := by
  simp only [amplitude, Bg.blockAmplitude, Bg.latticeWave, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sum,
    ObsEnergy.grid_weight_sum hg, Complex.ofReal_one]

private theorem momentumDot_axis (μ : Fin 2) (x : Lattice) :
    momentumDot (Pi.single μ (1 : ℝ)) x = (x μ : ℝ) := by
  unfold momentumDot
  rw [Finset.sum_eq_single μ]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem waveSymbol_zero (hκ : IsForm F κ) : waveSymbol κ 0 = 0 := by
  have h := hκ.elliptic 0 (fun _ => by simp [Real.pi_pos.le])
  simp only [latticeSymbol, Pi.zero_apply, Real.cos_zero, mul_one, sub_self,
    Finset.sum_const_zero, mul_zero] at h
  have hz := le_antisymm h.2 h.1
  have he : realMomentum (0 : Fin 2 → ℝ) = 0 := by funext i; simp
  rw [← he, waveSymbol_real (even_of_turn hκ.turn)
    (summable_abs_of_decay F.rate_pos.le hκ.decay), hz, Complex.ofReal_zero]

private theorem input_line_derivative (hκ : IsForm F κ) (μ : Fin 2) :
    HasDerivAt (fun t => waveSymbol κ (lineMomentum (Pi.single μ 1) t)) 0 0 := by
  have hs : Summable (fun x => Real.exp (F.rate / 2 * latticeSize x) * |κ x|) := by
    refine summable_of_sum_le (fun x => by positivity) (c := F.upper) ?_
    intro S
    refine (Finset.sum_le_sum fun x _ => ?_).trans (hκ.decay S)
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x) F.rate_pos.le]
  have hd := waveSymbol_line_hasDerivAt (summable_abs_of_decay F.rate_pos.le hκ.decay)
    (Pi.single μ 1) (momentumDot_summable (half_pos F.rate_pos) hs _)
  have hz : (∑' x, κ x * momentumDot (Pi.single μ 1) x) = 0 := by
    simp only [momentumDot_axis]
    have h := (Equiv.neg Lattice).tsum_eq (fun x => κ x * (x μ : ℝ))
    change (∑' x, κ (-x) * ((-x) μ : ℝ)) = _ at h
    simp only [even_of_turn hκ.turn, Pi.neg_apply, Int.cast_neg, mul_neg, tsum_neg] at h
    linarith
  simpa only [hz, Complex.ofReal_zero, mul_zero] using hd

private theorem block_turn_twice (g : StepGrid) (x : Lattice) :
    g.turn (g.turn x) = g.twiceCentre - x := by
  funext i
  fin_cases i <;> simp [StepGrid.turn, quarterTurn, StepGrid.twiceCentre] <;> ring

private theorem block_mean_coord (hg : g.IsRegular A) (μ : Fin 2) :
    (∑ k ∈ g.block, g.weight k * (k μ : ℝ)) = g.centre 0 μ := by
  classical
  let e : Lattice ≃ Lattice := (Equiv.neg Lattice).trans (Equiv.addLeft g.twiceCentre)
  have he (k : Lattice) : e k = g.turn (g.turn k) := by
    rw [block_turn_twice]
    simp [e, sub_eq_add_neg]
  have hidx (k : Lattice) : k ∈ g.block ↔ e k ∈ g.block := by
    rw [ObsGrid.mem_block_iff_index hg.lawful, ObsGrid.mem_block_iff_index hg.lawful, he,
      hg.lawful.index_turn, hg.lawful.index_turn, quarterTurn_twice, neg_eq_zero]
  have hblock : g.block.map e.toEmbedding = g.block := by
    ext k
    rw [Finset.mem_map]
    exact ⟨by rintro ⟨j,hj,rfl⟩; exact (hidx j).mp hj,
      fun hk => ⟨e.symm k,(hidx _).mpr (by rwa [e.apply_symm_apply]),e.apply_symm_apply k⟩⟩
  have hw (k : Lattice) : g.weight (e k) = g.weight k := by
    rw [he]
    simp only [StepGrid.weight, hg.lawful.rawWeight_turn hg.bump]
  have hh := congrArg (fun S : Finset Lattice => ∑ k ∈ S, g.weight k * (k μ : ℝ)) hblock
  rw [Finset.sum_map] at hh
  simp only [Equiv.toEmbedding_apply, hw] at hh
  simp only [he, block_turn_twice, Pi.sub_apply, Int.cast_sub, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum hg, one_mul] at hh
  simp only [StepGrid.centre, Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero, add_zero]
  linarith

private theorem amplitude_line_derivative (hg : g.IsRegular A) (μ : Fin 2) :
    HasDerivAt (fun t => amplitude g (lineMomentum (Pi.single μ 1) t))
      (Complex.I * (g.centre 0 μ : ℂ)) 0 := by
  have hs : Summable (fun x => |g.weight x|) :=
    summable_of_ne_finset_zero (s := g.block) fun x hx => by simp [weight_zero hg.lawful x hx]
  have hm : Summable (fun x => |g.weight x * momentumDot (Pi.single μ 1) x|) :=
    summable_of_ne_finset_zero (s := g.block) fun x hx => by simp [weight_zero hg.lawful x hx]
  have h := waveSymbol_line_hasDerivAt hs (Pi.single μ 1) hm
  have he : (∑' x, g.weight x * momentumDot (Pi.single μ 1) x) = g.centre 0 μ := by
    rw [tsum_eq_sum (s := g.block) (fun x hx => by simp [weight_zero hg.lawful x hx])]
    simpa only [momentumDot_axis] using block_mean_coord hg μ
  simpa only [he, ← amplitude_series hg.lawful] using h

private def coarseDirection (g : StepGrid) (μ : Fin 2) : Fin 2 → ℝ :=
  fun i => (g.mat μ i : ℝ)

private theorem principal_line (hg : g.IsLawful) (μ : Fin 2) (t : ℝ) :
    Bg.aliasMomentum g.mat (lineMomentum (coarseDirection g μ) t) 0 =
      lineMomentum (Pi.single μ 1) t := by
  let M := g.matᵀ.map (fun z : ℤ => (z : ℂ))
  have hm : M.det ≠ 0 := by
    dsimp [M]
    rw [← Int.cast_det, Matrix.det_transpose]
    exact_mod_cast grid_det_ne hg
  apply Matrix.mulVec_injective_of_det_ne_zero hm
  rw [alias_mulVec hg]
  funext i
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Matrix.transpose_apply, M, coarseDirection, lineMomentum, realMomentum]
  rw [Finset.sum_eq_single μ]
  · simp
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem line_neg (v : Fin 2 → ℝ) (t : ℝ) :
    lineMomentum v (-t) = -lineMomentum v t := by
  funext i
  simp [lineMomentum, realMomentum]

private theorem line_continuous (v : Fin 2 → ℝ) : Continuous (lineMomentum v) := by
  unfold lineMomentum realMomentum
  fun_prop

private theorem line_differentiable (v : Fin 2 → ℝ) :
    Differentiable ℝ (lineMomentum v) := by
  unfold lineMomentum realMomentum
  fun_prop

private theorem line_in_box (v : Fin 2 → ℝ) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), lineMomentum v t ∈ momentumBox r b := by
  apply (line_continuous v).continuousAt.eventually_mem
  apply (isOpen_box r b).mem_nhds
  rw [lineMomentum_zero]
  exact ⟨fun i => by simpa using hr, fun i => by simpa using hb⟩

private theorem differentiable_line {f : (Fin 2 → ℂ) → ℂ} {r b : ℝ}
    (hf : DifferentiableOn ℂ f (momentumBox r b)) (hr : 0 < r) (hb : 0 < b)
    (v : Fin 2 → ℝ) : DifferentiableAt ℝ (fun t => f (lineMomentum v t)) 0 := by
  have h0 : lineMomentum v 0 ∈ momentumBox r b := by
    rw [lineMomentum_zero]
    exact ⟨fun i => by simpa using hr, fun i => by simpa using hb⟩
  exact ((hf.differentiableAt ((isOpen_box r b).mem_nhds h0)).restrictScalars ℝ).comp _
    (line_differentiable v 0)

private theorem remainder_differentiable (H : AliasSetup A F g κ D) :
    DifferentiableOn ℂ (remainder g κ D) (momentumBox 4 (1 / 16)) := by
  classical
  unfold remainder
  refine (differentiableOn_const (1 : ℂ)).add (DifferentiableOn.fun_sum fun a ha => ?_)
  have h := amplitude_differentiable g
  have hA : Differentiable ℂ (fun p => amplitudeProduct g (Bg.aliasMomentum g.mat p a)) :=
    (h.comp (alias_differentiable g a)).mul (h.comp (alias_differentiable g a).neg)
  simp only [div_eq_mul_inv]
  exact hA.differentiableOn.mul ((denominator_differentiable H.grid.lawful H.form H.side a).inv
    fun p hp => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (H.off a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) p hp)))

private theorem principal_input_line (H : AliasSetup A F g κ D) (μ : Fin 2) :
    HasDerivAt (fun t => denominator g κ 0 (lineMomentum (coarseDirection g μ) t)) 0 0 := by
  simp only [denominator, principal_line H.grid.lawful]
  simpa only [mul_zero] using (input_line_derivative H.form μ).const_mul ((g.side : ℂ) ^ 2)

private theorem principal_input_zero (H : AliasSetup A F g κ D) (μ : Fin 2) :
    denominator g κ 0 (lineMomentum (coarseDirection g μ) 0) = 0 := by
  rw [denominator, principal_line H.grid.lawful, lineMomentum_zero, waveSymbol_zero H.form,
    mul_zero]

private theorem principal_amp_line (H : AliasSetup A F g κ D) (μ : Fin 2) :
    HasDerivAt (fun t => amplitude g (Bg.aliasMomentum g.mat
      (lineMomentum (coarseDirection g μ) t) 0)) (Complex.I * (g.centre 0 μ : ℂ)) 0 := by
  simp_rw [principal_line H.grid.lawful]
  exact amplitude_line_derivative H.grid μ

private theorem principal_amp_neg_line (H : AliasSetup A F g κ D) (μ : Fin 2) :
    HasDerivAt (fun t => amplitude g (-Bg.aliasMomentum g.mat
      (lineMomentum (coarseDirection g μ) t) 0)) (-(Complex.I * (g.centre 0 μ : ℂ))) 0 := by
  have h0 : HasDerivAt (fun t => amplitude g (lineMomentum (Pi.single μ 1) t))
      (Complex.I * (g.centre 0 μ : ℂ)) (-(0 : ℝ)) := by
    rw [neg_zero]
    exact amplitude_line_derivative H.grid μ
  have h := h0.scomp 0 (hasDerivAt_neg 0)
  simp_rw [principal_line H.grid.lawful]
  have he : (fun t => amplitude g (lineMomentum (Pi.single μ 1) t)) ∘ Neg.neg =
      fun t => amplitude g (-lineMomentum (Pi.single μ 1) t) := by
    funext t
    change amplitude g (lineMomentum (Pi.single μ 1) (-t)) = _
    rw [line_neg]
  rw [he] at h
  simpa only [neg_smul, one_smul] using h

private theorem principal_amp_zero (H : AliasSetup A F g κ D) (μ : Fin 2) :
    amplitude g (Bg.aliasMomentum g.mat (lineMomentum (coarseDirection g μ) 0) 0) = 1 ∧
    amplitude g (-Bg.aliasMomentum g.mat (lineMomentum (coarseDirection g μ) 0) 0) = 1 := by
  rw [principal_line H.grid.lawful, lineMomentum_zero, neg_zero, amplitude_zero H.grid]
  exact ⟨rfl,rfl⟩

private theorem cleared_line (H : AliasSetup A F g κ D) (μ : Fin 2) :
    HasDerivAt (fun t => cleared g κ D (lineMomentum (coarseDirection g μ) t)) 0 0 := by
  have hp := principal_amp_line H μ
  have hm := principal_amp_neg_line H μ
  have hD := principal_input_line H μ
  have hr := (differentiable_line (remainder_differentiable H) (by norm_num) (by norm_num)
    (coarseDirection g μ)).hasDerivAt
  have h := (hp.fun_mul hm).fun_add (hD.fun_mul hr)
  simpa only [cleared, amplitudeProduct, (principal_amp_zero H μ).1,
    (principal_amp_zero H μ).2, principal_input_zero H μ, zero_mul, mul_zero,
    mul_one, one_mul, add_zero, add_neg_cancel] using h

private theorem cleared_line_zero (H : AliasSetup A F g κ D) (μ : Fin 2) :
    cleared g κ D (lineMomentum (coarseDirection g μ) 0) = 1 := by
  simp only [cleared, amplitudeProduct, (principal_amp_zero H μ).1, (principal_amp_zero H μ).2,
    principal_input_zero H μ, zero_mul, add_zero, mul_one]

private theorem predSymbol_nil_split (H : AliasSetup A F g κ D) (x : Lattice) (p : Fin 2 → ℂ) :
    predSymbol g κ D [] x p =
      (amplitude g (-Bg.aliasMomentum g.mat p 0) / cleared g κ D p) *
        Bg.latticeWave (Bg.aliasMomentum g.mat p 0) x +
      quotientSymbol g κ D p * ∑ a ∈ D.erase 0,
        (amplitude g (-Bg.aliasMomentum g.mat p a) / denominator g κ a p) *
          Bg.latticeWave (Bg.aliasMomentum g.mat p a) x := by
  classical
  simp only [predSymbol, waveDiff, List.map_nil, List.prod_nil, mul_one]
  rw [← Finset.sum_erase_add D _ H.zero_mem, add_comm, Finset.mul_sum]
  simp only [predAmplitude, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [ite_eq_right (Finset.ne_of_mem_erase ha), mul_assoc]

private theorem off_line_differentiable (H : AliasSetup A F g κ D) (μ : Fin 2) (x : Lattice) :
    DifferentiableAt ℝ (fun t => ∑ a ∈ D.erase 0,
      (amplitude g (-Bg.aliasMomentum g.mat (lineMomentum (coarseDirection g μ) t) a) /
        denominator g κ a (lineMomentum (coarseDirection g μ) t)) *
      Bg.latticeWave (Bg.aliasMomentum g.mat (lineMomentum (coarseDirection g μ) t) a) x) 0 := by
  apply DifferentiableAt.fun_sum
  intro a ha
  have hf : DifferentiableOn ℂ (fun p =>
      (amplitude g (-Bg.aliasMomentum g.mat p a) / denominator g κ a p) *
        Bg.latticeWave (Bg.aliasMomentum g.mat p a) x) (momentumBox 4 (1 / 16)) := by
    have hA : DifferentiableOn ℂ (fun p => amplitude g (-Bg.aliasMomentum g.mat p a))
        (momentumBox 4 (1 / 16)) :=
      ((amplitude_differentiable g).comp (alias_differentiable g a).neg).differentiableOn
    have hw : Differentiable ℂ (fun p => Bg.latticeWave (Bg.aliasMomentum g.mat p a) x) := by
      unfold Bg.latticeWave Bg.aliasMomentum Matrix.mulVec dotProduct
      fun_prop
    simp only [div_eq_mul_inv]
    exact (hA.mul ((denominator_differentiable H.grid.lawful H.form H.side a).inv
      (fun p hp => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (H.off a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) p hp))))).mul
      hw.differentiableOn
  exact differentiable_line hf (by norm_num) (by norm_num) _

private theorem predSymbol_line_derivative (H : AliasSetup A F g κ D) (μ : Fin 2) (x : Lattice) :
    HasDerivAt (fun t => predSymbol g κ D [] x (lineMomentum (coarseDirection g μ) t))
      (Complex.I * ((x μ : ℝ) - g.centre 0 μ : ℝ)) 0 := by
  let p t := lineMomentum (coarseDirection g μ) t
  let f t := predSymbol g κ D [] x (p t)
  have hf : DifferentiableAt ℝ f 0 :=
    differentiable_line (predSymbol_differentiable H [] x) (by norm_num) (coarseRate_pos A) _
  have hW : HasDerivAt (fun t => Bg.latticeWave (Bg.aliasMomentum g.mat (p t) 0) x)
      (Complex.I * (x μ : ℂ)) 0 := by
    dsimp [p]
    simp_rw [principal_line H.grid.lawful]
    have h := wave_line_hasDerivAt (Pi.single μ 1) x 0
    simpa only [momentumDot_axis, lineMomentum_zero, Bg.latticeWave, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_intCast] using h
  have hW0 : Bg.latticeWave (Bg.aliasMomentum g.mat (p 0) 0) x = 1 := by
    dsimp [p]
    rw [principal_line H.grid.lawful, lineMomentum_zero]
    simp [Bg.latticeWave]
  have hAmp : HasDerivAt (fun t => amplitude g (-Bg.aliasMomentum g.mat (p t) 0))
      (-(Complex.I * (g.centre 0 μ : ℂ))) 0 := principal_amp_neg_line H μ
  have hAmp0 : amplitude g (-Bg.aliasMomentum g.mat (p 0) 0) = 1 :=
    (principal_amp_zero H μ).2
  have hInput : HasDerivAt (fun t => denominator g κ 0 (p t)) 0 0 :=
    principal_input_line H μ
  have hInput0 : denominator g κ 0 (p 0) = 0 := principal_input_zero H μ
  let R t := ∑ a ∈ D.erase 0,
    (amplitude g (-Bg.aliasMomentum g.mat (p t) a) / denominator g κ a (p t)) *
      Bg.latticeWave (Bg.aliasMomentum g.mat (p t) a) x
  have hOff : HasDerivAt R (deriv R 0) 0 := (off_line_differentiable H μ x).hasDerivAt
  have h := (hAmp.fun_mul hW).fun_add (hInput.fun_mul hOff)
  have hClear : HasDerivAt (fun t => cleared g κ D (p t)) 0 0 := cleared_line H μ
  have hClear0 : cleared g κ D (p 0) = 1 := cleared_line_zero H μ
  have h' := hClear.fun_mul hf.hasDerivAt
  have hD : HasDerivAt (fun t => cleared g κ D (p t) * f t) (deriv f 0) 0 := by
    simpa only [hClear0, zero_mul, one_mul, zero_add] using h'
  have hR : HasDerivAt (fun t =>
      amplitude g (-Bg.aliasMomentum g.mat (p t) 0) *
        Bg.latticeWave (Bg.aliasMomentum g.mat (p t) 0) x +
      denominator g κ 0 (p t) * ∑ a ∈ D.erase 0,
        (amplitude g (-Bg.aliasMomentum g.mat (p t) a) / denominator g κ a (p t)) *
          Bg.latticeWave (Bg.aliasMomentum g.mat (p t) a) x)
      (-(Complex.I * (g.centre 0 μ : ℂ)) + Complex.I * (x μ : ℂ)) 0 := by
    simpa only [hW0, hAmp0, hInput0, mul_one, one_mul, zero_mul, add_zero] using h
  have he : (fun t => cleared g κ D (p t) * f t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t =>
        amplitude g (-Bg.aliasMomentum g.mat (p t) 0) *
          Bg.latticeWave (Bg.aliasMomentum g.mat (p t) 0) x +
        denominator g κ 0 (p t) * ∑ a ∈ D.erase 0,
          (amplitude g (-Bg.aliasMomentum g.mat (p t) a) / denominator g κ a (p t)) *
            Bg.latticeWave (Bg.aliasMomentum g.mat (p t) a) x) := by
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), cleared g κ D (p t) ≠ 0 := by
      have hcont := (cleared_line H μ).continuousAt
      apply hcont.eventually_ne
      rw [cleared_line_zero H μ]
      norm_num
    filter_upwards [hne] with t ht
    dsimp only [f]
    rw [predSymbol_nil_split H, quotientSymbol]
    field_simp
  have hEq := hD.unique (hR.congr_of_eventuallyEq he)
  have hfinal : deriv f 0 = Complex.I * ((x μ : ℝ) - g.centre 0 μ : ℝ) := by
    rw [hEq]
    push_cast
    ring
  exact hf.hasDerivAt.congr_deriv hfinal

private theorem coarse_momentumDot (g : StepGrid) (μ : Fin 2) (Y : Lattice) :
    momentumDot (coarseDirection g μ) Y = ((g.mat *ᵥ Y) μ : ℝ) := by
  simp only [momentumDot, coarseDirection, Matrix.mulVec, dotProduct]
  push_cast
  rfl

private theorem prediction_dot_moment (H : AliasSetup A F g κ D)
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C) (x : Lattice) (μ : Fin 2) :
    HasSum (fun Y => g.pred C x Y * momentumDot (coarseDirection g μ) Y)
      ((x μ : ℝ) - g.centre 0 μ) := by
  have hs : Summable (fun Y => |g.pred C x Y|) := by
    simpa only [Real.norm_eq_abs] using (SpinPlanar.pred_abs H.grid hC).row x
  obtain ⟨a, ha, hweighted⟩ := pred_initial_summable H.grid hC
  have hw : Summable (fun Y => Real.exp (a * latticeSize Y) * |g.pred C x Y|) :=
    hweighted [] x
  let v := coarseDirection g μ
  have hm := momentumDot_summable ha hw v
  have hd := waveSymbol_line_hasDerivAt hs v hm
  have he : (fun t => waveSymbol (g.pred C x) (lineMomentum v t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => predSymbol g κ D [] x (lineMomentum v t)) := by
    filter_upwards [line_in_box v (by norm_num : 0 < (7 / 2 : ℝ)) (coarseRate_pos A)] with t ht
    exact predSymbol_real H hC [] x (fun i => t * v i) ht
  have hEq := hd.unique ((predSymbol_line_derivative H μ x).congr_of_eventuallyEq he)
  have hmu : ∑' Y, g.pred C x Y * momentumDot v Y = (x μ : ℝ) - g.centre 0 μ := by
    apply Complex.ofReal_injective
    exact mul_left_cancel₀ Complex.I_ne_zero hEq
  have hm' : Summable (fun Y => g.pred C x Y * momentumDot v Y) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hm)
  have hsum := hm'.hasSum
  rw [hmu] at hsum
  exact hsum

/-- Prediction reproduces constants and affine fields from their block-centre values. -/
theorem prediction_affine (H : AliasSetup A F g κ D) {C : Lattice → Lattice → ℝ}
    (hC : g.IsCovariance κ C) :
    (∀ x, HasSum (fun Y => g.pred C x Y) 1) ∧
      ∀ x μ, HasSum (fun Y => g.pred C x Y * g.centre Y μ) (x μ : ℝ) := by
  have hsum (x : Lattice) : HasSum (g.pred C x) 1 := by
    rw [← SpinPlanar.pred_mass H.grid H.form hC x]
    exact ((SpinPlanar.pred_abs H.grid hC).row x).of_norm.hasSum
  refine ⟨hsum, ?_⟩
  intro x μ
  let v := coarseDirection g μ
  have hcentre (Y : Lattice) : g.centre Y μ = g.centre 0 μ + momentumDot v Y := by
    rw [coarse_momentumDot g μ Y]
    simp [StepGrid.centre]
  have heq : (fun Y => g.pred C x Y * g.centre Y μ) =
      fun Y => g.pred C x Y * g.centre 0 μ + g.pred C x Y * momentumDot v Y := by
    funext Y
    rw [hcentre Y, mul_add]
  rw [heq]
  have h1 : HasSum (fun Y => g.pred C x Y * g.centre 0 μ) (g.centre 0 μ) := by
    simpa only [one_mul] using (hsum x).mul_right (g.centre 0 μ)
  have h2 := prediction_dot_moment H hC x μ
  have htotal : g.centre 0 μ + ((x μ : ℝ) - g.centre 0 μ) = (x μ : ℝ) := by ring
  simpa only [htotal] using h1.add h2

end SigmaModel.ObsPrediction


