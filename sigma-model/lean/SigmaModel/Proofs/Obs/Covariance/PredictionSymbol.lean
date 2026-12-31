module

public import SigmaModel.Proofs.Obs.Covariance.PredictionAmplitude
public import SigmaModel.Proofs.Obs.FreeStep.Overlap
public import SigmaModel.Proofs.Drift.Schur.RealAlias
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Drift.Schur.Resolvent
public import SigmaModel.Defs.Step.Prefix

/-! Pole-cleared prediction symbols, with their fine differences (L849–L861, L6697). -/

public section

open scoped Matrix

namespace SigmaModel.ObsPrediction

open FreeStep DriftSchur ObsFold

/-- Uniform analytic information for the pole-cleared one-step aliases. -/
structure AliasSetup (A : ℕ → ℝ) (F : FormClass) (g : StepGrid) (κ : Lattice → ℝ)
    (D : Finset Lattice) : Prop where
  grid : g.IsRegular A
  form : IsForm F κ
  digits : Bg.IsDigitSet g.matᵀ D
  zero_mem : (0 : Lattice) ∈ D
  side : 1 / F.rate ≤ (g.side : ℝ)
  off : ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16), 1 / 8 ≤ ‖denominator g κ a p‖
  principal : ∀ p, ‖p‖ ≤ 5 →
    ‖denominator g κ 0 p - momentumSquare p‖ ≤ ‖p‖ ^ 4 / 625 ∧ ‖denominator g κ 0 p‖ ≤ 51

variable {A : ℕ → ℝ} {F : FormClass} {g : StepGrid} {κ : Lattice → ℝ} {D : Finset Lattice}

private theorem small_box_subset :
    momentumBox (7 / 2) (coarseRate A) ⊆ momentumBox 4 (1 / 16) :=
  fun p hp => ⟨fun i => (hp.1 i).trans (by norm_num),
    fun i => (hp.2 i).trans_le ((min_le_left _ _).trans (by norm_num))⟩

private theorem cleared_lower_bound (H : AliasSetup A F g κ D)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox (7 / 2) (coarseRate A)) :
    1 / 32 ≤ ‖cleared g κ D p‖ :=
  (quotient_on_box H.grid H.form H.side H.digits H.off
    (fun z hz => (H.principal z hz).2)).1 p hp

/-- The prediction amplitude of an alias, with the pole at the principal momentum removed. -/
@[expose] noncomputable def predAmplitude (g : StepGrid) (κ : Lattice → ℝ)
    (D : Finset Lattice) (p : Fin 2 → ℂ) (a : Lattice) : ℂ :=
  if a = 0 then amplitude g (-Bg.aliasMomentum g.mat p a) / cleared g κ D p
  else quotientSymbol g κ D p *
    (amplitude g (-Bg.aliasMomentum g.mat p a) / denominator g κ a p)

/-- The multiplier of a list of forward differences on a wave. -/
@[expose] noncomputable def waveDiff (ds : List (Fin 2)) (p : Fin 2 → ℂ) : ℂ :=
  (ds.map (fun i => Bg.latticeWave p (unitStep i) - 1)).prod

/-- The coarse Fourier symbol of the row of the fine-differentiated prediction. -/
@[expose] noncomputable def predSymbol (g : StepGrid) (κ : Lattice → ℝ) (D : Finset Lattice)
    (ds : List (Fin 2)) (x : Lattice) (p : Fin 2 → ℂ) : ℂ :=
  ∑ a ∈ D, predAmplitude g κ D p a *
    (Bg.latticeWave (Bg.aliasMomentum g.mat p a) x *
      waveDiff ds (Bg.aliasMomentum g.mat p a))

private theorem waveDiff_shift (ds : List (Fin 2)) (p : Fin 2 → ℂ) (n : Lattice) :
    waveDiff ds (p + periodShift n) = waveDiff ds p := by
  induction ds with
  | nil => simp [waveDiff]
  | cons i ds ih =>
    simp only [waveDiff, List.map_cons, List.prod_cons, wave_shift] at ih ⊢

private theorem waveDiff_bound (ds : List (Fin 2)) {p : Fin 2 → ℂ} {L : ℝ}
    (hL : 1 ≤ L) (hp : ∀ i, |(p i).re| ≤ Real.pi)
    (hi : ∀ i, |(p i).im| ≤ L⁻¹) :
    L ^ ds.length * ‖waveDiff ds p‖ ≤
      (Real.exp 5 * (1 + L * ‖fun i => (p i).re‖)) ^ ds.length := by
  induction ds with
  | nil => simp [waveDiff]
  | cons i ds ih =>
    simp only [waveDiff, List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ]
    calc
      _ = (L * ‖Bg.latticeWave p (unitStep i) - 1‖) * (L ^ ds.length * ‖waveDiff ds p‖) := by
        unfold waveDiff
        ring
      _ ≤ _ := by
        rw [mul_comm ((Real.exp 5 * _) ^ ds.length)]
        exact mul_le_mul (scaled_wave_diff hL hp hi i) ih (by positivity) (by positivity)

private theorem amplitude_shift (p : Fin 2 → ℂ) (n : Lattice) :
    amplitude g (p + periodShift n) = amplitude g p := by
  simp only [amplitude, Bg.blockAmplitude, wave_shift]

private theorem predAmplitude_bound (H : AliasSetup A F g κ D)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox (7 / 2) (coarseRate A)) {a : Lattice}
    (ha : a ∈ D) :
    ‖predAmplitude g κ D p a‖ ≤ 13056 * ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ := by
  have hden := cleared_lower_bound H hp
  have hQ := (quotient_on_box H.grid H.form H.side H.digits H.off
    (fun z hz => (H.principal z hz).2)).2.2 p hp
  by_cases h : a = 0
  · rw [predAmplitude, ite_eq_left h, norm_div, div_le_iff₀ (by linarith only [hden])]
    nlinarith only [mul_le_mul_of_nonneg_left hden
      (show 0 ≤ 13056 * ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ by positivity),
      norm_nonneg (amplitude g (-Bg.aliasMomentum g.mat p a))]
  · rw [predAmplitude, ite_eq_right h, norm_mul, norm_div]
    have hL := H.off a ha h p (small_box_subset hp)
    have hb : ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ / ‖denominator g κ a p‖ ≤
        8 * ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ := by
      rw [div_le_iff₀ (by linarith only [hL])]
      nlinarith only [mul_le_mul_of_nonneg_left hL
        (show 0 ≤ 8 * ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ by positivity)]
    exact (mul_le_mul hQ hb (by positivity) (by norm_num)).trans_eq (by ring)

private theorem reduced_alias_im (H : AliasSetup A F g κ D)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox (7 / 2) (coarseRate A))
    {a n : Lattice} {q : Fin 2 → ℂ}
    (he : Bg.aliasMomentum g.mat p a = q + periodShift n) :
    ∀ i, |(q i).im| ≤ (g.side : ℝ)⁻¹ := by
  intro i
  have hi := congrArg Complex.im (congrFun he i)
  simp only [Pi.add_apply, Complex.add_im, periodShift_im, add_zero] at hi
  rw [← hi]
  have hL : 0 < (g.side : ℝ) := by exact_mod_cast H.grid.lawful.side_pos
  refine (alias_im_bound H.grid.lawful a (fun i => (hp.2 i).le) i).trans ?_
  rw [inv_eq_one_div]
  apply div_le_div_of_nonneg_right _ hL.le
  have h : coarseRate A ≤ 1 / 16 := (min_le_left _ _).trans (by norm_num)
  linarith

/-- Uniform analytic bounds through three forward differences in a single block. -/
theorem predSymbol_bound (A : ℕ → ℝ) :
    ∃ V : ℝ, 0 < V ∧ ∀ {F : FormClass} {g : StepGrid} {κ : Lattice → ℝ}
      {D : Finset Lattice}, AliasSetup A F g κ D →
      ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x ∈ g.block,
      ∀ p ∈ momentumBox (7 / 2) (coarseRate A),
        ‖predSymbol g κ D ds x p‖ ≤ V / (g.side : ℝ) ^ ds.length := by
  obtain ⟨B, hB, hA⟩ := amplitude_decay A 7
  obtain ⟨U, hU, hsum⟩ := alias_profile_sum
  let J := (13056 : ℝ) * B * Real.exp 4 * (Real.exp 5) ^ 3
  refine ⟨J * U, by dsimp [J]; positivity, ?_⟩
  intro F g κ D H ds hds x hx p hp
  let L := (g.side : ℝ)
  have hL : 0 < L := by dsimp [L]; exact_mod_cast H.grid.lawful.side_pos
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast H.grid.lawful.side_pos
  choose q n hq he using fun a : D => shift_to_cube (Bg.aliasMomentum g.mat p a)
  let w (a : D) := L * ‖fun i => (q a i).re‖
  have hw (a : D) : 0 ≤ w a := by dsimp [w]; positivity
  have him (a : D) := reduced_alias_im H hp (he a)
  have hwave (a : D) : ‖Bg.latticeWave (q a) x‖ ≤ Real.exp 4 := by
    refine (waveNormBound (him a) x).trans (Real.exp_le_exp.mpr ?_)
    rw [inv_mul_eq_div, div_le_iff₀ hL]
    have hb := ObsEnergy.block_diameter H.grid.lawful
      ((ObsGrid.mem_block_iff_index H.grid.lawful x).mp hx)
    exact (latticeSize_le_twice_euclNorm x).trans (by dsimp [L]; linarith)
  have hA' (a : D) :
      ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ ≤ B / (1 + w a) ^ 7 := by
    rw [he a, neg_add, ← periodShift_neg, amplitude_shift]
    have ht := hA H.grid (p := -q a)
      (fun i => by simpa only [Pi.neg_apply, Complex.neg_im, abs_neg] using him a i)
      (fun i => by simpa only [Pi.neg_apply, Complex.neg_re, abs_neg] using hq a i)
    rw [show (fun i => ((-q a) i).re) = -(fun i => (q a i).re) by
      funext i; rfl, norm_neg] at ht
    exact ht
  have hW (a : D) : L ^ ds.length * ‖waveDiff ds (q a)‖ ≤
      (Real.exp 5) ^ 3 * (1 + w a) ^ 3 := by
    have ht := waveDiff_bound ds hL₁ (hq a) (him a)
    refine ht.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_right₀ _ hds
    have h : 1 ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    simpa only [one_mul] using mul_le_mul h
      (show 1 ≤ 1 + w a by linarith [hw a]) (by norm_num) (Real.exp_pos _).le
  have hterm (a : D) :
      L ^ ds.length * ‖predAmplitude g κ D p a *
        (Bg.latticeWave (Bg.aliasMomentum g.mat p a) x *
          waveDiff ds (Bg.aliasMomentum g.mat p a))‖ ≤ J * ((1 + w a) ^ 4)⁻¹ := by
    rw [norm_mul, norm_mul]
    have hr : L ^ ds.length * (‖predAmplitude g κ D p a‖ *
        (‖Bg.latticeWave (Bg.aliasMomentum g.mat p a) x‖ *
         ‖waveDiff ds (Bg.aliasMomentum g.mat p a)‖)) =
        (‖predAmplitude g κ D p a‖ * ‖Bg.latticeWave (q a) x‖) *
        (L ^ ds.length * ‖waveDiff ds (q a)‖) := by
      rw [he a, wave_shift, waveDiff_shift]
      ring
    rw [hr]
    have hcoeff := (predAmplitude_bound H hp a.property).trans
      (mul_le_mul_of_nonneg_left (hA' a) (by norm_num))
    calc
      _ ≤ ((13056 * (B / (1 + w a) ^ 7)) * Real.exp 4) *
          ((Real.exp 5) ^ 3 * (1 + w a) ^ 3) :=
        mul_le_mul (mul_le_mul hcoeff (hwave a) (norm_nonneg _) (by positivity))
          (hW a) (by positivity) (by positivity)
      _ = _ := by
        dsimp [J]
        have hz : 1 + w a ≠ 0 := by linarith [hw a]
        field_simp [hz]
  apply (le_div_iff₀ (pow_pos hL ds.length)).mpr
  rw [mul_comm, predSymbol, ← Finset.sum_coe_sort D]
  calc
    _ ≤ ∑ a : D, L ^ ds.length * ‖predAmplitude g κ D p a *
        (Bg.latticeWave (Bg.aliasMomentum g.mat p a) x *
          waveDiff ds (Bg.aliasMomentum g.mat p a))‖ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ a : D, J * ((1 + w a) ^ 4)⁻¹ := Finset.sum_le_sum fun a _ => hterm a
    _ ≤ J * U := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [J]; positivity)
      exact hsum H.grid.lawful H.digits (fun i => (hp.1 i).le.trans (by norm_num)) q n he

private theorem cleared_differentiable (H : AliasSetup A F g κ D) :
    DifferentiableOn ℂ (cleared g κ D) (momentumBox 4 (1 / 16)) := by
  classical
  have hA (a : Lattice) :
      Differentiable ℂ (fun p => amplitudeProduct g (Bg.aliasMomentum g.mat p a)) := by
    have h := amplitude_differentiable g
    unfold amplitudeProduct
    exact (h.comp (alias_differentiable g a)).mul (h.comp (alias_differentiable g a).neg)
  have hD := denominator_differentiable H.grid.lawful H.form H.side
  have hR : DifferentiableOn ℂ (remainder g κ D) (momentumBox 4 (1 / 16)) := by
    unfold remainder
    refine (differentiableOn_const (1 : ℂ)).add (DifferentiableOn.fun_sum fun a ha => ?_)
    simp only [div_eq_mul_inv]
    exact (hA a).differentiableOn.mul ((hD a).inv fun p hp =>
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (H.off a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) p hp)))
  exact (hA 0).differentiableOn.add ((hD 0).mul hR)

private theorem predAmplitude_differentiable (H : AliasSetup A F g κ D) {a : Lattice}
    (ha : a ∈ D) : DifferentiableOn ℂ (fun p => predAmplitude g κ D p a)
      (momentumBox (7 / 2) (coarseRate A)) := by
  have hA : DifferentiableOn ℂ (fun p => amplitude g (-Bg.aliasMomentum g.mat p a))
      (momentumBox (7 / 2) (coarseRate A)) :=
    ((amplitude_differentiable g).comp (alias_differentiable g a).neg).differentiableOn
  by_cases h : a = 0
  · simp only [predAmplitude, ite_eq_left h, div_eq_mul_inv]
    exact hA.mul (((cleared_differentiable H).mono small_box_subset).inv
      (fun p hp => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (cleared_lower_bound H hp))))
  · simp only [predAmplitude, ite_eq_right h, div_eq_mul_inv]
    exact ((quotient_on_box H.grid H.form H.side H.digits H.off
      (fun z hz => (H.principal z hz).2)).2.1).mul
        (hA.mul (((denominator_differentiable H.grid.lawful H.form H.side a).mono
          small_box_subset).inv (fun p hp => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
            (H.off a ha h p (small_box_subset hp))))))

private theorem wave_differentiable (x : Lattice) :
    Differentiable ℂ (fun p => Bg.latticeWave p x) := by
  unfold Bg.latticeWave
  fun_prop

private theorem waveDiff_differentiable (ds : List (Fin 2)) :
    Differentiable ℂ (waveDiff ds) := by
  induction ds with
  | nil => exact differentiable_const _
  | cons i ds ih =>
    change Differentiable ℂ (fun p => (Bg.latticeWave p (unitStep i) - 1) * waveDiff ds p)
    exact ((wave_differentiable (unitStep i)).sub (differentiable_const _)).mul ih

theorem predSymbol_differentiable (H : AliasSetup A F g κ D) (ds : List (Fin 2))
    (x : Lattice) :
    DifferentiableOn ℂ (predSymbol g κ D ds x) (momentumBox (7 / 2) (coarseRate A)) := by
  unfold predSymbol
  apply DifferentiableOn.fun_sum
  intro a ha
  exact (predAmplitude_differentiable H ha).mul
    (((wave_differentiable x).comp (alias_differentiable g a)).differentiableOn.mul
      (((waveDiff_differentiable ds).comp (alias_differentiable g a)).differentiableOn))

private theorem nonzero_principal_on_face (H : AliasSetup A F g κ D)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox (7 / 2) (coarseRate A))
    (hi : ∃ i, 2 ≤ |(p i).re|) : denominator g κ 0 p ≠ 0 := by
  have hI (i : Fin 2) : |(p i).im| ≤ 1 / 16 := (small_box_subset hp).2 i |>.le
  have he : (momentumSquare p).re = (∑ i, (p i).re ^ 2) - ∑ i, (p i).im ^ 2 := by
    simp [momentumSquare, pow_two, Complex.mul_re]
    ring
  obtain ⟨i, hi⟩ := hi
  have hR : 4 ≤ ∑ j, (p j).re ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hi 2
    rw [sq_abs] at h
    norm_num at h
    exact h.trans (Finset.single_le_sum (fun j _ => sq_nonneg (p j).re) (Finset.mem_univ i))
  have hM (i : Fin 2) : (p i).im ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hI i) 2
  have hN := norm_le_five (small_box_subset hp)
  have h1 : ‖denominator g κ 0 p - momentumSquare p‖ ≤ 1 :=
    (H.principal p hN).1.trans ((div_le_iff₀ (by norm_num : 0 < (625 : ℝ))).mpr
      (by norm_num at *; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hN 4]))
  have h2 := (Complex.abs_re_le_norm _).trans h1
  simp only [Complex.sub_re, he, Fin.sum_univ_two] at h2 hR
  intro h
  rw [h, Complex.zero_re] at h2
  linarith only [(abs_le.mp h2).1, hR, hM 0, hM 1]

private theorem overlap_principal_nonzero (H : AliasSetup A F g κ D)
    {p : Fin 2 → ℂ} {n : Lattice} (hn : n ≠ 0)
    (hp : p ∈ momentumBox (7 / 2) (coarseRate A))
    (hpn : p + periodShift n ∈ momentumBox (7 / 2) (coarseRate A)) :
    denominator g κ 0 p ≠ 0 ∧ denominator g κ 0 (p + periodShift n) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hshift : 6 < |(periodShift n i).re| := by
    have hni : (1 : ℤ) ≤ |n i| := by have := abs_pos.mpr hi; omega
    have hni' : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast hni
    simp only [periodShift, Complex.mul_re, Complex.ofReal_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, abs_mul,
      abs_of_pos Real.two_pi_pos]
    linarith only [Real.pi_gt_three, mul_le_mul_of_nonneg_left hni' Real.two_pi_pos.le]
  have he : (periodShift n i).re = ((p + periodShift n) i).re - (p i).re := by simp
  have ht := abs_sub ((p + periodShift n) i).re (p i).re
  rw [← he] at ht
  exact ⟨nonzero_principal_on_face H hp ⟨i, by linarith only [hshift, ht, hpn.1 i]⟩,
    nonzero_principal_on_face H hpn ⟨i, by linarith only [hshift, ht, hp.1 i]⟩⟩

private theorem predSymbol_uncleared {p : Fin 2 → ℂ}
    (hd : denominator g κ 0 p ≠ 0) (ds : List (Fin 2)) (x : Lattice) :
    predSymbol g κ D ds x p = quotientSymbol g κ D p *
      ∑ a : D, (amplitude g (-Bg.aliasMomentum g.mat p a) /
        denominator g κ a p) * (Bg.latticeWave (Bg.aliasMomentum g.mat p a) x *
          waveDiff ds (Bg.aliasMomentum g.mat p a)) := by
  rw [Finset.sum_coe_sort D (fun a => (amplitude g (-Bg.aliasMomentum g.mat p a) /
    denominator g κ a p) * (Bg.latticeWave (Bg.aliasMomentum g.mat p a) x *
      waveDiff ds (Bg.aliasMomentum g.mat p a))), Finset.mul_sum, predSymbol]
  apply Finset.sum_congr rfl
  intro a _
  have he : predAmplitude g κ D p a = quotientSymbol g κ D p *
      (amplitude g (-Bg.aliasMomentum g.mat p a) / denominator g κ a p) := by
    by_cases ha : a = 0
    · subst a
      simp only [predAmplitude, ite_true, quotientSymbol]
      field_simp
    · exact ite_eq_right ha
  rw [he, mul_assoc]

/-- The pole-cleared prediction with its fine phases agrees on overlapping momentum boxes. -/
theorem predSymbol_periodic_overlap (H : AliasSetup A F g κ D) (ds : List (Fin 2))
    (x : Lattice) (p : Fin 2 → ℂ) (n : Lattice)
    (hp : p ∈ momentumBox (7 / 2) (coarseRate A))
    (hpn : p + periodShift n ∈ momentumBox (7 / 2) (coarseRate A)) :
    predSymbol g κ D ds x (p + periodShift n) = predSymbol g κ D ds x p := by
  by_cases hn : n = 0
  · subst n
    have he : periodShift (0 : Lattice) = 0 := by funext i; simp [periodShift]
    rw [he, add_zero]
  obtain ⟨hd, hd'⟩ := overlap_principal_nonzero H hn hp hpn
  let f k := (amplitude g (-k) / ((g.side : ℂ) ^ 2 * waveSymbol κ k)) *
    (Bg.latticeWave k x * waveDiff ds k)
  have hf : Bg.MomentumPeriodic f := by
    intro i k
    have he : Function.update k i (k i + (2 * Real.pi : ℝ)) = k + periodShift (Pi.single i 1) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [periodShift]
      · simp [Function.update_of_ne h, periodShift, Pi.single_eq_of_ne h]
    rw [he]
    simp only [f, neg_add, ← periodShift_neg, amplitude_shift, waveSymbol_shift,
      wave_shift, waveDiff_shift]
  have h := Bg.AliasReindex.proof g.mat D D (grid_det_ne H.grid.lawful) H.digits H.digits f hf p n
  rw [predSymbol_uncleared hd', predSymbol_uncleared hd,
    quotient_periodic_overlap H.grid.lawful H.digits H.zero_mem
      (fun p hp => (H.principal p hp).1) p n hp hpn]
  exact congrArg (quotientSymbol g κ D p * ·) h

private theorem grid_block_card (hg : g.IsLawful) : g.block.card = g.side ^ 2 := by
  rw [(Bg.GridDigits.proof g.mat (grid_det_ne hg)).2 g.block (block_digits hg), grid_det hg]
  simp

private theorem predAmplitude_schurTrial (hg : g.IsLawful) (p : Fin 2 → ℂ) (a : Lattice) :
    predAmplitude g κ D p a =
      schurTrial (D.erase 0) 0 (fun l => (g.block.card : ℂ) * waveSymbol κ
        (Bg.aliasMomentum g.mat p l))
        (fun l => amplitude g (Bg.aliasMomentum g.mat p l))
        (fun l => amplitude g (-Bg.aliasMomentum g.mat p l)) a := by
  classical
  simp only [grid_block_card hg, Nat.cast_pow, predAmplitude, schurTrial, schurDenominator,
    cleared, amplitudeProduct, denominator, remainder, quotientSymbol]
  split_ifs with h
  · rw [h]
  · rfl

private theorem predSymbol_real_nil (H : AliasSetup A F g κ D)
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C) (x : Lattice)
    (p : Fin 2 → ℝ) (hp : realMomentum p ∈ momentumBox (7 / 2) (coarseRate A)) :
    waveSymbol (g.pred C x) (realMomentum p) = predSymbol g κ D [] x (realMomentum p) := by
  obtain ⟨R, _, _, _, hR⟩ := precision_abs H.grid H.form
  have hCs (x : Lattice) : Summable fun y => |C x y| := by
    simpa only [Real.norm_eq_abs] using (cov_abs hC).row x
  have hKs (x : Lattice) : Summable fun y => |g.precision κ x y| := by
    simpa only [Real.norm_eq_abs] using (precision_abs H.grid H.form).row x
  have hKb (x : Lattice) : ∑' y, |g.precision κ x y| ≤ R := by
    simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using (hR.1 x).2
  have h := predictionAliasReal H.grid
    (summable_abs_of_decay F.rate_pos.le H.form.decay) hC hCs hKs hKb
    (grid_det_ne H.grid.lawful) (block_digits H.grid.lawful) H.digits H.zero_mem p
  have him (a : Lattice) (_ : a ∈ D) (i : Fin 2) :
      (Bg.aliasMomentum g.mat (realMomentum p) a i).im = 0 := by
    rw [← alias_real_im_zero H.grid.lawful]
    rfl
  have hoff (a : Lattice) (ha : a ∈ D.erase 0) :
      (g.block.card : ℂ) * waveSymbol κ (Bg.aliasMomentum g.mat (realMomentum p) a) ≠ 0 := by
    rw [grid_block_card H.grid.lawful, Nat.cast_pow]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (H.off a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) _ (small_box_subset hp)))
  have hden : cleared g κ D (realMomentum p) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (cleared_lower_bound H hp))
  have hΔ : schurDenominator (D.erase 0)
      (amplitude g (Bg.aliasMomentum g.mat (realMomentum p) 0) *
        amplitude g (-Bg.aliasMomentum g.mat (realMomentum p) 0))
      ((g.block.card : ℂ) * waveSymbol κ (Bg.aliasMomentum g.mat (realMomentum p) 0))
      (fun a => amplitude g (Bg.aliasMomentum g.mat (realMomentum p) a) *
        amplitude g (-Bg.aliasMomentum g.mat (realMomentum p) a))
      (fun a => (g.block.card : ℂ) * waveSymbol κ
        (Bg.aliasMomentum g.mat (realMomentum p) a)) ≠ 0 := by
    simpa only [grid_block_card H.grid.lawful, Nat.cast_pow, schurDenominator, amplitudeProduct,
      denominator, remainder, cleared] using hden
  have hpred := (h him hoff hΔ).1 x
  rw [waveSymbol, hpred, predSymbol]
  simp only [predAmplitude_schurTrial H.grid.lawful, waveDiff, List.map_nil, List.prod_nil, mul_one]
  rfl

private theorem predSymbol_diff (ds : List (Fin 2)) (i : Fin 2) (x : Lattice)
    (p : Fin 2 → ℂ) :
    predSymbol g κ D (i :: ds) x p =
      predSymbol g κ D ds (x + unitStep i) p - predSymbol g κ D ds x p := by
  simp only [predSymbol, waveDiff, List.map_cons, List.prod_cons, ← Finset.sum_sub_distrib,
    wave_add_site]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem latticeDiff_append_one {V : Type*} [AddCommGroup V] (ds : List (Fin 2))
    (i : Fin 2) (f : Lattice → V) (x : Lattice) :
    latticeDiff (ds ++ [i]) f x =
      latticeDiff ds f (x + unitStep i) - latticeDiff ds f x := by
  induction ds generalizing f with
  | nil => rfl
  | cons j ds ih =>
    simp only [List.cons_append, latticeDiff]
    exact ih _

private theorem pred_diff_summable {C : Lattice → Lattice → ℝ}
    (H : AliasSetup A F g κ D) (hC : g.IsCovariance κ C) (ds : List (Fin 2))
    (x : Lattice) :
    Summable (fun Y => |latticeDiff ds (fun w => g.pred C w Y) x|) := by
  induction ds using List.reverseRecOn generalizing x with
  | nil =>
    simpa only [latticeDiff, Real.norm_eq_abs] using
      (((cov_abs hC).mul (avg_abs H.grid).transpose).2.row x |> fun h => by
        rwa [← pred_eq H.grid.lawful] at h)
  | append_singleton ds i ih =>
    refine ((ih (x + unitStep i)).add (ih x)).of_nonneg_of_le (fun _ => abs_nonneg _) fun Y => ?_
    rw [latticeDiff_append_one]
    exact abs_sub _ _

private theorem predSymbol_append_diff (ds : List (Fin 2)) (i : Fin 2) (x : Lattice)
    (p : Fin 2 → ℂ) :
    predSymbol g κ D (ds ++ [i]) x p =
      predSymbol g κ D ds (x + unitStep i) p - predSymbol g κ D ds x p := by
  rw [← predSymbol_diff]
  unfold predSymbol
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  simp only [waveDiff, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, one_mul, mul_comm]

/-- Identification of the analytic trial with the actual prediction on the real cube. -/
theorem predSymbol_real (H : AliasSetup A F g κ D) {C : Lattice → Lattice → ℝ}
    (hC : g.IsCovariance κ C) (ds : List (Fin 2)) (x : Lattice) (p : Fin 2 → ℝ)
    (hp : realMomentum p ∈ momentumBox (7 / 2) (coarseRate A)) :
    waveSymbol (fun Y => latticeDiff ds (fun w => g.pred C w Y) x) (realMomentum p) =
      predSymbol g κ D ds x (realMomentum p) := by
  induction ds using List.reverseRecOn generalizing x with
  | nil => exact predSymbol_real_nil H hC x p hp
  | append_singleton ds i ih =>
    rw [predSymbol_append_diff, ← ih (x + unitStep i), ← ih x]
    unfold waveSymbol
    simp only [latticeDiff_append_one, Complex.ofReal_sub, sub_mul]
    have hs (x : Lattice) : Summable (fun Y =>
        ((latticeDiff ds (fun w => g.pred C w Y) x : ℝ) : ℂ) *
          Bg.latticeWave (realMomentum p) Y) := by
      apply Summable.of_norm
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_real_norm, mul_one] using
        pred_diff_summable H hC ds x
    exact (hs (x + unitStep i)).tsum_sub (hs x)

private theorem pred_initial_pointwise (hg : g.IsRegular A)
    {C : Lattice → Lattice → ℝ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hC : KernelLe (fun x y => euclNorm (x - y)) a C B B) (x Y : Lattice) :
    |g.pred C x Y| ≤ B * Real.exp (a * (euclNorm x + 2 * g.side)) *
      Real.exp (-(a * g.side) * euclNorm Y) := by
  let w := B * Real.exp (a * (euclNorm x + 2 * g.side)) *
    Real.exp (-(a * g.side) * euclNorm Y)
  have hpoint (k : Lattice) (hk : k ∈ g.block) : |C x (g.mat *ᵥ Y + k)| ≤ w := by
    let y := g.mat *ᵥ Y + k
    have hrow := hC.1 x
    have h := (hrow.1.le_tsum y (fun _ _ => by positivity)).trans hrow.2
    have hCy : |C x y| ≤ B * Real.exp (-a * euclNorm (x - y)) := by
      rw [Real.norm_eq_abs] at h
      have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a * euclNorm (x - y))).le
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
        show a * euclNorm (x - y) + -a * euclNorm (x - y) = 0 by ring,
        Real.exp_zero, mul_one] at hh
      exact hh
    have hd := ObsEnergy.euclNorm_add_le (-(x - y)) (x - k)
    rw [show -(x - y) + (x - k) = g.mat *ᵥ Y by dsimp [y]; abel,
      ObsEnergy.euclNorm_neg, hg.lawful.euclNorm_mat] at hd
    have hk' := ObsEnergy.block_diameter hg.lawful
      ((ObsGrid.mem_block_iff_index hg.lawful k).mp hk)
    have hsub := ObsEnergy.euclNorm_add_le x (-k)
    rw [← sub_eq_add_neg, ObsEnergy.euclNorm_neg] at hsub
    have he : -a * euclNorm (x - y) ≤ a * (euclNorm x + 2 * g.side) -
        (a * g.side) * euclNorm Y := by
      have hh : (g.side : ℝ) * euclNorm Y ≤ euclNorm (x - y) + euclNorm x + 2 * g.side := by
        linarith only [hd,hk',hsub]
      nlinarith only [mul_le_mul_of_nonneg_left hh ha.le]
    refine hCy.trans ?_
    unfold w
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) hB
  unfold StepGrid.pred
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ g.block, w * g.weight k := by
      apply Finset.sum_le_sum
      intro k hk
      have hw := weight_nonneg hg k
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (hpoint k hk) hw
    _ = w := by rw [← Finset.mul_sum, weight_sum hg, mul_one]

theorem pred_initial_summable (hg : g.IsRegular A) {C : Lattice → Lattice → ℝ}
    (hC : g.IsCovariance κ C) :
    ∃ a : ℝ, 0 < a ∧ ∀ ds : List (Fin 2), ∀ x,
      Summable (fun Y => Real.exp (a * latticeSize Y) *
        |latticeDiff ds (fun w => g.pred C w Y) x|) := by
  obtain ⟨r, B, hr, hB⟩ := hC.decay
  have hB₀ : 0 ≤ B := (tsum_nonneg fun Y => by positivity : 0 ≤
    ∑' Y, Real.exp (r * euclNorm ((0 : Lattice) - Y)) * ‖C 0 Y‖).trans (hB.1 0).2
  let a := r * (g.side : ℝ) / 4
  have hL : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,ha,?_⟩
  intro ds x
  induction ds using List.reverseRecOn generalizing x with
  | nil =>
    let M := B * Real.exp (r * (euclNorm x + 2 * g.side))
    refine ((latticeExpSummable (2 * a) (by positivity)).mul_left M).of_nonneg_of_le
      (fun _ => by positivity) fun Y => ?_
    refine (mul_le_mul_of_nonneg_left (pred_initial_pointwise hg hr hB₀ hB x Y)
      (Real.exp_pos _).le).trans ?_
    change _ ≤ M * Real.exp (-(2 * a) * euclNorm Y)
    rw [show Real.exp (a * latticeSize Y) *
      (B * Real.exp (r * (euclNorm x + 2 * g.side)) *
        Real.exp (-(r * g.side) * euclNorm Y)) =
      M * Real.exp (a * latticeSize Y - (r * g.side) * euclNorm Y) by
        rw [Real.exp_sub]
        dsimp [M]
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        ac_rfl]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [M]; positivity)
    have h := mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm Y) ha.le
    dsimp [a] at h ⊢
    linarith only [h]
  | append_singleton ds i ih =>
    refine ((ih (x + unitStep i)).add (ih x)).of_nonneg_of_le (fun _ => by positivity) fun Y => ?_
    rw [latticeDiff_append_one, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le

/-- Fourier inversion identifies the trial's coefficients with the actual differentiated row. -/
theorem predSymbol_coeff (H : AliasSetup A F g κ D) {C : Lattice → Lattice → ℝ}
    (hC : g.IsCovariance κ C) (ds : List (Fin 2)) (x : Lattice)
    {f : (Fin 2 → ℂ) → ℂ}
    (hf : Set.EqOn f (predSymbol g κ D ds x) (momentumBox (7 / 2) (coarseRate A))) :
    Bg.planeCoeff (fun p => f (realMomentum p)) =
      fun Y => ((latticeDiff ds (fun w => g.pred C w Y) x : ℝ) : ℂ) := by
  let k Y := latticeDiff ds (fun w => g.pred C w Y) x
  obtain ⟨a,ha,hs⟩ := pred_initial_summable H.grid hC
  have hs' : Summable (fun Y => Real.exp (a * latticeSize Y) * ‖(k Y : ℂ)‖) := by
    simpa only [k, Complex.norm_real, Real.norm_eq_abs] using hs ds x
  obtain ⟨_,_,hcf⟩ := Bg.KernelSymbol.proof a _ ha (fun Y => (k Y : ℂ)) hs' le_rfl
  change Bg.planeCoeff (fun p => waveSymbol k (realMomentum p)) = _ at hcf
  rw [← hcf]
  funext Y
  unfold Bg.planeCoeff
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro p hp
  have hp' (i : Fin 2) : |2 * Real.pi * p i| ≤ Real.pi := by
    have hl : (-1 / 2 : ℝ) ≤ p i := hp.1 i
    have hi : |p i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hl], hp.2 i⟩
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hi Real.two_pi_pos.le]
  have hb : realMomentum (fun i => 2 * Real.pi * p i) ∈
      momentumBox (7 / 2) (coarseRate A) := by
    refine ⟨fun i => ?_, fun i => by simpa using coarseRate_pos A⟩
    simpa using (hp' i).trans_lt (by linarith [Real.pi_lt_d2] : Real.pi < 7 / 2)
  dsimp only
  rw [hf hb, ← predSymbol_real H hC ds x _ hb]

end SigmaModel.ObsPrediction
