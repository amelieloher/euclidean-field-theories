module

public import SigmaModel.Proofs.Drift.Schur.AliasAction
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Bounds for the amplitude of a sampled bump

Finite differences of the bump give inverse powers of the fine momenta.
The imaginary tilt stays bounded on the support of the translated weights.
These are the amplitude estimates at L2324 and L2334.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

theorem waveNormBound {p : Fin 2 → ℂ} {b : ℝ} (hp : ∀ i, |(p i).im| ≤ b)
    (x : Lattice) : ‖Bg.latticeWave p x‖ ≤ Real.exp (b * latticeSize x) := by
  unfold Bg.latticeWave latticeSize
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, one_mul, Complex.im_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_im, Complex.intCast_im, Complex.intCast_re, mul_zero, zero_add]
  exact (neg_le_abs _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)))

private theorem latticeSize_add_le (x y : Lattice) :
    latticeSize (x + y) ≤ latticeSize x + latticeSize y := by
  rw [latticeSize, latticeSize, latticeSize, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Pi.add_apply, Int.cast_add] using abs_add_le (x i : ℝ) (y i : ℝ)

private theorem latticeSize_step (i : Fin 2) : latticeSize (unitStep i) = 1 := by
  have h0 : unitStep 0 = ![1, 0] := by decide
  have h1 : unitStep 1 = ![0, 1] := by decide
  fin_cases i
  · change latticeSize (unitStep 0) = 1
    norm_num [Fin.sum_univ_two, latticeSize, h0]
  · change latticeSize (unitStep 1) = 1
    norm_num [Fin.sum_univ_two, latticeSize, h1]

private theorem latticeSize_neg_step (i : Fin 2) : latticeSize (-unitStep i) = 1 := by
  simp only [latticeSize, Pi.neg_apply, Int.cast_neg, abs_neg]
  exact latticeSize_step i

private theorem diff_support {w : Lattice → ℝ} {R : ℝ}
    (hw : ∀ x, R < latticeSize x → w x = 0) (ds : List (Fin 2)) :
    ∀ x, R + ds.length < latticeSize x → latticeDiff ds w x = 0 := by
  induction ds generalizing R w with
  | nil =>
    simpa only [latticeDiff, List.length_nil, Nat.cast_zero, add_zero] using hw
  | cons i ds ih =>
    intro x hx
    have hi (y : Lattice) (hy : R + 1 < latticeSize y) :
        w (y + unitStep i) - w y = 0 := by
      have htri := latticeSize_add_le (y + unitStep i) (-unitStep i)
      rw [add_neg_cancel_right, latticeSize_neg_step] at htri
      rw [hw _ (by linarith), hw _ (by linarith), sub_self]
    exact ih hi x (by simpa [add_assoc, add_comm (1 : ℝ) (ds.length : ℝ)] using hx)

private theorem hasFiniteSupport_of_radius {w : Lattice → ℝ} {R : ℝ}
    (hw : ∀ x, R < latticeSize x → w x = 0) : Function.HasFiniteSupport w := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ((Finset.Icc (fun _ : Fin 2 => -(N : ℤ)) (fun _ => (N : ℤ))).finite_toSet).subset ?_
  intro x hx
  have hR : latticeSize x ≤ R := le_of_not_gt fun h => hx (hw x h)
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hc (i : Fin 2) : |(x i : ℝ)| ≤ latticeSize x :=
    Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact_mod_cast ((abs_le.mp ((hc i).trans (hR.trans hN.le))).1)
  · exact_mod_cast ((abs_le.mp ((hc i).trans (hR.trans hN.le))).2)

@[expose] noncomputable def bumpWave (w : Lattice → ℝ) (p : Fin 2 → ℂ) : ℂ :=
  ∑' x, (w x : ℂ) * Bg.latticeWave p x

private theorem wave_of_finite {w : Lattice → ℝ} (hw : Function.HasFiniteSupport w)
    (p : Fin 2 → ℂ) : Summable (fun x => (w x : ℂ) * Bg.latticeWave p x) := by
  refine summable_of_ne_finset_zero (s := hw.toFinset) fun x hx => ?_
  have hz : w x = 0 := by simpa [Function.support] using hx
  simp [hz]

private theorem bumpWave_diff_one {w : Lattice → ℝ} (hw : Function.HasFiniteSupport w)
    (i : Fin 2) (p : Fin 2 → ℂ) :
    bumpWave (fun x => w (x + unitStep i) - w x) p =
      (Bg.latticeWave p (-unitStep i) - 1) * bumpWave w p := by
  let e := Equiv.subRight (unitStep i)
  let h x := (w (x + unitStep i) : ℂ) * Bg.latticeWave p x
  have hr (x : Lattice) : h (e x) =
      Bg.latticeWave p (-unitStep i) * ((w x : ℂ) * Bg.latticeWave p x) := by
    change (w (x - unitStep i + unitStep i) : ℂ) * Bg.latticeWave p (x - unitStep i) = _
    rw [sub_add_cancel, sub_eq_add_neg, wave_add_site]
    ring
  have hs : Summable h := by
    apply e.summable_iff.mp
    change Summable (fun x => h (e x))
    simp_rw [hr]
    exact (wave_of_finite hw p).mul_left (Bg.latticeWave p (-unitStep i))
  have ht : (∑' x, h x) = Bg.latticeWave p (-unitStep i) * bumpWave w p := by
    rw [← e.tsum_eq h, tsum_congr hr, tsum_mul_left]
    rfl
  unfold bumpWave
  simp only [Complex.ofReal_sub, sub_mul]
  rw [hs.tsum_sub (wave_of_finite hw p), ht]
  simp only [bumpWave, one_mul]

private theorem bumpWave_diff_repeat {w : Lattice → ℝ} {R : ℝ}
    (hw : ∀ x, R < latticeSize x → w x = 0) (i : Fin 2) (p : Fin 2 → ℂ) (n : ℕ) :
    bumpWave (latticeDiff (List.replicate n i) w) p =
      (Bg.latticeWave p (-unitStep i) - 1) ^ n * bumpWave w p := by
  induction n generalizing w R with
  | zero => simp [latticeDiff]
  | succ n ih =>
    let v x := w (x + unitStep i) - w x
    have hv (x : Lattice) (hx : R + 1 < latticeSize x) : v x = 0 := by
      exact diff_support hw [i] x (by simpa using hx)
    rw [List.replicate_succ]
    change bumpWave (latticeDiff (List.replicate n i) v) p = _
    rw [ih hv, bumpWave_diff_one (hasFiniteSupport_of_radius hw), pow_succ, mul_assoc]

private theorem bumpWave_norm_le {w : Lattice → ℝ} {R B b : ℝ}
    (hw : ∀ x, R < latticeSize x → w x = 0)
    (hB : ∀ s : Finset Lattice, ∑ x ∈ s, |w x| ≤ B)
    (hb : 0 ≤ b) {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ b) :
    ‖bumpWave w p‖ ≤ Real.exp (b * R) * B := by
  let S := (hasFiniteSupport_of_radius hw).toFinset
  have hzero (x : Lattice) (hx : x ∉ S) : w x = 0 := by
    simpa [S, Function.support] using hx
  unfold bumpWave
  rw [tsum_eq_sum (s := S) (fun x hx => by simp [hzero x hx])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ S, Real.exp (b * R) * |w x| := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |w x|]
      have hne : w x ≠ 0 := by simpa [S, Function.support] using hx
      have hR : latticeSize x ≤ R := le_of_not_gt fun h => hne (hw x h)
      exact mul_le_mul_of_nonneg_right
        ((waveNormBound hp x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR hb)))
        (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hB S) (by positivity)

theorem bumpWaveDifferenceBound {w : Lattice → ℝ} {R B b : ℝ}
    (hw : ∀ x, R < latticeSize x → w x = 0)
    (hb : 0 ≤ b) {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ b) (i : Fin 2) (n : ℕ)
    (hB : ∀ s : Finset Lattice, ∑ x ∈ s, |latticeDiff (List.replicate n i) w x| ≤ B) :
    ‖Bg.latticeWave p (-unitStep i) - 1‖ ^ n * ‖bumpWave w p‖ ≤
      Real.exp (b * (R + n)) * B := by
  rw [← norm_pow, ← norm_mul, ← bumpWave_diff_repeat hw]
  exact bumpWave_norm_le (fun x hx => diff_support hw _ x (by simpa using hx)) hB hb hp

theorem wave_neg_step (p : Fin 2 → ℂ) (i : Fin 2) :
    Bg.latticeWave p (-unitStep i) = Complex.exp (-Complex.I * p i) := by
  have he : ∑ j, p j * ((-unitStep i) j : ℂ) = -p i := by
    rw [Finset.sum_eq_single i]
    · simp [unitStep]
    · intro j _ hj
      simp [unitStep, Pi.single_eq_of_ne hj]
    · simp
  rw [Bg.latticeWave, he, mul_neg, neg_mul]

private theorem exp_i_real_sub_one_lower {a : ℝ} (ha : |a| ≤ Real.pi) :
    2 * |a| / Real.pi ≤ ‖Complex.exp (Complex.I * (a : ℂ)) - 1‖ := by
  have ha' : |a / 2| ≤ Real.pi := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                                     linarith [Real.pi_pos]
  have hs : |a| / Real.pi ≤ Real.sin (|a| / 2) := by
    have h := Real.mul_le_sin (x := |a| / 2) (by positivity) (by linarith)
    convert h using 1
    ring
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), Real.abs_sin_eq_sin_abs_of_abs_le_pi ha',
    abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

theorem wave_neg_step_lower {p : Fin 2 → ℂ} {i : Fin 2} (hp : |(p i).re| ≤ Real.pi) :
    |(p i).re| / Real.pi ≤ ‖Bg.latticeWave p (-unitStep i) - 1‖ := by
  let z := Complex.exp (Complex.I * (-(p i).re : ℝ))
  let u := Bg.latticeWave p (-unitStep i)
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hu : u = (Real.exp (p i).im : ℂ) * z := by
    dsimp [u, z]
    rw [wave_neg_step, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hdist : ‖z - u‖ ≤ ‖u - 1‖ := by
    have h1 : ‖u‖ = Real.exp (p i).im := by
      rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one,
        abs_of_nonneg (Real.exp_pos _).le]
    calc
      _ = |‖u‖ - ‖(1 : ℂ)‖| := by
        rw [show z - u = (1 - (Real.exp (p i).im : ℂ)) * z by rw [hu, sub_mul, one_mul],
          norm_mul, hz, mul_one, h1, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ _ := abs_norm_sub_norm_le _ _
  have h := (norm_add_le (z - u) (u - 1)).trans (add_le_add hdist le_rfl)
  rw [sub_add_sub_cancel] at h
  have h2 := exp_i_real_sub_one_lower (a := -(p i).re) (by simpa only [abs_neg] using hp)
  change 2 * |-(p i).re| / Real.pi ≤ ‖z - 1‖ at h2
  rw [abs_neg, mul_div_assoc] at h2
  change |(p i).re| / Real.pi ≤ ‖u - 1‖
  linarith only [h, h2]

private theorem ordinary_weight_support {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    (x : Lattice) (hx : (ordinaryGrid φ L).weight x ≠ 0) :
    x ∈ (ordinaryGrid φ L).block ∧ latticeSize x ≤ 2 * (L : ℝ) := by
  have hi : (ordinaryGrid φ L).index x = 0 := by
    by_contra h
    exact hx (by simp [StepGrid.weight, StepGrid.rawWeight, h])
  have hx' := (ObsGrid.mem_block_iff_index (ordinaryGrid_isLawful φ hL) x).mpr hi
  have hblock := (ObsGrid.ordinary_mem_block φ hL x).mp hx'
  have hc (i : Fin 2) : |(x i : ℝ)| ≤ L := by
    rw [abs_of_nonneg (by exact_mod_cast (hblock i).1)]
    exact le_of_lt (by exact_mod_cast (hblock i).2)
  refine ⟨hx', ?_⟩
  rw [latticeSize, Fin.sum_univ_two, two_mul]
  exact add_le_add (hc 0) (hc 1)

private theorem blockAmplitude_bumpWave {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    (p : Fin 2 → ℂ) :
    Bg.blockAmplitude (ordinaryGrid φ L).block
      (fun x => (ordinaryGrid φ L).weight x) p = bumpWave (ordinaryGrid φ L).weight p := by
  rw [bumpWave, tsum_eq_sum (s := (ordinaryGrid φ L).block), Bg.blockAmplitude]
  · exact Finset.sum_coe_sort (ordinaryGrid φ L).block
      (fun x => ((ordinaryGrid φ L).weight x : ℂ) * Bg.latticeWave p x)
  · intro x hx
    have hz : (ordinaryGrid φ L).weight x = 0 := by
      by_contra hn
      exact hx (ordinary_weight_support hL x hn).1
    simp [hz]

private theorem component_max (q : Fin 2 → ℝ) : ∃ i, |q i| = ‖q‖ := by
  by_cases h : |q 0| ≤ |q 1|
  · use 1
    apply le_antisymm
    · exact norm_le_pi_norm q 1
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (q 1))).mpr
      intro j
      fin_cases j
      · exact h
      · exact le_rfl
  · use 0
    apply le_antisymm
    · exact norm_le_pi_norm q 0
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (q 0))).mpr
      intro j
      fin_cases j
      · exact le_rfl
      · exact le_of_not_ge h

private theorem ordinaryAmplitude_base {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {p : Fin 2 → ℂ}
    (hp : ∀ i, |(p i).im| ≤ (L : ℝ)⁻¹) :
    ‖Bg.blockAmplitude (ordinaryGrid φ L).block (fun x => (ordinaryGrid φ L).weight x) p‖ ≤
      Real.exp 2 := by
  let g := ordinaryGrid φ L
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have h (x : g.block) : ‖(g.weight x : ℂ) * Bg.latticeWave p x‖ ≤
      Real.exp 2 * g.weight x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (ObsEnergy.grid_weight_nonneg hg x), mul_comm (g.weight x)]
    by_cases hz : g.weight x = 0
    · rw [hz, mul_zero, mul_zero]
    · apply mul_le_mul_of_nonneg_right _ (ObsEnergy.grid_weight_nonneg hg x)
      refine (waveNormBound hp x).trans (Real.exp_le_exp.mpr ?_)
      rw [inv_mul_eq_div, div_le_iff₀ hL]
      exact (ordinary_weight_support hg.lawful.side_pos x hz).2
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans_eq
    (by rw [← Finset.mul_sum, ObsEnergy.grid_weight_sum hg, mul_one]))

theorem ordinaryAmplitude_decay (A : ℕ → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {φ : ℝ → ℝ} {L : ℕ},
      (ordinaryGrid φ L).IsRegular A → ∀ {p : Fin 2 → ℂ},
      (∀ i, |(p i).im| ≤ (L : ℝ)⁻¹) → (∀ i, |(p i).re| ≤ Real.pi) →
      ‖Bg.blockAmplitude (ordinaryGrid φ L).block (fun x => (ordinaryGrid φ L).weight x) p‖ ≤
        B / (1 + (L : ℝ) * ‖fun i => (p i).re‖) ^ 4 := by
  let K := Real.exp 6 * max 0 (A 4) * Real.pi ^ 4
  refine ⟨16 * max (Real.exp 2) K, by
    have := (Real.exp_pos 2).trans_le (le_max_left (Real.exp 2) K)
    positivity, ?_⟩
  intro φ L hg p hp hq
  let g := ordinaryGrid φ L
  let q (i : Fin 2) := (p i).re
  let s := (L : ℝ) * ‖q‖
  let Z := Bg.blockAmplitude g.block (fun x => g.weight x) p
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have hs : 0 ≤ s := mul_nonneg hL.le (norm_nonneg _)
  have hbase : ‖Z‖ ≤ Real.exp 2 := ordinaryAmplitude_base hg hp
  have hR (x : Lattice) (hx : 2 * (L : ℝ) < latticeSize x) : g.weight x = 0 := by
    by_contra hf
    exact hx.not_ge (ordinary_weight_support hg.lawful.side_pos x hf).2
  obtain ⟨i, hi⟩ := component_max q
  have hdiff (t : Finset Lattice) :
      (∑ x ∈ t, |latticeDiff (List.replicate 4 i) g.weight x|) ≤
        max 0 (A 4) / (L : ℝ) ^ 4 :=
    (by simpa [g, ordinaryGrid] using hg.diff_le (List.replicate 4 i) t :
      (∑ x ∈ t, |latticeDiff (List.replicate 4 i) g.weight x|) ≤ A 4 / (L : ℝ) ^ 4).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have h1 := bumpWaveDifferenceBound hR (inv_pos.mpr hL).le hp i 4 hdiff
  rw [← blockAmplitude_bumpWave (φ := φ) (L := L) hg.lawful.side_pos p] at h1
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hg.lawful.side_pos
  have ht : (L : ℝ)⁻¹ * (2 * L + 4) ≤ 6 := by
    rw [inv_mul_eq_div, div_le_iff₀ hL]
    linarith
  have hl := wave_neg_step_lower (hq i)
  change |q i| / Real.pi ≤ _ at hl
  rw [hi] at hl
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ‖q‖ / Real.pi) hl 4
  have hprod : (‖q‖ / Real.pi) ^ 4 * ‖Z‖ ≤ Real.exp 6 * (max 0 (A 4) / (L : ℝ) ^ 4) :=
    ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (by positivity))
  have hbig : s ^ 4 * ‖Z‖ ≤ K := by
    have h := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ((L : ℝ) * Real.pi) ^ 4)
    calc
      _ = ((‖q‖ / Real.pi) ^ 4 * ‖Z‖) * ((L : ℝ) * Real.pi) ^ 4 := by
        dsimp [s]
        field_simp
      _ ≤ _ := h
      _ = K := by dsimp [K]; field_simp
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < 1 + s) 4)).mpr
  by_cases hsmall : s ≤ 1
  · have hpow' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s)
      (show 1 + s ≤ 2 by linarith) 4
    calc
      _ ≤ Real.exp 2 * 2 ^ 4 := mul_le_mul hbase hpow' (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm (Real.exp 2), show (2 : ℝ) ^ 4 = 16 by norm_num]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · have hpow' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s)
      (show 1 + s ≤ 2 * s by linarith) 4
    calc
      _ ≤ ‖Z‖ * (2 * s) ^ 4 := mul_le_mul_of_nonneg_left hpow' (norm_nonneg _)
      _ = 16 * (s ^ 4 * ‖Z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbig.trans (le_max_right _ _)) (by norm_num)

private theorem ordinary_coord_eq (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (x : Lattice) (i : Fin 2) :
    (ordinaryGrid φ L).coord x i = ((x i : ℝ) - ((L : ℝ) - 1) / 2) / L := by
  let g := ordinaryGrid φ L
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : g.slope x i = (L : ℤ) * (2 * x i - ((L : ℤ) - 1)) := by
    obtain ⟨h₀, h₁⟩ := StepGrid.slope_apply g x
    fin_cases i
    · exact h₀.trans (by simp [g, ordinaryGrid])
    · exact h₁.trans (by simp [g, ordinaryGrid])
  rw [StepGrid.coord, hs]
  change (((L : ℤ) * (2 * x i - ((L : ℤ) - 1)) : ℤ) : ℝ) / (2 * (L : ℝ) ^ 2) = _
  push_cast
  field_simp

private theorem ordinaryWeight_centred {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {x : Lattice}
    (hx : (ordinaryGrid φ L).weight x ≠ 0) (i : Fin 2) :
    |(x i : ℝ) - ((L : ℝ) - 1) / 2| ≤ 0.14 * L := by
  let g := ordinaryGrid φ L
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have h : |g.coord x i| ≤ 0.14 := by
    by_contra! hc
    have hb := hg.bump.support _ hc
    apply hx
    change g.weight x = 0
    unfold StepGrid.weight StepGrid.rawWeight
    fin_cases i
    · change g.bump (g.coord x 0) = 0 at hb
      rw [hb, zero_mul]
      split_ifs <;> exact zero_div _
    · change g.bump (g.coord x 1) = 0 at hb
      rw [hb, mul_zero]
      split_ifs <;> exact zero_div _
  change |(ordinaryGrid φ L).coord x i| ≤ 0.14 at h
  rw [ordinary_coord_eq φ (L := L) hg.lawful.side_pos, abs_div, abs_of_pos hL] at h
  exact (div_le_iff₀ hL).mp h

theorem principalAmplitudeLower {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (q : Fin 2 → ℝ)
    (hq : ∀ i, (L : ℝ) * |q i| ≤ 4) :
    (1 / 4 : ℝ) ≤ ‖Bg.blockAmplitude (ordinaryGrid φ L).block
      (fun x => (ordinaryGrid φ L).weight x) (realMomentum q)‖ := by
  let g := ordinaryGrid φ L
  let c := (L - 1 : ℝ) / 2
  let e := Complex.exp (Complex.I * (-∑ i, q i * c : ℝ))
  have he : ‖e‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h0 := Complex.re_le_norm (e * Bg.blockAmplitude g.block (fun x => g.weight x)
    (realMomentum q))
  rw [norm_mul, he, one_mul] at h0
  refine (show _ ≤ _ from ?_).trans h0
  unfold Bg.blockAmplitude
  rw [Finset.mul_sum, Complex.re_sum]
  have hre (x : g.block) :
      (e * ((g.weight x : ℂ) * Bg.latticeWave (realMomentum q) x)).re =
        g.weight x * Real.cos (∑ i, q i * ((x.val i : ℝ) - c)) := by
    change (Complex.exp (Complex.I * (-∑ i, q i * c : ℝ)) *
      ((g.weight x : ℂ) * Bg.latticeWave (realMomentum q) x)).re = _
    rw [mul_left_comm, wave_real_phase, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    congr 2
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [hre]
  calc
    _ = ∑ x : g.block, g.weight x * (1 / 4) := by
      rw [← Finset.sum_mul, ObsEnergy.grid_weight_sum hg, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : g.weight x = 0
      · simp [hx]
      · apply mul_le_mul_of_nonneg_left _ (ObsEnergy.grid_weight_nonneg hg x)
        let s := ∑ i, q i * ((x.val i : ℝ) - c)
        have hs : |s| ≤ 28 / 25 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Fin.sum_univ_two, abs_mul, abs_mul]
          have hbound (i : Fin 2) : |q i| * |(x.val i : ℝ) - c| ≤ 0.14 * 4 := by
            calc
              _ ≤ |q i| * (0.14 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_left (ordinaryWeight_centred hg hx i) (abs_nonneg _)
              _ = 0.14 * ((L : ℝ) * |q i|) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hq i) (by norm_num)
          linarith only [hbound 0, hbound 1]
        have hs₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
        rw [sq_abs] at hs₂
        exact (show (1 / 4 : ℝ) ≤ 1 - s ^ 2 / 2 by linarith only [hs₂]).trans
          Real.one_sub_sq_div_two_le_cos

end SigmaModel.DriftSchur
