module

public import Phi44.Defs.S7.Reference
public import Mathlib.Topology.Basic
import Phi44.Proofs.S9.Flow.ReferenceGrid
import Phi44.Proofs.S9.Flow.ReferenceCutoff
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S7.Ref.ComplexFactor
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous mass and volume limits of covariance Fourier sums

A continuous momentum cutoff gives a Riemann sum. The cutoff error
is bounded by the singular nonzero-mode sum and the separate constant
mode in paper lines 2932–2934.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

private theorem omega_nonneg (q : Fin 4 → ℝ) : 0 ≤ omegaSymbol q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

private theorem omega_le (q : Fin 4 → ℝ) : omegaSymbol q ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
      linarith only [Real.neg_one_le_cos (q i)]
    _ = _ := by norm_num

private theorem omega_alias_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : omegaSymbol q ≤ (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) := by
  have hsin (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])
  have hcos (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    nlinarith only [h, Real.sin_sq_add_cos_sq (x / 2)]
  rw [omegaSymbol, omegaSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let p := aliasMomentum s q k i
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have he : (s : ℝ) * p = q i + (k i : ℕ) * (2 * Real.pi) := by
    dsimp only [p, aliasMomentum]
    field_simp
  have hc : Real.cos ((s : ℝ) * p) = Real.cos (q i) := by
    rw [he, Real.cos_add_nat_mul_two_pi]
  rw [← hc, hcos, hcos]
  have hh := hsin s (p / 2)
  rw [show (s : ℝ) * (p / 2) = ((s : ℝ) * p) / 2 by ring] at hh
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  change _ ≤ (s : ℝ) ^ 2 * (4 * Real.sin (p / 2) ^ 2)
  nlinarith only [hsq]

private noncomputable def rad (q : Fin 4 → ℝ) : ℝ :=
  ∑ i, min (q i) (2 * Real.pi - q i)

private theorem rad_continuous : Continuous rad :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).min (continuous_const.sub (continuous_apply i))

private theorem omega_pos_of_rad {q : Fin 4 → ℝ} (hq : 0 < rad q) : 0 < omegaSymbol q := by
  have hex : ∃ i : Fin 4, 0 < min (q i) (2 * Real.pi - q i) := by
    by_contra! h
    exact hq.not_ge (Finset.sum_nonpos fun i _ => h i)
  obtain ⟨i, hi⟩ := hex
  have h₁ := hi.trans_le (min_le_left _ _)
  have h₂ : q i < 2 * Real.pi := sub_pos.mp (hi.trans_le (min_le_right _ _))
  have hc : Real.cos (q i) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => h₁.ne' ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h₂).mp h
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
    (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
      (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ _))

private theorem rad_grid {N : ℕ} [NeZero N] (j : TorusSite N) :
    rad (torusMomentum j) = (2 * Real.pi / N) * torusDist1 j 0 := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let d := 2 * Real.pi / (N : ℝ)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdn : d * N = 2 * Real.pi := div_mul_cancel₀ _ hN.ne'
  unfold rad torusDist1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : torusMomentum j i = d * (j i).val := by
    unfold torusMomentum d
    ring
  change min (torusMomentum j i) (2 * Real.pi - torusMomentum j i) =
    d * (cdist (j i) 0 : ℝ)
  by_cases hz : j i = 0
  · rw [he, hz]
    simp only [cdist, sub_zero, ZMod.val_zero, min_self, Nat.cast_zero, mul_zero,
      min_eq_left (show 0 ≤ 2 * Real.pi by positivity)]
  · let : NeZero (j i) := ⟨hz⟩
    unfold cdist
    rw [sub_zero, zero_sub, ZMod.val_neg_of_ne_zero (j i), Nat.cast_min,
      Nat.cast_sub (ZMod.val_lt (j i)).le, he, ← hdn, ← mul_sub, ← mul_min_of_nonneg _ _ hd]

private noncomputable def cov (b m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  tau b m + ∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k

private noncomputable def cut (r : ℝ) (q : Fin 4 → ℝ) :=
  min 1 (max 0 ((rad q - r) / r))

private theorem cut_bounds (r : ℝ) (q : Fin 4 → ℝ) : 0 ≤ cut r q ∧ cut r q ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem cut_eq_one {r : ℝ} (hr : 0 < r) {q : Fin 4 → ℝ} (hq : 2 * r ≤ rad q) :
    cut r q = 1 :=
  min_eq_left (((le_div_iff₀ hr).2 (by linarith only [hq])).trans (le_max_right _ _))

private theorem aliasA_pos {s : ℕ} [NeZero s] {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    (h : 0 < t ∨ 0 < omegaSymbol q) : 0 < aliasA s ν t q k := by
  have hb : 0 < 1 - omegaSymbol (aliasMomentum s q k) / 64 := by
    linarith only [omega_le (aliasMomentum s q k)]
  unfold aliasA
  rcases h with hp | hp
  · exact add_pos_of_nonneg_of_pos (div_nonneg (by positivity [omega_nonneg (aliasMomentum s q k)]) hb.le) hp
  · have hω := hp.trans_le (omega_alias_lower q k)
    exact add_pos_of_pos_of_nonneg (div_pos (by rw [mul_assoc]; exact mul_pos hν hω) hb) ht

private theorem cov_continuousAt {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ)
    {p : ℝ × ℝ × (Fin 4 → ℝ)} (hν : 0 < p.1) (ht : 0 ≤ p.2.1)
    (h : 0 < p.2.1 ∨ 0 < omegaSymbol p.2.2) :
    ContinuousAt (fun v : ℝ × ℝ × (Fin 4 → ℝ) => cov b m v.1 v.2.1 v.2.2) p := by
  let s := b ^ m
  have hcont : Continuous (aliasFactor s) := by
    have hc := Complex.continuous_re.comp
      ((continuous_iff_continuousAt.mpr fun x => (complexAliasFactor_analytic s x).continuousAt).comp
        Complex.continuous_ofReal)
    convert hc using 1
    funext x
    simp only [Function.comp_apply, complexAliasFactor_ofReal s (hb.pow : Odd (b ^ m)), Complex.ofReal_re]
  unfold cov
  apply continuousAt_const.add
  apply tendsto_finsetSum
  intro k _
  have ha : Continuous (fun q => aliasF s q k) := by
    unfold aliasF
    exact continuous_finsetProd _ fun i _ => hcont.comp (by unfold aliasMomentum; fun_prop)
  have hD : Continuous (fun v : ℝ × ℝ × (Fin 4 → ℝ) => aliasA s v.1 v.2.1 v.2.2 k) := by
    have hω : Continuous (fun v : ℝ × ℝ × (Fin 4 → ℝ) => omegaSymbol (aliasMomentum s v.2.2 k)) := by
      unfold omegaSymbol aliasMomentum
      fun_prop
    unfold aliasA
    exact (((continuous_fst.mul continuous_const).mul hω).div
      (continuous_const.sub (hω.div_const _)) fun v => by
        change 1 - omegaSymbol (aliasMomentum s v.2.2 k) / 64 ≠ 0
        linarith only [omega_le (aliasMomentum s v.2.2 k)]).add (continuous_fst.comp continuous_snd)
  exact ((ha.comp (continuous_snd.comp continuous_snd)).continuousAt.pow 2).div hD.continuousAt
    (aliasA_pos hν ht _ _ h).ne'

private theorem cut_continuous (r : ℝ) : Continuous (cut r) :=
  continuous_const.min (continuous_const.max ((rad_continuous.sub continuous_const).div_const _))

private noncomputable def clamp (p : ℝ × ℝ × (Fin 4 → ℝ)) : ℝ × ℝ × (Fin 4 → ℝ) :=
  (max (1 / 4) p.1, max 0 p.2.1, p.2.2)

private theorem clamp_continuous : Continuous clamp :=
  (continuous_const.max continuous_fst).prodMk
    ((continuous_const.max (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

private noncomputable def cutoffFunction (b m : ℕ) (r : ℝ) (W : (Fin 4 → ℝ) → ℝ)
    (p : ℝ × ℝ) (q : Fin 4 → ℝ) :=
  W q * (cut r q * cov b m (max (1 / 4) p.1) (max 0 p.2) q)

private theorem cutoff_uncurry {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ)
    {r : ℝ} (hr : 0 < r) {W : (Fin 4 → ℝ) → ℝ} (hW : Continuous W) :
    Continuous (Function.uncurry (cutoffFunction b m r W)) := by
  let G (p : ℝ × ℝ × (Fin 4 → ℝ)) := cov b m p.1 p.2.1 p.2.2
  have hc : Continuous (fun p : ℝ × ℝ × (Fin 4 → ℝ) =>
      W p.2.2 * (cut r p.2.2 * G (clamp p))) := by
    refine (hW.comp (continuous_snd.comp continuous_snd)).mul
      (continuous_iff_continuousAt.mpr fun p => ?_)
    by_cases hp : rad p.2.2 < r
    · have hrad := (rad_continuous.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually
        (gt_mem_nhds hp)
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hrad] with u hu
      change rad u.2.2 < r at hu
      have hz : cut r u.2.2 = 0 := by
        unfold cut
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.le) hr.le), min_eq_right zero_le_one]
      rw [hz, zero_mul]
    · have hi := omega_pos_of_rad (hr.trans_le (le_of_not_gt hp))
      have hG : ContinuousAt G (clamp p) := cov_continuousAt hb m
        ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _)) (le_max_left _ _) (Or.inr hi)
      have hh : ContinuousAt (G ∘ clamp) p := hG.comp (clamp_continuous.continuousAt (x := p))
      exact ((cut_continuous r).comp (continuous_snd.comp continuous_snd)).continuousAt.mul hh
  exact hc.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

private theorem uniform_from_joint {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    {U : P → E → ℝ} (hU : Continuous (Function.uncurry U)) {Q : Set E} (hQ : IsCompact Q)
    {u : ℕ → P} {p : P} (hu : Tendsto u atTop (𝓝 p)) :
    TendstoUniformlyOn (fun n => U (u n)) (U p) atTop Q := by
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  have hc (v : P) : Continuous (U v) := hU.comp (continuous_const.prodMk continuous_id)
  let R (v : P) : C(Q, ℝ) := ⟨fun q => U v q, (hc v).comp continuous_subtype_val⟩
  have hR : Continuous R :=
    ContinuousMap.continuous_of_continuous_uncurry R (hU.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have ht : Tendsto (fun n => R (u n)) atTop (𝓝 (R p)) := hR.continuousAt.tendsto.comp hu
  exact ((hc p).continuousOn.tendsto_domRestrict_iff_tendstoUniformlyOn
    (fun n => (hc (u n)).continuousOn)).mp ht

private theorem cutoff_grid_limit {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, 1 / 2 ≤ ν n) (ht : ∀ n, 0 ≤ t n)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (htlim : Tendsto t atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) {W : (Fin 4 → ℝ) → ℝ} (hW : Continuous W) :
    ∃ l : ℝ, Tendsto (fun n => (∑ j : TorusSite (N n),
      W (torusMomentum j) * (cut r (torusMomentum j) * cov b m (ν n) (t n) (torusMomentum j))) /
        (N n : ℝ) ^ 4) atTop (𝓝 l) := by
  let U := cutoffFunction b m r W
  have hU : Continuous (Function.uncurry U) := cutoff_uncurry hb m hr hW
  let u (n : ℕ) := (ν n, t n)
  let L : ℝ × ℝ := (ν₀, 0)
  have hu : Tendsto u atTop (𝓝 L) := hνlim.prodMk_nhds htlim
  have hfc : Continuous (U L) := hU.comp (continuous_const.prodMk continuous_id)
  have hfuc := uniform_from_joint hU (isCompact_Icc (a := (0 : Fin 4 → ℝ))
    (b := fun _ => 2 * Real.pi)) hu
  have hl := criticalFlow_varying_grid_limit hN hfc.continuousOn hfuc
  refine ⟨_, hl.congr fun n => ?_⟩
  simp only [U, cutoffFunction, u, max_eq_right ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (hν n)),
    max_eq_right (ht n)]

private theorem omega_grid_pos {N : ℕ} [NeZero N] {j : TorusSite N} (hj : j ≠ 0) :
    0 < omegaSymbol (torusMomentum j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  have hv : 0 < (j i).val := Nat.pos_of_ne_zero (fun h => hi ((ZMod.val_eq_zero (j i)).mp h))
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hlo : 0 < torusMomentum j i := div_pos
    (mul_pos (by positivity) (Nat.cast_pos.mpr hv)) hN
  have hhi : torusMomentum j i < 2 * Real.pi := (div_lt_iff₀ hN).2
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt _)) (by positivity))
  have hm (k : Fin 4) : 0 ≤ min (torusMomentum j k) (2 * Real.pi - torusMomentum j k) := by
    have h := criticalFlow_momentum_mem_cube j
    exact le_min (h.1 k) (sub_nonneg.mpr (h.2 k))
  apply omega_pos_of_rad
  exact (lt_min hlo (sub_pos.mpr hhi)).trans_le
    (Finset.single_le_sum (f := fun k => min (torusMomentum j k) (2 * Real.pi - torusMomentum j k))
      (fun k _ => hm k) (Finset.mem_univ _))

private theorem cutoff_error {b m N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b)
    {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) {W : (Fin 4 → ℝ) → ℝ} (hW : ∀ q, |W q| ≤ 1) :
    |(∑ j : TorusSite N, W (torusMomentum j) * cov b m ν t (torusMomentum j)) / (N : ℝ) ^ 4 -
      (∑ j : TorusSite N, W (torusMomentum j) * (cut r (torusMomentum j) * cov b m ν t (torusMomentum j))) /
        (N : ℝ) ^ 4| ≤
      36 * ((N : ℝ) ^ 4 * t)⁻¹ + 36864 * (r / Real.pi + (N : ℝ)⁻¹) ^ 2 := by
  classical
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let R := ⌊(N : ℝ) * (r / Real.pi)⌋₊
  let S := Finset.univ.filter (fun j : TorusSite N => j ≠ 0 ∧ torusDist1 j 0 ≤ R)
  let q := torusMomentum (N := N)
  let D (j : TorusSite N) := W (q j) * cov b m ν t (q j) -
    W (q j) * (cut r (q j) * cov b m ν t (q j))
  have hcov (j : TorusSite N) := refCov_symbol_bounds gaussianReferencePlaneWave torusFourier hb ho m hν ht j
  have hcov0 (j : TorusSite N) : 0 ≤ cov b m ν t (q j) :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3072) (add_nonneg (omega_nonneg _) ht.1.le)).trans
      (hcov j).1
  have hD (j : TorusSite N) : |D j| ≤ cov b m ν t (q j) := by
    rw [show D j = W (q j) * ((1 - cut r (q j)) * cov b m ν t (q j)) by unfold D; ring]
    rw [abs_mul, abs_mul, abs_of_nonneg (hcov0 j), abs_of_nonneg (sub_nonneg.mpr (cut_bounds r (q j)).2)]
    have hc : 0 ≤ 1 - cut r (q j) := sub_nonneg.mpr (cut_bounds r (q j)).2
    exact (mul_le_mul_of_nonneg_right (hW _) (mul_nonneg hc (hcov0 j))).trans
      (by rw [one_mul]; exact mul_le_of_le_one_left (hcov0 j) (sub_le_self _ (cut_bounds r (q j)).1))
  have hD0 : |D 0| ≤ 36 / t := (hD 0).trans ((hcov 0).2.trans
    (div_le_div_of_nonneg_left (by norm_num) ht.1 (le_add_of_nonneg_left (omega_nonneg _))))
  have hDaway (j : TorusSite N) (hj : j ∉ insert 0 S) : D j = 0 := by
    have hd : ¬ torusDist1 j 0 ≤ R := by
      intro hd
      exact hj (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun he => hj (he ▸ Finset.mem_insert_self 0 S), hd⟩))
    have hx : (N : ℝ) * (r / Real.pi) < (torusDist1 j 0 : ℝ) :=
      lt_of_not_ge fun hx => hd ((Nat.le_floor_iff (by positivity)).2 hx)
    have hrad : 2 * r ≤ rad (q j) := by
      rw [rad_grid]
      apply le_of_lt
      have hh := mul_lt_mul_of_pos_left hx (show 0 < 2 * Real.pi / (N : ℝ) by positivity)
      rwa [show 2 * Real.pi / (N : ℝ) * (N * (r / Real.pi)) = 2 * r by
        field_simp [Real.pi_ne_zero, hN.ne']] at hh
    simp only [D, cut_eq_one hr hrad, one_mul, sub_self]
  have hDS (j : TorusSite N) (hj : j ∈ S) : |D j| ≤ 36 * (omegaSymbol (q j))⁻¹ := by
    have hp := omega_grid_pos (Finset.mem_filter.mp hj).2.1
    rw [← div_eq_mul_inv]
    exact (hD j).trans ((hcov j).2.trans (div_le_div_of_nonneg_left (by norm_num)
      hp (le_add_of_nonneg_right ht.1.le)))
  have hS0 : (0 : TorusSite N) ∉ S := by simp [S]
  have hsum : ∑ j : TorusSite N, |D j| ≤ 36 / t + 36 * ∑ j ∈ S, (omegaSymbol (q j))⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert 0 S)) (fun j _ hj => by rw [hDaway j hj, abs_zero]),
      Finset.sum_insert hS0, Finset.mul_sum]
    exact add_le_add hD0 (Finset.sum_le_sum hDS)
  have hR : ((R : ℝ) + 1) / N ≤ r / Real.pi + (N : ℝ)⁻¹ := by
    rw [add_div, one_div, add_le_add_iff_right, div_le_iff₀ hN, mul_comm (r / Real.pi)]
    exact Nat.floor_le (by positivity)
  have hsmall := (criticalFlow_smallMomentum (N := N) R).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 2) (by norm_num : 0 ≤ (1024 : ℝ)))
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 4)]
  change |∑ j : TorusSite N, D j| / (N : ℝ) ^ 4 ≤ _
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) (by positivity)).trans ?_
  rw [add_div, mul_div_assoc, div_div, mul_comm t, div_eq_mul_inv (36 : ℝ)]
  have hh := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 36)
  have h36 : (36 : ℝ) * 1024 = 36864 := by norm_num
  rw [← mul_assoc, h36] at hh
  exact add_le_add_right hh _

/-- Tested covariance Fourier sums at fixed level converge in the
simultaneous volume and mass limit if the constant mode tends to zero.
The frequency test can be the phase giving an individual matrix entry. -/
public theorem criticalFlow_covarianceGrid_limit {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Icc (1 / 2 : ℝ) 2)
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (htlim : Tendsto t atTop (𝓝 0))
    (hZero : Tendsto (fun n => ((N n : ℝ) ^ 4 * t n)⁻¹) atTop (𝓝 0))
    {W : (Fin 4 → ℝ) → ℝ} (hW : Continuous W) (hW1 : ∀ q, |W q| ≤ 1) :
    ∃ l : ℝ, Tendsto (fun n => (∑ j : TorusSite (N n), W (torusMomentum j) *
      (tau b m + ∑ k : Fin 4 → Fin (b ^ m),
        aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) (ν n) (t n) (torusMomentum j) k)) /
          (N n : ℝ) ^ 4) atTop (𝓝 l) := by
  change ∃ l : ℝ, Tendsto (fun n => (∑ j : TorusSite (N n),
    W (torusMomentum j) * cov b m (ν n) (t n) (torusMomentum j)) / (N n : ℝ) ^ 4) atTop (𝓝 l)
  apply criticalFlow_limit_of_cutoffs
  intro ε hε
  let r := Real.pi * Real.sqrt (ε / 73728)
  have hr : 0 < r := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨l, hl⟩ := cutoff_grid_limit ho m hN (fun n => (hν n).1)
    (fun n => (ht n).1.le) hνlim htlim hr hW
  refine ⟨_, l, hl, ?_⟩
  have hInv : Tendsto (fun n => (N n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hN
  have hlim := (hZero.const_mul (36 : ℝ)).add (((hInv.const_add (r / Real.pi)).pow 2).const_mul (36864 : ℝ))
  have he : 36 * (0 : ℝ) + 36864 * (r / Real.pi + 0) ^ 2 = ε / 2 := by
    simp only [mul_zero, zero_add, add_zero, r, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      Real.sq_sqrt (show 0 ≤ ε / 73728 by positivity)]
    ring
  rw [he] at hlim
  filter_upwards [hlim.eventually_lt_const (half_lt_self hε)] with n hn
  rw [Real.dist_eq]
  exact (cutoff_error hb ho (hν n) (ht n) hr hW1).trans_lt hn

end Phi44.Proofs
