module

public import SigmaModel.Statements.Spin.Harmonic
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Spin.Linear.Graph
import SigmaModel.Proofs.Spin.Linear.Window
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SpinValue.Stmt

The deterministic graph-chart estimate of L3395–L3404, with the extended seminorm.
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace SigmaModel

open SpinValuePath

private theorem size_ne_top {n : ℕ} {S : Finset Lattice} (o' : S) (b J : ℝ)
    (q : Config S n) : spinSize o' b J q ≠ ⊤ := by
  let w (y : {y : S // y ≠ o'}) : ℝ :=
    ‖(q y.1 : Amb n) - q o'‖ / (J * spinNoise b * euclNorm (y.1.1 - o'.1) ^ 2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range w
  have hle : (⨆ y, ENNReal.ofReal (w y)) ≤ ENNReal.ofReal M :=
    iSup_le fun y => ENNReal.ofReal_le_ofReal (hM (Set.mem_range_self y))
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩

private theorem one_le_size {n : ℕ} {S : Finset Lattice} (o' : S) (b J : ℝ)
    (q : Config S n) : 1 ≤ spinSize o' b J q := by
  unfold spinSize
  exact le_add_of_nonneg_right bot_le

private theorem size_mono {n : ℕ} {S : Finset Lattice} (o' : S) {b J : ℝ}
    (hg : 0 ≤ spinNoise b) (hJ : 0 ≤ J) {q q' : Config S n}
    (hch : ∀ y : S, ‖(q' y : Amb n) - q' o'‖ ≤ ‖(q y : Amb n) - q o'‖) :
    spinSize o' b J q' ≤ spinSize o' b J q := by
  unfold spinSize
  gcongr with y
  exact hch y.1

private theorem norm_le_size {n : ℕ} {S : Finset Lattice} (o' : S) {b J : ℝ}
    (hg : 0 < spinNoise b) (hJ : 0 < J) (q : Config S n) (y : S) :
    ‖(q y : Amb n) - q o'‖ ≤
      (spinSize o' b J q).toReal * (J * spinNoise b * euclNorm (y.1 - o'.1) ^ 2) := by
  by_cases hy : y = o'
  · subst y
    simp [euclNorm]
  have hpos : 0 < euclNorm (y.1 - o'.1) := by
    have hx : y.1 ≠ o'.1 := fun h => hy (Subtype.ext h)
    have : ∃ i, y.1 i ≠ o'.1 i := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := this
    refine (abs_pos.mpr ?_).trans_le (ObsTorus.coord_abs_le (y.1 - o'.1) i)
    rw [Int.cast_ne_zero, Pi.sub_apply]
    exact sub_ne_zero.mpr hi
  let w := ‖(q y : Amb n) - q o'‖ / (J * spinNoise b * euclNorm (y.1 - o'.1) ^ 2)
  let terms (x : {x : S // x ≠ o'}) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(q x.1 : Amb n) - q o'‖ /
      (J * spinNoise b * euclNorm (x.1.1 - o'.1) ^ 2))
  have hle' : ENNReal.ofReal w ≤ ⨆ x, terms x := le_iSup terms ⟨y, hy⟩
  have hle : ENNReal.ofReal w ≤ spinSize o' b J q :=
    hle'.trans (show (⨆ x, terms x) ≤ 1 + ⨆ x, terms x from le_add_of_nonneg_left bot_le)
  have hw := ENNReal.toReal_mono (size_ne_top o' b J q) hle
  rw [ENNReal.toReal_ofReal (by dsimp [w]; positivity)] at hw
  exact (div_le_iff₀ (by positivity)).mp hw

private theorem seminorm_bound {n : ℕ} {S : Finset Lattice} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o' : S) {b J : ℝ} (m : ℕ)
    (F : (S → Amb n) → E) (q : Config S n) (hq : spinGood b 3 q)
    {u : S → Amb n} (hu : SpinVelocity o' b q u) (hfin : spinSemi o' b J m F ≠ ⊤) :
    ‖fderiv ℝ F (Bg.ambientConfig q) u‖ ≤
      (spinSize o' b J q).toReal ^ m * (spinSemi o' b J m F).toReal := by
  have hle :
      ENNReal.ofReal ‖fderiv ℝ F (Bg.ambientConfig q) u‖ / spinSize o' b J q ^ m ≤
        spinSemi o' b J m F := by
    unfold spinSemi
    exact le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le u (le_iSup_of_le hu le_rfl)))
  have hsize := size_ne_top o' b J q
  have hz : spinSize o' b J q ≠ 0 := (zero_lt_one.trans_le (one_le_size o' b J q)).ne'
  have hpow : spinSize o' b J q ^ m ≠ ⊤ := ENNReal.pow_ne_top hsize
  apply (ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ hz)) (Or.inl hpow)).mp at hle
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hpow) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _),
    mul_comm] using ht

private theorem scaled_deriv_bound {n : ℕ} {S : Finset Lattice} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o' : S) {b J A : ℝ} (m : ℕ)
    (hJ : 0 < J) (hA : 0 < A) (F : (S → Amb n) → E)
    (hfin : spinSemi o' b J m F ≠ ⊤) (q : Config S n) (hq : spinGood b 3 q)
    (hsize : (spinSize o' b J q).toReal ≤ A) (u : S → Amb n)
    (htan : ∀ y, inner ℝ (q y : Amb n) (u y) = 0)
    (hvel : ∀ y, ‖u y‖ ≤ (2 * J * A) * (spinNoise b * euclNorm (y.1 - o'.1) ^ 2)) :
    ‖fderiv ℝ F (Bg.ambientConfig q) u‖ ≤ 2 * J * A ^ (m + 1) *
      (spinSemi o' b J m F).toReal := by
  let L := 2 * J * A
  have hL : 0 < L := by dsimp [L]; positivity
  have hu : SpinVelocity o' b q (L⁻¹ • u) := by
    intro y
    change inner ℝ (q y : Amb n) (L⁻¹ • u y) = 0 ∧
      ‖L⁻¹ • u y‖ ≤ spinNoise b * euclNorm (y.1 - o'.1) ^ 2
    refine ⟨by rw [real_inner_smul_right, htan, mul_zero], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← div_eq_inv_mul]
    rw [div_le_iff₀ hL, mul_comm _ L]
    exact hvel y
  have hderiv := seminorm_bound o' m F q hq hu hfin
  have he : L • (L⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  calc
    _ = L * ‖fderiv ℝ F (Bg.ambientConfig q) (L⁻¹ • u)‖ := by
      conv_lhs => rw [← he, map_smul, norm_smul, Real.norm_of_nonneg hL.le]
    _ ≤ L * (A ^ m * (spinSemi o' b J m F).toReal) :=
      mul_le_mul_of_nonneg_left (hderiv.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hsize _) ENNReal.toReal_nonneg)) hL.le
    _ = _ := by rw [pow_succ]; dsimp [L]; ring

private theorem graph_value {n : ℕ} {S : Finset Lattice} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o' : S) {b J : ℝ} (m : ℕ)
    (hg : 0 < spinNoise b) (hJ : 0 < J) (F : (S → Amb n) → E)
    (hF : SpinTestNear b F) (hzero : ∀ e : Sph n, F (fun _ => e) = 0)
    (q : Config S n) (hq : spinGood b 3 q)
    (hcap : ∀ y : S, ‖(q y : Amb n) - q o'‖ ≤ 1 / 2) :
    ENNReal.ofReal ‖F (Bg.ambientConfig q)‖ ≤
      ENNReal.ofReal (2 * J) * spinSize o' b J q ^ (m + 1) * spinSemi o' b J m F := by
  by_cases htop : spinSemi o' b J m F = ⊤
  · have hpos : 0 < spinSize o' b J q := zero_lt_one.trans_le (one_le_size o' b J q)
    rw [htop, ENNReal.mul_top (mul_ne_zero
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' (pow_ne_zero _ hpos.ne'))]
    exact le_top
  let e := q o'
  let z (y : S) := Bg.spinProj (e : Amb n) (q y : Amb n)
  let p (t : ℝ) (y : S) := ray (e : Amb n) (z y) t
  let u (t : ℝ) (y : S) := velocity (e : Amb n) (z y) t
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hproj (y : S) := project_cap e (q y) (hcap y)
  have hz (y : S) : ‖z y‖ ≤ 1 / 2 := (hproj y).2.1.trans (hcap y)
  have hp₁ : p 1 = Bg.ambientConfig q := funext fun y => (hproj y).2.2
  have hp₀ : p 0 = fun _ => (e : Amb n) := funext fun y => ray_zero _ _
  let qt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Config S n :=
    fun y => ⟨p t y, mem_sphere_zero_iff_norm.mpr (norm_ray he (hproj y).1 (hz y) ht)⟩
  have hch (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : S) :
      ‖(qt t ht y : Amb n) - qt t ht x‖ ≤ ‖(q y : Amb n) - q x‖ := by
    change ‖p t y - p t x‖ ≤ ‖Bg.ambientConfig q y - Bg.ambientConfig q x‖
    rw [← hp₁]
    exact ray_contract he (hproj y).1 (hproj x).1 (hz y) (hz x) ht
  have hgood (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : spinGood b 3 (qt t ht) :=
    fun edge hmem => (hch t ht edge.1 edge.2).trans (hq edge hmem)
  let A := (spinSize o' b J q).toReal
  have hA : 0 < A :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_size o' b J q)).ne' (size_ne_top o' b J q)
  let D := 2 * J * A ^ (m + 1) * (spinSemi o' b J m F).toReal
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => F (p s)) (fderiv ℝ F (p t) (u t)) t := by
    obtain ⟨U, hU, hFU, hmem⟩ := hF
    have hpt : p t ∈ U := hmem _ (hgood t ht)
    have hFp := (hFU.contDiffAt (hU.mem_nhds hpt)).differentiableAt one_ne_zero
    exact hFp.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun y => hasDerivAt_ray (hz y) ht)
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℝ F (p t) (u t)‖ ≤ D := by
    have hsize := ENNReal.toReal_mono (size_ne_top o' b J q)
      (size_mono o' hg.le hJ.le (fun y => hch t ht o' y))
    refine scaled_deriv_bound o' m hJ hA F htop (qt t ht) (hgood t ht) hsize (u t)
      (fun y => velocity_tangent he (hproj y).1 (hz y) ht) ?_
    intro y
    calc
      _ ≤ 2 * ‖z y‖ := velocity_le he (hz y) ht
      _ ≤ 2 * ‖(q y : Amb n) - q o'‖ := mul_le_mul_of_nonneg_left (hproj y).2.1 (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (norm_le_size o' hg hJ q y) (by norm_num)).trans_eq
        (by dsimp [A]; ring)
  have hb : ‖F (p 1) - F (p 0)‖ ≤ D :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => hv t ⟨ht.1, ht.2.le⟩)
  rw [hp₁, hp₀, hzero e, sub_zero] at hb
  refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
  dsimp only [D, A]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top (size_ne_top o' b J q)),
    ENNReal.ofReal_toReal htop]

theorem SpinValue.proof : SpinValue.Stmt := by
  intro m J hJ
  obtain ⟨b₀, hb₀, hsmall⟩ :=
    SpinLinearBounds.eventual_noise_log_pow_small 12 (by norm_num : (0 : ℝ) < 1 / 48)
  have hJ' : 0 < J := zero_lt_one.trans_le hJ
  refine ⟨2 * J, b₀, by positivity, hb₀, ?_⟩
  intro n b hb o S o' ho E _ _ F hF hzero q hq
  obtain ⟨hlog, hnoise⟩ := hsmall b hb
  have hg : 0 < spinNoise b := by
    unfold spinNoise
    exact inv_pos.mpr (Real.sqrt_pos_of_pos (zero_lt_one.trans (hb₀.trans_le hb)))
  refine graph_value o' m hg hJ' F hF hzero q hq fun y => ?_
  have hr := SpinLinearBounds.radius_le_of_log_ge_one hlog
  have hdist := (SpinLinearBounds.window_distance y).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ ≤ 6 * spinNoise b * Real.log b ^ 2 * euclNorm (y.1 - o) :=
      SpinLinearBounds.chord_from_centre o' ho q hq y
    _ ≤ 6 * spinNoise b * Real.log b ^ 2 * (2 * (2 * Real.log b ^ 10)) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = 24 * (spinNoise b * Real.log b ^ 12) := by ring
    _ ≤ _ := by linarith

end SigmaModel
