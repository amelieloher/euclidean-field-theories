module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.CenteredLattice
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.GreenFourier
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.MultiplierProfile

/-!
# Poisson translates for the torus Green differences

Nonzero translates yield the period error at L2578. Annuli below the
first nonzero torus momentum contribute only the plane coefficient.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg.GreenBounds

/-- Fourier sampling with the positive phase convention of the torus Green row. -/
@[expose] noncomputable def sampleGreen (s : ℕ) [NeZero s] (f : (Fin 2 → ℝ) → ℂ)
    (z : Lattice) : ℂ :=
  ((s : ℂ) * (s : ℂ))⁻¹ *
    ∑ k : Site s s, f (torusMomentum k) * latticeWave (fun i => (torusMomentum k i : ℂ)) z

private theorem wave_star_neg (p : Fin 2 → ℝ) (z : Lattice) :
    star (latticeWave (fun i => (p i : ℂ)) (-z)) = latticeWave (fun i => (p i : ℂ)) z := by
  simp only [latticeWave, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    map_sum, Complex.conj_ofReal, map_intCast, neg_mul, neg_neg]

private def negResidueEquiv (s : ℕ) [NeZero s] (x : Site s s) :
    {z : Lattice // reduceSite s s z = x} ≃ {z : Lattice // reduceSite s s z = -x} where
  toFun z := ⟨-z, by rw [map_neg, z.property]⟩
  invFun z := ⟨-z, by rw [map_neg, z.property, neg_neg]⟩
  left_inv z := Subtype.ext (neg_neg _)
  right_inv z := Subtype.ext (neg_neg _)

private theorem sampleGreen_eq_residue_sum (s : ℕ) [NeZero s] (x : Site s s)
    (f : (Fin 2 → ℝ) → ℂ) (hc : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (hs : Summable (fun z => ‖planeCoeff f z‖)) :
    sampleGreen s f (centeredSite x) =
      ∑' m : Lattice, planeCoeff f (-(centeredSite x + (s : ℤ) • m)) := by
  have hq : reduceSite s s (-centeredSite x) = -x := by rw [map_neg, reduce_centeredSite]
  have hw (k : Site s s) : star (rectWave k (-x)) =
      latticeWave (fun i => (torusMomentum k i : ℂ)) (centeredSite x) := by
    rw [← hq]
    have h := (TorusFourier.proof s s).1 k (-centeredSite x)
    change rectWave k (reduceSite s s (-centeredSite x)) = _ at h
    rw [h, wave_star_neg]
  unfold sampleGreen
  simp only [← hw]
  rw [(sample_eq_sum_coefficients f hc hp hs s s (-x)).2]
  let e := (centeredResidueEquiv s x).trans (negResidueEquiv s x)
  rw [← e.tsum_eq (fun y => planeCoeff f y.1)]
  apply tsum_congr
  intro m
  change planeCoeff f (-(centeredResidueEquiv s x m).1) = _
  rw [centeredResidueEquiv_apply_val]

private theorem latticeRadius_neg (z : Lattice) : latticeRadius (-z) = latticeRadius z := by
  rw [latticeRadius, show (fun i => ((-z) i : ℝ)) = -(fun i => (z i : ℝ)) by
    funext i; simp]
  rw [WithLp.toLp_neg, norm_neg]
  rfl

private theorem sample_alias_norm_le (s : ℕ) [NeZero s] (x : Site s s)
    (f : (Fin 2 → ℝ) → ℂ) (hc : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (hs : Summable (fun z => ‖planeCoeff f z‖)) :
    ‖sampleGreen s f (centeredSite x) - planeCoeff f (-centeredSite x)‖ ≤
      ∑' m : {m : Lattice // m ≠ 0}, ‖planeCoeff f (-(centeredSite x + (s : ℤ) • m.1))‖ := by
  let φ (m : Lattice) := planeCoeff f (-(centeredSite x + (s : ℤ) • m))
  have hφ : Summable (fun m => ‖φ m‖) := by
    apply hs.comp_injective
    intro m n hh
    have hmn := add_left_cancel (neg_injective hh)
    have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne s
    exact funext fun i => mul_left_cancel₀ hs' (congrFun hmn i)
  rw [sampleGreen_eq_residue_sum s x f hc hp hs]
  have hz : φ 0 = planeCoeff f (-centeredSite x) := by simp [φ]
  rw [← hz]
  change ‖(∑' m, φ m) - φ 0‖ ≤ _
  rw [← hφ.of_norm.sum_add_tsum_subtype_compl ({0} : Finset Lattice)]
  simp only [Finset.sum_singleton, add_sub_cancel_left]
  let e : {m : Lattice // m ≠ 0} ≃
      {m : Lattice // m ∉ ({0} : Finset Lattice)} :=
    Equiv.subtypeEquivRight (fun m => by simp)
  rw [← e.tsum_eq (fun m => φ m.1)]
  exact norm_tsum_le_tsum_norm (hφ.subtype (fun m : Lattice => m ≠ 0))

theorem sample_alias_bound (N : ℕ) (hN : 4 ≤ N) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ) [NeZero s], ∀ x : Site s s,
      ∀ a B : ℝ, 0 < a → 0 ≤ B → ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f →
      (∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) →
      Summable (fun z => ‖planeCoeff f z‖) →
      (∀ z, ‖planeCoeff f z‖ ≤ B / (1 + a * latticeRadius z) ^ N) →
      ‖sampleGreen s f (centeredSite x) - planeCoeff f (-centeredSite x)‖ ≤
        K * B / (a * s) ^ N := by
  let w (m : {m : Lattice // m ≠ 0}) := 1 / (1 + latticeRadius m.1) ^ N
  have hw : Summable w := (summable_inverse_radius hN).subtype _
  let K := (4 : ℝ) ^ N * (1 + ∑' m, w m)
  have hW : 0 ≤ ∑' m, w m := tsum_nonneg fun m => by
    have := latticeRadius_nonneg m.1
    positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro s _ x a B ha hB f hc hp hs hb
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  refine (sample_alias_norm_le s x f hc hp hs).trans ?_
  let c := 4 ^ N * B / (a * s) ^ N
  have h (m : {m : Lattice // m ≠ 0}) :
      ‖planeCoeff f (-(centeredSite x + (s : ℤ) • m.1))‖ ≤ c * w m := by
    have ht := latticeRadius_period_translate s x m.1 m.property
    have hR := latticeRadius_nonneg m.1
    refine (hb _).trans ?_
    dsimp [c, w]
    rw [div_mul_div_comm, mul_one, ← mul_pow, latticeRadius_neg, mul_comm (4 ^ N) B]
    have hh : a * s * (1 + latticeRadius m.1) / 4 ≤
        1 + a * latticeRadius (centeredSite x + (s : ℤ) • m.1) := by
      nlinarith only [mul_le_mul_of_nonneg_left ht ha.le]
    calc
      _ ≤ B / (a * s * (1 + latticeRadius m.1) / 4) ^ N :=
        div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ (by positivity) hh _)
      _ = _ := by rw [div_pow, div_div_eq_mul_div]
  have hinj : Function.Injective (fun m : {m : Lattice // m ≠ 0} =>
      -(centeredSite x + (s : ℤ) • m.1)) := by
    intro m n hh
    have hmn := add_left_cancel (neg_injective hh)
    have hs'' : (s : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne s
    exact Subtype.ext (funext fun i => mul_left_cancel₀ hs'' (congrFun hmn i))
  refine (Summable.tsum_le_tsum h (hs.comp_injective hinj) (hw.mul_left c)).trans ?_
  rw [tsum_mul_left]
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ c * (1 + ∑' m, w m) := by gcongr; linarith
    _ = _ := by dsimp [K, c]; ring

private theorem torusMomentum_centered (s : ℕ) (k : Site s s) (i : Fin 2) :
    torusMomentum k i = 2 * Real.pi * (centeredSite k i : ℝ) / (s : ℝ) := by
  fin_cases i <;> rfl

private theorem abs_torusMomentum_le_pi (s : ℕ) [NeZero s] (k : Site s s) (i : Fin 2) :
    |torusMomentum k i| ≤ Real.pi := by
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  rw [torusMomentum_centered, abs_div, abs_of_pos hs, abs_mul, abs_of_nonneg (by positivity),
    div_le_iff₀ hs]
  nlinarith only [mul_le_mul_of_nonneg_left (abs_centeredSite_coord s k i)
    (show 0 ≤ 2 * Real.pi by positivity)]

private theorem norm_torusMomentum_ge (s : ℕ) [NeZero s] (k : Site s s) (hk : k ≠ 0) :
    2 * Real.pi / (s : ℝ) ≤ ‖torusMomentum k‖ := by
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  obtain ⟨i, hi⟩ : ∃ i, centeredSite k i ≠ 0 := by
    by_contra! h
    exact hk (by rw [← reduce_centeredSite s k, show centeredSite k = 0 from funext h, map_zero])
  have hi' : (1 : ℝ) ≤ |(centeredSite k i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |centeredSite k i| from Int.one_le_abs hi)
  refine le_trans ?_ (norm_le_pi_norm (torusMomentum k) i)
  rw [Real.norm_eq_abs, torusMomentum_centered, abs_div, abs_of_pos hs, abs_mul,
    abs_of_nonneg (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hi' (show 0 ≤ 2 * Real.pi by positivity)
  exact div_le_div_of_nonneg_right (by simpa only [mul_one] using hm) hs.le

theorem sampleGreen_annulus_zero (us : List (Fin 2 × Bool)) (s : ℕ) [NeZero s] {a : ℝ}
    (ha : 0 < a) (has : a ≤ 1 / (s : ℝ)) (z : Lattice) :
    sampleGreen s (greenAnnulus us a) z = 0 := by
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hzero : torusMomentum (0 : Site s s) = 0 := by ext i; fin_cases i <;> simp [torusMomentum]
  have hz : latticeOmega (torusMomentum (0 : Site s s)) = 0 := by simp [hzero, latticeOmega]
  unfold sampleGreen
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  by_cases hk : k = 0
  · subst k
    simp [greenAnnulus, differenceMultiplier, hz]
  · have hsmall : 2 * a < 2 * Real.pi / (s : ℝ) := by
      apply (lt_div_iff₀ hs).mpr
      nlinarith only [(le_div_iff₀ hs).mp has, Real.pi_gt_three]
    rw [greenAnnulus_support us ha _ (abs_torusMomentum_le_pi s k)
      (hsmall.trans_le (norm_torusMomentum_ge s k hk)), zero_mul]

/-- The finite Fourier average commutes with the annular series. -/
theorem sampleGreen_decomposition (us : List (Fin 2 × Bool)) (s : ℕ) [NeZero s]
    (z : Lattice) :
    HasSum (fun j => sampleGreen s (greenAnnulus us (greenScale j)) z)
      (sampleGreen s (differenceMultiplier us) z - sampleGreen s (greenExterior us) z) := by
  let W (k : Site s s) := latticeWave (fun i => (torusMomentum k i : ℂ)) z
  have h (k : Site s s) := (hasSum_greenAnnulus us (torusMomentum k)).mul_right (W k)
  have hh := (hasSum_sum (s := (Finset.univ : Finset (Site s s))) (fun k _ => h k)).mul_left
    (((s : ℂ) * (s : ℂ))⁻¹)
  simpa only [W, sampleGreen, sub_mul, Finset.sum_sub_distrib, mul_sub] using hh

end SigmaModel.Bg.GreenBounds
