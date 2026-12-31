module

public import Phi44.Statements.S1314.InfVol
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Torus momentum approximation for Lemma 13.7

The grid approximations approach each coordinate from smaller absolute values.
This preserves the closed wavelength condition at paper line 4709.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.InfBounds

private noncomputable def inward (N : ℕ) (x : ℝ) : ℤ :=
  ⌊((N : ℝ) - 2) * x / (2 * Real.pi)⌋

private theorem inward_bounds {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : 0 ≤ x) (hπ : x ≤ Real.pi) :
    0 ≤ (inward N x : ℝ) ∧ (inward N x : ℝ) * 2 ≤ (N : ℝ) - 2 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : 0 < 2 * Real.pi := by positivity
  unfold inward
  constructor
  · exact_mod_cast (Int.floor_nonneg.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hn) hx) hpi.le))
  · have h₁ := Int.floor_le (((N : ℝ) - 2) * x / (2 * Real.pi))
    have h₂ : ((N : ℝ) - 2) * x / (2 * Real.pi) ≤ ((N : ℝ) - 2) / 2 := by
      apply (div_le_iff₀ hpi).mpr
      calc
        ((N : ℝ) - 2) * x ≤ ((N : ℝ) - 2) * Real.pi :=
          mul_le_mul_of_nonneg_left hπ (sub_nonneg.mpr hn)
        _ = _ := by ring
    linarith only [h₁, h₂]

private noncomputable def signedInward (N : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then inward N |x| else -inward N |x|

private theorem valMinAbs_signedInward {N : ℕ} [NeZero N] (hN : 2 ≤ N) {x : ℝ}
    (hx : |x| ≤ Real.pi) :
    ((signedInward N x : ℤ) : ZMod N).valMinAbs = signedInward N x := by
  obtain ⟨hl, hu⟩ := inward_bounds hN (abs_nonneg x) hx
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
  · change -(N : ℤ) < signedInward N x * 2
    exact_mod_cast (show -(N : ℝ) < (signedInward N x : ℝ) * 2 by
      have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
      unfold signedInward
      split_ifs <;> push_cast <;> linarith only [hl, hu, hn])
  · change signedInward N x * 2 ≤ (N : ℤ)
    exact_mod_cast (show (signedInward N x : ℝ) * 2 ≤ (N : ℝ) by
      have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
      unfold signedInward
      split_ifs <;> push_cast <;> linarith only [hl, hu, hn])

private noncomputable def inwardReal (N : ℕ) (x : ℝ) : ℝ :=
  2 * Real.pi * (inward N x : ℝ) / N

private theorem inwardReal_bounds {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : 0 ≤ x) :
    0 ≤ inwardReal N x ∧ inwardReal N x ≤ x ∧
      x - inwardReal N x ≤ (2 * x + 2 * Real.pi) / N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  let z := ((N : ℝ) - 2) * x / (2 * Real.pi)
  have hlo : (0 : ℤ) ≤ ⌊z⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hn) hx) hpi.le)
  have hle : (⌊z⌋ : ℝ) * (2 * Real.pi) ≤ ((N : ℝ) - 2) * x :=
    (le_div_iff₀ hpi).mp (Int.floor_le z)
  have hlt : ((N : ℝ) - 2) * x < ((⌊z⌋ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one z)
  change 0 ≤ 2 * Real.pi * (⌊z⌋ : ℝ) / N ∧ _ ∧ _
  refine ⟨div_nonneg (mul_nonneg hpi.le (by exact_mod_cast hlo)) hpos.le, ?_, ?_⟩
  · unfold inwardReal
    change 2 * Real.pi * (⌊z⌋ : ℝ) / N ≤ x
    exact (div_le_iff₀ hpos).mpr (by linarith only [hle, hx])
  · unfold inwardReal
    change x - 2 * Real.pi * (⌊z⌋ : ℝ) / N ≤ (2 * x + 2 * Real.pi) / N
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith only [hlt]

private theorem side_tendsto (D : TunedSetup) (hb : 2 ≤ D.b) :
    Tendsto (fun M => (D.side M : ℝ)) atTop atTop := by
  have hb' : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  have hQ : (0 : ℝ) < D.Q := by exact_mod_cast D.Q_pos
  simpa only [TunedSetup.side, levelSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow] using
    (tendsto_pow_atTop_atTop_of_one_lt hb').const_mul_atTop hQ

private theorem inwardReal_tendsto (D : TunedSetup) (hb : 2 ≤ D.b) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun M => inwardReal (D.side M) x) atTop (𝓝 x) := by
  have hside := side_tendsto D hb
  have hlarge : ∀ᶠ M in atTop, 2 ≤ D.side M := by
    filter_upwards [hside.eventually_ge_atTop (2 : ℝ)] with M hM
    exact_mod_cast hM
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun M => (2 * x + 2 * Real.pi) / (D.side M : ℝ))
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [hlarge] with M hM
    obtain ⟨_, hle, herr⟩ := inwardReal_bounds hM hx
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · exact tendsto_const_nhds.div_atTop hside

/-- Grid momenta converging in the closed Brillouin zone and preserving the wavelength bound. -/
public theorem momentum_approximation (D : TunedSetup) (hb : 2 ≤ D.b) {p : Fin 4 → ℝ}
    (hp : p ∈ brillouinZone) :
    ∃ ks : ∀ M, TorusSite (D.side M),
      Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p) ∧
      ∀ᶠ M in atTop, latticeSymbol (torusMomentumBZ (ks M)) ≤ latticeSymbol p := by
  let ks (M : ℕ) : TorusSite (D.side M) := fun j => (signedInward (D.side M) (p j) : ℤ)
  have hlarge : ∀ᶠ M in atTop, 2 ≤ D.side M := by
    filter_upwards [(side_tendsto D hb).eventually_ge_atTop (2 : ℝ)] with M hM
    exact_mod_cast hM
  have hpπ (j : Fin 4) : |p j| ≤ Real.pi := abs_le.mpr ⟨hp.1 j, hp.2 j⟩
  have hpoint {M : ℕ} (hM : 2 ≤ D.side M) (j : Fin 4) :
      torusMomentumBZ (ks M) j =
        if 0 ≤ p j then inwardReal (D.side M) |p j| else -inwardReal (D.side M) |p j| := by
    unfold torusMomentumBZ
    change 2 * Real.pi * (((signedInward (D.side M) (p j) : ℤ) : ZMod (D.side M)).valMinAbs : ℝ) /
      (D.side M : ℝ) = _
    rw [valMinAbs_signedInward hM (hpπ j)]
    unfold signedInward inwardReal
    split_ifs
    · rfl
    · push_cast
      ring
  refine ⟨ks, tendsto_pi_nhds.mpr fun j => ?_, ?_⟩
  · have h := inwardReal_tendsto D hb (abs_nonneg (p j))
    refine Tendsto.congr' (hlarge.mono fun M hM => (hpoint hM j).symm) ?_
    by_cases hj : 0 ≤ p j
    · simpa only [ite_eq_left hj, abs_of_nonneg hj] using h
    · simpa only [ite_eq_right hj, abs_of_neg (lt_of_not_ge hj), neg_neg] using h.neg
  · filter_upwards [hlarge] with M hM
    unfold latticeSymbol
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun j _ => sub_le_sub_left ?_ 1
    rw [← Real.cos_abs (p j), ← Real.cos_abs (torusMomentumBZ (ks M) j)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hpπ j)
    obtain ⟨h₀, h₁, _⟩ := inwardReal_bounds hM (abs_nonneg (p j))
    rw [hpoint hM j]
    split_ifs
    · simpa only [abs_of_nonneg h₀] using h₁
    · simpa only [abs_neg, abs_of_nonneg h₀] using h₁

/-- The two torus representatives have the same lattice dispersion. -/
public theorem omega_torusMomentum_eq {N : ℕ} [NeZero N] (k : TorusSite N) :
    omegaSymbol (torusMomentum k) = latticeSymbol (torusMomentumBZ k) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hcos (i : Fin 4) : Real.cos (torusMomentumBZ k i) = Real.cos (torusMomentum k i) := by
    unfold torusMomentumBZ torusMomentum
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · push_cast
      rfl
    · push_cast
      have h : 2 * Real.pi * ((↑(k i).val : ℝ) - ↑N) / ↑N =
          2 * Real.pi * (↑(k i).val : ℝ) / ↑N + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp
        ring
      rw [h, Real.cos_add_int_mul_two_pi]
  unfold omegaSymbol latticeSymbol
  rw [Finset.mul_sum]
  simp only [hcos]

private theorem continuous_euclidNorm : Continuous euclidNorm := by
  unfold euclidNorm
  fun_prop

private theorem abs_coord_le_euclidNorm (p : Fin 4 → ℝ) (j : Fin 4) :
    |p j| ≤ euclidNorm p := by
  unfold euclidNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ j))

private theorem euclidNorm_pos {p : Fin 4 → ℝ} (hp : p ≠ 0) : 0 < euclidNorm p := by
  by_contra! h
  apply hp
  funext j
  have hzero := (abs_coord_le_euclidNorm p j).trans h
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

/-- The momentum level is eventually fixed when the lower threshold is strict. -/
public theorem eventually_momentumLevel {D : TunedSetup} (hb : 2 ≤ D.b)
    {p : Fin 4 → ℝ} {ks : ∀ M, TorusSite (D.side M)}
    (hk : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p)) {i : ℕ}
    (hi : (D.b : ℝ)⁻¹ < (D.b : ℝ) ^ i * euclidNorm p)
    (hj : ∀ j < i, (D.b : ℝ) ^ j * euclidNorm p < (D.b : ℝ)⁻¹) :
    ∀ᶠ M in atTop, ks M ≠ 0 ∧ momentumLevel D.b (momNorm (ks M)) = i := by
  have hn : Tendsto (fun M => momNorm (ks M)) atTop (𝓝 (euclidNorm p)) :=
    continuous_euclidNorm.continuousAt.tendsto.comp hk
  have hb₀ : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hprev : ∀ᶠ M in atTop, ∀ j ∈ Finset.range i,
      (D.b : ℝ) ^ j * momNorm (ks M) < (D.b : ℝ)⁻¹ := by
    refine (eventually_all_finset (I := Finset.range i)).mpr fun j hj' => ?_
    exact ((hn.const_mul ((D.b : ℝ) ^ j)).eventually_lt_const (hj j (Finset.mem_range.mp hj')))
  filter_upwards [(hn.const_mul ((D.b : ℝ) ^ i)).eventually_const_lt hi, hprev] with M hM hprevM
  have hpos : 0 < momNorm (ks M) := by
    by_contra! hn'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hb₀.le _) hn'))
      ((inv_pos.mpr hb₀).trans hM)
  refine ⟨?_, ?_⟩
  · intro hzero
    rw [hzero] at hpos
    simp [momNorm] at hpos
  · obtain ⟨hmem, hmin⟩ := momentumLevel_spec hb hpos
    refine le_antisymm (hmin i hM.le) (le_of_not_gt fun hlt => ?_)
    exact (not_lt.mpr hmem) (hprevM _ (Finset.mem_range.mpr hlt))

private theorem euclidNorm_radial {t : ℝ} (ht : 0 ≤ t) (p : Fin 4 → ℝ) :
    euclidNorm (fun j => t * p j) = t * euclidNorm p := by
  unfold euclidNorm
  simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- At a lower shell boundary approach radially from larger norm, preserving all prior strict tests. -/
public theorem bound_at_momentumLevel {D : TunedSetup} (hb : 2 ≤ D.b)
    {F : (Fin 4 → ℝ) → ℝ} (hF : Continuous F)
    {i : ℕ} {B : ℝ} {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) (hp₀ : p ≠ 0)
    (hi : momentumLevel D.b (euclidNorm p) = i)
    (hbound : ∀ q ∈ brillouinZone,
      (D.b : ℝ)⁻¹ < (D.b : ℝ) ^ i * euclidNorm q →
      (∀ j < i, (D.b : ℝ) ^ j * euclidNorm q < (D.b : ℝ)⁻¹) → F q ≤ B) :
    F p ≤ B := by
  obtain ⟨hmem, hmin⟩ := momentumLevel_spec hb (euclidNorm_pos hp₀)
  rw [hi] at hmem hmin
  have hprev (j : ℕ) (hj : j < i) : (D.b : ℝ) ^ j * euclidNorm p < (D.b : ℝ)⁻¹ :=
    lt_of_not_ge fun h => (not_le_of_gt hj) (hmin j h)
  rcases hmem.lt_or_eq with hlt | heq
  · exact hbound p hp hlt hprev
  have hb' : (1 : ℝ) ≤ D.b := by exact_mod_cast (show 1 ≤ D.b by omega)
  have hnorm : euclidNorm p < Real.pi := by
    have hpow : 1 ≤ (D.b : ℝ) ^ i := one_le_pow₀ hb'
    have hpn := (le_mul_of_one_le_left (euclidNorm_pos hp₀).le hpow).trans_eq heq.symm
    exact hpn.trans_lt ((inv_le_one_of_one_le₀ hb').trans_lt (by linarith [Real.one_le_pi_div_two]))
  let q (t : ℝ) : Fin 4 → ℝ := fun j => t * p j
  have hq : Tendsto q (𝓝[>] (1 : ℝ)) (𝓝 p) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      nhdsWithin_le_nhds
    simpa only [q, one_mul] using ht.mul_const (p j)
  have hnormq := continuous_euclidNorm.continuousAt.tendsto.comp hq
  have hprior : ∀ᶠ t in 𝓝[>] (1 : ℝ), ∀ j ∈ Finset.range i,
      (D.b : ℝ) ^ j * euclidNorm (q t) < (D.b : ℝ)⁻¹ := by
    refine (eventually_all_finset (I := Finset.range i)).mpr fun j hj => ?_
    exact (hnormq.const_mul ((D.b : ℝ) ^ j)).eventually_lt_const (hprev j (Finset.mem_range.mp hj))
  refine le_of_tendsto (hF.continuousAt.tendsto.comp hq) ?_
  filter_upwards [self_mem_nhdsWithin, hnormq.eventually_lt_const hnorm, hprior] with t ht htπ htprior
  have ht' : 1 < t := ht
  apply hbound (q t)
  · have hcoord (j : Fin 4) := (abs_coord_le_euclidNorm (q t) j).trans htπ.le
    exact ⟨fun j => (abs_le.mp (hcoord j)).1, fun j => (abs_le.mp (hcoord j)).2⟩
  · change (D.b : ℝ)⁻¹ < (D.b : ℝ) ^ i * euclidNorm (fun j => t * p j)
    rw [euclidNorm_radial (by linarith only [ht']), mul_left_comm, ← heq]
    exact lt_mul_of_one_lt_left (inv_pos.mpr (zero_lt_one.trans_le hb')) ht'
  · exact fun j hj => htprior j (Finset.mem_range.mpr hj)

end Phi44.Proofs.InfBounds
