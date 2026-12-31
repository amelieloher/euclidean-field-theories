module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Bg.Gauss2.Pinned.Kernel
public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier
public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
public import Mathlib.Tactic.Ring

/-!
# Pinned kinetic form for `DriftTorusIntegrals`

The finite-torus Fourier bound used at L2199 and L2463–L2466.
-/

public section

open scoped Matrix
open Finset

namespace SigmaModel.DriftTorus

open Bg Bg.TorusGreenLemmas

noncomputable section

variable {s : ℕ} [NeZero s]

/-- The folded kinetic matrix on the square torus. -/
@[expose] def kinetic (s : ℕ) (κ : Lattice → ℝ) : Matrix (Site s s) (Site s s) ℝ :=
  foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer κ)

omit [NeZero s] in
private theorem kinetic_fiber (κ : Lattice → ℝ) (x y : Site s s) :
    kinetic s κ x y = ∑' z : {z // (Periods.square s s).proj z = y - x}, κ z := by
  let T := Periods.square s s
  let e : {z // T.proj z = y} ≃ {z // T.proj z = y - x} :=
    { toFun z := ⟨z.val - T.lift x, by simp [z.property, T.proj_lift]⟩
      invFun z := ⟨z.val + T.lift x, by simp [z.property, T.proj_lift]⟩
      left_inv z := Subtype.ext (sub_add_cancel _ _)
      right_inv z := Subtype.ext (add_sub_cancel_right _ _) }
  change (∑' z : {z // T.proj z = y}, κ (z.val - T.lift x)) = _
  exact e.tsum_eq (fun z => κ z.val)

private def rectChar (k : Site s s) : AddChar (Site s s) ℂ where
  toFun := rectWave k
  map_zero_eq_one' := wave_zero k
  map_add_eq_mul' := wave_add k

private theorem kinetic_eigen {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (k x : Site s s) :
    ∑ y, (kinetic s κ x y : ℂ) * rectWave k y =
      (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x := by
  let T := Periods.square s s
  have ha := FreeStep.summable_abs_of_decay F.rate_pos.le hκ.decay
  have hc : Summable (fun z => ‖(κ z : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hm := (QuotientFourierMultiplier.proof Lattice (Site s s) T.proj
    (fun z => (κ z : ℂ)) (rectChar k) hc).2.2 x
  have hz (z : Lattice) : rectChar k (T.proj z) =
      latticeWave (FreeStep.realMomentum (torusMomentum k)) z :=
    (TorusFourier.proof s s).1 k z
  have hcast (y : Site s s) : (kinetic s κ x y : ℂ) =
      ∑' z : {z // T.proj z = y - x}, (κ z : ℂ) := by
    have hsum := (ha.of_abs).subtype (fun z => T.proj z = y - x)
    rw [kinetic_fiber]
    exact (Complex.ofRealCLM.map_tsum hsum)
  simp only [hz] at hm
  change (∑ y, (∑' z : {z // T.proj z = y - x}, (κ z : ℂ)) * rectWave k y) =
    FreeStep.waveSymbol κ (FreeStep.realMomentum (torusMomentum k)) * rectWave k x at hm
  rw [FreeStep.waveSymbol_real (FreeStep.even_of_turn hκ.turn) ha] at hm
  simpa only [hcast] using hm

omit [NeZero s] in
private theorem symbol_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    formSymbol κ (torusMomentum (0 : Site s s)) = 0 := by
  have h0 : torusMomentum (0 : Site s s) = 0 := by
    funext i
    fin_cases i <;> simp [torusMomentum]
  rw [h0]
  have h := hκ.elliptic 0 (by simp [Real.pi_pos.le])
  simp only [latticeSymbol, Pi.zero_apply, Real.cos_zero, mul_one, sub_self, sum_const_zero,
    mul_zero] at h
  exact le_antisymm h.2 h.1

private theorem symbol_pos {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (k : Site s s) (hk : k ≠ 0) : 0 < formSymbol κ (torusMomentum k) := by
  have h (p : Fin 2 → ℝ) : latticeSymbol p = latticeOmega p := by
    unfold latticeSymbol latticeOmega
    apply sum_congr rfl
    intro i _
    rw [show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
    ring_nf
  exact (mul_pos F.lower_pos (by rw [h]; exact omega_pos k hk)).trans_le
    (hκ.elliptic _ (momentum_bound k)).1

theorem kinetic_row_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (x : Site s s) : ∑ y, kinetic s κ x y = 0 := by
  have h := kinetic_eigen hκ (0 : Site s s) x
  simp only [symbol_zero (s := s) hκ, zero_wave, Complex.ofReal_zero, mul_one] at h
  exact_mod_cast h

omit [NeZero s] in
private theorem kinetic_symm (κ : Lattice → ℝ) (he : ∀ z, κ (-z) = κ z)
    (x y : Site s s) : kinetic s κ x y = kinetic s κ y x := by
  let T := Periods.square s s
  let e : {z // T.proj z = y - x} ≃ {z // T.proj z = x - y} :=
    { toFun z := ⟨-z.val, by rw [map_neg, z.property, neg_sub]⟩
      invFun z := ⟨-z.val, by rw [map_neg, z.property, neg_sub]⟩
      left_inv z := Subtype.ext (neg_neg _)
      right_inv z := Subtype.ext (neg_neg _) }
  rw [kinetic_fiber, kinetic_fiber, ← e.tsum_eq]
  exact tsum_congr fun z => (he z.val).symm

private def fourier (f : Site s s → ℝ) (k : Site s s) : ℂ :=
  ∑ x, star (rectWave k x) * (f x : ℂ)

private theorem fourier_inv (f : Site s s → ℝ) (x : Site s s) :
    (f x : ℂ) = ((s * s : ℕ) : ℂ)⁻¹ * ∑ k, fourier f k * rectWave k x :=
  ((TorusFourier.proof s s).2.2 (fun x => (f x : ℂ))).1 x

private theorem kinetic_mulVec_fourier {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (f : Site s s → ℝ) (x : Site s s) :
    ((kinetic s κ *ᵥ f) x : ℂ) = ((s * s : ℕ) : ℂ)⁻¹ *
      ∑ k, fourier f k * (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x := by
  simp only [Matrix.mulVec_apply, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  let b : ℂ := ((s * s : ℕ) : ℂ)⁻¹
  change _ = b * _
  calc
    _ = ∑ y, b * (∑ k, (kinetic s κ x y : ℂ) * (fourier f k * rectWave k y)) := by
      refine sum_congr rfl fun y _ => ?_
      rw [fourier_inv f y, ← mul_sum]
      change (kinetic s κ x y : ℂ) * (b * _) = b * ((kinetic s κ x y : ℂ) * _)
      ac_rfl
    _ = b * ∑ k, ∑ y, (kinetic s κ x y : ℂ) * (fourier f k * rectWave k y) := by
      rw [← mul_sum, sum_comm]
    _ = _ := ?_
  refine congrArg (b * ·) (sum_congr rfl fun k _ => ?_)
  simp_rw [show ∀ y : Site s s,
    (kinetic s κ x y : ℂ) * (fourier f k * rectWave k y) =
      fourier f k * ((kinetic s κ x y : ℂ) * rectWave k y) from fun _ => by ring]
  rw [← mul_sum, kinetic_eigen hκ, mul_assoc]

private theorem kinetic_quad_fourier {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (f : Site s s → ℝ) :
    f ⬝ᵥ (kinetic s κ *ᵥ f) = ((s * s : ℕ) : ℝ)⁻¹ *
      ∑ k, formSymbol κ (torusMomentum k) * ‖fourier f k‖ ^ 2 := by
  have hconj (k : Site s s) : star (fourier f k) = ∑ x, (f x : ℂ) * rectWave k x := by
    rw [fourier, star_sum]
    have hr (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [star_mul, star_star, hr]
  apply Complex.ofReal_injective
  push_cast
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, kinetic_mulVec_fourier hκ]
  simp only [← Nat.cast_mul]
  let b : ℂ := ((s * s : ℕ) : ℂ)⁻¹
  let v (k x : Site s s) := fourier f k * (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x
  change (∑ x, (f x : ℂ) * (b * ∑ k, v k x)) = b * _
  calc
    _ = ∑ x, b * (∑ k, (f x : ℂ) * v k x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum]
      ac_rfl
    _ = b * ∑ k, ∑ x, (f x : ℂ) * v k x := by rw [← mul_sum, sum_comm]
    _ = _ := ?_
  refine congrArg (b * ·) (sum_congr rfl fun k _ => ?_)
  unfold v
  simp_rw [show ∀ x : Site s s, (f x : ℂ) *
    (fourier f k * (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x) =
    ((formSymbol κ (torusMomentum k) : ℂ) * fourier f k) *
      ((f x : ℂ) * rectWave k x) from fun _ => by ring]
  rw [← mul_sum, ← hconj, mul_assoc, Complex.star_def, Complex.mul_conj']

private theorem kinetic_nonneg {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (f : Site s s → ℝ) : 0 ≤ f ⬝ᵥ (kinetic s κ *ᵥ f) := by
  rw [kinetic_quad_fourier hκ]
  apply mul_nonneg (by positivity)
  refine sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
  by_cases hk : k = 0
  · simp [hk, symbol_zero hκ]
  · exact (symbol_pos hκ k hk).le

private theorem kinetic_constant {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (f : Site s s → ℝ) (hf : kinetic s κ *ᵥ f = 0) :
    ∃ c : ℝ, f = fun _ => c := by
  classical
  have hs : (∑ k, formSymbol κ (torusMomentum k) * ‖fourier f k‖ ^ 2) = 0 := by
    have h := kinetic_quad_fourier hκ f
    rw [hf, dotProduct_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (by
      exact_mod_cast mul_ne_zero (NeZero.ne s) (NeZero.ne s)))
  have hz (k : Site s s) (hk : k ≠ 0) : fourier f k = 0 := by
    have hle := single_le_sum
      (f := fun l => formSymbol κ (torusMomentum l) * ‖fourier f l‖ ^ 2)
      (fun l _ => mul_nonneg (by
        by_cases hl : l = 0
        · simp [hl, symbol_zero hκ]
        · exact (symbol_pos hκ l hl).le) (sq_nonneg _)) (mem_univ k)
    rw [hs] at hle
    by_contra hn
    exact (not_lt_of_ge hle) (mul_pos (symbol_pos hκ k hk) (pow_pos (norm_pos_iff.mpr hn) 2))
  refine ⟨f 0, funext fun x => Complex.ofReal_injective ?_⟩
  have hi (y : Site s s) : (f y : ℂ) = ((s * s : ℕ) : ℂ)⁻¹ * fourier f 0 := by
    rw [fourier_inv f y, sum_eq_single 0 (fun k _ hk => by simp [hz k hk]) (by simp),
      zero_wave, mul_one]
  rw [hi x, hi 0]

theorem kinetic_pinned_posDef {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (o : Site s s) : (pinnedMatrix (kinetic s κ) o).PosDef := by
  have hK : (kinetic s κ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
    · intro i j
      exact kinetic_symm κ (FreeStep.even_of_turn hκ.turn) j i
    · simpa only [star_trivial] using kinetic_nonneg hκ
  exact (PinnedGaussianKernel.proof _ o hK (kinetic_row_zero hκ) (kinetic_constant hκ)).1

theorem kinetic_col_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (x : Site s s) : ∑ y, kinetic s κ y x = 0 := by
  simpa only [kinetic_symm κ (FreeStep.even_of_turn hκ.turn) (y := x)] using
    kinetic_row_zero hκ x

private theorem pd_quad_coercive {I : Type} [Fintype I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : I → ℝ, c * (∑ i, f i ^ 2) ≤ f ⬝ᵥ (A *ᵥ f) := by
  let B (v : EuclideanSpace ℝ I) := v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
  have hBc : Continuous B := by
    unfold B dotProduct
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row]
    fun_prop
  have hB (v : EuclideanSpace ℝ I) (hv : v ≠ 0) : 0 < B v := by
    have h : v.ofLp ≠ 0 := fun h => hv (by exact PiLp.ext (fun i => congrFun h i))
    simpa only [B, star_trivial] using hA.dotProduct_mulVec_pos h
  have hvs (v : EuclideanSpace ℝ I) (hv : v ≠ 0) :
      ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ I) 1).Nonempty
  · obtain ⟨v, hv, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hne hBc.continuousOn
    have hv' : v ≠ 0 := by intro h; simp [h] at hv
    refine ⟨B v, hB v hv', fun f => ?_⟩
    let u : EuclideanSpace ℝ I := WithLp.toLp 2 f
    by_cases hu : u = 0
    · have hf : f = 0 := congrArg WithLp.ofLp hu
      simp [hf, Matrix.mulVec_zero]
    let w := ‖u‖⁻¹ • u
    have hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hvs u hu
    have hm : B v ≤ B w := hmin hw
    have hBw : B w = ‖u‖⁻¹ ^ 2 * B u := by
      change (‖u‖⁻¹ • u.ofLp) ⬝ᵥ (A *ᵥ (‖u‖⁻¹ • u.ofLp)) = _
      simp only [B, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hBw] at hm
    have h := (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖u‖))
    rw [mul_comm (‖u‖⁻¹ ^ 2) (B u), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu), one_pow, mul_one] at h
    have hnorm : ‖u‖ ^ 2 = ∑ i, f i ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, u, Real.norm_eq_abs, sq_abs]
    rwa [hnorm] at h
  · refine ⟨1, zero_lt_one, fun f => ?_⟩
    have hf : f = 0 := by
      by_contra h
      let u : EuclideanSpace ℝ I := WithLp.toLp 2 f
      have hu : u ≠ 0 := fun hu => h (congrArg WithLp.ofLp hu)
      exact hne ⟨‖u‖⁻¹ • u, by rw [Metric.mem_sphere, dist_zero_right, hvs u hu]⟩
    simp [hf, Matrix.mulVec_zero]

theorem kinetic_coercive {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (o : Site s s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (u : Site s s → Amb n), u o = 0 →
      c * (∑ x, ‖u x‖ ^ 2) ≤ (∑ x, ∑ y, kinetic s κ x y * inner ℝ (u x) (u y)) / 2 := by
  classical
  obtain ⟨c, hc, hb⟩ := pd_quad_coercive (kinetic_pinned_posDef hκ o)
  refine ⟨c / 2, half_pos hc, fun n u hu => ?_⟩
  have h (j : Fin n) :
      c * (∑ x, (u x).ofLp j ^ 2) ≤ ∑ x, ∑ y, kinetic s κ x y * (u x).ofLp j * (u y).ofLp j := by
    have hs (f : Site s s → ℝ) (hf : f o = 0) :
        ∑ x : {x : Site s s // x ≠ o}, f x = ∑ x, f x := by
      rw [Fintype.sum_eq_add_sum_subtype_ne f o, hf, zero_add]
    have hq := hb (fun x => (u x.val).ofLp j)
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row, pinnedMatrix,
      Matrix.submatrix_apply] at hq
    have hz : (u o).ofLp j = 0 := by simp [hu]
    rw [hs (fun x => (u x).ofLp j ^ 2) (by simp [hz])] at hq
    simp only [Finset.mul_sum] at hq
    have he (x : {x : Site s s // x ≠ o}) :
        ∑ y : {y : Site s s // y ≠ o}, (u x.val).ofLp j *
          (kinetic s κ x y * (u y.val).ofLp j) =
        ∑ y, kinetic s κ x y * (u x.val).ofLp j * (u y).ofLp j := by
      simp_rw [mul_left_comm ((u x.val).ofLp j), ← mul_assoc]
      exact hs (fun y => kinetic s κ x y * (u x.val).ofLp j * (u y).ofLp j)
        (by simp only [hz, mul_zero])
    simp_rw [he] at hq
    rw [hs (fun x => ∑ y, kinetic s κ x y * (u x).ofLp j * (u y).ofLp j)
      (by simp [hz]), ← Finset.mul_sum] at hq
    exact hq
  have ht := Finset.sum_le_sum (s := univ) (fun j _ => h j)
  simp only [← Finset.mul_sum] at ht
  rw [sum_comm] at ht
  have hn (v : Amb n) : ‖v‖ ^ 2 = ∑ j, v.ofLp j ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [show c / 2 * (∑ x, ‖u x‖ ^ 2) * 2 = c * ∑ x, ‖u x‖ ^ 2 by ring]
  simp_rw [hn, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  conv_rhs => simp only [mul_sum]
  refine ht.trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring

end

end SigmaModel.DriftTorus
