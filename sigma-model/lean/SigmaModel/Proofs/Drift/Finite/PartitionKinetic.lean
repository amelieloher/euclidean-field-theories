module

public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Proofs.Bg.Gauss2.Pinned.Fourier
public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier

/-! # Pinned kinetic covariance for DriftPartitionCoeffBounds, L2463–L2466 -/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftFinite

open Bg Bg.TorusGreenLemmas FreeStep

private theorem torus_momentum_abs_lower {s : ℕ} [NeZero s] (k : Site s s)
    (i : Fin 2) (hi : torusMomentum k i ≠ 0) :
    2 * Real.pi / (s : ℝ) ≤ |torusMomentum k i| := by
  have hs : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hlocal (z : ℤ) (hz : 2 * Real.pi * (z : ℝ) / (s : ℝ) ≠ 0) :
      2 * Real.pi / (s : ℝ) ≤ |2 * Real.pi * (z : ℝ) / (s : ℝ)| := by
    have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
    have hz₁ : (1 : ℤ) ≤ |z| := by have hh := abs_pos.mpr hz₀; omega
    have hz₂ : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz₁
    rw [abs_div, abs_of_pos hs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply div_le_div_of_nonneg_right _ hs.le
    exact le_mul_of_one_le_right (by positivity) hz₂
  fin_cases i
  · exact hlocal k.1.valMinAbs hi
  · exact hlocal k.2.valMinAbs hi

private theorem formSymbol_torus_lower {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {s : ℕ} [NeZero s] {k : Site s s} (hk : k ≠ 0) :
    16 * F.lower / (s : ℝ) ^ 2 ≤ formSymbol κ (torusMomentum k) := by
  obtain ⟨i, hi⟩ := momentum_ne_zero k hk
  have h₁ := torus_momentum_abs_lower k i hi
  have h₂ : (2 * Real.pi / (s : ℝ)) ^ 2 ≤ ∑ j, torusMomentum k j ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
    rw [sq_abs]
    exact single_le_sum (s := univ) (f := fun j => torusMomentum k j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  calc
    16 * F.lower / (s : ℝ) ^ 2 =
        F.lower * ((4 / Real.pi ^ 2) * (2 * Real.pi / (s : ℝ)) ^ 2) := by
      have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
      field_simp [Real.pi_ne_zero, hs]; ring
    _ ≤ F.lower * ((4 / Real.pi ^ 2) * ∑ j, torusMomentum k j ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) F.lower_pos.le
    _ ≤ F.lower * latticeSymbol (torusMomentum k) :=
      mul_le_mul_of_nonneg_left (latticeSymbol_ge_square _ (momentum_bound k)) F.lower_pos.le
    _ ≤ _ := (hκ.elliptic _ (momentum_bound k)).1

private theorem pinned_inverse_bound {s : ℕ} [NeZero s]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (K : Matrix (Site s s) (Site s s) ℝ) (hK : K.PosSemidef)
    (heig : ∀ k x, ∑ y, (K x y : ℂ) * rectWave k y =
      (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x) :
    let A := pinnedMatrix K 0
    A.PosDef ∧ ∀ x, A⁻¹ x x ≤ (s : ℝ) ^ 2 / (4 * F.lower) := by
  intro A
  let f (k : Site s s) := formSymbol κ (torusMomentum k)
  have hzero : f 0 = 0 := by
    have h := hκ.elliptic (0 : Fin 2 → ℝ) (fun _ => by simp [Real.pi_nonneg])
    have hp : torusMomentum (0 : Site s s) = 0 := by
      funext i
      fin_cases i <;> simp [torusMomentum]
    have hω : latticeSymbol 0 = 0 := by simp [latticeSymbol]
    rw [hω, mul_zero, mul_zero] at h
    change formSymbol κ (torusMomentum (0 : Site s s)) = 0
    rw [hp]
    exact le_antisymm h.2 h.1
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hF := F.lower_pos
  have hpos : ∀ k ≠ 0, 0 < f k := fun _ hk =>
    lt_of_lt_of_le (by positivity) (formSymbol_torus_lower hκ hk)
  obtain ⟨hA, _, hdiag, _⟩ := Bg.PinnedGaussianFourier.proof s s K 0 f hK hzero hpos heig
  refine ⟨hA, fun x => (hdiag x).2.trans ?_⟩
  let V : ℝ := Fintype.card (Site s s)
  have hV : 0 < V := by dsimp [V]; exact_mod_cast Fintype.card_pos
  let B := ((s : ℝ) ^ 2 / (16 * F.lower))
  have hBn : 0 ≤ B := by dsimp [B]; positivity
  have hbound (k : Site s s) (hk : k ∈ univ.erase 0) : (f k)⁻¹ ≤ B := by
    have hm := formSymbol_torus_lower hκ (mem_erase.mp hk).1
    have hh := inv_anti₀ (by positivity : 0 < 16 * F.lower / (s : ℝ) ^ 2) hm
    simpa only [B, inv_div] using hh
  have hcard : ((univ.erase (0 : Site s s)).card : ℝ) ≤ V := by
    dsimp [V]
    rw [← card_univ]
    exact_mod_cast card_le_card (erase_subset _ _)
  change 4 / V * ∑ k ∈ univ.erase 0, (f k)⁻¹ ≤ _
  calc
    _ ≤ 4 / V * ∑ _k ∈ univ.erase (0 : Site s s), B :=
      mul_le_mul_of_nonneg_left (sum_le_sum hbound) (by positivity)
    _ ≤ 4 / V * (V * B) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hBn) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, show (4 : ℝ) * (V * B) = (4 * B) * V by ring,
        mul_div_cancel_right₀ _ hV.ne']
      dsimp [B]
      ring

@[expose] noncomputable def foldedForm (s : ℕ) (κ : Lattice → ℝ) : Matrix (Site s s) (Site s s) ℝ :=
  foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer κ)

private def diffFiber {s : ℕ} (x y : Site s s) :
    {z : Lattice // (Periods.square s s).proj z = y} ≃
      {z : Lattice // (Periods.square s s).proj z = y - x} where
  toFun z := ⟨z - (Periods.square s s).lift x, by
    rw [map_sub, z.property, (Periods.square s s).proj_lift]⟩
  invFun z := ⟨z + (Periods.square s s).lift x, by
    rw [map_add, z.property, (Periods.square s s).proj_lift, sub_add_cancel]⟩
  left_inv z := Subtype.ext (sub_add_cancel ..)
  right_inv z := Subtype.ext (add_sub_cancel_right ..)

private theorem foldedForm_fiber {s : ℕ} (κ : Lattice → ℝ) (x y : Site s s) :
    foldedForm s κ x y = ∑' z : {z : Lattice // (Periods.square s s).proj z = y - x}, κ z := by
  exact (diffFiber x y).tsum_eq (fun z => κ z)

private theorem foldedForm_symm {s : ℕ} (κ : Lattice → ℝ) (hκ : ∀ x, κ (-x) = κ x) :
    (foldedForm s κ).IsHermitian := by
  ext x y
  change foldedForm s κ y x = foldedForm s κ x y
  rw [foldedForm_fiber, foldedForm_fiber]
  let q := (Periods.square s s).proj
  let E : {z : Lattice // q z = x - y} ≃ {z : Lattice // q z = y - x} :=
    { toFun := fun z => ⟨-z, by rw [map_neg, z.property, neg_sub]⟩
      invFun := fun z => ⟨-z, by rw [map_neg, z.property, neg_sub]⟩
      left_inv := fun z => Subtype.ext (neg_neg _)
      right_inv := fun z => Subtype.ext (neg_neg _) }
  have h := E.tsum_eq (fun z => κ z)
  change (∑' z : {z : Lattice // q z = x - y}, κ (-z)) =
    ∑' z : {z : Lattice // q z = y - x}, κ z at h
  simpa only [hκ] using h

private theorem foldedForm_eigen {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (k x : Site s s) :
    ∑ y, (foldedForm s κ x y : ℂ) * rectWave k y =
      (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x := by
  let q := (Periods.square s s).proj
  let χ : AddChar (Site s s) ℂ :=
    { toFun := rectWave k, map_zero_eq_one' := wave_zero k, map_add_eq_mul' := wave_add k }
  have ha := summable_abs_of_decay F.rate_pos.le hκ.decay
  have haC : Summable (fun z => ‖(κ z : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hχ (z : Lattice) : χ (q z) = latticeWave (realMomentum (torusMomentum k)) z :=
    (Bg.TorusFourier.proof s s).1 k z
  have h := (Bg.QuotientFourierMultiplier.proof Lattice (Site s s) q
    (fun z => (κ z : ℂ)) χ haC).2.2 x
  simp_rw [hχ] at h
  rw [show (∑' z, (κ z : ℂ) * latticeWave (realMomentum (torusMomentum k)) z) =
    (formSymbol κ (torusMomentum k) : ℂ) from waveSymbol_real (even_of_turn hκ.turn) ha _] at h
  convert h using 1
  refine sum_congr rfl fun y _ => congrArg (· * rectWave k y) ?_
  rw [foldedForm_fiber]
  exact Complex.ofRealCLM.map_tsum (ha.of_norm.subtype fun z => q z = y - x)

private theorem foldedForm_nonnegative {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) : (foldedForm s κ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨foldedForm_symm κ (even_of_turn hκ.turn), fun u => ?_⟩
  let N : ℝ := s * s
  let K := foldedForm s κ
  let f (k : Site s s) := formSymbol κ (torusMomentum k)
  let c (k : Site s s) : ℂ := ∑ y : Site s s, star (rectWave k y) * (u y : ℂ)
  have hN : 0 < N := by
    dsimp [N]
    have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
    positivity
  have hi (x : Site s s) : (u x : ℂ) = (N : ℂ)⁻¹ * ∑ k, c k * rectWave k x := by
    simpa only [N, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using
      ((Bg.TorusFourier.proof s s).2.2 (fun y => (u y : ℂ))).1 x
  have hm (x : Site s s) : ((K *ᵥ u) x : ℂ) =
      (N : ℂ)⁻¹ * ∑ k, (f k : ℂ) * c k * rectWave k x := by
    rw [Matrix.mulVec_apply, dotProduct]
    push_cast
    conv_lhs => enter [2, y, 2]; rw [hi]
    simp only [← mul_assoc]
    calc
      _ = (N : ℂ)⁻¹ * ∑ y, ∑ k, (K x y : ℂ) * (c k * rectWave k y) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y _ => ?_
        change (K x y : ℂ) * (N : ℂ)⁻¹ * (∑ k, c k * rectWave k y) = _
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ac_rfl
      _ = (N : ℂ)⁻¹ * ∑ k, c k * ∑ y, (K x y : ℂ) * rectWave k y := by
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ac_rfl
      _ = _ := by
        simp_rw [K, foldedForm_eigen hκ, mul_assoc]
        simp only [f, mul_left_comm (c _)]
  have hc (k : Site s s) : ∑ x, (u x : ℂ) * rectWave k x = star (c k) := by
    simp only [c, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
      mul_comm]
  have hq : ((u ⬝ᵥ (K *ᵥ u) : ℝ) : ℂ) =
      (N : ℂ)⁻¹ * ∑ k, (f k : ℂ) * c k * star (c k) := by
    simp only [dotProduct]
    push_cast [hm]
    calc
      _ = (N : ℂ)⁻¹ * ∑ x, ∑ k, (u x : ℂ) * ((f k : ℂ) * c k * rectWave k x) := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by ac_rfl
      _ = _ := by
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        calc
          _ = ∑ x, ((f k : ℂ) * c k) * ((u x : ℂ) * rectWave k x) :=
            sum_congr rfl fun _ _ => by ac_rfl
          _ = _ := by rw [← Finset.mul_sum, hc]
  have hn (k : Site s s) : 0 ≤ f k := by
    have h := latticeSymbol_ge_square _ (momentum_bound k)
    have h₀ : 0 ≤ (4 / Real.pi ^ 2) * ∑ i, torusMomentum k i ^ 2 := by positivity
    exact (mul_nonneg F.lower_pos.le (h₀.trans h)).trans
      ((hκ.elliptic _ (momentum_bound k)).1)
  have hq' : (u ⬝ᵥ (K *ᵥ u) : ℝ) = N⁻¹ * ∑ k, f k * ‖c k‖ ^ 2 := by
    have hh (k : Site s s) : (f k : ℂ) * c k * star (c k) = ((f k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul]
    simpa only [hh, ← Complex.ofReal_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_inj] using hq
  simp only [star_trivial]
  change 0 ≤ u ⬝ᵥ (K *ᵥ u)
  rw [hq']
  exact mul_nonneg (inv_nonneg.mpr hN.le) (sum_nonneg fun k _ => mul_nonneg (hn k) (sq_nonneg _))

theorem pinned_form_covariance {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) :
    let A := pinnedMatrix (foldedForm s κ) 0
    A.PosDef ∧ ∀ x, A⁻¹ x x ≤ (s : ℝ) ^ 2 / (4 * F.lower) :=
  pinned_inverse_bound hκ _ (foldedForm_nonnegative hκ) (foldedForm_eigen hκ)

end SigmaModel.DriftFinite
