module

public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Compact.LocalCentres.Radial
import SigmaModel.Proofs.Loc.Score.GoodCharts

/-!
# Spin tests for IncrementHessian
Two-site affine perturbations in normalized coordinates, P2:L2887–2889.
-/

public section

namespace SigmaModel.IncrementHessian

open Compact CompactLocalCentres Set

noncomputable section

variable {X : Type*} [DecidableEq X] {n R : ℕ} [NeZero R]

/-- An affine test that moves at most two sites, allowing repeated labels. -/
@[expose] def spinLine (e : Sph n) (x y : X) (a b : Amb n) (t : ℝ) : X → Amb n :=
  (fun _ => (e : Amb n)) + t • (Pi.single x a + Pi.single y b)

private def normalizeSpin (e : Sph n) (v : Amb n) : Sph n :=
  if h : v ≠ 0 then unitSpin v h else e

/-- The configuration read by the normalized extension on a two-site line. -/
def spinTest (e : Sph n) (x y : X) (a b : Amb n) (t : ℝ) : Config X n :=
  fun j => normalizeSpin e (spinLine e x y a b t j)

@[simp] theorem spinTest_zero (e : Sph n) (x y : X) (a b : Amb n) :
    spinTest e x y a b 0 = fun _ => e := by
  funext j
  simp [spinTest, spinLine, normalizeSpin, spin_ne_zero, unitSpin_coe]

theorem spinTest_off (e : Sph n) (x y j : X) (a b : Amb n) (t : ℝ)
    (hx : j ≠ x) (hy : j ≠ y) : spinTest e x y a b t j = e := by
  simp [spinTest, spinLine, hx, hy, normalizeSpin, spin_ne_zero, unitSpin_coe]

private theorem spinLine_near (e : Sph n) (x y j : X) {a b : Amb n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖spinLine e x y a b t j - (e : Amb n)‖ ≤ 2 * t := by
  have ha' : ‖(Pi.single x a : X → Amb n) j‖ ≤ 1 := by
    by_cases h : j = x <;> simp [h, ha]
  have hb' : ‖(Pi.single y b : X → Amb n) j‖ ≤ 1 := by
    by_cases h : j = y <;> simp [h, hb]
  simp only [spinLine, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht]
  rw [mul_comm 2 t]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha' hb' |>.trans_eq
    (by norm_num))) ht

theorem spinLine_norm (e : Sph n) (x y j : X) {a b : Amb n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ ‖spinLine e x y a b t j‖ := by
  have h := norm_sub_norm_le (e : Amb n) (spinLine e x y a b t j)
  rw [norm_sub_rev] at h
  have he : ‖(e : Amb n)‖ = 1 := by simp
  rw [he] at h
  linarith [spinLine_near e x y j ha hb ht]

private theorem spinTest_near (e : Sph n) (x y j : X) {a b : Amb n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 8) :
    ‖(spinTest e x y a b t j : Amb n) - (e : Amb n)‖ ≤ 4 * t := by
  have hh := spinLine_norm e x y j ha hb ht ht'
  have hpos : 0 < ‖spinLine e x y a b t j‖ := by linarith
  unfold spinTest normalizeSpin
  rw [dite_eq_left (norm_pos_iff.mp hpos)]
  exact (LocScore.normalize_near_spin _ e (spinLine_near e x y j ha hb ht) hpos).trans_eq
    (by ring)

omit [NeZero R] in
theorem spinTest_chart (e : Sph n) (x y : Site R R) {a b : Amb n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {τ t : ℝ} (hτ : 0 < τ)
    (ht : 0 ≤ t) (ht' : t ≤ min (1/8) (τ/16)) :
    spinTest e x y a b t ∈ chart τ := by
  intro j
  unfold chord
  have hj := dist_triangle ((spinTest e x y a b t j.1 : Sph n) : Amb n)
    (e : Amb n) ((spinTest e x y a b t j.tip : Sph n) : Amb n)
  simp only [dist_eq_norm] at hj
  rw [norm_sub_rev (e : Amb n)] at hj
  linarith [spinTest_near e x y j.1 ha hb ht (ht'.trans (min_le_left _ _)),
    spinTest_near e x y j.tip ha hb ht (ht'.trans (min_le_left _ _)),
    ht'.trans (min_le_right _ _)]

omit [NeZero R] in
theorem spinLine_mem (e : Sph n) (x y : Site R R) {a b : Amb n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {τ t : ℝ} (hτ : 0 < τ)
    (ht : 0 ≤ t) (ht' : t ≤ min (1/8) (τ/16)) :
    spinLine e x y a b t ∈ ambientChart (chart τ) := by
  have hn (j : Site R R) : spinLine e x y a b t j ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (spinLine_norm e x y j ha hb ht (ht'.trans (min_le_left _ _))))
  refine ⟨hn, ?_⟩
  have he : (fun j => unitSpin (spinLine e x y a b t j) (hn j)) = spinTest e x y a b t := by
    funext j
    unfold spinTest normalizeSpin
    rw [dite_eq_left (hn j)]
  rw [he]
  exact spinTest_chart e x y ha hb hτ ht ht'

theorem spinTest_value (U : Config X n → ℝ) (e : Sph n) (x y : X) {a b : Amb n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/8) :
    normalizedExtension U (spinLine e x y a b t) = U (spinTest e x y a b t) := by
  have hn (j : X) : spinLine e x y a b t j ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (spinLine_norm e x y j ha hb ht ht'))
  rw [normalizedExtension, dite_eq_left hn]
  congr 1
  funext j
  unfold spinTest normalizeSpin
  rw [dite_eq_left (hn j)]

/-- Corresponding sites give the same normalized test on a matched patch. -/
theorem spinTest_agree {R' s : ℕ} [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} (m : Match A A' s) (e : Sph n)
    (x y : neighbourhood A s) (a b : Amb n) (t : ℝ) :
    m.agree (spinTest e x.val y.val a b t)
      (spinTest e (m.equiv x).val (m.equiv y).val a b t) := by
  intro j
  have hsingle (i : neighbourhood A s) (w : Amb n) :
      (Pi.single i.val w : Site R R → Amb n) j.val =
        (Pi.single (m.equiv i).val w : Site R' R' → Amb n) (m.equiv j).val := by
    by_cases h : j = i
    · subst j
      simp
    · have h₁ : j.val ≠ i.val := fun he => h (Subtype.ext he)
      have h₂ : (m.equiv j).val ≠ (m.equiv i).val :=
        fun he => h (m.equiv.injective (Subtype.ext he))
      simp [h₁, h₂]
  simp only [spinTest, spinLine, Pi.add_apply, Pi.smul_apply, hsingle]

/-- The cubic derivative for the affine test sums eight mixed site derivatives. -/
theorem spinLine_third (U : Config (Site R R) n → ℝ) {τ C csp : ℝ}
    (hU : IsRegularEnergy τ C csp U) (hC : 0 ≤ C) (hcsp : 0 ≤ csp)
    (e : Sph n) (x y : Site R R) {a b : Amb n} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hv : spinLine e x y a b t ∈ ambientChart (chart τ))
    (ht' : t ≤ 1/8) :
    |iteratedFDeriv ℝ 3 (normalizedExtension U) (spinLine e x y a b t)
      (fun _ => Pi.single x a + Pi.single y b)| ≤ 64 * C := by
  let sites : Fin 2 → Site R R := ![x, y]
  let dirs : Fin 2 → Amb n := ![a, b]
  let D := iteratedFDeriv ℝ 3 (normalizedExtension U) (spinLine e x y a b t)
  have he : (fun _ : Fin 3 => Pi.single x a + Pi.single y b) =
      fun _ : Fin 3 => ∑ j : Fin 2, (Pi.single (sites j) (dirs j) : Site R R → Amb n) := by
    simp [Fin.sum_univ_two, sites, dirs]
  have hdir (k : Fin 2) : ‖dirs k‖ ≤ 1 := by
    fin_cases k <;> assumption
  have hder (j : Fin 3 → Fin 2) :
      ‖D (fun i => Pi.single (sites (j i)) (dirs (j i)))‖ ≤ 8 * C := by
    have h := weighted_jet_off_sphere U (chart τ) (isOpen_chart τ) hU.1 _ hv
      (fun k => spinLine_norm e x y k ha hb ht ht') C hC (fun _ => 1) (fun _ => zero_le_one)
      (m := 3) (fun q hq I u hu => by
        have hb := hU.2.2.1 q hq 3 (by decide) (by decide) I u hu
        rw [Real.norm_eq_abs]
        simp only [Finset.prod_const_one, mul_one]
        refine hb.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr ?_))
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcsp) (Nat.cast_nonneg _))
      (sites ∘ j) (dirs ∘ j) (fun i => hdir (j i))
    norm_num at h
    exact h
  change |D (fun _ => Pi.single x a + Pi.single y b)| ≤ 64 * C
  rw [he, ContinuousMultilinearMap.map_sum, ← Real.norm_eq_abs]
  refine (norm_sum_le_of_le _ (fun j _ => hder j)).trans ?_
  norm_num [← mul_assoc]

end

end SigmaModel.IncrementHessian
