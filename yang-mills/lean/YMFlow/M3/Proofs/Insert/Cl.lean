module

public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# l.insert, helper: directional derivatives and Taylor remainders on `ℝ⁴`

`dd f v = ∂_v f`, `ddn l f v = ∂_v^l f` and `Rem L f v z = f(z - v) - Σ_{l<L} (-1)^l/l! ∂_v^l f(z)`. For a smooth `f`:
`‖Rem L f v z‖ ≤ B‖v‖^L` if `‖D^L f‖ ≤ B` (mean value inequality, induction on `L`), and `D(Rem L f v) = Rem L (Df) v`
(symmetry of the second derivative), so `‖D^q Rem L f v‖ ≤ B‖v‖^L` if `‖D^{q+L} f‖ ≤ B`. Taylor's formula
`f(z + d) = Σ_{l<L} ∂_d^l f(z)/l! + Rem L f (-d) z`, and the expansion of `∂_v` in the coordinates of `v`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The directional derivative `∂_v f`. -/
def dd (f : (Dir → ℝ) → F) (v : Dir → ℝ) : (Dir → ℝ) → F := fun z => fderiv ℝ f z v

/-- `∂_v^l f`. -/
def ddn (l : ℕ) (f : (Dir → ℝ) → F) (v : Dir → ℝ) : (Dir → ℝ) → F := (fun g => dd g v)^[l] f

/-- The Taylor remainder `Rem L f v z = f(z - v) - Σ_{l<L} (-1)^l/l! ∂_v^l f(z)`. -/
def Rem (L : ℕ) (f : (Dir → ℝ) → F) (v z : Dir → ℝ) : F :=
  f (z - v) - ∑ l ∈ Finset.range L, ((-1 : ℝ) ^ l / l.factorial) • ddn l f v z

theorem ddn_zero (f : (Dir → ℝ) → F) (v : Dir → ℝ) : ddn 0 f v = f := rfl

theorem ddn_succ (l : ℕ) (f : (Dir → ℝ) → F) (v : Dir → ℝ) : ddn (l + 1) f v = ddn l (dd f v) v :=
  Function.iterate_succ_apply _ _ _

theorem ddn_succ' (l : ℕ) (f : (Dir → ℝ) → F) (v : Dir → ℝ) : ddn (l + 1) f v = dd (ddn l f v) v :=
  Function.iterate_succ_apply' _ _ _

lemma le_infty_nat (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem contDiff_dd {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : Dir → ℝ) : ContDiff ℝ ∞ (dd f v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_ddn (l : ℕ) {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : Dir → ℝ) : ContDiff ℝ ∞ (ddn l f v) := by
  induction l generalizing f with
  | zero => exact hf
  | succ l ih => rw [ddn_succ]; exact ih (contDiff_dd hf v)

theorem contDiff_rem (L : ℕ) {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : Dir → ℝ) : ContDiff ℝ ∞ (Rem L f v) :=
  (hf.comp (contDiff_id.sub contDiff_const)).sub
    (ContDiff.sum fun l _ => contDiff_const.smul (contDiff_ddn l hf v))

theorem dd_smul_dir (f : (Dir → ℝ) → F) (s : ℝ) (v : Dir → ℝ) : dd f (s • v) = s • dd f v := by
  funext z; simp [dd]

theorem dd_smul_fun {f : (Dir → ℝ) → F} (hf : Differentiable ℝ f) (s : ℝ) (v : Dir → ℝ) :
    dd (s • f) v = s • dd f v := by
  funext z
  have h : fderiv ℝ (fun y => s • f y) z = s • fderiv ℝ f z := ((hf z).hasFDerivAt.const_smul s).fderiv
  change fderiv ℝ (fun y => s • f y) z v = s • fderiv ℝ f z v
  rw [h]
  rfl

theorem dd_add_fun {f g : (Dir → ℝ) → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : Dir → ℝ) :
    dd (f + g) v = dd f v + dd g v := by
  funext z
  have h : fderiv ℝ (fun y => f y + g y) z = fderiv ℝ f z + fderiv ℝ g z :=
    ((hf z).hasFDerivAt.add (hg z).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y + g y) z v = fderiv ℝ f z v + fderiv ℝ g z v
  rw [h]
  rfl

theorem ddn_smul_dir (l : ℕ) {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (s : ℝ) (v : Dir → ℝ) :
    ddn l f (s • v) = s ^ l • ddn l f v := by
  induction l with
  | zero => simp [ddn_zero]
  | succ l ih =>
    rw [ddn_succ', ddn_succ', ih, dd_smul_dir, dd_smul_fun ((contDiff_ddn l hf v).differentiable (by simp)),
      smul_smul, pow_succ, mul_comm]

/-- **The swap of two derivatives.** -/
theorem fderiv_dd {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : Dir → ℝ) :
    fderiv ℝ (dd f v) = dd (fderiv ℝ f) v := by
  funext x
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd' := hf'.differentiable (by simp)
  have h3 : HasFDerivAt (fun x => fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x v) x := by
    have := (hd' x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    refine this.congr_fderiv ?_
    ext w
    have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact le_infty_nat 2)
    simpa using hsym w v
  exact h3.fderiv

theorem fderiv_ddn (l : ℕ) {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : Dir → ℝ) :
    fderiv ℝ (ddn l f v) = ddn l (fderiv ℝ f) v := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih => rw [ddn_succ, ih (contDiff_dd hf v), fderiv_dd hf, ddn_succ]

theorem fderiv_rem (L : ℕ) {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v : Dir → ℝ) :
    fderiv ℝ (Rem L f v) = Rem L (fderiv ℝ f) v := by
  funext z
  have hd := hf.differentiable (by simp)
  have h1 : HasFDerivAt (fun z => f (z - v)) (fderiv ℝ f (z - v)) z := by
    have := (hd (z - v)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const v)
    rwa [ContinuousLinearMap.comp_id] at this
  have h2 : HasFDerivAt (fun z => ∑ l ∈ Finset.range L, ((-1 : ℝ) ^ l / l.factorial) • ddn l f v z)
      (∑ l ∈ Finset.range L, ((-1 : ℝ) ^ l / l.factorial) • ddn l (fderiv ℝ f) v z) z := by
    refine HasFDerivAt.fun_sum fun l _ => ?_
    have hl := ((contDiff_ddn l hf v).differentiable (by simp) z).hasFDerivAt
    rw [fderiv_ddn l hf] at hl
    exact hl.const_smul _
  exact (h1.sub h2).fderiv

/-- **The remainder is bounded by the `L`-th derivative.** -/
theorem rem_bound (L : ℕ) : ∀ {f : (Dir → ℝ) → F}, ContDiff ℝ ∞ f → ∀ {B : ℝ},
    (∀ y, ‖iteratedFDeriv ℝ L f y‖ ≤ B) → ∀ v z, ‖Rem L f v z‖ ≤ B * ‖v‖ ^ L := by
  induction L with
  | zero =>
    intro f _ B hB v z
    have h := hB (z - v)
    rw [norm_iteratedFDeriv_zero] at h
    simpa [Rem] using h
  | succ L ih =>
    intro f hf B hB v z
    have hd := hf.differentiable (by simp)
    have hdv := contDiff_dd hf v
    have hB' : ∀ y, ‖iteratedFDeriv ℝ L (dd f v) y‖ ≤ B * ‖v‖ := fun y => by
      have h1 := norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ f) (c := v) (x := y) (N := ∞) (n := L)
        ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt) (le_infty_nat L)
      rw [norm_iteratedFDeriv_fderiv] at h1
      calc ‖iteratedFDeriv ℝ L (dd f v) y‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (L + 1) f y‖ := h1
        _ ≤ ‖v‖ * B := mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
        _ = B * ‖v‖ := mul_comm _ _
    have hih := fun s : ℝ => ih hdv hB' (s • v) z
    -- the function of `s`
    let T : ℝ → F := fun s => f (z - s • v) -
      ∑ l ∈ Finset.range (L + 1), ((-1 : ℝ) ^ l / l.factorial * s ^ l) • ddn l f v z
    let T' : ℝ → F := fun s => -Rem L (dd f v) (s • v) z
    have hT : ∀ s, T s = Rem (L + 1) f (s • v) z := fun s => by
      simp only [T, Rem]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ddn_smul_dir l hf, Pi.smul_apply, smul_smul]
    have hT' : ∀ s, HasDerivAt T (T' s) s := fun s => by
      have a1 : HasDerivAt (fun s : ℝ => z - s • v) (-v) s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_sub z
      have b1 := (hd (z - s • v)).hasFDerivAt.comp_hasDerivAt s a1
      have b2 : HasDerivAt (fun s => ∑ l ∈ Finset.range (L + 1), ((-1 : ℝ) ^ l / l.factorial * s ^ l) •
          ddn l f v z) (∑ l ∈ Finset.range (L + 1), ((-1 : ℝ) ^ l / l.factorial * (l * s ^ (l - 1))) •
          ddn l f v z) s := by
        refine HasDerivAt.fun_sum fun l _ => ?_
        exact ((hasDerivAt_pow l s).const_mul _).smul_const _
      have hS : ∑ l ∈ Finset.range (L + 1), ((-1 : ℝ) ^ l / l.factorial * (l * s ^ (l - 1))) • ddn l f v z =
          -∑ l ∈ Finset.range L, ((-1 : ℝ) ^ l / l.factorial) • ddn l (dd f v) (s • v) z := by
        rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ddn_succ, ddn_smul_dir l (contDiff_dd hf v), Pi.smul_apply, smul_smul, ← neg_smul]
        congr 1
        rw [Nat.factorial_succ, Nat.add_sub_cancel]
        push_cast
        field_simp
        ring
      have e : T' s = fderiv ℝ f (z - s • v) (-v) -
          ∑ l ∈ Finset.range (L + 1), ((-1 : ℝ) ^ l / l.factorial * (l * s ^ (l - 1))) • ddn l f v z := by
        rw [hS]
        simp only [T', Rem, map_neg, dd]
        abel
      rw [e]
      exact b1.sub b2
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := T) (f' := T') (a := 0) (b := 1)
      (C := B * ‖v‖ ^ (L + 1)) (fun s _ => (hT' s).hasDerivWithinAt) (fun s hs => by
        simp only [T', norm_neg]
        refine (hih s).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_pow, pow_succ]
        have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z)
        have hs1 : s ^ L ≤ 1 := pow_le_one₀ hs.1 hs.2.le
        have := mul_le_mul_of_nonneg_left hs1 (pow_nonneg (norm_nonneg v) L)
        calc B * ‖v‖ * (s ^ L * ‖v‖ ^ L) = B * ‖v‖ * (‖v‖ ^ L * s ^ L) := by ring
          _ ≤ B * ‖v‖ * (‖v‖ ^ L * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1
              (pow_nonneg (norm_nonneg v) L)) (mul_nonneg hB0 (norm_nonneg v))
          _ = B * (‖v‖ ^ L * ‖v‖) := by ring) 1 (by simp)
    have h0 : T 0 = 0 := by
      simp [T, Finset.sum_range_succ', ddn_zero]
    simp only [h0, sub_zero, mul_one, hT, one_smul] at hmv
    exact hmv

/-- **The derivatives of the remainder.** -/
theorem rem_iter_bound (L q : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Dir → ℝ) → F},
    ContDiff ℝ ∞ f → ∀ {B : ℝ}, (∀ y, ‖iteratedFDeriv ℝ (q + L) f y‖ ≤ B) →
      ∀ v z, ‖iteratedFDeriv ℝ q (Rem L f v) z‖ ≤ B * ‖v‖ ^ L := by
  induction q with
  | zero =>
    intro F _ _ f hf B hB v z
    rw [norm_iteratedFDeriv_zero]
    exact rem_bound L hf (fun y => by have h := hB y; rwa [Nat.zero_add] at h) v z
  | succ q ih =>
    intro F _ _ f hf B hB v z
    rw [← norm_iteratedFDeriv_fderiv, fderiv_rem L hf v]
    refine ih (hf.fderiv_right (m := ∞) (by simp)) (fun y => ?_) v z
    rw [norm_iteratedFDeriv_fderiv, show q + L + 1 = q + 1 + L by omega]
    exact hB y

/-- **Taylor's formula with the remainder `Rem`.** -/
theorem taylor_eq (L : ℕ) {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (z d : Dir → ℝ) :
    f (z + d) = ∑ l ∈ Finset.range L, (1 / (l.factorial : ℝ)) • ddn l f d z + Rem L f (-d) z := by
  have h : ∀ l, ((-1 : ℝ) ^ l / l.factorial) • ddn l f (-d) z = (1 / (l.factorial : ℝ)) • ddn l f d z := by
    intro l
    rw [show -d = (-1 : ℝ) • d by simp, ddn_smul_dir l hf, Pi.smul_apply, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, ← mul_pow]
    norm_num
  simp only [Rem, sub_neg_eq_add, ← h]
  abel

/-! ## Directional derivatives in coordinates -/

/-- The unit vector `e_a`. -/
def ev (a : Dir) : Dir → ℝ := Pi.single a 1

theorem vec_eq_sum (v : Dir → ℝ) : v = ∑ a, v a • ev a := by
  funext k
  simp [ev, Finset.sum_apply, Pi.single_apply]

theorem dd_coord (f : (Dir → ℝ) → F) (v : Dir → ℝ) : dd f v = ∑ a, v a • dd f (ev a) := by
  funext z
  simp only [dd, Finset.sum_apply, Pi.smul_apply]
  conv_lhs => rw [vec_eq_sum v]
  rw [map_sum]
  simp

theorem dd_sum_fun {ι : Type} (s : Finset ι) {g : ι → (Dir → ℝ) → F} (hg : ∀ i ∈ s, Differentiable ℝ (g i))
    (c : ι → ℝ) (v : Dir → ℝ) : dd (∑ i ∈ s, c i • g i) v = ∑ i ∈ s, c i • dd (g i) v := by
  funext z
  have h : fderiv ℝ (fun y => ∑ i ∈ s, c i • g i y) z = ∑ i ∈ s, c i • fderiv ℝ (g i) z :=
    (HasFDerivAt.fun_sum (u := s) (fun i hi => ((hg i hi) z).hasFDerivAt.const_smul (c i))).fderiv
  have hs : (∑ i ∈ s, c i • g i) = fun y => ∑ i ∈ s, c i • g i y := by
    funext y; simp [Finset.sum_apply]
  simp only [dd, Finset.sum_apply, Pi.smul_apply]
  rw [hs, h]
  simp

theorem ddn_one (f : (Dir → ℝ) → F) (v z : Dir → ℝ) : ddn 1 f v z = ∑ a, v a • dd f (ev a) z := by
  rw [ddn_succ', ddn_zero, dd_coord]
  simp [Finset.sum_apply]

theorem ddn_two {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v z : Dir → ℝ) :
    ddn 2 f v z = ∑ a, ∑ b, (v a * v b) • dd (dd f (ev b)) (ev a) z := by
  have h1 : dd f v = ∑ b, v b • dd f (ev b) := dd_coord f v
  have h2 : ∀ a, dd (∑ b, v b • dd f (ev b)) (ev a) = ∑ b, v b • dd (dd f (ev b)) (ev a) := fun a =>
    dd_sum_fun (g := fun b => dd f (ev b)) _ (fun b _ => (contDiff_dd hf _).differentiable (by simp)) _ _
  rw [ddn_succ', ddn_succ', ddn_zero, dd_coord (dd f v), h1]
  simp only [h2, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]

theorem ddn_three {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (v z : Dir → ℝ) :
    ddn 3 f v z = ∑ a, ∑ b, ∑ c, (v a * v b * v c) • dd (dd (dd f (ev c)) (ev b)) (ev a) z := by
  have k1 : ∀ b, dd (dd f v) (ev b) = ∑ c, v c • dd (dd f (ev c)) (ev b) := fun b => by
    rw [dd_coord f v]
    exact dd_sum_fun (g := fun c => dd f (ev c)) _ (fun c _ => (contDiff_dd hf _).differentiable (by simp)) _ _
  have k2 : ∀ a b, dd (dd (dd f v) (ev b)) (ev a) = ∑ c, v c • dd (dd (dd f (ev c)) (ev b)) (ev a) :=
    fun a b => by
      rw [k1 b]
      exact dd_sum_fun (g := fun c => dd (dd f (ev c)) (ev b)) _
        (fun c _ => (contDiff_dd (contDiff_dd hf _) _).differentiable (by simp)) _ _
  rw [ddn_succ, ddn_two (contDiff_dd hf v)]
  simp only [k2, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]

end YMFlow.M3.Proofs.Insert
