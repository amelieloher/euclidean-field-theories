module

public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Defs.LocalTerms
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Symbols, the transverse inverse, the Fourier pairing and test fields

the working note for M1, Definition 4.1 (the text quoted from sections/06-linear.tex:19-27 and the paragraphs
"Norms" and "Realization (b)"). All operators here act in the same way on each component, so they are
real kernels (`Kern`) and their symbols are complex `4 × 4` matrices.

* `Kern.symbolK`: the symbol `Ŷ(k)_{ii'} = Σ_z Y((0,i),(z,i')) e^{ik·z}`, the convention of the Core's
  `LocalTerms.symbol` (`LocalTerms.symbol_eq_symbolK`); `Kern.act_wave` shows that a translation
  invariant kernel with summable rows maps the plane wave `e^{ik·x} v` to `e^{ik·x} Ŷ(k) v`.
* `projOf h`, `piOf h`: the orthogonal projections onto `h` and onto its complement; `Π(k) = piOf (h(k))`.
* `transInvMat Y h = (Y + P_h)⁻¹ - P_h`, the transverse inverse; `transInvMat_mulVec_self`,
  `transInvMat_mul` and `transInvMat_unique` show that it is the matrix which vanishes on `h` and
  inverts `Y` on the complement of `h`, whenever `Y h = 0`, `h* Y = 0` and `Y` is invertible on the
  complement (`IsUnit (Y + P_h).det`).
* `fourierField`, `covKernel`, `fourierPair`: `Â(k)`, the kernel `Y(e,e')` of a symbol and the pairing
  `(2π)^{-4} ∫ f̂* Y ĝ dk`; `fourierPair_eq_sum` shows that for finitely supported fields the pairing
  is the finite sum `Σ_{e,e'} f_e f_{e'} Y(e,e')`.
* `IsTestField`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder

namespace YMFlow

/-! ## Plane waves and symbols -/

/-- `k·x = Σ_a k_a x_a` for a real momentum `k` and a point `x` of `ℤ⁴`. -/
def kdot (k : Dir → ℝ) (x : Pt ℤ) : ℝ := ∑ a, k a * (x a : ℝ)

/-- The plane wave `e^{ik·x}`. -/
def ewave (k : Dir → ℝ) (x : Pt ℤ) : ℂ := Complex.exp ((kdot k x : ℂ) * Complex.I)

/-- The symbol `Ŷ(k)_{ii'} = Σ_z Y((0,i),(z,i')) e^{ik·z}` of a kernel (note, Definition 4.1, quoting
sections/06-linear.tex:19): the same formula as the Core's `LocalTerms.symbol`. A `tsum`; it converges
absolutely when the rows of `Y` are summable, which is the case for every form of the class (e.class). -/
def Kern.symbolK (Y : Kern) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => ∑' z : Pt ℤ,
    (Y (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))

/-- The symbol of the Core's local terms is the symbol of their kernel. -/
theorem LocalTerms.symbol_eq_symbolK {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) :
    W.symbol = W.kernel.symbolK := rfl

theorem exp_I_sum_eq_ewave (k : Dir → ℝ) (z : Pt ℤ) :
    Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) = ewave k z := by
  unfold ewave kdot
  congr 1
  push_cast
  ring

theorem ewave_add (k : Dir → ℝ) (x z : Pt ℤ) : ewave k (x + z) = ewave k x * ewave k z := by
  unfold ewave kdot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem norm_ewave (k : Dir → ℝ) (x : Pt ℤ) : ‖ewave k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A translation invariant kernel with summable rows maps the plane wave `e^{ik·x} v` to
`e^{ik·x} Ŷ(k) v` (note, Definition 4.1, sections/06-linear.tex:19): the characterisation of the
symbol. The plane wave is the complex field `(x',i') ↦ e^{ik·x'} v_{i'}`; the series converges. -/
theorem Kern.hasSum_wave (Y : Kern) (hY : Y.TransInv)
    (hs : ∀ i i', Summable fun z : Pt ℤ => Y (0, i) (z, i'))
    (k : Dir → ℝ) (v : Dir → ℂ) (x : Pt ℤ) (i : Dir) :
    HasSum (fun f : Link ℤ => (Y (x, i) f : ℂ) * (ewave k f.1 * v f.2))
      (ewave k x * (Y.symbolK k *ᵥ v) i) := by
  have hrow : ∀ i', Summable fun z : Pt ℤ => (Y (0, i) (z, i') : ℂ) * ewave k z := by
    intro i'
    refine Summable.of_norm_bounded (hs i i').norm fun z => ?_
    rw [norm_mul, norm_ewave, mul_one, Complex.norm_real]
  have hslice : ∀ i', HasSum (fun x' : Pt ℤ => (Y (x, i) (x', i') : ℂ) * (ewave k x' * v i'))
      (ewave k x * (Y.symbolK k i i' * v i')) := by
    intro i'
    have h1 : HasSum (fun z : Pt ℤ => (Y (0, i) (z, i') : ℂ) * ewave k z) (Y.symbolK k i i') := by
      have h := (hrow i').hasSum
      have e : Y.symbolK k i i' = ∑' z : Pt ℤ, (Y (0, i) (z, i') : ℂ) * ewave k z := by
        simp only [Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave]
      rw [e]
      exact h
    have h2 := (h1.mul_right (v i')).mul_left (ewave k x)
    rw [← (Equiv.addLeft x).hasSum_iff]
    refine h2.congr_fun fun z => ?_
    have ht := hY x (0, i) (z, i')
    simp only [zero_add] at ht
    simp only [Function.comp_apply, Equiv.coe_addLeft, ewave_add, add_comm x z, ht]
    ring
  have hpieces : ∀ i', HasSum
      (fun f : Link ℤ => if f.2 = i' then (Y (x, i) f : ℂ) * (ewave k f.1 * v f.2) else 0)
      (ewave k x * (Y.symbolK k i i' * v i')) := by
    intro i'
    have hinj : Function.Injective (fun x' : Pt ℤ => ((x', i') : Link ℤ)) :=
      fun a b h => (Prod.mk.inj h).1
    rw [← hinj.hasSum_iff]
    · refine (hslice i').congr_fun fun x' => ?_
      simp
    · intro f hf
      have hne : f.2 ≠ i' := fun h => hf ⟨f.1, Prod.ext rfl h.symm⟩
      simp [hne]
  have hall := hasSum_sum (s := Finset.univ) fun i' _ => hpieces i'
  convert hall using 1
  · funext f
    rw [Finset.sum_ite_eq]
    simp
  · simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-! ## The projections `P_h`, `Π` and the transverse inverse -/

/-- The orthogonal projection `P_h = h h* / (h* h)` onto the line of a vector `h ∈ ℂ⁴`; zero if
`h = 0` (then `(h* h)⁻¹ = 0`). -/
def projOf (h : Dir → ℂ) : Matrix Dir Dir ℂ := (star h ⬝ᵥ h)⁻¹ • vecMulVec h (star h)

/-- The orthogonal projection `1 - P_h` onto the complement of `h`. -/
def piOf (h : Dir → ℂ) : Matrix Dir Dir ℂ := 1 - projOf h

/-- `Π(k)`, the orthogonal projection onto the complement of `h(k)` (note, Definition 4.1, quoting
sections/06-linear.tex:21). For `k ∈ [-π,π]⁴`, `h(k) = 0` only at `k = 0`, where `Π(0) = 1`;
the note does not use `Π(0)`. -/
def piK (k : Dir → ℝ) : Matrix Dir Dir ℂ := piOf (hvec k)

/-- The transverse inverse of a matrix `Y` with respect to `h` (note, Definition 4.1, "Norms"):
`(Y + P_h)⁻¹ - P_h`. If `Y h = 0`, `h* Y = 0` and `Y` is invertible on the complement of `h`, it is
the matrix which vanishes on `h` and inverts `Y` on the complement (`transInvMat_mulVec_self`,
`transInvMat_mul`, `transInvMat_unique`). For `h = 0` it is `0` (the note puts `C_K(0) = 0`). -/
def transInvMat (Y : Matrix Dir Dir ℂ) (h : Dir → ℂ) : Matrix Dir Dir ℂ :=
  if h = 0 then 0 else (Y + projOf h)⁻¹ - projOf h

/-- The transverse inverse `C_K(k)` of a translation invariant form `K` (note, Definition 4.1,
"Norms", and sections/06-linear.tex:29). -/
def Kern.transInv (K : Kern) (k : Dir → ℝ) : Matrix Dir Dir ℂ := transInvMat (K.symbolK k) (hvec k)

theorem projOf_mulVec_self {h : Dir → ℂ} (hh : h ≠ 0) : projOf h *ᵥ h = h := by
  have hs : star h ⬝ᵥ h ≠ 0 := fun h0 => hh (dotProduct_star_self_eq_zero.1 h0)
  unfold projOf
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, inv_mul_cancel₀ hs,
    one_smul]

theorem projOf_mul_eq_zero {h : Dir → ℂ} {Y : Matrix Dir Dir ℂ} (hY : star h ᵥ* Y = 0) :
    projOf h * Y = 0 := by
  unfold projOf
  rw [Matrix.smul_mul, vecMulVec_mul, hY]
  ext i j
  simp

theorem mul_projOf {h : Dir → ℂ} (X : Matrix Dir Dir ℂ) :
    X * projOf h = (star h ⬝ᵥ h)⁻¹ • vecMulVec (X *ᵥ h) (star h) := by
  unfold projOf
  rw [Matrix.mul_smul, mul_vecMulVec]

/-- The transverse inverse vanishes on `h`. -/
theorem transInvMat_mulVec_self {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hY : Y *ᵥ h = 0)
    (hu : IsUnit (Y + projOf h).det) : transInvMat Y h *ᵥ h = 0 := by
  by_cases hh : h = 0
  · simp [transInvMat, hh]
  have hA : (Y + projOf h) *ᵥ h = h := by rw [add_mulVec, hY, projOf_mulVec_self hh, zero_add]
  have hAi : (Y + projOf h)⁻¹ *ᵥ h = h := by
    have e := congrArg ((Y + projOf h)⁻¹ *ᵥ ·) hA
    simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at e
    exact e.symm
  rw [transInvMat, if_neg hh, sub_mulVec, hAi, projOf_mulVec_self hh, sub_self]

/-- The transverse inverse inverts `Y` on the complement of `h`: `C Y = Π`. -/
theorem transInvMat_mul {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hh : h ≠ 0) (hY : Y *ᵥ h = 0)
    (hY' : star h ᵥ* Y = 0) (hu : IsUnit (Y + projOf h).det) :
    transInvMat Y h * Y = piOf h := by
  have hA : (Y + projOf h) *ᵥ h = h := by rw [add_mulVec, hY, projOf_mulVec_self hh, zero_add]
  have hAi : (Y + projOf h)⁻¹ *ᵥ h = h := by
    have e := congrArg ((Y + projOf h)⁻¹ *ᵥ ·) hA
    simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at e
    exact e.symm
  have hP : (Y + projOf h)⁻¹ * projOf h = projOf h := by
    rw [mul_projOf, hAi]
    rfl
  have h1 : (Y + projOf h)⁻¹ * (Y + projOf h) = 1 := nonsing_inv_mul _ hu
  rw [Matrix.mul_add, hP] at h1
  rw [transInvMat, if_neg hh, Matrix.sub_mul, projOf_mul_eq_zero hY', sub_zero, piOf,
    eq_sub_of_add_eq h1]

/-- Uniqueness: a matrix which vanishes on `h` and satisfies `X Y = Π` is the transverse inverse. -/
theorem transInvMat_unique {Y X : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hh : h ≠ 0) (hY : Y *ᵥ h = 0)
    (hY' : star h ᵥ* Y = 0) (hu : IsUnit (Y + projOf h).det) (hX : X *ᵥ h = 0)
    (hXY : X * Y = piOf h) : X = transInvMat Y h := by
  have key : ∀ Z : Matrix Dir Dir ℂ, Z *ᵥ h = 0 → Z * Y = piOf h →
      Z * (Y + projOf h) = piOf h := by
    intro Z hZ hZY
    rw [Matrix.mul_add, hZY, mul_projOf, hZ]
    simp
  have h1 := key X hX hXY
  have h2 := key _ (transInvMat_mulVec_self hY hu) (transInvMat_mul hh hY hY' hu)
  calc X = X * (Y + projOf h) * (Y + projOf h)⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = transInvMat Y h * (Y + projOf h) * (Y + projOf h)⁻¹ := by rw [h1, h2]
    _ = transInvMat Y h := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

/-! ## Fourier transforms, kernels of symbols, the pairing -/

/-- `Â_i(k) = Σ_x A_{(x,i)} e^{-ik·x}` (note, Definition 4.1, quoting sections/06-linear.tex:19). A
`tsum`, used for finitely supported fields and for test fields, where it converges absolutely; the
note's mean-square limit for general square summable fields is not needed in the statements written
here. -/
def fourierField (A : Field ℤ ℝ) (k : Dir → ℝ) : Dir → ℂ :=
  fun i => ∑' x : Pt ℤ, (A (x, i) : ℂ) * star (ewave k x)

/-- The Euclidean norm `|k|` of a real momentum (note, Definition 4.1, "Norms": "For real `k`, `|k|` is
the Euclidean norm"). Mathlib's `‖k‖` on `Dir → ℝ` is the largest coordinate, not this norm. -/
def kEuc (k : Dir → ℝ) : ℝ := Real.sqrt (∑ i, k i ^ 2)

/-- The cube `[-π,π]⁴` of momenta. -/
def kbox : Set (Dir → ℝ) := Set.Icc (fun _ => -Real.pi) fun _ => Real.pi

/-- The normalised measure `(2π)^{-4} dk` on `[-π,π]⁴` of Fact 2.1. -/
def fourierMeasure : MeasureTheory.Measure (Dir → ℝ) :=
  ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) • MeasureTheory.volume.restrict kbox

/-- The square summable complex functions on `ℤ⁴` (one component of a field), `ℓ²(ℤ⁴)`. -/
abbrev FourierSeq : Type := lp (fun _ : Pt ℤ => ℂ) 2

/-- `L²([-π,π]⁴, (2π)^{-4} dk)`. -/
abbrev FourierL2 : Type := MeasureTheory.Lp ℂ 2 fourierMeasure

/-- The kernel `Y((x,i),(x',i')) = (2π)^{-4} ∫ e^{ik·(x-x')} Y(k)_{ii'} dk` of a symbol `Y` (note,
Definition 4.1, Realization (b)); `e^{ik·(x-x')}` is written `e^{ik·x} \overline{e^{ik·x'}}`. The note
proves that the integral is real for the symbols it uses; the definition takes the real part. -/
def covKernel (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) : Kern := fun e e' =>
  ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * star (ewave k e'.1) * Y k e.2 e'.2).re

/-- The pairing `⟨f, Y g⟩ = (2π)^{-4} ∫ f̂(k)* Y(k) ĝ(k) dk` (note, Definition 4.1, Realization (b);
for `Y = C_K` this is the definition of `⟨f, C_K f⟩`). Real part, as in `covKernel`. -/
def fourierPair (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (f g : Field ℤ ℝ) : ℝ :=
  ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, star (fourierField f k) ⬝ᵥ (Y k *ᵥ fourierField g k)).re

/-- The Fourier transform of a field supported on `s × Dir` is a finite sum. -/
theorem fourierField_eq_sum (A : Field ℤ ℝ) (s : Finset (Pt ℤ))
    (hA : ∀ x i, x ∉ s → A (x, i) = 0) (k : Dir → ℝ) (i : Dir) :
    fourierField A k i = ∑ x ∈ s, (A (x, i) : ℂ) * star (ewave k x) := by
  unfold fourierField
  rw [tsum_eq_sum (s := s)]
  intro x hx
  simp [hA x i hx]

theorem continuous_ewave (x : Pt ℤ) : Continuous fun k : Dir → ℝ => ewave k x := by
  unfold ewave kdot
  fun_prop

/-- For a field supported on `s × Dir` and a symbol with integrable entries, the pairing is the finite
sum `Σ_{e,e'} f_e f_{e'} Y(e,e')` (note, Definition 4.1, Realization (b), "by Fubini's theorem"):
the characterisation of `fourierPair` and `covKernel`. -/
theorem fourierPair_eq_sum (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (f : Field ℤ ℝ) (s : Finset (Pt ℤ))
    (hf : ∀ x i, x ∉ s → f (x, i) = 0) :
    fourierPair Y f f = ∑ i, ∑ i', ∑ x ∈ s, ∑ x' ∈ s,
      f (x, i) * f (x', i') * covKernel Y (x, i) (x', i') := by
  have hI : ∀ k, star (fourierField f k) ⬝ᵥ (Y k *ᵥ fourierField f k) =
      ∑ i, ∑ i', ∑ x ∈ s, ∑ x' ∈ s, ((f (x, i) * f (x', i') : ℝ) : ℂ) *
        (ewave k x * star (ewave k x') * Y k i i') := by
    intro k
    simp only [dotProduct, mulVec, Pi.star_apply, fourierField_eq_sum f s hf k, star_sum,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [Complex.conj_conj]
    push_cast
    ring
  have hint : ∀ (i i' : Dir) (x x' : Pt ℤ) (a : ℝ), Integrable
      (fun k => (a : ℂ) * (ewave k x * star (ewave k x') * Y k i i')) (volume.restrict kbox) := by
    intro i i' x x' a
    refine Integrable.const_mul ?_ _
    refine (hY i i').bdd_mul (c := 1) ?_ ?_
    · exact ((continuous_ewave x).mul (continuous_ewave x').star).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun k => ?_
      rw [norm_mul, norm_star, norm_ewave, norm_ewave, one_mul]
  unfold fourierPair
  simp_rw [hI]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => hint i i' x x' _]
  simp_rw [integral_finsetSum _ fun i' _ => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun x' _ => hint _ i' x x' _]
  simp_rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => hint _ _ x x' _]
  simp_rw [integral_finsetSum _ fun x' _ => hint _ _ _ x' _, integral_const_mul, Complex.re_sum,
    Complex.re_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  unfold covKernel
  ring

/-! ## Test fields -/

/-- A test field (note, Definition 4.1, quoting sections/06-linear.tex:27): `|f_e| ≤ C e^{-c|e|}` for
some `c, C > 0`, and `⟨f, ∇φ⟩ = 0` for every finitely supported `φ`. Here `|e|` is the distance of the
base point of `e` from the origin in the maximum norm (the Core's `ldist`); another norm changes `c`. -/
def IsTestField (f : Field ℤ ℝ) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ e : Link ℤ, |f e| ≤ C * Real.exp (-c * (ldist e (0, e.2) : ℝ))) ∧
    ∀ φ : Pt ℤ →₀ ℝ, l2inner f (gradFin φ) = 0

end YMFlow
