module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The logarithm of the partition function is superadditive

Paper `paper/phi44eps.tex`, line 4637. `logPartition g b J h Λ` is the logarithm of the partition function in the finite set `Λ ⊂ ℤ³`, in the uniform field `h ≥ 0`.

* `logPartition_union`: `log Z(Λ₁) + log Z(Λ₂) ≤ log Z(Λ₁ ∪ Λ₂)` for disjoint sets. The interaction between the two sets is `E = ∑ J(x-y)φ(x)φ(y)`; its mean without it is
  nonnegative by the first inequality of Griffiths, and `e^E ≥ 1 + E`.
* `logPartition_image_add`: invariance under translations.
* `exists_logPartition_le`: `log Z(Λ) ≤ K|Λ|`, since `½⟨φ,Jφ⟩ ≤ ½(∑|J|)∑φ²`.
-/

public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Pressure

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The partition function as a real integral. -/
private def realPartition (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ℝ := ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X

private theorem realPartition_submatrix (e : Y ≃ X) (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    realPartition g b (J.submatrix e e) (fun y => h (e y)) = realPartition g b J h := by
  have hE (φ : X → ℝ) : ferroExponent (J.submatrix e e) (fun y => h (e y)) (fun y => φ (e y)) = ferroExponent J h φ := by
    unfold ferroExponent
    rw [← e.sum_comp fun x => ∑ y, J x y * φ x * φ y, ← e.sum_comp fun x => h x * φ x]
    congr 2
    exact sum_congr rfl fun x _ => e.sum_comp fun y => J (e x) y * φ (e x) * φ y
  have hp := measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e
  unfold realPartition ferroRef
  rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [← hE]
  congr 2
  exact funext fun y => (Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e φ y).symm

/-- The exponent of a decoupled ferromagnet is the sum of the exponents of the parts. -/
private theorem ferroExponent_split (p : X → Prop) [DecidablePred p] {J : Matrix X X ℝ} (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) (h φ : X → ℝ) :
    ferroExponent J h φ =
      ferroExponent (J.submatrix Subtype.val Subtype.val) (fun x : {x // p x} => h x) (fun x => φ x) +
        ferroExponent (J.submatrix Subtype.val Subtype.val) (fun x : {x // ¬p x} => h x) (fun x => φ x) := by
  have split : ∀ f : X → ℝ, ∑ x, f x = ∑ x : {x // p x}, f x + ∑ x : {x // ¬p x}, f x := fun f =>
    (Fintype.sum_subtype_add_sum_subtype p f).symm
  have h1 : ∀ x : {x // p x}, ∑ y, J x y * φ x * φ y = ∑ y : {x // p x}, J x y * φ x * φ y := fun x => by
    rw [split, add_eq_left]
    exact Finset.sum_eq_zero fun y _ => by rw [(hJ x y x.2 y.2).1]; ring
  have h2 : ∀ x : {x // ¬p x}, ∑ y, J x y * φ x * φ y = ∑ y : {x // ¬p x}, J x y * φ x * φ y := fun x => by
    rw [split, add_eq_right]
    exact Finset.sum_eq_zero fun y _ => by rw [(hJ y x y.2 x.2).2]; ring
  unfold ferroExponent
  rw [split fun x => ∑ y, J x y * φ x * φ y, split fun x => h x * φ x, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun x _ => h2 x]
  simp only [Matrix.submatrix_apply]
  ring

/-- Without couplings between two parts the partition function is a product. -/
private theorem realPartition_split (p : X → Prop) [DecidablePred p] (g : ℝ≥0∞) (b : ℝ) {J : Matrix X X ℝ}
    (hJ : ∀ x y, p x → ¬p y → J x y = 0 ∧ J y x = 0) (h : X → ℝ) :
    realPartition g b J h = realPartition g b (J.submatrix Subtype.val Subtype.val) (fun x : {x // p x} => h x) *
      realPartition g b (J.submatrix Subtype.val Subtype.val) fun x : {x // ¬p x} => h x := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : X => singleSpin g b) p
  unfold realPartition ferroRef
  rw [← integral_prod_mul, ← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ferroExponent_split p hJ, Real.exp_add]
  rfl

private theorem expBounded_apply (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  rw [one_mul, one_mul]
  linarith [Real.add_one_le_exp (∑ y, |φ y|)]

end General

/-- The partition function increases with the entries of the matrix off the diagonal, in a field `h ≥ 0`. -/
private theorem realPartition_mono {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J K : Matrix X X ℝ} {h : X → ℝ} (hK : IsFerromagnetic K)
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x y, K x y ≤ J x y) : realPartition g b K h ≤ realPartition g b J h := by
  have hE (φ : X → ℝ) : ferroExponent J h φ = ferroExponent K h φ + ferroExponent (J - K) 0 φ := by
    simp only [ferroExponent, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    ring
  have hG := griffithsInequalities_ferroLaw hg b hK hh
  have h1 : 0 ≤ ∫ φ, ferroExponent (J - K) 0 φ ∂ferroLaw g b K h := by
    have hi (x y : X) : Integrable (fun φ : X → ℝ => (J - K) x y * φ x * φ y) (ferroLaw g b K h) := by
      have := (integrable_ferroLaw hg b K h (F := fun φ => φ x * φ y) (by fun_prop) (expBounded_mul (expBounded_apply x) (expBounded_apply y))).const_mul ((J - K) x y)
      simpa only [mul_assoc] using this
    have he : ∫ φ, ferroExponent (J - K) 0 φ ∂ferroLaw g b K h = (∑ x, ∑ y, (J - K) x y * ∫ φ, φ x * φ y ∂ferroLaw g b K h) / 2 := by
      simp only [ferroExponent, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [integral_div, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hi x y]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [mul_assoc]
      exact integral_const_mul _ _
    rw [he]
    refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (sub_nonneg.2 (hle x y)) ?_) zero_le_two
    have := (hG 2 2 ![x, y] ![x, y]).1
    simpa [spinMoment, Fin.prod_univ_two] using this
  have hZ := integral_exp_ferroExponent_pos hg b K h
  rw [integral_ferroLaw hg, le_div_iff₀ hZ, zero_mul] at h1
  have hi := integrable_mul_exp_ferroExponent hg b K h (continuous_ferroExponent (J - K) 0) (expBounded_ferroExponent (J - K) 0)
  calc realPartition g b K h ≤ realPartition g b K h + ∫ φ, ferroExponent (J - K) 0 φ * Real.exp (ferroExponent K h φ) ∂ferroRef g b X := by linarith
    _ = ∫ φ, (Real.exp (ferroExponent K h φ) + ferroExponent (J - K) 0 φ * Real.exp (ferroExponent K h φ)) ∂ferroRef g b X :=
        (integral_add (integrable_exp_ferroExponent hg b K h) hi).symm
    _ ≤ realPartition g b J h := by
        refine integral_mono ((integrable_exp_ferroExponent hg b K h).add hi) (integrable_exp_ferroExponent hg b J h) fun φ => ?_
        simp only [hE φ, Real.exp_add]
        nlinarith [Real.add_one_le_exp (ferroExponent (J - K) 0 φ), Real.exp_pos (ferroExponent K h φ)]

/-! ### Finite sets of sites -/

/-- The logarithm of the partition function in the finite set `Λ`, in the uniform field `h`. -/
@[expose] def logPartition (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : ℝ) (Λ : Finset Site) : ℝ :=
  Real.log (ferroPartition g b (kernelMatrix J Λ) fun _ => h).toReal

private theorem logPartition_eq {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (h : ℝ) (Λ : Finset Site) :
    logPartition g b J h Λ = Real.log (realPartition g b (kernelMatrix J Λ) fun _ => h) := by
  rw [logPartition, ferroPartition_eq_ofReal hg, ENNReal.toReal_ofReal (integral_exp_ferroExponent_pos hg b _ _).le, realPartition]

theorem logPartition_empty {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (h : ℝ) : logPartition g b J h ∅ = 0 := by
  rw [logPartition_eq hg, realPartition]
  have : ∀ φ : (∅ : Finset Site) → ℝ, ferroExponent (kernelMatrix J ∅) (fun _ => h) φ = 0 := fun φ => by simp [ferroExponent]
  have h1 : (ferroRef g b (∅ : Finset Site)).real Set.univ = 1 := by
    rw [ferroRef, measureReal_def, Measure.pi_univ]
    simp
  simp [this, h1]

/-- The partition function is invariant under translations. -/
theorem logPartition_image_add {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (h : ℝ) (Λ : Finset Site) (a : Site) :
    logPartition g b J h (Λ.image (· + a)) = logPartition g b J h Λ := by
  let e : Λ ≃ (Λ.image (· + a) : Finset Site) :=
    ⟨fun x => ⟨x.1 + a, Finset.mem_image_of_mem _ x.2⟩,
      fun y => ⟨y.1 - a, by
        obtain ⟨x, hx, hy⟩ := Finset.mem_image.1 y.2
        rw [← hy, add_sub_cancel_right]
        exact hx⟩,
      fun x => Subtype.ext (add_sub_cancel_right _ _), fun y => Subtype.ext (sub_add_cancel _ _)⟩
  have h1 := realPartition_submatrix e g b (kernelMatrix J (Λ.image (· + a))) fun _ => h
  have h2 : (kernelMatrix J (Λ.image (· + a))).submatrix e e = kernelMatrix J Λ := by
    ext x y
    exact congrArg J (add_sub_add_right_eq_sub x.1 y.1 a)
  rw [logPartition_eq hg, logPartition_eq hg, ← h1, h2]

/-- The logarithm of the partition function is superadditive, for a ferromagnet in a uniform field `h ≥ 0`. -/
theorem logPartition_union {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Site → ℝ} (hJ : IsInteractionKernel J) {h : ℝ} (hh : 0 ≤ h) (A B : Finset Site)
    (hAB : Disjoint A B) : logPartition g b J h A + logPartition g b J h B ≤ logPartition g b J h (A ∪ B) := by
  classical
  let p : (A ∪ B : Finset Site) → Prop := fun y => y.1 ∈ A
  let K : Matrix (A ∪ B : Finset Site) (A ∪ B : Finset Site) ℝ := fun x y => if (p x ↔ p y) then kernelMatrix J (A ∪ B) x y else 0
  have hF := isFerromagnetic_kernelMatrix hJ (A ∪ B)
  have hK : IsFerromagnetic K := by
    refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
    · simp only [K, hF.1.apply x y, iff_comm (a := p y)]
    · simp only [K]
      split_ifs
      · exact hF.2 x y hxy
      · exact le_rfl
  have hKle : ∀ x y, K x y ≤ kernelMatrix J (A ∪ B) x y := fun x y => by
    simp only [K]
    split_ifs with hp
    · exact le_rfl
    · exact hF.2 x y fun hxy => hp (by rw [hxy])
  let e₁ : {y : (A ∪ B : Finset Site) // p y} ≃ A :=
    ⟨fun y => ⟨y.1.1, y.2⟩, fun x => ⟨⟨x.1, Finset.mem_union_left _ x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₂ : {y : (A ∪ B : Finset Site) // ¬p y} ≃ B :=
    ⟨fun y => ⟨y.1.1, (Finset.mem_union.1 y.1.2).resolve_left y.2⟩,
      fun x => ⟨⟨x.1, Finset.mem_union_right _ x.2⟩, Finset.disjoint_right.1 hAB x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have s₁ : K.submatrix Subtype.val Subtype.val = (kernelMatrix J A).submatrix e₁ e₁ := by
    ext x y
    exact ite_eq_left (iff_of_true x.2 y.2)
  have s₂ : K.submatrix Subtype.val Subtype.val = (kernelMatrix J B).submatrix e₂ e₂ := by
    ext x y
    exact ite_eq_left (iff_of_false x.2 y.2)
  have h1 := realPartition_split p g b (J := K) (fun x y hx hy => by simp [K, hx, hy]) fun _ => h
  rw [s₁, s₂, realPartition_submatrix e₁ g b _ fun _ => h, realPartition_submatrix e₂ g b _ fun _ => h] at h1
  have h2 := realPartition_mono hg b hK (fun _ => hh) hKle
  rw [h1] at h2
  have hA : 0 < realPartition g b (kernelMatrix J A) fun _ => h := integral_exp_ferroExponent_pos hg b _ _
  have hB : 0 < realPartition g b (kernelMatrix J B) fun _ => h := integral_exp_ferroExponent_pos hg b _ _
  rw [logPartition_eq hg, logPartition_eq hg, logPartition_eq hg, ← Real.log_mul hA.ne' hB.ne']
  exact Real.log_le_log (mul_pos hA hB) h2

/-- The exponent is at most a sum over single spins, with a constant that does not depend on the volume. -/
private theorem ferroExponent_kernelMatrix_le {J : Site → ℝ} (hs : Summable J) (h : ℝ) (Λ : Finset Site) (φ : Λ → ℝ) :
    ferroExponent (kernelMatrix J Λ) (fun _ => h) φ ≤ ((∑' x, |J x|) + |h|) * quadWeight φ := by
  have hs' : Summable fun x => |J x| := hs.abs
  set S := ∑' x, |J x| with hS
  have hrow (x : Λ) : ∑ y : Λ, |J (x.1 - y.1)| ≤ S := by
    rw [Finset.sum_coe_sort Λ fun y => |J (x.1 - y)|]
    have := (hs'.comp_injective (sub_right_injective (b := x.1))).sum_le_tsum Λ fun _ _ => abs_nonneg _
    refine this.trans (le_of_eq ?_)
    exact (Equiv.subLeft x.1).tsum_eq fun y => |J y|
  have hcol (y : Λ) : ∑ x : Λ, |J (x.1 - y.1)| ≤ S := by
    rw [Finset.sum_coe_sort Λ fun x => |J (x - y.1)|]
    have := (hs'.comp_injective (sub_left_injective (b := y.1))).sum_le_tsum Λ fun _ _ => abs_nonneg _
    refine this.trans (le_of_eq ?_)
    exact (Equiv.subRight y.1).tsum_eq fun y => |J y|
  have h1 : ∑ x, ∑ y, kernelMatrix J Λ x y * φ x * φ y ≤ S * ∑ x, φ x ^ 2 := by
    calc ∑ x, ∑ y, kernelMatrix J Λ x y * φ x * φ y
        ≤ ∑ x : Λ, ∑ y : Λ, (|J (x.1 - y.1)| * φ x ^ 2 / 2 + |J (x.1 - y.1)| * φ y ^ 2 / 2) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          change J (x.1 - y.1) * φ x * φ y ≤ _
          have h1 : |φ x * φ y| ≤ (φ x ^ 2 + φ y ^ 2) / 2 :=
            abs_le.2 ⟨by linarith only [sq_nonneg (φ x + φ y), add_sq (φ x) (φ y)], by linarith only [sq_nonneg (φ x - φ y), sub_sq (φ x) (φ y)]⟩
          have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (J (x.1 - y.1)))
          rw [← abs_mul, ← mul_assoc] at h2
          linarith only [h2, le_abs_self (J (x.1 - y.1) * φ x * φ y)]
      _ = (∑ x : Λ, (∑ y : Λ, |J (x.1 - y.1)|) * φ x ^ 2) / 2 + (∑ y : Λ, (∑ x : Λ, |J (x.1 - y.1)|) * φ y ^ 2) / 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_mul]
          congr 2
          exact Finset.sum_comm
      _ ≤ (∑ x : Λ, S * φ x ^ 2) / 2 + (∑ y : Λ, S * φ y ^ 2) / 2 := by
          gcongr with x _ y _
          · exact hrow x
          · exact hcol y
      _ = S * ∑ x, φ x ^ 2 := by rw [← Finset.mul_sum]; ring
  have h2 : ∑ x, h * φ x ≤ |h| * quadWeight φ := by
    rw [quadWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    rw [← sq_abs]
    nlinarith [sq_nonneg (|φ x| - 1), abs_nonneg (φ x)]
  have h3 : ∑ x, φ x ^ 2 ≤ quadWeight φ := Finset.sum_le_sum fun x _ => by linarith
  have h0 : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  unfold ferroExponent
  nlinarith [mul_le_mul_of_nonneg_left h3 hS0, mul_nonneg hS0 h0]

/-- The partition function is at most a product over the sites. -/
theorem exists_logPartition_le {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {J : Site → ℝ} (hs : Summable J) (h : ℝ) :
    ∃ K : ℝ, ∀ Λ : Finset Site, logPartition g b J h Λ ≤ K * Λ.card := by
  set c := (∑' x, |J x|) + |h|
  refine ⟨Real.log (∫ x, Real.exp (c * (1 + x ^ 2)) ∂singleSpin g b), fun Λ => ?_⟩
  have h1 : ∫ φ : Λ → ℝ, Real.exp (c * quadWeight φ) ∂ferroRef g b Λ = (∫ x, Real.exp (c * (1 + x ^ 2)) ∂singleSpin g b) ^ Λ.card := by
    simp only [quadWeight, Finset.mul_sum, Real.exp_sum, ferroRef]
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (c * (1 + x ^ 2))), Fintype.card_coe]
  have hpos := integral_exp_ferroExponent_pos hg b (kernelMatrix J Λ) fun _ => h
  rw [logPartition_eq hg, mul_comm, ← Real.log_pow, ← h1]
  refine Real.log_le_log hpos (integral_mono (integrable_exp_ferroExponent hg b _ _) (integrable_exp_quadWeight hg b c) fun φ => ?_)
  exact Real.exp_le_exp.2 (ferroExponent_kernelMatrix_le hs h Λ φ)

end Phi44Eps.Proofs.Pressure
