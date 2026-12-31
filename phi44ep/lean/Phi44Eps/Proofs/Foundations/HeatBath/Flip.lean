module

public import Phi44Eps.Proofs.Foundations.HeatBath.Resample
import Phi44Eps.Proofs.Foundations.HeatBath.Exp

/-!
# Order and flips under the heat-bath dynamics

Paper `paper/phi44eps.tex`, e.heatbath.flip, lines 9376–9383. With `n` sites and `M = ∑ₓ resample x` the semigroup is `e^{-tn} e^{tM}`, a series with nonnegative coefficients in the
powers of `M`. One application of `M` preserves increasing functions, and `δ(M f) ≤ (n - 1 + bJ) δf` at every site. So `δ(P_t f) ≤ e^{-tn} e^{t(n-1+bJ)} δf = e^{-t} e^{tbJ} δf`.
-/

public section

open scoped Matrix Nat

namespace Phi44Eps.Proofs.HeatBath

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The largest change under a flip -/

theorem abs_flip_le (f : (X → Bool) → ℝ) (x : X) (σ : X → Bool) : |f (Function.update σ x true) - f (Function.update σ x false)| ≤ flipChange f x :=
  le_ciSup (f := fun σ : X → Bool => |f (Function.update σ x true) - f (Function.update σ x false)|) (Set.finite_range _).bddAbove σ

omit [Fintype X] in
theorem flipChange_le {f : (X → Bool) → ℝ} {x : X} {c : ℝ} (h : ∀ σ, |f (Function.update σ x true) - f (Function.update σ x false)| ≤ c) : flipChange f x ≤ c :=
  ciSup_le h

theorem flipChange_nonneg (f : (X → Bool) → ℝ) (x : X) : 0 ≤ flipChange f x := (abs_nonneg _).trans (abs_flip_le f x fun _ => true)

/-! ### The sum of the resampling maps -/

variable (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ)

/-- The matrix of `∑ₓ resample x`. -/
@[expose] noncomputable def jumpMatrix : Matrix (X → Bool) (X → Bool) ℝ := isingRate b J h + (Fintype.card X : ℝ) • 1

theorem jumpMatrix_mulVec (f : (X → Bool) → ℝ) (σ : X → Bool) : (jumpMatrix b J h *ᵥ f) σ = ∑ x, resample b J h x f σ := by
  rw [jumpMatrix, Matrix.add_mulVec, Pi.add_apply, isingRate_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Finset.sum_sub_distrib]
  simp

theorem jumpMatrix_nonneg (σ τ : X → Bool) : 0 ≤ jumpMatrix b J h σ τ := by
  have h1 : jumpMatrix b J h σ τ = (jumpMatrix b J h *ᵥ Pi.single τ 1) σ := by simp [Matrix.mulVec_single]
  rw [h1, jumpMatrix_mulVec]
  have h2 (ρ : X → Bool) : (0 : ℝ) ≤ Pi.single (M := fun _ => ℝ) τ 1 ρ := by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  exact Finset.sum_nonneg fun x _ => add_nonneg (mul_nonneg (plusProb_nonneg b J h x σ) (h2 _)) (mul_nonneg (sub_nonneg.2 (plusProb_le_one b J h x σ)) (h2 _))

/-- `P_t = e^{-tn} e^{tM}`. -/
theorem isingHeatBath_eq (t : ℝ) : isingHeatBath b J h t = Real.exp (-(t * Fintype.card X)) • NormedSpace.exp (t • jumpMatrix b J h) := by
  rw [isingHeatBath, ← exp_add_smul_one, jumpMatrix, smul_add, smul_smul, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

theorem isingHeatBath_nonneg {t : ℝ} (ht : 0 ≤ t) (σ τ : X → Bool) : 0 ≤ isingHeatBath b J h t σ τ := by
  rw [isingHeatBath_eq]
  exact mul_nonneg (Real.exp_pos _).le (exp_apply_nonneg (fun a c => mul_nonneg ht (jumpMatrix_nonneg b J h a c)) σ τ)

theorem hasSum_isingHeatBath (t : ℝ) (f : (X → Bool) → ℝ) (σ : X → Bool) :
    HasSum (fun k : ℕ => (Real.exp (-(t * Fintype.card X)) * ((k ! : ℝ)⁻¹ * t ^ k)) * (jumpMatrix b J h ^ k *ᵥ f) σ) ((isingHeatBath b J h t *ᵥ f) σ) := by
  rw [isingHeatBath_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have := (hasSum_exp_mulVec (t • jumpMatrix b J h) f σ).mul_left (Real.exp (-(t * Fintype.card X)))
  simp only [smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at this
  convert this using 2 with k
  ring

/-- The constants are invariant. -/
theorem isingHeatBath_mulVec_const (t c : ℝ) : (isingHeatBath b J h t *ᵥ fun _ => c) = fun _ => c := by
  have h0 : (t • isingRate b J h) *ᵥ (fun _ => c) = 0 := by
    funext σ
    rw [Matrix.smul_mulVec, Pi.smul_apply, isingRate_mulVec]
    simp [resample, ← add_mul]
  funext σ
  refine (hasSum_exp_mulVec (t • isingRate b J h) (fun _ => c) σ).unique ?_
  convert hasSum_ite_eq (0 : ℕ) c using 2 with k
  cases k with
  | zero => simp
  | succ k => rw [pow_succ, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, ite_eq_right k.succ_ne_zero]

theorem isingHeatBath_sum (t : ℝ) (σ : X → Bool) : ∑ τ, isingHeatBath b J h t σ τ = 1 := by
  have := congrFun (isingHeatBath_mulVec_const b J h t 1) σ
  simpa [Matrix.mulVec, dotProduct] using this

/-- The semigroup is a contraction in the supremum norm. -/
theorem abs_isingHeatBath_mulVec_le {t : ℝ} (ht : 0 ≤ t) {f : (X → Bool) → ℝ} {c : ℝ} (hf : ∀ σ, |f σ| ≤ c) (σ : X → Bool) : |(isingHeatBath b J h t *ᵥ f) σ| ≤ c := by
  calc |∑ τ, isingHeatBath b J h t σ τ * f τ| ≤ ∑ τ, |isingHeatBath b J h t σ τ * f τ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ, isingHeatBath b J h t σ τ * c := Finset.sum_le_sum fun τ _ => by
        rw [abs_mul, abs_of_nonneg (isingHeatBath_nonneg b J h ht σ τ)]
        exact mul_le_mul_of_nonneg_left (hf τ) (isingHeatBath_nonneg b J h ht σ τ)
    _ = c := by rw [← Finset.sum_mul, isingHeatBath_sum, one_mul]

/-! ### Order -/

variable {b J}

omit [Fintype X] in
private theorem update_mono (x : X) (s : Bool) : Monotone fun σ : X → Bool => Function.update σ x s := by
  intro σ τ hστ y
  rcases eq_or_ne y x with rfl | hy
  · simp
  · simpa [hy] using hστ y

omit [Fintype X] in
private theorem update_false_le_true (x : X) (σ : X → Bool) : Function.update σ x false ≤ Function.update σ x true := by
  intro y
  rcases eq_or_ne y x with rfl | hy
  · simp
  · simp [hy]

theorem resample_mono (hJ : IsFerromagnetic J) (x : X) {f : (X → Bool) → ℝ} (hf : Monotone f) : Monotone (resample b J h x f) := by
  intro σ τ hστ
  have h1 := hf (update_mono x true hστ)
  have h2 := hf (update_mono x false hστ)
  have h3 := hf (update_false_le_true x τ)
  have h4 := plusProb_mono (b := b) h hJ x hστ
  have h5 := plusProb_nonneg b J h x σ
  have h6 := plusProb_le_one b J h x σ
  simp only [resample] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 h5, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h6), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h3)]

/-- "So `P_t` preserves increasing functions" (line 9378). -/
theorem isingHeatBath_mono (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) {f : (X → Bool) → ℝ} (hf : Monotone f) : Monotone (isingHeatBath b J h t *ᵥ f) := by
  have hk (k : ℕ) : Monotone (jumpMatrix b J h ^ k *ᵥ f) := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      intro σ τ hστ
      rw [pow_succ_mulVec, jumpMatrix_mulVec, jumpMatrix_mulVec]
      exact Finset.sum_le_sum fun x _ => resample_mono h hJ x ih hστ
  exact fun σ τ hστ => hasSum_le (fun k => mul_le_mul_of_nonneg_left (hk k hστ) (by positivity)) (hasSum_isingHeatBath b J h t f σ) (hasSum_isingHeatBath b J h t f τ)

/-! ### Flips -/

/-- One resampling (line 9380): the change under a flip at `z` is at most `δf(z) + b J(z,x) δf(x)`, and it is zero for `z = x`. -/
theorem abs_resample_flip_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (x z : X) (f : (X → Bool) → ℝ) (σ : X → Bool) :
    |resample b J h x f (Function.update σ z true) - resample b J h x f (Function.update σ z false)| ≤
      flipChange f z + b * (bondMatrix J z x * flipChange f x) - if x = z then flipChange f z else 0 := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [resample_update, bondMatrix_self]
  rw [ite_eq_right hxz, sub_zero, bondMatrix_symm hJ.1 z x, resample, resample]
  have hc (s u : Bool) : Function.update (Function.update σ z u) x s = Function.update (Function.update σ x s) z u := Function.update_comm hxz.symm _ _ _
  have e1 := abs_flip_le f z (Function.update σ x true)
  have e2 := abs_flip_le f z (Function.update σ x false)
  have e3 := abs_flip_le f x (Function.update σ z false)
  have e4 := abs_plusProb_flip_le h hb hJ x z σ
  have p0 := plusProb_nonneg b J h x (Function.update σ z true)
  have p1 := plusProb_le_one b J h x (Function.update σ z true)
  rw [← hc, ← hc] at e1 e2
  set p := plusProb b J h x (Function.update σ z true)
  set q := plusProb b J h x (Function.update σ z false)
  set A := f (Function.update (Function.update σ z true) x true)
  set B := f (Function.update (Function.update σ z true) x false)
  set A' := f (Function.update (Function.update σ z false) x true)
  set B' := f (Function.update (Function.update σ z false) x false)
  have key : p * A + (1 - p) * B - (q * A' + (1 - q) * B') = p * (A - A') + (1 - p) * (B - B') + (p - q) * (A' - B') := by ring
  rw [key]
  calc _ ≤ |p * (A - A')| + |(1 - p) * (B - B')| + |(p - q) * (A' - B')| := abs_add_three _ _ _
    _ ≤ p * flipChange f z + (1 - p) * flipChange f z + b * bondMatrix J x z * flipChange f x := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (sub_nonneg.2 p1)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 p0) (mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 p1)))
          (mul_le_mul e4 e3 (abs_nonneg _) ((abs_nonneg _).trans e4))
    _ = _ := by ring

/-- `δ(M f) ≤ (n - 1 + bJ) δf`. -/
theorem flipChange_jumpMatrix_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (f : (X → Bool) → ℝ) (z : X) :
    flipChange (jumpMatrix b J h *ᵥ f) z ≤ ((b • bondMatrix J + ((Fintype.card X : ℝ) - 1) • 1) *ᵥ flipChange f) z := by
  refine flipChange_le fun σ => ?_
  rw [jumpMatrix_mulVec, jumpMatrix_mulVec, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => abs_resample_flip_le h hb hJ x z f σ).trans (le_of_eq ?_))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  ring

omit [DecidableEq X] in
theorem mulVec_mono {A : Matrix X X ℝ} (hA : ∀ i j, 0 ≤ A i j) {v w : X → ℝ} (hvw : ∀ i, v i ≤ w i) (i : X) : (A *ᵥ v) i ≤ (A *ᵥ w) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvw j) (hA i j)

/-- **Flips** (e.heatbath.flip, line 9382): `δ(P_t f) ≤ e^{-t} e^{tbJ} δf` at every site, for functions of the configuration. -/
theorem flipChange_isingHeatBath_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) (f : (X → Bool) → ℝ) (x : X) :
    flipChange (isingHeatBath b J h t *ᵥ f) x ≤ Real.exp (-t) * (NormedSpace.exp ((t * b) • bondMatrix J) *ᵥ flipChange f) x := by
  set N : Matrix X X ℝ := b • bondMatrix J + ((Fintype.card X : ℝ) - 1) • 1 with hN
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hN0 (i j : X) : 0 ≤ N i j := by
    refine add_nonneg (mul_nonneg hb (bondMatrix_nonneg hJ i j)) (mul_nonneg (sub_nonneg.2 hcard) ?_)
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have hk (k : ℕ) (z : X) : flipChange (jumpMatrix b J h ^ k *ᵥ f) z ≤ (N ^ k *ᵥ flipChange f) z := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [pow_succ_mulVec, pow_succ_mulVec]
      exact (flipChange_jumpMatrix_le h hb hJ _ z).trans (mulVec_mono hN0 ih z)
  have hE : Real.exp (-t) * (NormedSpace.exp ((t * b) • bondMatrix J) *ᵥ flipChange f) x =
      Real.exp (-(t * Fintype.card X)) * (NormedSpace.exp (t • N) *ᵥ flipChange f) x := by
    rw [hN, smul_add, smul_smul, smul_smul, exp_add_smul_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hS := (hasSum_exp_mulVec (t • N) (flipChange f) x).mul_left (Real.exp (-(t * Fintype.card X)))
  rw [hE]
  refine flipChange_le fun σ => ?_
  have hD := (hasSum_isingHeatBath b J h t f (Function.update σ x true)).sub (hasSum_isingHeatBath b J h t f (Function.update σ x false))
  have hb' (k : ℕ) : |(Real.exp (-(t * Fintype.card X)) * ((k ! : ℝ)⁻¹ * t ^ k)) * (jumpMatrix b J h ^ k *ᵥ f) (Function.update σ x true) -
      (Real.exp (-(t * Fintype.card X)) * ((k ! : ℝ)⁻¹ * t ^ k)) * (jumpMatrix b J h ^ k *ᵥ f) (Function.update σ x false)| ≤
      Real.exp (-(t * Fintype.card X)) * ((k ! : ℝ)⁻¹ * ((t • N) ^ k *ᵥ flipChange f) x) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc (k ! : ℝ)⁻¹, ← mul_assoc (Real.exp _) (_ * _)]
    exact mul_le_mul_of_nonneg_left ((abs_flip_le _ x σ).trans (hk k x)) (by positivity)
  rw [abs_le]
  exact ⟨neg_le.1 (hasSum_le (fun k => (neg_le_abs _).trans (hb' k)) hD.neg hS), hasSum_le (fun k => (le_abs_self _).trans (hb' k)) hD hS⟩

end Phi44Eps.Proofs.HeatBath

namespace Phi44Eps.Proofs

open HeatBath

/-- Order and flips (e.heatbath.flip, lines 9376–9383). -/
theorem isingHeatBathFlip : Phi44Eps.IsingHeatBathFlip.Stmt := fun _ _ _ b J h hb hJ _ F ht =>
  ⟨fun hF => isingHeatBath_mono (b := b) (J := J) h hJ ht (hF.comp (spinField_mono b)), fun x => flipChange_isingHeatBath_le h hb.le hJ ht (fun σ => F (spinField b σ)) x⟩

end Phi44Eps.Proofs
