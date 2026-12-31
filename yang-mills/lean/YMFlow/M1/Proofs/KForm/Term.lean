module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# One term of the cover sum (Statement 6.1)

For a gauge invariant `G` the form `D²G(1)` is invariant under conjugation by constants
(note:1310, "each `a'_Y` is invariant under constant gauge transformations"), and for a `C²` function the
second derivative is symmetric.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KForm

variable {N : ℕ}

theorem derivForm_apply {l : ℕ} (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (es : Fin l → Link ℤ)
    (x : Fin l → Lie N) :
    derivForm G Y l es x =
      if h : ∀ i, es i ∈ Y then
        derivX G Y 1 l (fun i => Pi.single (⟨es i, h i⟩ : Y) (x i)) else 0 := by
  unfold derivForm
  split_ifs with h
  · rfl
  · rfl

/-! ### Conjugation -/

theorem Lie_ext' {X Y : Lie N} (h : X.mat = Y.mat) : X = Y := Subtype.ext h

theorem mat_zero' : (0 : Lie N).mat = 0 := rfl

theorem adSU_mat' (V : SU N) (X : Lie N) :
    (adSU V X).mat = (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

theorem adSU_zero' (V : SU N) : adSU V 0 = 0 :=
  Lie_ext' (by simp [adSU_mat', mat_zero'])

theorem adSU_add' (V : SU N) (X Y : Lie N) : adSU V (X + Y) = adSU V X + adSU V Y :=
  Subtype.ext (by
    show (V : Matrix (Fin N) (Fin N) ℂ) * (X.mat + Y.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) = _
    rw [Matrix.mul_add, Matrix.add_mul]; rfl)

theorem adSU_smul' (V : SU N) (r : ℝ) (X : Lie N) : adSU V (r • X) = r • adSU V X :=
  Subtype.ext (by
    show (V : Matrix (Fin N) (Fin N) ℂ) * (r • X.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl)

theorem adSU_mul' (V W : SU N) (X : Lie N) : adSU (V * W) X = adSU V (adSU W X) :=
  Lie_ext' (by simp [adSU_mat', Matrix.mul_assoc])

theorem adSU_one' (X : Lie N) : adSU 1 X = X :=
  Lie_ext' (by simp [adSU_mat'])

theorem adSU_inv_adSU' (V : SU N) (X : Lie N) : adSU V⁻¹ (adSU V X) = X := by
  rw [← adSU_mul', inv_mul_cancel, adSU_one']

theorem adSU_adSU_inv' (V : SU N) (X : Lie N) : adSU V (adSU V⁻¹ X) = X := by
  rw [← adSU_mul', mul_inv_cancel, adSU_one']

theorem expSU_adSU' (V : SU N) (X : Lie N) : expSU (adSU V X) = V * expSU X * V⁻¹ := by
  have hWu : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have hinv : (V : Matrix (Fin N) (Fin N) ℂ)⁻¹ = star (V : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.inv_eq_right_inv hWu
  have hunit : IsUnit (V : Matrix (Fin N) (Fin N) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (by rw [(Matrix.mem_specialUnitaryGroup_iff.mp V.2).2]; exact isUnit_one)
  refine Subtype.ext ?_
  show NormedSpace.exp ((V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ)) =
    (V : Matrix (Fin N) (Fin N) ℂ) * NormedSpace.exp X.mat * ((V⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)
  have h2 : ((V⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (V : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [h2, ← hinv]
  exact Matrix.exp_conj _ _ hunit

/-- `Ad_V` as a continuous linear map of `𝔰𝔲(N)`. -/
def adL (V : SU N) : Lie N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := adSU V
      map_add' := adSU_add' V
      map_smul' := adSU_smul' V }

theorem adL_apply (V : SU N) (X : Lie N) : adL V X = adSU V X := rfl

/-- `Ad_V` on the variables `Y → 𝔰𝔲(N)`, as a continuous linear equivalence. -/
def adPi (V : SU N) (Y : Finset (Link ℤ)) : (Y → Lie N) ≃L[ℝ] (Y → Lie N) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun e : Y => (adL V).comp (ContinuousLinearMap.proj e))
    (ContinuousLinearMap.pi fun e : Y => (adL V⁻¹).comp (ContinuousLinearMap.proj e))
    (fun b => funext fun e => adSU_inv_adSU' V (b e))
    (fun b => funext fun e => adSU_adSU_inv' V (b e))

theorem adPi_apply (V : SU N) (Y : Finset (Link ℤ)) (b : Y → Lie N) (e : Y) :
    adPi V Y b e = adSU V (b e) := rfl

theorem adPi_single (V : SU N) (Y : Finset (Link ℤ)) (e : Y) (Z : Lie N) :
    adPi V Y (Pi.single e Z) = Pi.single e (adSU V Z) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [adPi_apply]
  · simp [adPi_apply, Pi.single_eq_of_ne h, adSU_zero']

theorem extendZero_adPi (V : SU N) (Y : Finset (Link ℤ)) (b : Y → Lie N) :
    extendZero Y (adPi V Y b) = fun e => adSU V (extendZero Y b e) := by
  funext e
  by_cases he : e ∈ Y
  · simp [extendZero, he, adPi_apply]
  · simp [extendZero, he, adSU_zero']

theorem chart_adPi (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (V : SU N) (Y : Finset (Link ℤ))
    (b : Y → Lie N) : chart G Y 1 (adPi V Y b) = chart G Y 1 b := by
  have h : gaugeAct (fun _ => V) (expMul (extendZero Y b) 1) = expMul (extendZero Y (adPi V Y b)) 1 := by
    funext e
    simp only [gaugeAct, expMul, extendZero_adPi, Pi.one_apply, mul_one, expSU_adSU']
  unfold chart
  rw [← h]
  exact hG _ _

/-- Conjugation invariance of the derivatives of a gauge invariant function at the flat field. -/
theorem derivX_adPi (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (V : SU N) (Y : Finset (Link ℤ))
    (l : ℕ) (v : Fin l → (Y → Lie N)) :
    derivX G Y 1 l (fun i => adPi V Y (v i)) = derivX G Y 1 l v := by
  have h1 : chart G Y 1 ∘ (adPi V Y) = chart G Y 1 := funext (chart_adPi G hG V Y)
  have h2 := (adPi V Y).iteratedFDerivWithin_comp_right (chart G Y 1) (s := Set.univ)
    uniqueDiffOn_univ (x := 0) (Set.mem_univ _) l
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, h1] at h2
  unfold derivX
  conv_rhs => rw [h2]
  simp

theorem derivForm_adSU (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (V : SU N) (Y : Finset (Link ℤ))
    {l : ℕ} (es : Fin l → Link ℤ) (x : Fin l → Lie N) :
    derivForm G Y l es (fun i => adSU V (x i)) = derivForm G Y l es x := by
  rw [derivForm_apply, derivForm_apply]
  split_ifs with h
  · rw [← derivX_adPi G hG V Y l (fun i => Pi.single (⟨es i, h i⟩ : Y) (x i))]
    congr 1
    funext i
    rw [adPi_single]
  · rfl

/-! ### Symmetry of the second derivative -/

theorem derivForm_swap (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y) (e e' : Link ℤ) (X X' : Lie N) :
    derivForm G Y 2 ![e', e] ![X', X] = derivForm G Y 2 ![e, e'] ![X, X'] := by
  rw [derivForm_apply, derivForm_apply]
  by_cases h : e ∈ Y ∧ e' ∈ Y
  · have h1 : ∀ i, (![e', e] : Fin 2 → Link ℤ) i ∈ Y := by
      intro i; fin_cases i
      · exact h.2
      · exact h.1
    have h2 : ∀ i, (![e, e'] : Fin 2 → Link ℤ) i ∈ Y := by
      intro i; fin_cases i
      · exact h.1
      · exact h.2
    rw [dif_pos h1, dif_pos h2]
    have hs : IsSymmSndFDerivAt ℝ (chart G Y 1) 0 :=
      (hG 1).isSymmSndFDerivAt (by
        simp only [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top)
    unfold derivX
    have := hs.iteratedFDeriv_cons (v := Pi.single (⟨e, h.1⟩ : Y) X) (w := Pi.single (⟨e', h.2⟩ : Y) X')
    have e1 : (fun i : Fin 2 => Pi.single (⟨(![e', e] : Fin 2 → Link ℤ) i, h1 i⟩ : Y)
        ((![X', X] : Fin 2 → Lie N) i)) =
        ![Pi.single (⟨e', h.2⟩ : Y) X', Pi.single (⟨e, h.1⟩ : Y) X] := by
      funext i; fin_cases i <;> rfl
    have e2 : (fun i : Fin 2 => Pi.single (⟨(![e, e'] : Fin 2 → Link ℤ) i, h2 i⟩ : Y)
        ((![X, X'] : Fin 2 → Lie N) i)) =
        ![Pi.single (⟨e, h.1⟩ : Y) X, Pi.single (⟨e', h.2⟩ : Y) X'] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
    exact this.symm
  · rw [dif_neg, dif_neg]
    · intro hh; exact h ⟨hh 0, hh 1⟩
    · intro hh; exact h ⟨hh 1, hh 0⟩

end YMFlow.M1.KForm
