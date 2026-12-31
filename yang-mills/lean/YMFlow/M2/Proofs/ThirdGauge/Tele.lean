module

public import YMFlow.M2.Proofs.ThirdGauge.Gauss3
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor24

/-!
# x.thirdgauge: one step of the telescoping (10:278-283)

With `Q_k = E[D³𝓡_{m'+k}(X_k)[A^k_1, A^k_2, A^k_3]]`, `A^k_s = J_{m'+k,n-k}B_s`, one has
`Q_{k+1} - Q_k = E[Ξ_{m'+k+1}(X_{k+1})[A^{k+1}_1, A^{k+1}_2, A^{k+1}_3]]` (e.third): `X_k = J X_{k+1} + Z_k`
with `Z_k` independent of `X_{k+1}`, and the expectation over `Z_k` is `gaussDeriv`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The columns `J_{m'+k,n-k}(·, e_s)`. -/
@[expose] def colA (p : BlockParams) (m' n : ℕ) (es : Fin 3 → Link ℤ) (k : ℕ) : Fin 3 → Link ℤ → ℝ :=
  fun s f => Jmulti p (m' + k) (n - k) f (es s)

/-- The pairing of `Ξ_{L+1}(Y)` with the columns `a`. -/
@[expose] def xiPair (p : BlockParams) (L : ℕ) {β0 β1 : ℝ} (R0 : WeaklyLocal N β0)
    (R1 : WeaklyLocal N β1) (a : Fin 3 → Link ℤ → ℝ) (Y : Field ℤ (Lie N)) (Ys : Fin 3 → Lie N) : ℝ :=
  ∑' gs : Fin 3 → Link ℤ, (∏ s, a s (gs s)) * XiDeriv p L R0 R1 Y gs Ys

theorem colA_succ {p : BlockParams} {m' n : ℕ} {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ S) (es : Fin 3 → Link ℤ) {k : ℕ} (hk : k < n) :
    colA p m' n es k = fun s f => ∑' g, Jseq p (m' + k) f g * colA p m' n es (k + 1) s g := by
  funext s f
  unfold colA
  rw [show n - k = n - (k + 1) + 1 by omega, jmulti_succ_left hS hJ]
  rfl

theorem colA_col {p : BlockParams} {m' n : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) (es : Fin 3 → Link ℤ)
    (k : ℕ) (s : Fin 3) : ∑' f, ENNReal.ofReal |colA p m' n es k s f| ≤ ENNReal.ofReal (T ^ n) := by
  refine (col_jmulti_real hT hJc _ _ (es s)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact pow_le_pow_right₀ hT (Nat.sub_le n k)

theorem colA_entry {p : BlockParams} {m' n : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) (es : Fin 3 → Link ℤ)
    (k : ℕ) (s : Fin 3) (f : Link ℤ) : ENNReal.ofReal |colA p m' n es k s f| ≤ ENNReal.ofReal (T ^ n) :=
  (ENNReal.le_tsum f).trans (colA_col hT hJc es k s)

section Step

variable {p : BlockParams} {m' n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {Z : ℕ → Ω₀ → Field ℤ (Lie N)} {T CU : ℝ} {β0 β1 : ℝ} (R0 : WeaklyLocal N β0)
  (R1 : WeaklyLocal N β1)

/-- The uniform bound of `qform` with the columns `colA`. -/
theorem enorm_qform_colA_le (hT : 1 ≤ T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) {β : ℝ}
    (R : WeaklyLocal N β) {KR : ℝ}
    (hR : ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal KR)
    (es : Fin 3 → Link ℤ) (k : ℕ) (Ys : Fin 3 → Lie N) (A : Field ℤ (Lie N)) :
    ‖Lib.Taylor.qform R A (colA p m' n es k) Ys‖ₑ ≤ (∏ i, ‖Ys i‖ₑ) * (ENNReal.ofReal (T ^ n) *
      ENNReal.ofReal (T ^ n) * (ENNReal.ofReal (T ^ n) * ENNReal.ofReal KR)) :=
  enorm_qform_le R A _ Ys (colA_col hT hJc es k 0) (colA_entry hT hJc es k 1)
    (colA_entry hT hJc es k 2) (hR A)

theorem summable_qform_colA (hT : 1 ≤ T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) {β : ℝ}
    (R : WeaklyLocal N β) {KR : ℝ}
    (hR : ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal KR)
    (es : Fin 3 → Link ℤ) (k : ℕ) (Ys : Fin 3 → Lie N) (A : Field ℤ (Lie N)) :
    Summable fun fs : Fin 3 → Link ℤ => (∏ s, colA p m' n es k s (fs s)) * R.deriv A fs Ys :=
  summable_qform R A _ Ys ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    (colA_col hT hJc es k 0) (colA_entry hT hJc es k 1) (colA_entry hT hJc es k 2) (hR A)

/-- `|qform| ≤ c` as a real bound. -/
theorem abs_qform_colA_le (hT : 1 ≤ T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) {β : ℝ}
    (R : WeaklyLocal N β) {KR : ℝ}
    (hR : ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R.term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal KR)
    (es : Fin 3 → Link ℤ) (k : ℕ) (Ys : Fin 3 → Lie N) (A : Field ℤ (Lie N)) :
    |Lib.Taylor.qform R A (colA p m' n es k) Ys| ≤ ((∏ i, ‖Ys i‖ₑ) * (ENNReal.ofReal (T ^ n) *
      ENNReal.ofReal (T ^ n) * (ENNReal.ofReal (T ^ n) * ENNReal.ofReal KR))).toReal := by
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  refine ENNReal.toReal_mono ?_ (enorm_qform_colA_le hT hJc R hR es k Ys A)
  exact ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top Ys) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top))

/-- **One step of the telescoping**: `|Q_{k+1} - Q_k| ≤ E|Ξ-pairing(X_{k+1})|`. -/
theorem step_diff (hZ : IsLevelFamily p m' n P Z) (hT : 1 ≤ T)
    (hJr : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T)
    (hJc : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T)
    (hG : ∀ ℓ e e', |Gseq p ℓ e e'| ≤ CU) {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ g, ‖B g‖ ≤ M)
    (es : Fin 3 → Link ℤ) (Ys : Fin 3 → Lie N) {c C : ℝ} (hdec0 : HasDecayOf R0.a β0 c C)
    {K0 K1 : ℝ}
    (hR0 : ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R0.term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal K0)
    (hR1 : ∀ A e, ∑' es : Fin 2 → Link ℤ, ∑' t, dirDerivSup (R1.term t) A
      (Fin.cons e es : Fin 3 → Link ℤ) ≤ ENNReal.ofReal K1) {k : ℕ} (hk : k < n) :
    ‖(∫ ω, Lib.Taylor.qform R1 (telescopeField p m' n B Z (k + 1) ω) (colA p m' n es (k + 1)) Ys ∂P) -
        ∫ ω, Lib.Taylor.qform R0 (telescopeField p m' n B Z k ω) (colA p m' n es k) Ys ∂P‖ₑ ≤
      ∫⁻ ω, ‖xiPair p (m' + k) R0 R1 (colA p m' n es (k + 1))
        (telescopeField p m' n B Z (k + 1) ω) Ys‖ₑ ∂P := by
  haveI := hZ.1
  set J := Jseq p (m' + k)
  set a := colA p m' n es (k + 1)
  set X1 := fun ω => telescopeField p m' n B Z (k + 1) ω
  have hZk : IsCentredGaussianField P (Z k) (scalarCov (Gseq p (m' + k))) := hZ.2.2 ⟨k, hk⟩
  have hX1 : Measurable X1 := measurable_X hZ B (k + 1)
  have hS : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
  -- `Q_k` with `X_k = J X_{k+1} + Z_k`
  have hA : ∫ ω, Lib.Taylor.qform R0 (telescopeField p m' n B Z k ω) (colA p m' n es k) Ys ∂P =
      ∫ ω, Lib.Taylor.qform R0 (J.act (X1 ω) + Z k ω) (colA p m' n es k) Ys ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_telescope_step hZ hJr hG hB hk] with ω hω
    rw [hω]
  set F : Field ℤ (Lie N) → Field ℤ (Lie N) → ℝ := fun y z => Lib.Taylor.qform R0 (J.act y + z) (colA p m' n es k) Ys
  have hFm : Measurable (Function.uncurry F) :=
    (measurable_qform R0 _ Ys).comp (((Lib.Misc.measurable_act' J).comp measurable_fst).add measurable_snd)
  obtain ⟨hGint, hB2⟩ := integral_indep hX1 hZk.1 (indep_X_Z hZ B hk) hFm
    (fun y z => abs_qform_colA_le hT hJc R0 hR0 es k Ys _)
  -- the inner expectation
  have hC : ∀ y, (Summable fun gs : Fin 3 → Link ℤ =>
      (∏ s, a s (gs s)) * R0.gaussDeriv (Gseq p (m' + k)) J y gs Ys) ∧
      ∫ ω', F y (Z k ω') ∂P = ∑' gs, (∏ s, a s (gs s)) * R0.gaussDeriv (Gseq p (m' + k)) J y gs Ys := by
    intro y
    have h := integral_qform_eq R0 hZk hdec0 hS hS ENNReal.ofReal_ne_top (hJc (m' + k)) (hJr (m' + k)) a
      (colA_col hT hJc es (k + 1)) y Ys
    refine ⟨h.1, ?_⟩
    rw [← h.2]
    simp only [F, colA_succ hS hJr es hk]
    rfl
  have hD : ∀ y, Lib.Taylor.qform R1 y a Ys - ∫ ω', F y (Z k ω') ∂P = xiPair p (m' + k) R0 R1 a y Ys := by
    intro y
    rw [(hC y).2]
    unfold Lib.Taylor.qform xiPair XiDeriv
    rw [← Summable.tsum_sub (summable_qform_colA hT hJc R1 hR1 es (k + 1) Ys y) (hC y).1]
    exact tsum_congr fun gs => by ring
  have hQ1 : Integrable (fun ω => Lib.Taylor.qform R1 (X1 ω) a Ys) P :=
    Integrable.of_bound ((measurable_qform R1 a Ys).comp hX1).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_qform_colA_le hT hJc R1 hR1 es (k + 1) Ys _)
  rw [hA, hB2, ← integral_sub hQ1 hGint]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun ω => ?_))
  rw [hD]

end Step

end YMFlow.M2.Proofs.ThirdGauge
