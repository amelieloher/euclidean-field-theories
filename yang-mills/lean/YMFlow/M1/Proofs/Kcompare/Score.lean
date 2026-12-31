module

public import YMFlow.M1.Proofs.Kcompare.CMeas
public import YMFlow.M1.Proofs.Kcompare.Y0d
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart09
import YMFlow.Lib.Taylor.Taylor02

/-!
# Kcompare, helper: the scores `L_i`, `L_{12}` as Borel functions on `{χ ≠ 0}` (Step 2)

In the coarse variable, `Y^s(A, B') = c(A) + s⁻² Σ_f ρ(exp(sB'_f) Q_f(exp(sA))⁻¹)`, and
`(Y, M) ↦ ρ(exp(Y) M)` is `C^∞` jointly in `Y` and the matrix `M`: the derivatives in `B'` are
continuous functions of the matrices `Q_f(exp(sA))⁻¹`. Where `χ ≠ 0` the field `exp(sA)` is close to
flat, so `Q_f(exp(sA)) = Q_f(exp(sA), ω)` (Axiom (iii), `Q_flat`), a Borel function of `(U, ω)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ}

section Meas

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {Z : Type*} [MeasurableSpace Z] {P : Measure Z}

theorem aestronglyMeasurable_iteratedFDeriv_slice {g : E × Y → ℝ} (hg : ContDiff ℝ ∞ g) (κ : Z → Y)
    (hκ : AEStronglyMeasurable κ P) (n : ℕ) (a : E) :
    AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun x => g (x, κ z)) a) P := by
  simp_rw [Lib.Taylor.iteratedFDeriv_fst_slice hg]
  have hc : Continuous fun y : Y => (iteratedFDeriv ℝ n g (a, y)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ E Y) := by
    have h1 : Continuous fun y : Y => iteratedFDeriv ℝ n g (a, y) :=
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (by fun_prop)
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E Y)).continuous.comp h1
  exact hc.comp_aestronglyMeasurable hκ

end Meas

variable {L : ℕ+}

/-- The slice of `s⁻² Σ_f ρ(exp(sB'_f) M_f)` along `t ↦ B + Σ_i t_i X_i 1_{e_i}`, jointly in `t` and
the matrices `M`. -/
def sliceG (s : ℝ) (B : Field (Torus L) (Lie N)) {k : ℕ} (es : Fin k → Link (Torus L))
    (Xs : Fin k → Lie N) (p : (Fin k → ℝ) × (Link (Torus L) → Lib.SUChart.Mat N)) : ℝ :=
  s⁻¹ ^ 2 * ∑ f, Lib.SUChart.rrM N (p.2 f) (s • (B f + ∑ i, p.1 i • atLink (es i) (Xs i) f))

theorem contDiff_sliceG_aff (s : ℝ) (B : Field (Torus L) (Lie N)) {k : ℕ}
    (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) (f : Link (Torus L)) :
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × (Link (Torus L) → Lib.SUChart.Mat N) =>
      s • (B f + ∑ i, p.1 i • atLink (es i) (Xs i) f)) := by
  have h : ContDiff ℝ ∞ (fun t : Fin k → ℝ => s • (B f + ∑ i, t i • atLink (es i) (Xs i) f)) :=
    (contDiff_const.add (ContDiff.sum fun i _ =>
      (contDiff_apply ℝ ℝ i).smul contDiff_const)).const_smul s
  exact h.comp contDiff_fst

theorem contDiff_sliceG_mat {k : ℕ} (f : Link (Torus L)) :
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × (Link (Torus L) → Lib.SUChart.Mat N) => p.2 f) :=
  (contDiff_apply ℝ (Lib.SUChart.Mat N) f).comp contDiff_snd

theorem contDiff_sliceG_term (s : ℝ) (B : Field (Torus L) (Lie N)) {k : ℕ}
    (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) (f : Link (Torus L)) :
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × (Link (Torus L) → Lib.SUChart.Mat N) =>
      Lib.SUChart.rrM N (p.2 f) (s • (B f + ∑ i, p.1 i • atLink (es i) (Xs i) f))) :=
  by
  have h1 := contDiff_sliceG_aff s B es Xs f
  have h2 := contDiff_sliceG_mat (N := N) (k := k) f
  have h3 := h1.prodMk h2
  have h4 := (Lib.SUChart.contDiff_rrM (N := N)).comp h3
  exact h4

theorem contDiff_sliceG (s : ℝ) (B : Field (Torus L) (Lie N)) {k : ℕ} (es : Fin k → Link (Torus L))
    (Xs : Fin k → Lie N) : ContDiff ℝ ∞ (sliceG s B es Xs) :=
  contDiff_const.mul (ContDiff.sum fun f _ => contDiff_sliceG_term s B es Xs f)

/-- The matrices `(q_f⁻¹)_f`. -/
def Minv (q : Field (Torus L) (SU N)) : Link (Torus L) → Lib.SUChart.Mat N := fun f => (((q f)⁻¹ : SU N) : Lib.SUChart.Mat N)

theorem iter_const_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : W → ℝ} {k : ℕ}
    (hk : k ≠ 0) (c : ℝ) {x : W} (hg : ContDiffAt ℝ k g x) :
    iteratedFDeriv ℝ k (fun y => c + g y) x = iteratedFDeriv ℝ k g x := by
  have : (fun y => c + g y) = (fun _ => c) + g := rfl
  rw [this, iteratedFDeriv_add_apply contDiff_const.contDiffAt hg, iteratedFDeriv_const_of_ne hk]
  simp

variable {ε : ℝ} {K : Construction N ε}

theorem slice_Ys_eq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N) (s : ℝ)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)) {k : ℕ}
    (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N) :
    ∃ c : ℝ, ∀ t : Fin k → ℝ, F.Ys m hm1 H s A (B + ∑ i, t i • atLink (es i) (Xs i)) =
      c + sliceG s B es Xs (t, Minv (F.Qf m hm1 (expField (s • A)))) := by
  refine ⟨s⁻¹ ^ 2 * F.Wt m hm1.prev (expField (s • A)) -
    ∑ e : FreeT K.b (F.side m), Real.log (H.J (s • A e.1) / H.J 0), fun t => ?_⟩
  unfold Flow.Ys Flow.Phi sliceG Minv
  have : ∀ f, rho (expField (s • (B + ∑ i, t i • atLink (es i) (Xs i))) f *
      (F.Qf m hm1 (expField (s • A)) f)⁻¹) = Lib.SUChart.rrM N (((F.Qf m hm1 (expField (s • A)) f)⁻¹ : SU N) : Lib.SUChart.Mat N)
        (s • (B f + ∑ i, t i • atLink (es i) (Xs i) f)) := by
    intro f
    rw [← Lib.SUChart.rho_expSU_mul]
    simp only [expField, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
  simp_rw [this]
  ring

/-- `dirDeriv` of `Y^s(A, ·)` through the matrices `Q_f(exp(sA))⁻¹`. -/
theorem dirDeriv_Ys_eq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N) (s : ℝ)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)) {k : ℕ}
    (hk : k ≠ 0) (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N) :
    dirDeriv (fun B' => F.Ys m hm1 H s A B') B es Xs =
      iteratedFDeriv ℝ k (fun t => sliceG s B es Xs (t, Minv (F.Qf m hm1 (expField (s • A))))) 0
        (fun i => Pi.single i 1) := by
  obtain ⟨c, hc⟩ := slice_Ys_eq F m hm1 H s A B es Xs
  unfold dirDeriv
  rw [show (fun t : Fin k → ℝ => F.Ys m hm1 H s A (B + ∑ i, t i • atLink (es i) (Xs i))) =
      fun t => c + sliceG s B es Xs (t, Minv (F.Qf m hm1 (expField (s • A)))) from funext hc,
    iter_const_add hk c (show ContDiffAt ℝ k (fun t : Fin k → ℝ =>
      sliceG s B es Xs (t, Minv (F.Qf m hm1 (expField (s • A))))) 0 from
      ((contDiff_sliceG s B es Xs).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le
        (by exact_mod_cast le_top))]

/-! ## Near flat fields `Q_f = Q_f(·, ω)` -/

theorem absSU_hol_le (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) {R : Type} [CommRing R] (U : Field R (SU N))
    (p : Plaq R) {c : ℝ} (hU : ∀ e, absSU (U e) ≤ c) : absSU (hol U p) ≤ 4 * c := by
  unfold hol
  have h1 := hmul (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (U (p.1, p.2.1.2))⁻¹
  have h2 := hmul (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2))
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have h3 := hmul (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
  rw [hinv] at h1 h2
  have := hU (p.1, p.2.1.1)
  have := hU (p.1 + unit p.2.1.1, p.2.1.2)
  have := hU (p.1 + unit p.2.1.2, p.2.1.1)
  have := hU (p.1, p.2.1.2)
  linarith

theorem Qf_eq_Q (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (U : Field (Torus (F.side m)) (SU N))
    (hU : ∀ p : Plaq (Torus (F.side m)), absSU (hol U p) ≤ K.δ₀) (w0 : Ω (F.side (m + 1))) :
    F.Qf m hm1 U = K.Q (F.side_succ hm1) U w0 := by
  funext f
  exact (K.Q_flat (F.side_succ hm1) U w0 f fun p _ => hU p).symm

theorem measurable_expField :
    Measurable (expField : Field (Torus L) (Lie N) → Field (Torus L) (SU N)) :=
  (continuous_pi fun e => Lib.SUChart.continuous_expSU.comp (continuous_apply e)).measurable

/-- **The integrand `χ ∂^k Y^s` is a.e. strongly measurable**, when `exp(sA)` is close to flat where
`χ ≠ 0`; more generally for any function of the scores. -/
theorem aesm_chi_mul {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {χ φ ψ : Z → ℝ}
    (hχ : Measurable χ) (hψ : AEStronglyMeasurable ψ μ) (h : ∀ z, χ z ≠ 0 → φ z = ψ z) :
    AEStronglyMeasurable (fun z => χ z * φ z) μ := by
  have : (fun z => χ z * φ z) = fun z => χ z * ψ z := by
    funext z
    by_cases hz : χ z = 0
    · simp [hz]
    · rw [h z hz]
  rw [this]
  exact hχ.aestronglyMeasurable.mul hψ

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The score through `Q(exp(sA(U,V)), ω)`, a Borel function of `(U, ω)`. -/
def scoreQ (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) {k : ℕ}
    (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N)
    (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) : ℝ :=
  iteratedFDeriv ℝ k (fun t => sliceG S.s (S.Bfld V) es Xs
    (t, Minv (K.Q (F.side_succ hm1) (expField (S.s • S.Afld p.1 V)) p.2))) 0 (fun i => Pi.single i 1)

theorem aesm_scoreQ (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (V : Field (Torus (F.side (m + 1))) (SU N)) {k : ℕ}
    (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N)
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) :
    AEStronglyMeasurable (scoreQ S V es Xs) μ := by
  have hA : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      expField (S.s • S.Afld p.1 V)) :=
    measurable_expField.comp ((((Lib.Misc.measurable_Afld_joint hL S).comp
      (measurable_fst.prodMk measurable_const))).const_smul S.s)
  have hQ : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      K.Q (F.side_succ hm1) (expField (S.s • S.Afld p.1 V)) p.2) :=
    (K.Q_meas (F.side_succ hm1)).comp (hA.prodMk measurable_snd)
  have hW : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      fun f => (K.Q (F.side_succ hm1) (expField (S.s • S.Afld p.1 V)) p.2 f)⁻¹) :=
    measurable_pi_lambda _ fun f => ((measurable_pi_apply f).comp hQ).inv
  have hc : Continuous fun W : Link (Torus (F.side (m + 1))) → SU N =>
      fun f => ((W f : SU N) : Lib.SUChart.Mat N) :=
    continuous_pi fun f => continuous_subtype_val.comp (continuous_apply f)
  have hκ := hc.comp_aestronglyMeasurable (μ := μ) hW.aestronglyMeasurable
  have h := aestronglyMeasurable_iteratedFDeriv_slice (contDiff_sliceG S.s (S.Bfld V) es Xs) _ hκ k 0
  have hev : Continuous fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin k → ℝ) ℝ =>
      T (fun i => Pi.single i 1) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin k → ℝ) ℝ _).continuous
  exact hev.comp_aestronglyMeasurable h

/-- Where `exp(sA)` is close to flat, the score is `scoreQ`. -/
theorem dirDeriv_eq_scoreQ (H : HaarChart N) (S : EventSetting F m hm1 c₁ χ₀ D)
    (V : Field (Torus (F.side (m + 1))) (SU N)) {k : ℕ} (hk : k ≠ 0)
    (es : Fin k → Link (Torus (F.side (m + 1)))) (Xs : Fin k → Lie N)
    (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))
    (hflat : ∀ q : Plaq (Torus (F.side m)), absSU (hol (expField (S.s • S.Afld p.1 V)) q) ≤ K.δ₀) :
    dirDeriv (fun B' => F.Ys m hm1 H S.s (S.Afld p.1 V) B') (S.Bfld V) es Xs = scoreQ S V es Xs p := by
  rw [dirDeriv_Ys_eq F m hm1 H S.s _ _ hk, Qf_eq_Q F m hm1 _ hflat p.2]
  rfl

end YMFlow.M1.Kcompare
