module

public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of the components in a conditional mixture

The components are those in paper lines 1228–1231. Their Hessians are used at line 1259.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

public theorem mix_hessian_isSymm {H : TorusField N → ℝ} (h : ContDiff ℝ ∞ H)
    (φ : TorusField N) : (hessian H φ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (h.contDiffAt.isSymmSndFDerivAt (by norm_num)) _ _

public theorem mix_hessian_isConvolution {H : TorusField N → ℝ}
    (h : IsRegularEnergy H) : IsConvolution (hessian H 0) := by
  classical
  intro a x y
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
  have he : H ∘ L = H := funext (h.2.2.1.1 a)
  have hb (u : TorusSite N) : L (Pi.single (u + a) 1) = Pi.single u 1 := by
    ext i
    change (Pi.single (u + a) 1 : TorusField N) (i + a) = (Pi.single u 1 : TorusField N) i
    simp [Pi.single_apply]
  have hd := L.iteratedFDeriv_comp_right h.1 (x := (0 : TorusField N))
    (i := 2) (by norm_num)
  rw [he, map_zero] at hd
  change iteratedFDeriv ℝ 2 H 0 (fun i => Pi.single (![x + a, y + a] i) 1) =
    iteratedFDeriv ℝ 2 H 0 (fun i => Pi.single (![x, y] i) 1)
  rw [hd]
  change iteratedFDeriv ℝ 2 H 0 (fun i => L (Pi.single (![x + a, y + a] i) 1)) = _
  congr 1
  funext i
  fin_cases i
  · exact hb x
  · exact hb y

private theorem mix_iteratedFDeriv_succ_of_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → ℝ} {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (h : iteratedFDeriv ℝ k G = fun _ => A) :
    iteratedFDeriv ℝ (k + 1) G = 0 := by
  have hz : fderiv ℝ (fun _ : E => A) = 0 := fderiv_const A
  rw [iteratedFDeriv_succ_eq_comp_left, h, hz]
  funext x
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm.toLinearEquiv.map_zero

private theorem mix_iteratedFDeriv_zero_of_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → ℝ} {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (h : iteratedFDeriv ℝ k G = fun _ => A) (j : ℕ) :
    iteratedFDeriv ℝ (k + 1 + j) G = 0 := by
  induction j with
  | zero => exact mix_iteratedFDeriv_succ_of_const A h
  | succ j ih => exact mix_iteratedFDeriv_succ_of_const 0 ih

private noncomputable def mixDot (f : TorusField N) : TorusField N →L[ℝ] ℝ :=
  ∑ i, f i • ContinuousLinearMap.proj i

private theorem mixDot_apply (f φ : TorusField N) : mixDot f φ = f ⬝ᵥ φ := by
  simp [mixDot, dotProduct]

public theorem mix_shifted_derivatives {H : TorusField N → ℝ} (h : IsRegularEnergy H)
    (z f : TorusField N) : HasBoundedHigherDerivs (fun φ => H (φ + z) - f ⬝ᵥ φ) ∧
      ∀ φ, hessian (fun ψ => H (ψ + z) - f ⬝ᵥ ψ) φ = hessian H (φ + z) := by
  have hs : ContDiff ℝ ∞ (fun φ => H (φ + z)) :=
    h.1.comp (contDiff_id.add contDiff_const)
  have hf : (fun φ => f ⬝ᵥ φ) = ⇑(mixDot f) := (funext (mixDot_apply f)).symm
  have hl : ContDiff ℝ ∞ (fun φ => f ⬝ᵥ φ) := hf ▸ (mixDot f).contDiff
  have hd (k : ℕ) (hk : 2 ≤ k) (φ : TorusField N) :
      iteratedFDeriv ℝ k (fun ψ => H (ψ + z) - f ⬝ᵥ ψ) φ =
        iteratedFDeriv ℝ k H (φ + z) := by
    have hlinear : iteratedFDeriv ℝ 1 (mixDot f) = fun _ =>
        (continuousMultilinearCurryFin1 ℝ (TorusField N) ℝ).symm (mixDot f) := by
      funext ψ
      ext v
      simp [iteratedFDeriv_one_apply]
    have hz : iteratedFDeriv ℝ k (mixDot f) = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact mix_iteratedFDeriv_zero_of_const _ hlinear j
    rw [fun_iteratedFDeriv_sub_apply (hs.of_le (by exact_mod_cast le_top)).contDiffAt
      (hl.of_le (by exact_mod_cast le_top)).contDiffAt, iteratedFDeriv_comp_add_right,
      hf, hz]
    exact sub_zero _
  refine ⟨⟨hs.sub hl, fun k hk => ?_⟩, fun φ => ?_⟩
  · obtain ⟨C, hC⟩ := h.2.2.2 k hk
    exact ⟨C, fun φ => hd k hk φ ▸ hC (φ + z)⟩
  · ext x y
    simp only [hessian, Matrix.of_apply, derivEntry, hd 2 le_rfl]

private noncomputable def mixHalfBil (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    TorusField N →L[ℝ] TorusField N →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap)

private theorem mixHalfBil_apply (A : Matrix (TorusSite N) (TorusSite N) ℝ) (x y : TorusField N) :
    mixHalfBil A x y = 1 / 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  simp [mixHalfBil, dotProduct]

public theorem mix_quadratic_derivatives {A : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hA : A.IsSymm) :
    HasBoundedHigherDerivs (fun φ => 1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))) ∧
      ∀ φ, hessian (fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ))) φ = A := by
  let Q : TorusField N → ℝ := fun φ => 1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))
  have hQ : Q = fun x => mixHalfBil A x x := funext fun x => (mixHalfBil_apply A x x).symm
  have hdiff : fderiv ℝ Q = ⇑(mixHalfBil A + (mixHalfBil A).flip) := by
    rw [hQ]
    funext x
    have hd := ((mixHalfBil A).hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).fderiv
    simp only [id_eq] at hd
    rw [hd]
    ext v
    simp
  have hconst : iteratedFDeriv ℝ 2 Q = fun _ => iteratedFDeriv ℝ 2 Q 0 := by
    funext x
    ext v
    simp only [iteratedFDeriv_two_apply, hdiff, ContinuousLinearMap.fderiv]
  change HasBoundedHigherDerivs Q ∧ ∀ φ, hessian Q φ = A
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hQ]
    exact ((mixHalfBil A).contDiff.comp contDiff_id).clm_apply contDiff_id
  · intro k hk
    by_cases h : k = 2
    · subst k
      exact ⟨‖iteratedFDeriv ℝ 2 Q 0‖, fun φ => by rw [congrFun hconst φ]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
      exact ⟨0, fun φ => by rw [mix_iteratedFDeriv_zero_of_const _ hconst j]; simp⟩
  · intro φ
    ext x y
    simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply, hdiff,
      ContinuousLinearMap.fderiv, add_apply, ContinuousLinearMap.flip_apply,
      mixHalfBil_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [hA.apply]
    ring

end Phi44.Proofs
