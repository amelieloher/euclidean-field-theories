module

public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Torus.Torus01

/-!
# Holomorphy of the functions of Statement 4.11 (helper of Analytic)

`σ_{ℓ,z}`, `t_{j,z}`, `D_z`, `𝒫_m`, `ŵ_m(k_0)`, `ȟ` are entire; entrywise holomorphy at a point
(`HoloAt`) is stable under sums, products, scalar multiples and inverses of matrices with invertible
determinant (cofactors over the determinant, note:864).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- Entrywise complex differentiability of a matrix function at a point. -/
def HoloAt (f : (Dir → ℂ) → Matrix Dir Dir ℂ) (k : Dir → ℂ) : Prop :=
  ∀ i i', DifferentiableAt ℂ (fun k => f k i i') k

theorem holoOn_of_holoAt {f : (Dir → ℂ) → Matrix Dir Dir ℂ} {S : Set (Dir → ℂ)}
    (h : ∀ k ∈ S, HoloAt f k) : _root_.YMFlow.Analytic.HoloOn f S := fun i i' k hk =>
  (h k hk i i').differentiableWithinAt

theorem diff_prod {ι : Type} (u : Finset ι) {g : ι → (Dir → ℂ) → ℂ}
    (hg : ∀ i ∈ u, Differentiable ℂ (g i)) : Differentiable ℂ (fun k => ∏ i ∈ u, g i k) :=
  fun x => Lib.Misc.diffAt_prod u fun i hi => hg i hi x

theorem differentiable_sigma_coord (ℓ : ℕ) (z : ℤ) (α : Dir) :
    Differentiable ℂ (fun k : Dir → ℂ => sigmaA ℓ z (k α)) :=
  (Lib.Torus.differentiable_sigmaA ℓ z).comp (Lib.Misc.differentiable_coord α)

theorem differentiable_tjz (b r j : ℕ) (z : Pt ℤ) (i i' : Dir) :
    Differentiable ℂ (fun k => tjz b r j z k i i') := by
  unfold tjz
  simp only [diagonal_apply]
  by_cases h : i = i'
  · subst h
    simp only [if_true]
    have h1 := differentiable_sigma_coord (b ^ j) (z i) i
    have h2 : Differentiable ℂ (fun k : Dir → ℂ => ∏ α, sigmaA (b ^ j) (z α) (k α) ^ (2 * r)) :=
      diff_prod _ fun α _ => by have := differentiable_sigma_coord (b ^ j) (z α) α; fun_prop
    exact ((differentiable_const _).mul (h1.pow 2)).mul h2
  · simp only [h, if_false]
    exact differentiable_const _

theorem differentiable_what0 (b r m : ℕ) : Differentiable ℂ (what0 b r m) := by
  unfold what0
  exact diff_prod _ fun α _ => by have := differentiable_sigma_coord (b ^ m) 0 α; fun_prop

theorem differentiable_hcheck (i : Dir) : Differentiable ℂ (fun k => hcheck k i) := by
  unfold hcheck
  have := Lib.Misc.differentiable_coord i
  fun_prop

/-! ## Closure properties of `HoloAt` -/

variable {f g : (Dir → ℂ) → Matrix Dir Dir ℂ} {k : Dir → ℂ}

theorem HoloAt.add (hf : HoloAt f k) (hg : HoloAt g k) : HoloAt (fun k => f k + g k) k :=
  fun i i' => by simp only [Matrix.add_apply]; exact (hf i i').add (hg i i')

theorem HoloAt.sub (hf : HoloAt f k) (hg : HoloAt g k) : HoloAt (fun k => f k - g k) k :=
  fun i i' => by simp only [Matrix.sub_apply]; exact (hf i i').sub (hg i i')

theorem HoloAt.smul {c : (Dir → ℂ) → ℂ} (hc : DifferentiableAt ℂ c k) (hf : HoloAt f k) :
    HoloAt (fun k => c k • f k) k :=
  fun i i' => by simp only [Matrix.smul_apply, smul_eq_mul]; exact hc.mul (hf i i')

theorem HoloAt.mul (hf : HoloAt f k) (hg : HoloAt g k) : HoloAt (fun k => f k * g k) k :=
  fun i i' => by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun j _ => (hf i j).mul (hg j i')

theorem HoloAt.sum {ι : Type} (s : Finset ι) {F : ι → (Dir → ℂ) → Matrix Dir Dir ℂ}
    (h : ∀ a ∈ s, HoloAt (F a) k) : HoloAt (fun k => ∑ a ∈ s, F a k) k := fun i i' => by
  simp only [Matrix.sum_apply]
  exact DifferentiableAt.fun_sum fun a ha => h a ha i i'

theorem holoAt_tjz (b r j : ℕ) (z : Pt ℤ) : HoloAt (tjz b r j z) k := fun i i' =>
  (differentiable_tjz b r j z i i').differentiableAt

theorem differentiableAt_det (hf : HoloAt f k) : DifferentiableAt ℂ (fun k => (f k).det) k := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def]
  refine DifferentiableAt.const_smul ?_ _
  exact Lib.Misc.diffAt_prod _ fun i _ => hf (σ i) i

theorem HoloAt.adjugate (hf : HoloAt f k) : HoloAt (fun k => (f k).adjugate) k := fun i i' => by
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det fun a c => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = i'
  · simp only [h, if_true]; exact differentiableAt_const _
  · simp only [h, if_false]; exact hf a c

theorem HoloAt.inv (hf : HoloAt f k) (hu : (f k).det ≠ 0) : HoloAt (fun k => (f k)⁻¹) k := by
  have e : (fun k => (f k)⁻¹) = fun k => ((f k).det)⁻¹ • (f k).adjugate := by
    funext k
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [e]
  exact HoloAt.smul ((differentiableAt_det hf).inv hu) hf.adjugate

theorem diffAt_quad {A : (Dir → ℂ) → Matrix Dir Dir ℂ} (hA : HoloAt A k) :
    DifferentiableAt ℂ (fun k => hcheck k ⬝ᵥ (A k *ᵥ hcheck k)) k := by
  simp only [dotProduct, Matrix.mulVec]
  exact DifferentiableAt.fun_sum fun i _ => ((differentiable_hcheck i) k).mul
    (DifferentiableAt.fun_sum fun j _ => (hA i j).mul ((differentiable_hcheck j) k))

theorem holoAt_vecMulVec {A : (Dir → ℂ) → Matrix Dir Dir ℂ} (hA : HoloAt A k) :
    HoloAt (fun k => vecMulVec (A k *ᵥ hcheck k) (hcheck k ᵥ* A k)) k := fun i i' => by
  simp only [vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct]
  exact (DifferentiableAt.fun_sum fun j _ => (hA i j).mul ((differentiable_hcheck j) k)).mul
    (DifferentiableAt.fun_sum fun j _ => ((differentiable_hcheck j) k).mul (hA j i'))

end YMFlow.M1.Analytic
