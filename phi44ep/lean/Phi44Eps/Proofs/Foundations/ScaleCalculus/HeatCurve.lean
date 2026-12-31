module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Ito
import Mathlib.Tactic.Linarith

/-!
# Solutions of a heat equation with a variable matrix

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 206–210 and 5877), for an abstract finite set `X`. `IsHeat A K u u₁ u₂` says that `∂_t u_t = ∑ A_t(x,y) ∂_x∂_y u_t` for the
times in `K`, with continuous derivatives of slow growth. The means `∫ G(k + B_t w)` of a function `G` of class `C²` solve the equation with `A = Ḃ Bᵀ` (`isHeat_of_curve`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Topology

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

variable {X : Type*} [Fintype X]

theorem MatBdd.mono {T : Type*} {I J : Set T} {B : T → Matrix X X ℝ} {M : ℝ} (h : MatBdd I B M) (hJ : J ⊆ I) : MatBdd J B M := ⟨h.1, fun t ht => h.2 t (hJ ht)⟩

/-- `u` solves the heat equation with the matrix `A_t` for the times in `K`, with the gradient `u₁` and the Hessian `u₂`; everything is continuous and grows slowly. -/
structure IsHeat (A : ℝ → Matrix X X ℝ) (K : Set ℝ) (u : ℝ → (X → ℝ) → ℝ) (u₁ : X → ℝ → (X → ℝ) → ℝ) (u₂ : X → X → ℝ → (X → ℝ) → ℝ) : Prop where
  d₁ : ∀ t ∈ K, ∀ k, HasFDerivAt (u t) (form fun x => u₁ x t k) k
  d₂ : ∀ x, ∀ t ∈ K, ∀ k, HasFDerivAt (u₁ x t) (form fun y => u₂ x y t k) k
  dt : ∀ t ∈ K, ∀ k, HasDerivAt (fun t => u t k) (∑ x, ∑ y, A t x y * u₂ x y t k) t
  c₀ : ContinuousOn (Function.uncurry u) (K ×ˢ univ)
  c₁ : ∀ x, ContinuousOn (Function.uncurry (u₁ x)) (K ×ˢ univ)
  c₂ : ∀ x y, ContinuousOn (Function.uncurry (u₂ x y)) (K ×ˢ univ)
  s₀ : Small K u
  s₁ : ∀ x, Small K (u₁ x)
  s₂ : ∀ x y, Small K (u₂ x y)

theorem IsHeat.congr {A : ℝ → Matrix X X ℝ} {K J : Set ℝ} {u v : ℝ → (X → ℝ) → ℝ} {u₁ : X → ℝ → (X → ℝ) → ℝ} {u₂ : X → X → ℝ → (X → ℝ) → ℝ} (h : IsHeat A K u u₁ u₂)
    (hJ : IsOpen J) (hK : K ⊆ J) (e : ∀ t ∈ J, v t = u t) : IsHeat A K v u₁ u₂ where
  d₁ t ht k := by
    rw [e t (hK ht)]
    exact h.d₁ t ht k
  d₂ := h.d₂
  dt t ht k := (h.dt t ht k).congr_of_eventuallyEq (by filter_upwards [hJ.mem_nhds (hK ht)] with t ht using congrFun (e t ht) k)
  c₀ := h.c₀.congr fun p hp => congrFun (e p.1 (hK hp.1)) p.2
  c₁ := h.c₁
  c₂ := h.c₂
  s₀ := h.s₀.congr fun t ht k => congrFun (e t (hK ht)) k
  s₁ := h.s₁
  s₂ := h.s₂

/-- The Gaussian means of a function of class `C²` along a curve of matrices. -/
theorem isHeat_of_curve [DecidableEq X] {A : ℝ → Matrix X X ℝ} {K J : Set ℝ} (hJ : IsOpen J) (hK : K ⊆ J) {G : (X → ℝ) → ℝ} {G₁ : X → (X → ℝ) → ℝ} {G₂ : X → X → (X → ℝ) → ℝ}
    (d₁ : ∀ k, HasFDerivAt G (form fun x => G₁ x k) k) (d₂ : ∀ x k, HasFDerivAt (G₁ x) (form fun y => G₂ x y k) k) (cG₂ : ∀ x y, Continuous (G₂ x y))
    (sG : Small (univ : Set Unit) fun _ => G) (sG₁ : ∀ x, Small (univ : Set Unit) fun _ => G₁ x) (sG₂ : ∀ x y, Small (univ : Set Unit) fun _ => G₂ x y)
    {B B' : ℝ → Matrix X X ℝ} (hB : ∀ t ∈ J, ∀ x y, HasDerivAt (fun t => B t x y) (B' t x y) t) {M M' : ℝ} (bB : MatBdd J B M) (bB' : MatBdd J B' M')
    (hA : ∀ t ∈ J, B' t * (B t)ᵀ = A t) :
    IsHeat A K (fun t k => ∫ w, G (k + B t *ᵥ w) ∂stdG X) (fun x t k => ∫ w, G₁ x (k + B t *ᵥ w) ∂stdG X) fun x y t k => ∫ w, G₂ x y (k + B t *ᵥ w) ∂stdG X := by
  have cG₁ (x : X) : Continuous (G₁ x) := continuous_iff_continuousAt.2 fun k => (d₂ x k).continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.2 fun k => (d₁ k).continuousAt
  have hMK := bB.mono hK
  have hrc (x y : X) : ContinuousOn (fun t => B t x y) K := fun t ht => (hB t (hK ht) x y).continuousAt.continuousWithinAt
  have sT {f : (X → ℝ) → ℝ} (sf : Small (univ : Set Unit) fun _ => f) (K : Set ℝ) : Small K fun _ => f := sf.comp (fun _ => ()) fun _ _ => mem_univ _
  have cT {f : (X → ℝ) → ℝ} (cf : Continuous f) (K : Set ℝ) : ContinuousOn (Function.uncurry fun (_ : ℝ) => f) (K ×ˢ univ) := (cf.comp continuous_snd).continuousOn
  refine ⟨fun t _ k => hasFDerivAt_mean d₁ cG₁ sG sG₁ _ k, fun x t _ k => hasFDerivAt_mean (d₂ x) (cG₂ x) (sG₁ x) (sG₂ x) _ k, fun t ht k => ?_,
    continuousOn_mean (sT sG _) (cT cG _) hMK hrc, fun x => continuousOn_mean (sT (sG₁ x) _) (cT (cG₁ x) _) hMK hrc,
    fun x y => continuousOn_mean (sT (sG₂ x y) _) (cT (cG₂ x y) _) hMK hrc, (sT sG _).mean hMK, fun x => (sT (sG₁ x) _).mean hMK, fun x y => (sT (sG₂ x y) _).mean hMK⟩
  have h := hasDerivAt_mean hJ (u := fun _ => G) (u' := fun _ _ => 0) (u₁ := fun x _ => G₁ x) (u₂ := fun x y _ => G₂ x y)
    (fun t _ k => hasDerivAt_const t _) (fun _ _ => d₁) (fun x _ _ => d₂ x) continuousOn_const (fun x => cT (cG₁ x) _) (fun x y _ _ => cG₂ x y) (sT sG _) (Small.const 0)
    (fun x => sT (sG₁ x) _) (fun x y => sT (sG₂ x y) _) hB bB bB' k (hK ht)
  rwa [integral_zero, zero_add, hA t (hK ht)] at h

end Phi44Eps.Proofs.Scale
