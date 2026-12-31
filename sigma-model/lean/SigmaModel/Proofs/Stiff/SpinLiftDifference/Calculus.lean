module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Jets of products in separate variables, and jets of functions of site fields

General calculus for `SpinLiftDifference` (P2:L2684–2691): the derivatives of
`p ↦ f p.2 • g p.1` in pure directions, and the expansion of a multilinear map of site fields over
the labels of the sites.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.SpinLiftDifference

variable {E E₁ E₂ F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Successive directional derivatives along a list of directions, the head last. -/
noncomputable def iterDir (l : List E) (f : E → F) : E → F :=
  l.foldr (fun w h x => fderiv ℝ h x w) f

@[simp] theorem iterDir_nil (f : E → F) : iterDir [] f = f := rfl

theorem iterDir_cons (w : E) (l : List E) (f : E → F) :
    iterDir (w :: l) f = fun x => fderiv ℝ (iterDir l f) x w := rfl

theorem contDiffOn_iterDir {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (l : List E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterDir l f) U := by
  induction l with
  | nil => exact hf
  | cons w l ih =>
    rw [iterDir_cons]
    exact (ih.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

/-- The iterated derivative applied to a list of directions is the successive derivative. -/
theorem iteratedFDeriv_eq_iterDir {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (l : List E) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ l.length f x l.get = iterDir l f x := by
  induction l generalizing x with
  | nil => simp [iteratedFDeriv_zero_apply]
  | cons w l ih =>
    change iteratedFDeriv ℝ (l.length + 1) f x (w :: l).get = fderiv ℝ (iterDir l f) x w
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top l.length)
    have hw : (w :: l).get (0 : Fin (l.length + 1)) = w := rfl
    have ht : Fin.tail (n := l.length) (α := fun _ => E) (w :: l).get = l.get := by
      funext i
      rfl
    rw [iteratedFDeriv_succ_apply_left, hw, ht]
    have he : (fun y => iteratedFDeriv ℝ l.length f y l.get) =ᶠ[𝓝 x] iterDir l f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    rw [← he.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd]

/-- A direction which moves one of the two variables only. -/
def pureDir (a : E₁ ⊕ E₂) : E₁ × E₂ := Sum.elim (fun w => (w, 0)) (fun w => (0, w)) a

theorem iterDir_separate {f : E₂ → ℝ} {g : E₁ → F} {U₁ : Set E₁} {U₂ : Set E₂}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U₁)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U₂) (l : List (E₁ ⊕ E₂)) {p : E₁ × E₂} (hp₁ : p.1 ∈ U₁)
    (hp₂ : p.2 ∈ U₂) :
    iterDir (l.map pureDir) (fun q : E₁ × E₂ => f q.2 • g q.1) p =
      iterDir (l.filterMap Sum.getRight?) f p.2 • iterDir (l.filterMap Sum.getLeft?) g p.1 := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    have he : iterDir (l.map pureDir) (fun q : E₁ × E₂ => f q.2 • g q.1) =ᶠ[𝓝 p]
        fun q => iterDir (l.filterMap Sum.getRight?) f q.2 •
          iterDir (l.filterMap Sum.getLeft?) g q.1 := by
      filter_upwards [(hU₁.prod hU₂).mem_nhds (show p ∈ U₁ ×ˢ U₂ from ⟨hp₁, hp₂⟩)] with q hq
      exact ih hq.1 hq.2
    have hA : DifferentiableAt ℝ (iterDir (l.filterMap Sum.getRight?) f) p.2 :=
      ((contDiffOn_iterDir hU₂ hf _).contDiffAt (hU₂.mem_nhds hp₂)).differentiableAt (by simp)
    have hB : DifferentiableAt ℝ (iterDir (l.filterMap Sum.getLeft?) g) p.1 :=
      ((contDiffOn_iterDir hU₁ hg _).contDiffAt (hU₁.mem_nhds hp₁)).differentiableAt (by simp)
    have hA' := hA.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hB' := hB.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have h := hA'.smul hB'
    rw [List.map_cons, iterDir_cons]
    change fderiv ℝ (iterDir (l.map pureDir) (fun q : E₁ × E₂ => f q.2 • g q.1)) p (pureDir a) = _
    rw [he.fderiv_eq]
    refine (congrArg (fun L : E₁ × E₂ →L[ℝ] F => L (pureDir a)) h.fderiv).trans ?_
    cases a with
    | inl w =>
      simp [pureDir, iterDir_cons, List.filterMap_cons]
    | inr w =>
      simp [pureDir, iterDir_cons, List.filterMap_cons]

/-- The jet of a product in separate variables, in directions which move one of them each. -/
theorem iteratedFDeriv_separate {f : E₂ → ℝ} {g : E₁ → F} {U₁ : Set E₁} {U₂ : Set E₂}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U₁)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U₂) (l : List (E₁ ⊕ E₂)) {p : E₁ × E₂} (hp₁ : p.1 ∈ U₁)
    (hp₂ : p.2 ∈ U₂) {n : ℕ} (d : Fin n → E₁ × E₂) (hd : List.ofFn d = l.map pureDir) :
    iteratedFDeriv ℝ n (fun q : E₁ × E₂ => f q.2 • g q.1) p d =
      iteratedFDeriv ℝ (l.filterMap Sum.getRight?).length f p.2
          (l.filterMap Sum.getRight?).get •
        iteratedFDeriv ℝ (l.filterMap Sum.getLeft?).length g p.1
          (l.filterMap Sum.getLeft?).get := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E₁ × E₂ => f q.2 • g q.1) (U₁ ×ˢ U₂) :=
    (hf.comp contDiffOn_snd fun q hq => hq.2).smul (hg.comp contDiffOn_fst fun q hq => hq.1)
  have h : iteratedFDeriv ℝ n (fun q : E₁ × E₂ => f q.2 • g q.1) p d =
      iterDir (List.ofFn d) (fun q : E₁ × E₂ => f q.2 • g q.1) p := by
    rw [← iteratedFDeriv_eq_iterDir (hU₁.prod hU₂) hs _ (show p ∈ U₁ ×ˢ U₂ from ⟨hp₁, hp₂⟩)]
    have key : ∀ (k : ℕ) (hk : k = n) (e : Fin k → E₁ × E₂), (∀ i, e i = d (Fin.cast hk i)) →
        iteratedFDeriv ℝ k (fun q : E₁ × E₂ => f q.2 • g q.1) p e =
          iteratedFDeriv ℝ n (fun q : E₁ × E₂ => f q.2 • g q.1) p d := by
      intro k hk e he
      subst hk
      exact congrArg _ (funext he)
    refine (key _ List.length_ofFn _ fun i => ?_).symm
    rw [List.get_ofFn]
  rw [h, hd, iterDir_separate hU₁ hU₂ hg hf l hp₁ hp₂,
    iteratedFDeriv_eq_iterDir hU₂ hf _ hp₂, iteratedFDeriv_eq_iterDir hU₁ hg _ hp₁]

/-- A multilinear map of site fields is the sum of its values on fields at single sites. -/
theorem multilinear_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → E) F) (a : Fin k → ι → E) :
    A a = ∑ J : Fin k → ι, A fun t => Pi.single (J t) (a t (J t)) := by
  have h : a = fun t => ∑ j, Pi.single j (a t j) := by
    funext t
    exact (Finset.univ_sum_single (a t)).symm
  conv_lhs => rw [h]
  exact A.map_sum (fun t j => Pi.single j (a t j))

/-- A function which is unchanged by a linear change of the variable has covariant jets. -/
theorem iteratedFDeriv_of_invariant {f : E → F} (L : E ≃L[ℝ] E) (hf : ∀ x, f (L x) = f x)
    (k : ℕ) (x : E) (h : Fin k → E) :
    iteratedFDeriv ℝ k f x h = iteratedFDeriv ℝ k f (L x) (fun i => L (h i)) := by
  have he : f ∘ L = f := funext hf
  have hc := L.iteratedFDerivWithin_comp_right (𝕜 := ℝ) f (s := univ) uniqueDiffOn_univ
    (x := x) (mem_univ _) k
  rw [preimage_univ, he, iteratedFDerivWithin_univ] at hc
  rw [hc]
  rfl

end SigmaModel.SpinLiftDifference
