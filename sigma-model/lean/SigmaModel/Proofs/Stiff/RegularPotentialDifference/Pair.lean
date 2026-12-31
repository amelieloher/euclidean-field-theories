module

public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Bilinear
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Coordinates
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.FrameBounds

/-! # One precision pair in RegularPotentialDifference (P2:L2683–2687). -/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

@[expose] def pairDot (T : Endpoint D) (b : Bool) (z : EuclidCoords g.X d)
    (x y : g.X) (p : Joint g d) : ℝ :=
  inner ℝ (shiftedFrame T x p (localCoord D.trunc D.tests.τ b z x p))
    (shiftedFrame T y p (localCoord D.trunc D.tests.τ b z y p))

theorem pairDot_smooth (T : Endpoint D) (hτ : 0 < D.tests.τ) (b : Bool)
    (z : EuclidCoords g.X d) (x y : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pairDot T b z x y) 0 :=
  ((shiftedFrame_smooth T x).clm_apply (localCoord_smooth D.trunc hτ b z x).contDiffAt).inner ℝ
    ((shiftedFrame_smooth T y).clm_apply (localCoord_smooth D.trunc hτ b z y).contDiffAt)

section Bilinear
variable {P E F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem bilinear_le_128 {κ : Type*} (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1)
    {f : P → E} {g : P → F} {x : P} (u : κ → P) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A C : ℝ} {m : ℕ} (hm : m ≤ 7) (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfa : ∀ j ≤ m, ∀ σ : Fin j → κ,
      ‖iteratedFDeriv ℝ j f x (u ∘ σ)‖ ≤ A * ∏ i, w (σ i))
    (hgc : ∀ j ≤ m, ∀ σ : Fin j → κ,
      ‖iteratedFDeriv ℝ j g x (u ∘ σ)‖ ≤ C * ∏ i, w (σ i))
    (σ : Fin m → κ) :
    ‖iteratedFDeriv ℝ m (fun p => B (f p) (g p)) x (u ∘ σ)‖ ≤
      128 * A * C * ∏ i, w (σ i) := by
  refine (norm_iteratedFDeriv_bilinear_weighted B u hw hf hg hA hC hfa hgc σ).trans ?_
  have hp : (2 : ℝ)^m ≤ 128 := (pow_le_pow_right₀ one_le_two hm).trans (by norm_num)
  have hw0 : 0 ≤ ∏ i, w (σ i) := Finset.prod_nonneg fun i _ => hw (σ i)
  have hbp := mul_le_mul hp hB (norm_nonneg B) (by norm_num : (0 : ℝ) ≤ 128)
  rw [mul_one] at hbp
  gcongr

end Bilinear

private def evalCLM : (Amb d →L[ℝ] Amb (d+1)) →L[ℝ] Amb d →L[ℝ] Amb (d+1) :=
  (ContinuousLinearMap.apply ℝ (Amb (d+1))).flip

private theorem norm_evalCLM_le : ‖evalCLM (d := d)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro L u
  simpa only [evalCLM, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, one_mul]
    using L.le_opNorm u

/-- First differentiate the frame acting on its coordinate, then take the inner product. -/
theorem pairDot_delta {κ : Type*} {m : ℕ} (hm : m ≤ 7) (T₀ T₁ : Endpoint D)
    (hτ : 0 < D.tests.τ) (b : Bool) (z : EuclidCoords g.X d) (x y : g.X)
    (u : κ → Joint g d) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {F X Y R S : ℝ} (hF : 0 ≤ F) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hframe : ∀ a : Bool,
      let t := if a then y else x
      let α := if a then S else R
      ∀ j ≤ m, ∀ σ : Fin j → κ,
      (∀ T ∈ ({T₀, T₁} : Set (Endpoint D)),
        ‖iteratedFDeriv ℝ j (shiftedFrame T t) 0 (u ∘ σ)‖ ≤ F * ∏ i, w (σ i)) ∧
      ‖iteratedFDeriv ℝ j (shiftedFrame T₁ t - shiftedFrame T₀ t) 0 (u ∘ σ)‖ ≤
        (F * α) * ∏ i, w (σ i))
    (hcoord : ∀ a : Bool, let t := if a then y else x
      ∀ j ≤ m, ∀ σ : Fin j → κ,
        ‖iteratedFDeriv ℝ j (localCoord D.trunc D.tests.τ b z t) 0 (u ∘ σ)‖ ≤
          (if a then Y else X) * ∏ i, w (σ i))
    (σ : Fin m → κ) :
    |iteratedFDeriv ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y) 0 (u ∘ σ)| ≤
      (128^3 * F^2 * X * Y * (R+S)) * ∏ i, w (σ i) := by
  let f := fun (T : Endpoint D) (a : Bool) p =>
    shiftedFrame T (if a then y else x) p (localCoord D.trunc D.tests.τ b z (if a then y else x) p)
  let f₀ := f T₀
  let f₁ := f T₁
  have hs (T : Endpoint D) (a : Bool) : ContDiffAt ℝ m (f T a) 0 :=
    ((shiftedFrame_smooth T _).clm_apply
      (localCoord_smooth D.trunc hτ b z _).contDiffAt).of_le (by simp)
  have hb (T : Endpoint D) (hT : T ∈ ({T₀, T₁} : Set (Endpoint D))) (a : Bool)
      (j : ℕ) (hj : j ≤ m) (σ : Fin j → κ) :
      ‖iteratedFDeriv ℝ j (f T a) 0 (u ∘ σ)‖ ≤ 128 * F * (if a then Y else X) * ∏ i, w (σ i) :=
    bilinear_le_128 evalCLM norm_evalCLM_le u hw (hj.trans hm)
      ((shiftedFrame_smooth T _).of_le (by simp))
      ((localCoord_smooth D.trunc hτ b z _).contDiffAt.of_le (by simp))
      hF (by cases a <;> assumption) (fun k hk ρ => (hframe a k (hk.trans hj) ρ).1 T hT)
      (fun k hk => hcoord a k (hk.trans hj)) σ
  have hd (a : Bool) (j : ℕ) (hj : j ≤ m) (σ : Fin j → κ) :
      ‖iteratedFDeriv ℝ j (f₁ a - f₀ a) 0 (u ∘ σ)‖ ≤
        (128 * (F * (if a then S else R)) * (if a then Y else X)) * ∏ i, w (σ i) := by
    have he : f₁ a - f₀ a = fun p =>
        evalCLM ((shiftedFrame T₁ (if a then y else x) - shiftedFrame T₀ (if a then y else x)) p)
          (localCoord D.trunc D.tests.τ b z (if a then y else x) p) := by
      funext p
      simp only [f₁, f₀, f, evalCLM, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.apply_apply, Pi.sub_apply, sub_apply]
    rw [he]
    exact bilinear_le_128 evalCLM norm_evalCLM_le u hw (hj.trans hm)
      (((shiftedFrame_smooth T₁ _).sub (shiftedFrame_smooth T₀ _)).of_le (by simp))
      ((localCoord_smooth D.trunc hτ b z _).contDiffAt.of_le (by simp))
      (mul_nonneg hF (by cases a <;> assumption)) (by cases a <;> assumption)
      (fun k hk ρ => (hframe a k (hk.trans hj) ρ).2) (fun k hk => hcoord a k (hk.trans hj)) σ
  have he : pairDot T₁ b z x y - pairDot T₀ b z x y =
      (fun p => inner ℝ ((f₁ false - f₀ false) p) (f₁ true p)) +
      (fun p => inner ℝ (f₀ false p) ((f₁ true - f₀ true) p)) := by
    funext p
    simp only [pairDot, f₁, f₀, f, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.add_apply,
      inner_sub_left, inner_sub_right]
    ring
  have h₀ : T₀ ∈ ({T₀, T₁} : Set (Endpoint D)) := Set.mem_insert _ _
  have h₁ : T₁ ∈ ({T₀, T₁} : Set (Endpoint D)) := Set.mem_insert_of_mem _ rfl
  have hx := bilinear_le_128 (innerSL ℝ) (norm_innerSL_le ℝ) u hw hm
    ((hs T₁ false).sub (hs T₀ false)) (hs T₁ true)
    (A := 128 * (F * R) * X) (C := 128 * F * Y)
    (by positivity) (by positivity) (hd false) (hb T₁ h₁ true) σ
  have hy := bilinear_le_128 (innerSL ℝ) (norm_innerSL_le ℝ) u hw hm
    (hs T₀ false) ((hs T₁ true).sub (hs T₀ true))
    (A := 128 * F * X) (C := 128 * (F * S) * Y)
    (by positivity) (by positivity) (hb T₀ h₀ false) (hd true) σ
  rw [he]
  simp only [Pi.sub_apply, f₁, f₀]
  rw [iteratedFDeriv_add_apply (((hs T₁ false).sub (hs T₀ false)).inner ℝ (hs T₁ true))
    ((hs T₀ false).inner ℝ ((hs T₁ true).sub (hs T₀ true))), add_apply, ← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans ((add_le_add hx hy).trans (le_of_eq (by ring)))

end
end SigmaModel.RegularPotentialDifference
