module

public import YMFlow.M1.Proofs.Kcompare.Wsmooth
import YMFlow.Lib.Misc.Misc04

/-!
# Kcompare, helper: the derivatives of `Y_0` in the coarse variable (Step 2)

`∂_{e,X} Y_0(A, ·)(B) = ⟨X, B_e - (T̄A)_e⟩` and `∂_{e₁,X₁}∂_{e₂,X₂} Y_0(A, ·)(B) = δ_{e₁e₂}⟨X₁, X₂⟩`,
from `‖Y‖² = Σ_a ⟨t_a, Y⟩²` and the derivatives of squares of affine functions.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {N : ℕ}

section Sq

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iter_const_mul {g : W → ℝ} (c : ℝ) {i : ℕ} {x : W} (hg : ContDiffAt ℝ i g x) :
    iteratedFDeriv ℝ i (fun y => c * g y) x = c • iteratedFDeriv ℝ i g x := by
  simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := c) hg

theorem fderiv_aff (L : W →L[ℝ] ℝ) (c : ℝ) : fderiv ℝ (fun y => c + L y) = fun _ => L := by
  funext y
  exact ((hasFDerivAt_const c y).add L.hasFDerivAt).fderiv.trans (zero_add _)

theorem iter1_aff_sq (L : W →L[ℝ] ℝ) (c : ℝ) (v u : W) :
    iteratedFDeriv ℝ 1 (fun y => (c + L y) ^ 2) v ![u] = 2 * (c + L v) * L u := by
  rw [iteratedFDeriv_one_apply]
  have hd : DifferentiableAt ℝ (fun y => c + L y) v :=
    ((hasFDerivAt_const c v).add L.hasFDerivAt).differentiableAt
  rw [show ((![u] : Fin 1 → W) 0) = u from rfl, Lib.Misc.sq_grad hd, fderiv_aff]

theorem iter2_aff_sq (L : W →L[ℝ] ℝ) (c : ℝ) (v u₁ u₂ : W) :
    iteratedFDeriv ℝ 2 (fun y => (c + L y) ^ 2) v ![u₁, u₂] = 2 * (L u₁ * L u₂) := by
  rw [iteratedFDeriv_two_apply]
  have hc : ContDiffAt ℝ 2 (fun y => c + L y) v := (contDiff_const.add L.contDiff).contDiffAt
  rw [show ((![u₁, u₂] : Fin 2 → W) 0) = u₁ from rfl, show ((![u₁, u₂] : Fin 2 → W) 1) = u₂ from rfl,
    Lib.Misc.sq_hess hc, fderiv_aff]
  simp

end Sq

variable {L : ℕ+}

/-- The coordinate `B ↦ ⟨t_a, B_f⟩`. -/
def coordL (f : Link (Torus L)) (a : LieIdx N) : Field (Torus L) (Lie N) →L[ℝ] ℝ :=
  (innerSL ℝ (lieBasis N a)).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Link (Torus L) => Lie N) f)

theorem coordL_apply (f : Link (Torus L)) (a : LieIdx N) (B : Field (Torus L) (Lie N)) :
    coordL f a B = inner ℝ (lieBasis N a) (B f) := rfl

/-- `Q(B) = Σ_f ‖B_f - w_f‖² / 2` in coordinates. -/
theorem halfsq_eq (w : Field (Torus L) (Lie N)) (B : Field (Torus L) (Lie N)) :
    (∑ f, ‖B f - w f‖ ^ 2) / 2 =
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (w f) + coordL f a B) ^ 2 := by
  rw [div_eq_inv_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (lieBasis N).sum_sq_inner_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coordL_apply, inner_sub_right]
  ring

theorem contDiff_halfsq (w : Field (Torus L) (Lie N)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun B : Field (Torus L) (Lie N) =>
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (w f) + coordL f a B) ^ 2) :=
  contDiff_const.mul (ContDiff.sum fun f _ => ContDiff.sum fun a _ =>
    (contDiff_const.add (coordL f a).contDiff).pow 2)

/-- The first derivative of `Q`. -/
theorem iter1_halfsq (w B u : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 1 (fun B' : Field (Torus L) (Lie N) =>
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (w f) + coordL f a B') ^ 2) B ![u] =
      ∑ f, inner ℝ (B f - w f) (u f) := by
  have hs : ∀ f a, ContDiffAt ℝ 1 (fun B' : Field (Torus L) (Lie N) =>
      (-inner ℝ (lieBasis N a) (w f) + coordL f a B') ^ 2) B := fun f a =>
    ((contDiff_const.add (coordL f a).contDiff).pow 2).contDiffAt
  have hs2 : ∀ f, ContDiffAt ℝ 1 (fun B' : Field (Torus L) (Lie N) =>
      ∑ a, (-inner ℝ (lieBasis N a) (w f) + coordL f a B') ^ 2) B := fun f =>
    (ContDiff.sum fun a _ => (contDiff_const.add (coordL f a).contDiff).pow 2).contDiffAt
  rw [iter_const_mul _ (ContDiff.sum fun f _ => ContDiff.sum fun a _ =>
      (contDiff_const.add (coordL f a).contDiff).pow 2).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun f _ => hs2 f)]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun a _ => hs f a)]
  simp only [sum_apply, iter1_aff_sq]
  rw [← (lieBasis N).sum_inner_mul_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm (lieBasis N a)]
  simp only [coordL_apply, inner_sub_right]
  ring

/-- The second derivative of `Q`. -/
theorem iter2_halfsq (w B u₁ u₂ : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 (fun B' : Field (Torus L) (Lie N) =>
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (w f) + coordL f a B') ^ 2) B ![u₁, u₂] =
      ∑ f, inner ℝ (u₁ f) (u₂ f) := by
  have hs : ∀ f a, ContDiffAt ℝ 2 (fun B' : Field (Torus L) (Lie N) =>
      (-inner ℝ (lieBasis N a) (w f) + coordL f a B') ^ 2) B := fun f a =>
    ((contDiff_const.add (coordL f a).contDiff).pow 2).contDiffAt
  have hs2 : ∀ f, ContDiffAt ℝ 2 (fun B' : Field (Torus L) (Lie N) =>
      ∑ a, (-inner ℝ (lieBasis N a) (w f) + coordL f a B') ^ 2) B := fun f =>
    (ContDiff.sum fun a _ => (contDiff_const.add (coordL f a).contDiff).pow 2).contDiffAt
  rw [iter_const_mul _ (ContDiff.sum fun f _ => ContDiff.sum fun a _ =>
      (contDiff_const.add (coordL f a).contDiff).pow 2).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun f _ => hs2 f)]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun a _ => hs f a)]
  simp only [sum_apply, iter2_aff_sq]
  rw [← (lieBasis N).sum_inner_mul_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm (lieBasis N a)]
  simp only [coordL_apply]
  ring

variable {ε : ℝ} {K : Construction N ε}

theorem Y0_eq_halfsq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.Y0 m hm1 A B = (∑ e, ∑ e', perKern (F.side m) (F.side m) (F.Kt m hm1.prev) e e' *
        inner ℝ (A e) (A e')) / 2 +
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (F.TbarT m hm1 A f) + coordL f a B) ^ 2 := by
  unfold Flow.Y0
  rw [halfsq_eq]

theorem contDiff_Y0B (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (A : Field (Torus (F.side m)) (Lie N))
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun B' => F.Y0 m hm1 A B') := by
  have : (fun B' => F.Y0 m hm1 A B') = fun B' =>
      (∑ e, ∑ e', perKern (F.side m) (F.side m) (F.Kt m hm1.prev) e e' * inner ℝ (A e) (A e')) / 2 +
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (F.TbarT m hm1 A f) + coordL f a B') ^ 2 :=
    funext fun B' => Y0_eq_halfsq F m hm1 A B'
  rw [this]
  exact contDiff_const.add (contDiff_halfsq _)

theorem atLink_apply_self {e : Link (Torus L)} (X : Lie N) : atLink e X e = X := by
  simp [atLink]

theorem atLink_apply_ne {e f : Link (Torus L)} (h : f ≠ e) (X : Lie N) : atLink e X f = 0 := by
  simp [atLink, h]

/-- `∂_{e,X} Y_0(A, ·)(B) = ⟨X, B_e - (T̄A)_e⟩`. -/
theorem dirDeriv_Y0B_one (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (e : Link (Torus (F.side (m + 1)))) (X : Lie N) :
    dirDeriv (fun B' => F.Y0 m hm1 A B') B ![e] ![X] = inner ℝ X (B e - F.TbarT m hm1 A e) := by
  rw [dirDeriv_eq_iter _ _ (contDiff_Y0B F m hm1 A).contDiffAt]
  have : (fun B' => F.Y0 m hm1 A B') = (fun _ => (∑ e, ∑ e', perKern (F.side m) (F.side m)
      (F.Kt m hm1.prev) e e' * inner ℝ (A e) (A e')) / 2) + fun B' =>
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (F.TbarT m hm1 A f) + coordL f a B') ^ 2 :=
    funext fun B' => Y0_eq_halfsq F m hm1 A B'
  rw [this, iteratedFDeriv_add_apply contDiff_const.contDiffAt (contDiff_halfsq _).contDiffAt,
    iteratedFDeriv_const_of_ne (by norm_num)]
  simp only [Pi.zero_apply, zero_add]
  have e1 : (fun i : Fin 1 => atLink ((![e] : Fin 1 → Link (Torus (F.side (m + 1)))) i)
      ((![X] : Fin 1 → Lie N) i)) = ![atLink e X] := by
    funext i; fin_cases i; rfl
  rw [e1, iter1_halfsq, Finset.sum_eq_single e]
  · rw [atLink_apply_self, real_inner_comm]
  · intro f _ hf
    rw [atLink_apply_ne hf, inner_zero_right]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `∂_{e₁,X₁}∂_{e₂,X₂} Y_0(A, ·)(B) = δ_{e₁e₂}⟨X₁, X₂⟩`. -/
theorem dirDeriv_Y0B_two (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X₁ X₂ : Lie N) :
    dirDeriv (fun B' => F.Y0 m hm1 A B') B ![e₁, e₂] ![X₁, X₂] =
      if e₁ = e₂ then inner ℝ X₁ X₂ else 0 := by
  rw [dirDeriv_eq_iter _ _ (contDiff_Y0B F m hm1 A).contDiffAt]
  have : (fun B' => F.Y0 m hm1 A B') = (fun _ => (∑ e, ∑ e', perKern (F.side m) (F.side m)
      (F.Kt m hm1.prev) e e' * inner ℝ (A e) (A e')) / 2) + fun B' =>
      (1 / 2 : ℝ) * ∑ f, ∑ a, (-inner ℝ (lieBasis N a) (F.TbarT m hm1 A f) + coordL f a B') ^ 2 :=
    funext fun B' => Y0_eq_halfsq F m hm1 A B'
  rw [this, iteratedFDeriv_add_apply contDiff_const.contDiffAt (contDiff_halfsq _).contDiffAt,
    iteratedFDeriv_const_of_ne (by norm_num)]
  simp only [Pi.zero_apply, zero_add]
  have e1 : (fun i : Fin 2 => atLink ((![e₁, e₂] : Fin 2 → Link (Torus (F.side (m + 1)))) i)
      ((![X₁, X₂] : Fin 2 → Lie N) i)) = ![atLink e₁ X₁, atLink e₂ X₂] := by
    funext i; fin_cases i <;> rfl
  rw [e1, iter2_halfsq, Finset.sum_eq_single e₁]
  · rw [atLink_apply_self]
    by_cases h : e₁ = e₂
    · subst h; rw [atLink_apply_self, if_pos rfl]
    · rw [atLink_apply_ne h, inner_zero_right, if_neg h]
  · intro f _ hf
    rw [atLink_apply_ne hf, inner_zero_left]
  · intro h; exact absurd (Finset.mem_univ _) h

end YMFlow.M1.Kcompare
