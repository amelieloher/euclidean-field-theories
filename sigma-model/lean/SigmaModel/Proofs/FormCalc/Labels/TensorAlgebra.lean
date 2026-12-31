module

public import SigmaModel.Statements.FormCalc.RotLabels

/-! # TensorAlgebra
The weighted divergence and first-index contraction in L3902–L3904 and L3939.
-/

public section

namespace SigmaModel.FormCalc

open Finset

variable {κ : Type*}

private theorem alt_cons {j : ℕ} {C : (Fin (j + 1) → κ) → ℝ}
    (hC : IsAltArray C) (σ : Equiv.Perm (Fin j)) (a : κ) (I : Fin j → κ) :
    C (Fin.cons a (I ∘ σ)) = (Equiv.Perm.sign σ : ℤ) * C (Fin.cons a I) := by
  let e : Fin j ↪ Fin (j + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let τ := σ.viaFintypeEmbedding e
  have h : Fin.cons a (I ∘ σ) = Fin.cons a I ∘ τ := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · have ht : τ 0 = 0 := by
        apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
        rintro ⟨k, hk⟩
        exact Fin.succ_ne_zero k hk
      simp [Function.comp_apply, ht]
    · have ht : τ k.succ = (σ k).succ := Equiv.Perm.viaFintypeEmbedding_apply_image σ e k
      simp [Function.comp_apply, ht]
  rw [h, hC]
  simp [τ, Equiv.Perm.viaFintypeEmbedding_sign]

private theorem alt_swap_heads {j : ℕ} {C : (Fin (j + 1 + 1) → κ) → ℝ}
    (hC : IsAltArray C) (a b : κ) (I : Fin j → κ) :
    C (Fin.cons a (Fin.cons b I)) = -C (Fin.cons b (Fin.cons a I)) := by
  let σ : Equiv.Perm (Fin (j + 1 + 1)) := Equiv.swap 0 (Fin.succ 0)
  have h : Fin.cons a (Fin.cons b I) = Fin.cons b (Fin.cons a I) ∘ σ := by
    funext i
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) i
    · simp [σ, Function.comp_apply]
    · simp [σ, Function.comp_apply]
    · have ht : σ l.succ.succ = l.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero _
          (Fin.succ_injective _ h))
      simp [Function.comp_apply, ht]
  rw [h, hC]
  simp [σ]

variable [Fintype κ] [DecidableEq κ]

open Bg (coordDeriv)

private theorem coord_smooth {f : (κ → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (a : κ) :
    ContDiff ℝ 1 (coordDeriv a f) :=
  (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private theorem coord_comm {f : (κ → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (a b : κ) (z : κ → ℝ) :
    coordDeriv b (coordDeriv a f) z = coordDeriv a (coordDeriv b f) z := by
  have h (a b : κ) :
      coordDeriv b (coordDeriv a f) z = fderiv ℝ (fderiv ℝ f) z
        (Pi.single b 1) (Pi.single a 1) := by
    unfold coordDeriv
    rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z)
      (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

private theorem coord_mul {f g : (κ → ℝ) → ℝ} {z : κ → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : κ) :
    coordDeriv a (fun y => f y * g y) z =
      f z * coordDeriv a g z + g z * coordDeriv a f z := by
  simp only [coordDeriv, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]

private theorem coord_sub {f g : (κ → ℝ) → ℝ} {z : κ → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : κ) :
    coordDeriv a (fun y => f y - g y) z = coordDeriv a f z - coordDeriv a g z := by
  simp only [coordDeriv, fderiv_fun_sub hf hg, sub_apply]

private theorem coord_sum {ι : Type*} [Fintype ι] {f : ι → (κ → ℝ) → ℝ} {z : κ → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) z) (a : κ) :
    coordDeriv a (fun y => ∑ i, f i y) z = ∑ i, coordDeriv a (f i) z := by
  simp only [coordDeriv, fderiv_fun_sum (fun i _ => hf i), _root_.sum_apply]

private noncomputable def weighted (D : (κ → ℝ) → ℝ) (a : κ)
    (f : (κ → ℝ) → ℝ) (z : κ → ℝ) : ℝ :=
  coordDeriv a D z * f z - coordDeriv a f z

private theorem weighted_smooth {D f : (κ → ℝ) → ℝ}
    (hD : ContDiff ℝ 2 D) (hf : ContDiff ℝ 2 f) (a : κ) :
    ContDiff ℝ 1 (weighted D a f) :=
  ((coord_smooth hD a).mul (hf.of_le (by norm_num))).sub (coord_smooth hf a)

private theorem weighted_comm {D f : (κ → ℝ) → ℝ}
    (hD : ContDiff ℝ 2 D) (hf : ContDiff ℝ 2 f) (a b : κ) (z : κ → ℝ) :
    weighted D b (weighted D a f) z = weighted D a (weighted D b f) z := by
  have hD' (a : κ) := (coord_smooth hD a).differentiable one_ne_zero z
  have hf' (a : κ) := (coord_smooth hf a).differentiable one_ne_zero z
  have hz := hf.differentiable two_ne_zero z
  unfold weighted
  rw [coord_sub (f := fun y => coordDeriv a D y * f y) ((hD' a).mul hz) (hf' a),
    coord_sub (f := fun y => coordDeriv b D y * f y) ((hD' b).mul hz) (hf' b),
    coord_mul (hD' a) hz, coord_mul (hD' b) hz, coord_comm hD a b z, coord_comm hf a b z]
  ring

private theorem weighted_mul {D f g : (κ → ℝ) → ℝ} {z : κ → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (b : κ) :
    weighted D b (fun y => g y * f y) z =
      g z * weighted D b f z - coordDeriv b g z * f z := by
  rw [weighted, coord_mul hg hf, weighted]
  ring

private theorem weighted_sum {f : κ → (κ → ℝ) → ℝ} {D : (κ → ℝ) → ℝ} {z : κ → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) z) (b : κ) :
    weighted D b (fun y => ∑ a, f a y) z = ∑ a, weighted D b (f a) z := by
  simp only [weighted, coord_sum hf, mul_sum, sum_sub_distrib]

private theorem weighted_const_mul (D : (κ → ℝ) → ℝ) (c : ℝ) (a : κ)
    (f : (κ → ℝ) → ℝ) (z : κ → ℝ) (hf : DifferentiableAt ℝ f z) :
    weighted D a (fun y => c * f y) z = c * weighted D a f z := by
  rw [weighted_mul hf (differentiableAt_const _)]
  simp [coordDeriv]

omit [DecidableEq κ] in
private theorem sum_of_skew (g : κ → κ → ℝ) (hg : ∀ a b, g a b = -g b a) :
    (∑ a, ∑ b, g a b) = 0 := by
  have h : (∑ a, ∑ b, g a b) = -(∑ a, ∑ b, g a b) := by
    calc
      (∑ a, ∑ b, g a b) = ∑ a, ∑ b, g b a := sum_comm
      _ = ∑ a, ∑ b, -g a b := by
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => hg b a
      _ = -(∑ a, ∑ b, g a b) := by simp only [sum_neg_distrib]
  linarith

private theorem div_as_sum {j : ℕ} (D : (κ → ℝ) → ℝ)
    (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ) (z : κ → ℝ) (I : Fin j → κ) :
    tensorDiv D F z I = ∑ a, weighted D a (fun y => F y (Fin.cons a I)) z := by
  exact sum_congr rfl fun a _ => by unfold weighted; ring

private theorem weighted_neg (D : (κ → ℝ) → ℝ) (a : κ)
    (f : (κ → ℝ) → ℝ) (z : κ → ℝ) :
    weighted D a (fun y => -f y) z = -weighted D a f z := by
  simp only [weighted, coordDeriv, fderiv_fun_neg, neg_apply]
  ring

private theorem div_and_contract_alt {j : ℕ} (D W : (κ → ℝ) → ℝ)
    (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hAlt : ∀ z, IsAltArray (F z)) (z : κ → ℝ) :
    IsAltArray (tensorDiv D F z) ∧ IsAltArray (tensorContract W F z) := by
  constructor
  · intro σ I
    simp only [div_as_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [show (fun y => F y (Fin.cons a (I ∘ σ))) =
      (fun y => (Equiv.Perm.sign σ : ℤ) * F y (Fin.cons a I)) from
        funext fun y => alt_cons (hAlt y) σ a I]
    exact weighted_const_mul D _ a _ z ((contDiff_pi.mp hF _).differentiable one_ne_zero z)
  · intro σ I
    simp only [tensorContract, mul_sum]
    exact sum_congr rfl fun a _ => by rw [alt_cons (hAlt z) σ]; ring

private theorem div_change_weight {j : ℕ} {D W : (κ → ℝ) → ℝ}
    {z : κ → ℝ} (hD : DifferentiableAt ℝ D z) (hW : DifferentiableAt ℝ W z)
    (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ) (I : Fin j → κ) :
    tensorDiv (fun y => D y + W y) F z I = tensorDiv D F z I + tensorContract W F z I := by
  simp only [tensorDiv, tensorContract, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [coordDeriv, fderiv_fun_add hD hW, add_apply]
  ring

private theorem div_div_zero {j : ℕ} (D : (κ → ℝ) → ℝ)
    (F : (κ → ℝ) → (Fin (j + 1 + 1) → κ) → ℝ) (hD : ContDiff ℝ 2 D)
    (hF : ContDiff ℝ 2 F) (hAlt : ∀ z, IsAltArray (F z)) (z : κ → ℝ) (I : Fin j → κ) :
    tensorDiv D (tensorDiv D F) z I = 0 := by
  let C (a b : κ) (y : κ → ℝ) := F y (Fin.cons a (Fin.cons b I))
  have hC (a b : κ) : ContDiff ℝ 2 (C a b) := contDiff_pi.mp hF _
  simp only [div_as_sum]
  change (∑ b, weighted D b (fun y => ∑ a, weighted D a (C a b) y) z) = 0
  have hsum (b : κ) :
      weighted D b (fun y => ∑ a, weighted D a (C a b) y) z =
        ∑ a, weighted D b (weighted D a (C a b)) z :=
    weighted_sum (fun a => (weighted_smooth hD (hC a b) a).differentiable one_ne_zero z) b
  simp only [hsum]
  apply sum_of_skew
  intro b a
  rw [show C a b = fun y => -C b a y from funext fun y => alt_swap_heads (hAlt y) a b I]
  rw [show weighted D a (fun y => -C b a y) = fun y => -weighted D a (C b a) y from
    funext fun y => weighted_neg D a (C b a) y, weighted_neg, weighted_comm hD (hC b a)]

private theorem contract_contract_zero {j : ℕ} (W : (κ → ℝ) → ℝ)
    (F : (κ → ℝ) → (Fin (j + 1 + 1) → κ) → ℝ) (hAlt : ∀ z, IsAltArray (F z))
    (z : κ → ℝ) (I : Fin j → κ) :
    tensorContract W (tensorContract W F) z I = 0 := by
  simp only [tensorContract, mul_sum]
  apply sum_of_skew
  intro b a
  rw [alt_swap_heads (hAlt z) a b I]
  ring

private theorem div_contract_anticomm {j : ℕ} (D W : (κ → ℝ) → ℝ)
    (F : (κ → ℝ) → (Fin (j + 1 + 1) → κ) → ℝ) (hW : ContDiff ℝ 2 W)
    (hF : ContDiff ℝ 2 F) (hAlt : ∀ z, IsAltArray (F z)) (z : κ → ℝ) (I : Fin j → κ) :
    tensorDiv D (tensorContract W F) z I = -tensorContract W (tensorDiv D F) z I := by
  let C (a b : κ) (y : κ → ℝ) := F y (Fin.cons a (Fin.cons b I))
  have hC (a b : κ) : DifferentiableAt ℝ (C a b) z :=
    (contDiff_pi.mp hF _).differentiable two_ne_zero z
  have hw (a : κ) := (coord_smooth hW a).differentiable one_ne_zero z
  have hskew (a b : κ) : C a b = fun y => -C b a y :=
    funext fun y => alt_swap_heads (hAlt y) a b I
  have hess : (∑ b, ∑ a, coordDeriv b (coordDeriv a W) z * C a b z) = 0 := by
    apply sum_of_skew
    intro b a
    rw [coord_comm hW a b z, congrFun (hskew a b) z, mul_neg]
  simp only [div_as_sum, tensorContract, mul_sum]
  change (∑ b, weighted D b (fun y => ∑ a, coordDeriv a W y * C a b y) z) =
    -(∑ b, ∑ a, coordDeriv b W z * weighted D a (C a b) z)
  have hsum (b : κ) :
      weighted D b (fun y => ∑ a, coordDeriv a W y * C a b y) z =
        ∑ a, (coordDeriv a W z * weighted D b (C a b) z -
          coordDeriv b (coordDeriv a W) z * C a b z) := by
    rw [weighted_sum (f := fun a y => coordDeriv a W y * C a b y)
      (fun a => (hw a).mul (hC a b)) b]
    exact sum_congr rfl fun a _ => weighted_mul (hC a b) (hw a) b
  simp only [hsum, sum_sub_distrib, hess, sub_zero]
  rw [sum_comm]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [hskew b a, weighted_neg, mul_neg]

theorem TensorAlgebra.proof : TensorAlgebra.Stmt := by
  intro κ _ _ D W hD hW
  constructor
  · intro j F hF hAlt z
    obtain ⟨hdiv, hcontract⟩ := div_and_contract_alt D W F hF hAlt z
    exact ⟨hdiv, hcontract, div_change_weight (hD.differentiable two_ne_zero z)
      (hW.differentiable two_ne_zero z) F⟩
  · intro j F hF hAlt z I
    exact ⟨div_div_zero D F hD hF hAlt z I, contract_contract_zero W F hAlt z I,
      div_contract_anticomm D W F hW hF hAlt z I⟩

end SigmaModel.FormCalc
