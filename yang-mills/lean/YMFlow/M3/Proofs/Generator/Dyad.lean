module

public import YMFlow.M3.Proofs.Generator.Lat
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# l.generator, helper: the dyadic pieces of a convolution

`Dy ℓ S c P`: the functions `P (i,l)` are smooth, vanish for `‖x‖ ≥ 4·2^l` and their derivatives of the order `q` are
at most `C_q 2^{l(S-q)}` up to `c` logarithms. The convolution over a coset of `ℤ⁴` of a family which acts as a sum
(`Cv`) with a family of annular pieces is such a family.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {ι : Type} {ℓ : ι → ℝ}

/-- A dyadic family of the order `S`. -/
structure Dy (ℓ : ι → ℝ) (S : ℝ) (c : ℕ) (P : ι × ℕ → (Dir → ℝ) → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (P p)
  supp : ∀ i l x, 4 * 2 ^ l ≤ ‖x‖ → P (i, l) x = 0
  size : ∀ q : ℕ, Sb ℓ (S - q) c q P

theorem Dy.add {S : ℝ} {c : ℕ} {P Q : ι × ℕ → (Dir → ℝ) → ℝ} (h : Dy ℓ S c P) (h' : Dy ℓ S c Q) :
    Dy ℓ S c (fun p x => P p x + Q p x) := by
  refine ⟨fun p => (h.smooth p).add (h'.smooth p), fun i l x hx => ?_, fun q => ?_⟩
  · rw [h.supp i l x hx, h'.supp i l x hx, add_zero]
  · obtain ⟨K, hK, hb⟩ := h.size q
    obtain ⟨K', hK', hb'⟩ := h'.size q
    refine ⟨K + K', add_nonneg hK hK', fun i l x => ?_⟩
    have e1 : iteratedFDeriv ℝ q (fun x => P (i, l) x + Q (i, l) x) x =
        iteratedFDeriv ℝ q (P (i, l)) x + iteratedFDeriv ℝ q (Q (i, l)) x :=
      fun_iteratedFDeriv_add_apply ((h.smooth _).of_le (by exact_mod_cast le_top)).contDiffAt
        ((h'.smooth _).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (hb i l x) (hb' i l x)).trans (le_of_eq ?_))
    ring

/-- A difference of derivatives against the next derivative. -/
theorem iter_lip {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℕ) {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ (q + 1) g x‖ ≤ B) (x y : Dir → ℝ) :
    ‖iteratedFDeriv ℝ q g x - iteratedFDeriv ℝ q g y‖ ≤ B * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ q g) :=
    hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top q)
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (fun z _ => hd z) (fun z _ => ?_)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [norm_fderiv_iteratedFDeriv]
  exact hB z

/-- **The convolution with annular pieces.** -/
theorem Cv.dy {s₁ s₂ : ℝ} {c₁ c₂ : ℕ} {w : ι → Dir → ℝ} {F D : ι × ℕ → (Dir → ℝ) → ℝ} (hF : Cv ℓ s₁ c₁ w F)
    (hFs : ∀ i l x, 2 * 2 ^ l ≤ ‖x‖ → F (i, l) x = 0) (hD : ∀ p, ContDiff ℝ ∞ (D p))
    (hDs : ∀ i l x, 2 * 2 ^ l ≤ ‖x‖ → D (i, l) x = 0) (hDb : ∀ q : ℕ, Sb ℓ (s₂ - q) c₂ q D)
    (hℓ : ∀ i, 1 / 2 ≤ ℓ i) :
    Dy ℓ (s₁ + s₂ + 4) (c₁ + c₂)
      (fun p x => ∑ z ∈ Bx p.2, F p (ptR z + w p.1) * D p (x - (ptR z + w p.1))) := by
  have hsm : ∀ (p : ι × ℕ) (a : Dir → ℝ), ContDiff ℝ ∞ (fun x => D p (x - a)) := fun p a =>
    (hD p).comp (contDiff_id.sub contDiff_const)
  refine ⟨fun p => ContDiff.sum fun z _ => contDiff_const.mul (hsm p _), fun i l x hx => ?_, fun q => ?_⟩
  · refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : 2 * 2 ^ l ≤ ‖ptR z + w i‖
    · rw [hFs i l _ h, zero_mul]
    · rw [hDs i l (x - (ptR z + w i)), mul_zero]
      have := norm_sub_norm_le x (ptR z + w i)
      linarith [not_le.mp h]
  · obtain ⟨K, hK, hb⟩ := hF
    obtain ⟨A₀, hA₀, h0⟩ := hDb q
    obtain ⟨A₁, hA₁, h1⟩ := hDb (q + 1)
    refine ⟨K * max A₀ A₁, by positivity, fun i l x => ?_⟩
    have hl := two_pow_pos' l
    have hL := one_le_Lg (hℓ i) hl.le
    have e1 : iteratedFDeriv ℝ q (fun x => ∑ z ∈ Bx l, F (i, l) (ptR z + w i) * D (i, l) (x - (ptR z + w i))) x =
        ∑ z ∈ Bx l, F (i, l) (ptR z + w i) • iteratedFDeriv ℝ q (D (i, l)) (x - (ptR z + w i)) := by
      have hs : ∀ z, ContDiff ℝ q (fun x => D (i, l) (x - (ptR z + w i))) := fun z =>
        (hsm (i, l) _).of_le (by exact_mod_cast le_top)
      rw [iteratedFDeriv_fun_sum_apply fun z _ => (contDiff_const.mul (hs z)).contDiffAt]
      refine Finset.sum_congr rfl fun z _ => ?_
      have e2 : iteratedFDeriv ℝ q (fun x => F (i, l) (ptR z + w i) * D (i, l) (x - (ptR z + w i))) x =
          F (i, l) (ptR z + w i) • iteratedFDeriv ℝ q (fun x => D (i, l) (x - (ptR z + w i))) x :=
        iteratedFDeriv_const_smul_apply' (a := F (i, l) (ptR z + w i)) (hs z).contDiffAt
      rw [e2, iteratedFDeriv_comp_sub]
    rw [e1]
    set A := max A₀ A₁ * ((2 : ℝ) ^ l) ^ (s₂ - q) * Lg (ℓ i) (2 ^ l) ^ c₂ with hA
    have hA0 : 0 ≤ A := by positivity
    refine (hb i l _ (iteratedFDeriv ℝ q (D (i, l))) A hA0 (fun y => (h0 i l y).trans ?_) (fun y y' => ?_) x).trans
      (le_of_eq ?_)
    · rw [hA]; gcongr; exact le_max_left _ _
    · refine iter_lip (hD (i, l)) q (fun y => (h1 i l y).trans ?_) y y'
      have e3 : ((2 : ℝ) ^ l) ^ (s₂ - ((q + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ l) ^ (s₂ - q) * ((2 : ℝ) ^ l)⁻¹ := by
        rw [← Real.rpow_neg_one ((2 : ℝ) ^ l), ← Real.rpow_add hl]; congr 1; push_cast; ring
      rw [e3, hA]
      calc _ ≤ max A₀ A₁ * (((2 : ℝ) ^ l) ^ (s₂ - q) * ((2 : ℝ) ^ l)⁻¹) * Lg (ℓ i) (2 ^ l) ^ c₂ := by
            gcongr; exact le_max_right _ _
        _ = _ := by ring
    · have e4 : ((2 : ℝ) ^ l) ^ (s₁ + s₂ + 4 - q) = ((2 : ℝ) ^ l) ^ (s₁ + 4) * ((2 : ℝ) ^ l) ^ (s₂ - q) := by
        rw [← Real.rpow_add hl]; congr 1; ring
      rw [e4, hA, pow_add]; ring

end YMFlow.M3.Proofs.Generator
