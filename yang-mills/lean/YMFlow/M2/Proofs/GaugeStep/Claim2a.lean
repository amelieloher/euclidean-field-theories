module

public import YMFlow.M2.Proofs.GaugeStep.Ident
import YMFlow.Lib.Misc.Misc16

/-!
# Step 4 of l.gauge, part one: the identity for `R` and the sizes of the link derivatives

* `FinT R B`: the termwise sizes of the derivatives of orders `1, 2, 3` at `B` are summable (from
  Localisation.Bound); then the derivatives have multilinear coefficients (`FinT.isCml`) and are the sums
  of the derivatives of the terms (`hasSum_deriv`).
* `deriv_id2`: the identity of `term_id2` summed over the terms.
* `K1_sub_le`, `K2_le`, `K3_le`: `|D Ψ_1 - 1| ≤ M|z|`, `|D²Ψ_1| ≤ tM`, `|D³Ψ_1| ≤ t²M` at single links.
* `coef3_sub`, `enorm_coef3`, …: elementary bounds for multilinear coefficients.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Diameters -/

theorem tupleDiam_le_of {m k : ℕ} (u : Fin m → Link ℤ) (v : Fin k → Link ℤ)
    (h : ∀ i, ∃ j, v i = u j) : tupleDiam v ≤ tupleDiam u := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  obtain ⟨j₁, h₁⟩ := h st.1
  obtain ⟨j₂, h₂⟩ := h st.2
  rw [h₁, h₂]
  exact Lib.Misc.ldist_le_diam u j₁ j₂

theorem weight_le_of {m k : ℕ} (u : Fin m → Link ℤ) (v : Fin k → Link ℤ)
    (h : ∀ i, ∃ j, v i = u j) {D : ℝ} (hD : 0 ≤ D) :
    ENNReal.ofReal ((1 + (tupleDiam v : ℝ)) ^ D) ≤ ENNReal.ofReal ((1 + (tupleDiam u : ℝ)) ^ D) := by
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hD)
  have := tupleDiam_le_of u v h
  have : (tupleDiam v : ℝ) ≤ tupleDiam u := by exact_mod_cast this
  linarith

/-! ## Multilinear coefficients -/

theorem enorm_coef3 {d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ} (hd : IsCml d) (es : Fin 3 → Link ℤ)
    (a b c : Lie N) : ‖d es ![a, b, c]‖ₑ ≤
      ENNReal.ofReal (dimL N ^ 3) * coordDerivMax (d es) * ENNReal.ofReal (‖a‖ * ‖b‖ * ‖c‖) := by
  have := enorm_coef_le hd es ![a, b, c]
  rwa [prod_enorm3] at this

theorem enorm_coef2 {d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ} (hd : IsCml d) (es : Fin 2 → Link ℤ)
    (a b : Lie N) : ‖d es ![a, b]‖ₑ ≤
      ENNReal.ofReal (dimL N ^ 2) * coordDerivMax (d es) * ENNReal.ofReal (‖a‖ * ‖b‖) := by
  have := enorm_coef_le hd es ![a, b]
  rwa [prod_enorm2] at this

theorem enorm_coef1 {d : (Fin 1 → Link ℤ) → (Fin 1 → Lie N) → ℝ} (hd : IsCml d) (es : Fin 1 → Link ℤ)
    (a : Lie N) : ‖d es ![a]‖ₑ ≤
      ENNReal.ofReal (dimL N ^ 1) * coordDerivMax (d es) * ENNReal.ofReal ‖a‖ := by
  have := enorm_coef_le hd es ![a]
  rw [Fin.prod_univ_one, Matrix.cons_val_fin_one] at this
  rw [ofReal_norm]
  exact this

private theorem upd30 (a b c x : Lie N) :
    Function.update (![a, b, c] : Fin 3 → Lie N) 0 x = ![x, b, c] := by
  funext i
  fin_cases i <;> simp

private theorem upd31 (a b c x : Lie N) :
    Function.update (![a, b, c] : Fin 3 → Lie N) 1 x = ![a, x, c] := by
  funext i
  fin_cases i <;> simp

private theorem upd32 (a b c x : Lie N) :
    Function.update (![a, b, c] : Fin 3 → Lie N) 2 x = ![a, b, x] := by
  funext i
  fin_cases i <;> simp

/-- Telescoping for a trilinear coefficient. -/
theorem coef3_sub {d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ} (hd : IsCml d) (es : Fin 3 → Link ℤ)
    (Y₀ Y₁ Y₂ X₀ X₁ X₂ : Lie N) :
    d es ![Y₀, Y₁, Y₂] - d es ![X₀, X₁, X₂] =
      d es ![Y₀ - X₀, Y₁, Y₂] + d es ![X₀, Y₁ - X₁, Y₂] + d es ![X₀, X₁, Y₂ - X₂] := by
  obtain ⟨M, hM⟩ := hd es
  simp only [hM]
  have h0 := M.map_update_sub ![Y₀, Y₁, Y₂] 0 Y₀ X₀
  have h1 := M.map_update_sub ![X₀, Y₁, Y₂] 1 Y₁ X₁
  have h2 := M.map_update_sub ![X₀, X₁, Y₂] 2 Y₂ X₂
  simp only [upd30, upd31, upd32] at h0 h1 h2
  rw [h0, h1, h2]
  ring

/-- The size of a coefficient is at most its row norm of order one. -/
theorem cdm_le_row0 (d : (Fin 1 → Link ℤ) → (Fin 1 → Lie N) → ℝ) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ENNReal.ofReal ((1 + (tupleDiam (![e] : Fin 1 → Link ℤ) : ℝ)) ^ D) * coordDerivMax (d ![e]) ≤
      coefRowNorm (l' := 0) d e D := by
  have _ := hD
  unfold coefRowNorm
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → Link ℤ))
  rw [cons_fin0]

/-! ## The identity for `R` -/

/-- The termwise sizes of the derivatives of orders `1, 2, 3` at `B` are summable. -/
@[expose] def FinT (R : WeaklyLocal N β) (B : Field ℤ (Lie N)) : Prop :=
  ∀ l' : ℕ, l' < 3 → ∀ es : Fin (l' + 1) → Link ℤ, ∑' q, dirDerivSup (R.term q) B es ≠ ⊤

section Rlev

variable {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β) {B : Field ℤ (Lie N)}
include hc hN

theorem FinT.isCml (hB : FinT R B) {l' : ℕ} (hl : l' < 3) :
    IsCml (k := l' + 1) (fun es Xs => R.deriv B es Xs) :=
  fun es => deriv_cml hc hN R B (by omega) es (hB l' hl es)

theorem hasSum_deriv (hB : FinT R B) {l' : ℕ} (hl : l' < 3) (es : Fin (l' + 1) → Link ℤ)
    (Xs : Fin (l' + 1) → Lie N) : HasSum (fun q => Mq R q B es Xs) (R.deriv B es Xs) := by
  have hs := summable_dirDeriv' hc hN R B (by omega) es (hB l' hl es) Xs
  rw [deriv_eq_tsum hc hN R B (by omega) es Xs]
  exact (hs.congr fun q => dirDeriv_eq_Mq hc hN R q B (by omega) es Xs).hasSum

end Rlev

/-- **The identity of Step 4 for `R`.** -/
theorem deriv_id2 {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) (t σ : ℝ) (A : Field ℤ (Lie N))
    (φ : Pt ℤ → Lie N) (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t)
    (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6) (hA : FinT R A) (hP : FinT R (Psi t σ A φ))
    (e₁ e₂ e₃ : Link ℤ) (X₁ X₂ X₃ : Lie N) :
    R.deriv A ![e₁, e₂, e₃] ![X₁, X₂, X₃] =
      R.deriv (Psi t σ A φ) ![e₁, e₂, e₃]
          ![K1 t σ A φ e₁ (mid t X₁), K1 t σ A φ e₂ (mid t X₂), K1 t σ A φ e₃ (mid t X₃)] +
        R.deriv (Psi t σ A φ) ![e₁, e₃]
          ![if e₂ = e₁ then K2 t σ A φ e₁ (mid t X₁) (mid t X₂) else 0, K1 t σ A φ e₃ (mid t X₃)] +
        R.deriv (Psi t σ A φ) ![e₁, e₂]
          ![if e₃ = e₁ then K2 t σ A φ e₁ (mid t X₁) (mid t X₃) else 0, K1 t σ A φ e₂ (mid t X₂)] +
        R.deriv (Psi t σ A φ) ![e₁, e₂]
          ![K1 t σ A φ e₁ (mid t X₁), if e₃ = e₂ then K2 t σ A φ e₂ (mid t X₂) (mid t X₃) else 0] +
        R.deriv (Psi t σ A φ) ![e₁]
          ![if e₂ = e₁ ∧ e₃ = e₁ then K3 t σ A φ e₁ (mid t X₁) (mid t X₂) (mid t X₃) else 0] := by
  have H := ((((hasSum_deriv h.log h.pos R hP (l' := 2) (by norm_num) ![e₁, e₂, e₃]
    ![K1 t σ A φ e₁ (mid t X₁), K1 t σ A φ e₂ (mid t X₂), K1 t σ A φ e₃ (mid t X₃)]).add
    (hasSum_deriv h.log h.pos R hP (l' := 1) (by norm_num) ![e₁, e₃]
      ![if e₂ = e₁ then K2 t σ A φ e₁ (mid t X₁) (mid t X₂) else 0, K1 t σ A φ e₃ (mid t X₃)])).add
    (hasSum_deriv h.log h.pos R hP (l' := 1) (by norm_num) ![e₁, e₂]
      ![if e₃ = e₁ then K2 t σ A φ e₁ (mid t X₁) (mid t X₃) else 0, K1 t σ A φ e₂ (mid t X₂)])).add
    (hasSum_deriv h.log h.pos R hP (l' := 1) (by norm_num) ![e₁, e₂]
      ![K1 t σ A φ e₁ (mid t X₁), if e₃ = e₂ then K2 t σ A φ e₂ (mid t X₂) (mid t X₃) else 0])).add
    (hasSum_deriv h.log h.pos R hP (l' := 0) (by norm_num) ![e₁]
      ![if e₂ = e₁ ∧ e₃ = e₁ then K3 t σ A φ e₁ (mid t X₁) (mid t X₂) (mid t X₃) else 0])
  refine (hasSum_deriv h.log h.pos R hA (l' := 2) (by norm_num) ![e₁, e₂, e₃] ![X₁, X₂, X₃]).unique ?_
  convert H using 1
  funext q
  exact term_id2 h R q t σ A φ ht htp hz e₁ e₂ e₃ X₁ X₂ X₃

/-! ## The sizes of the derivatives of the link map -/

section Sizes

variable {c₁ M t σ : ℝ} {A : Field ℤ (Lie N)} {φ : Pt ℤ → Lie N}
  (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
  (ht : 0 < t) (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6)
include hM ht hz

theorem K1_sub_le (h : SUF N c₁) (f : Link ℤ) (X : Lie N) :
    ‖K1 t σ A φ f (mid t X) - X‖ ≤ M * ‖zs t σ A φ f‖ * ‖X‖ := by
  set v : E3 N := mid 1 X
  have hv : mid t X = t • v := by simp [v, mid]
  have hX : fderiv ℝ lnk 0 v = X := by rw [fderiv_lnk_zero h]; simp [v, mid]
  have e1 : K1 t σ A φ f (mid t X) = fderiv ℝ lnk (zs t σ A φ f) v := by
    rw [K1, ← fderiv_eq_iter1, hv, map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [e1]
  conv_lhs => rw [← hX]
  rw [← sub_apply]
  refine ((fderiv ℝ lnk (zs t σ A φ f) - fderiv ℝ lnk 0).le_opNorm v).trans ?_
  have hv' : ‖v‖ = ‖X‖ := by rw [norm_mid zero_le_one, one_mul]
  rw [hv']
  gcongr
  exact fderiv_lnk_sub_le h hM (hz f)

theorem K2_le (f : Link ℤ) (X Y : Lie N) :
    ‖K2 t σ A φ f (mid t X) (mid t Y)‖ ≤ t * M * (‖X‖ * ‖Y‖) := by
  refine (norm_K2_le hM ht hz f _ _).trans (le_of_eq ?_)
  rw [norm_mid ht.le, norm_mid ht.le]
  field_simp

theorem K3_le (f : Link ℤ) (X Y Z : Lie N) :
    ‖K3 t σ A φ f (mid t X) (mid t Y) (mid t Z)‖ ≤ t ^ 2 * M * (‖X‖ * ‖Y‖ * ‖Z‖) := by
  refine (norm_K3_le hM ht hz f _ _ _).trans (le_of_eq ?_)
  rw [norm_mid ht.le, norm_mid ht.le, norm_mid ht.le]
  field_simp

end Sizes

end YMFlow.M2.Proofs.GaugeStep
