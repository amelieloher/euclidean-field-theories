module

public import Phi44.Proofs.S8a.Wick.AveragedJets
public import Phi44.Defs.S8a.Tensor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! The row totals in line 1929. Translation symmetry permits replacing
the anchored index by a normalized sum over all its positions. -/

open Finset Matrix
open scoped ContDiff

namespace Phi44.Proofs.StepWick

variable {X : Type*} [Fintype X] {N : ℕ} [NeZero N]

private noncomputable def translate (a : TorusSite N) : TorusField N →L[ℝ] TorusField N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i - a)

omit [NeZero N] in
private theorem translate_apply (a : TorusSite N) (z : TorusField N) (i : TorusSite N) :
    translate a z i = z (i - a) := rfl

omit [NeZero N] in
private theorem translate_single (a y : TorusSite N) :
    translate a (Pi.single y 1) = Pi.single (y + a) 1 := by
  funext i
  simp only [translate_apply, Pi.single_apply, sub_eq_iff_eq_add]

private theorem powerSum_translate (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ) (p q : ℕ)
    (a : TorusSite N) (e : X ≃ X)
    (hJ : ∀ x y, J (e x) (y + a) = J x y) (hD : ∀ x y, D (e x) (e y) = D x y)
    (z : TorusField N) :
    powerSum J D p q (translate a z) = powerSum J D p q z := by
  have hr (x : X) : row (J (e x)) (translate a z) = row (J x) z := by
    simp only [row_apply, dotProduct, translate_apply]
    symm
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => by
      change J x y * z y = J (e x) (y + a) * z (y + a - a)
      rw [hJ, add_sub_cancel_right]
  unfold powerSum
  symm
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  simp only [hD, twoPowers, hr]

private theorem powerSum_jet_translate (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ) (p q k : ℕ)
    (a : TorusSite N) (e : X ≃ X)
    (hJ : ∀ x y, J (e x) (y + a) = J x y) (hD : ∀ x y, D (e x) (e y) = D x y)
    (xs : Fin k → TorusSite N) :
    derivEntry k (powerSum J D p q) 0 (fun i => xs i + a) =
      derivEntry k (powerSum J D p q) 0 xs := by
  let L := translate a
  have he : powerSum J D p q ∘ L = powerSum J D p q :=
    funext (powerSum_translate J D p q a e hJ hD)
  have hc : ContDiff ℝ (k : ℕ∞ω) (powerSum J D p q) := (powerSum_smooth ..).of_le (by simp)
  have hh := L.iteratedFDeriv_comp_right hc 0 le_rfl
  rw [he, map_zero L] at hh
  have hv := congrArg (fun M => M (fun i => Pi.single (xs i) (1 : ℝ))) hh
  simpa only [derivEntry, ContinuousMultilinearMap.compContinuousLinearMap_apply, L, translate_single] using hv.symm

private theorem total_eq_full {k : ℕ} (T : (Fin (k + 1) → TorusSite N) → ℝ)
    (hT : ∀ (a : TorusSite N) xs, T (fun i => xs i + a) = T xs) :
    (Fintype.card (TorusSite N) : ℝ) * tensorTotal T = ∑ xs, T xs := by
  have he (a : TorusSite N) : (∑ ys : Fin k → TorusSite N, T (Fin.cons a ys)) = tensorTotal T := by
    unfold tensorTotal
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (Equiv.addRight a)) _ _ fun ys => ?_
    have ht := hT a (Fin.cons 0 ys)
    rw [← ht]
    congr 1
    funext i
    exact Fin.cases (by simp) (fun j => by simp [Equiv.arrowCongr_apply]) i
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => TorusSite N)
  have h : (∑ xs, T xs) = ∑ a : TorusSite N, ∑ ys : Fin k → TorusSite N, T (Fin.cons a ys) := by
    calc
      _ = ∑ u : TorusSite N × (Fin k → TorusSite N), T (Fin.cons u.1 u.2) :=
        Fintype.sum_equiv e.symm _ _ fun xs => congrArg T (e.apply_symm_apply xs).symm
      _ = _ := Fintype.sum_prod_type _
  rw [h]
  simp only [he, sum_const, card_univ, nsmul_eq_mul]

public theorem card_torus_real (N : ℕ) [NeZero N] : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 4 := by
  simp [TorusSite, ZMod.card]

private theorem sum_site_units : (∑ i : TorusSite N, Pi.single i (1 : ℝ)) = fun _ => 1 := by
  funext j
  simp [Pi.single_apply]

/-- The diagonal of the derivative can be computed by restricting to the constant field line. -/
private theorem derivative_constant_line (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ)
    (p q : ℕ) (c : ℝ) (hJ : ∀ x, row (J x) (fun _ => 1) = c) :
    iteratedFDeriv ℝ (p + q) (powerSum J D p q) (0 : TorusField N) (fun _ => fun _ => 1) =
      ((p + q).factorial : ℝ) * c ^ (p + q) * ∑ x, ∑ y, D x y := by
  let L : ℝ →L[ℝ] TorusField N := ContinuousLinearMap.toSpanSingleton ℝ (fun _ => 1)
  have hF : ContDiff ℝ ((p + q : ℕ) : ℕ∞ω) (powerSum J D p q) :=
    (powerSum_smooth ..).of_le (by simp)
  have he (s : ℝ) : (powerSum J D p q ∘ L) s = (c ^ (p + q) * ∑ x, ∑ y, D x y) * s ^ (p + q) := by
    simp only [Function.comp_apply, powerSum, twoPowers, L, ContinuousLinearMap.toSpanSingleton_apply,
      map_smul, hJ, smul_eq_mul, mul_pow, pow_add, mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hh := L.iteratedFDeriv_comp_right hF (0 : ℝ) le_rfl
  have hv := congrArg (fun M => M (fun _ => (1 : ℝ))) hh
  rw [funext he, map_zero L] at hv
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, prod_const_one, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.toSpanSingleton_apply_one] at hv
  rw [← hv, iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_self,
    Nat.sub_self, pow_zero, mul_one]
  ring

/-- A homogeneous term's anchored derivative total follows from the
constant-mode profile and the simultaneous translation symmetry. -/
public theorem powerSum_total (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ)
    (k p q : ℕ) (hk : k + 1 = p + q) (c : ℝ) (hJ : ∀ x, row (J x) (fun _ => 1) = c)
    (htr : ∀ a : TorusSite N, ∃ e : X ≃ X,
      (∀ x y, J (e x) (y + a) = J x y) ∧ (∀ x y, D (e x) (e y) = D x y)) :
    tensorTotal (derivEntry (k + 1) (powerSum J D p q) 0) =
      ((p + q).factorial : ℝ) * c ^ (p + q) * ((N : ℝ) ^ 4)⁻¹ * ∑ x, ∑ y, D x y := by
  let F := powerSum J D p q
  have htr' (a : TorusSite N) (xs : Fin (k + 1) → TorusSite N) :
      derivEntry (k + 1) F 0 (fun i => xs i + a) = derivEntry (k + 1) F 0 xs := by
    obtain ⟨e, h₁, h₂⟩ := htr a
    exact powerSum_jet_translate J D p q _ a e h₁ h₂ xs
  have h := total_eq_full _ htr'
  rw [card_torus_real] at h
  have hexpand := (iteratedFDeriv ℝ (k + 1) F (0 : TorusField N)).toMultilinearMap.map_sum
    (fun (_ : Fin (k + 1)) z => (Pi.single z 1 : TorusField N))
  simp only [sum_site_units] at hexpand
  change iteratedFDeriv ℝ (k + 1) F (0 : TorusField N) (fun _ => fun _ => 1) =
    ∑ xs, derivEntry (k + 1) F 0 xs at hexpand
  have hdiag (j : ℕ) (hj : j = p + q) :
      iteratedFDeriv ℝ j F (0 : TorusField N) (fun _ => fun _ => 1) =
        ((p + q).factorial : ℝ) * c ^ (p + q) * ∑ x, ∑ y, D x y := by
    subst j
    exact derivative_constant_line J D p q c hJ
  rw [← hexpand, hdiag _ hk] at h
  have hN : ((N : ℝ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  change tensorTotal (derivEntry (k + 1) F 0) = _
  calc
    _ = ((N : ℝ) ^ 4)⁻¹ * (((N : ℝ) ^ 4) * tensorTotal (derivEntry (k + 1) F 0)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    _ = _ := by rw [h]; ring

public theorem tensorTotal_two (f : (Fin 2 → TorusSite N) → ℝ) :
    tensorTotal f = ∑ y : TorusSite N, f ![0, y] := by
  unfold tensorTotal
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (TorusSite N)) _ _ fun x => ?_
  congr 1
  funext i
  fin_cases i
  · rfl
  · simp [Equiv.funUnique]

end Phi44.Proofs.StepWick
