module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S9.LinearEquation.SoftProbe
import Phi44Eps.Proofs.S1314.Sources.Norms
import Phi44Eps.Proofs.S1314.Sources.StartTerms
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The derivatives at zero source

Paper `paper/phi44eps.tex`, lines 5191–5196. At zero source the first derivative of an even function of the source vanishes, and the second derivative of a translation invariant function is a convolution: `‖T‖₀ ≤ C R^{-α} ∑_x |∂²T(0)(0,x)|` for `ℓ = 2`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open LinearEq

variable {ε R : ℝ} {T : SourceJet}

theorem isSource_zero : IsSource 0 := ⟨0, fun y => by simp⟩

theorem finite_single' (x : Site) : (Pi.single x 1 : Field).support.Finite := (Set.finite_singleton x).subset Pi.support_single_subset

/-- The second derivative at zero source is bilinear. -/
theorem bilinear_two (hT : IsSourceJet T) : IsFiniteBilinear fun u v => T 2 0 ![u, v] := by
  have e (u v : Field) : (![u, v] : Fin 2 → Field) = Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) (Fin.elim0 : Fin 0 → Field) u) v := by
    funext i
    fin_cases i <;> rfl
  simp only [e]
  refine ⟨fun v hv => linear_second_last hT isSource_zero (fun i => i.elim0) hv, fun u hu => linear_snoc hT isSource_zero fun i => ?_⟩
  rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last]
  exact hu

theorem finite_linear_expand {Φ : Field → ℝ} (h : IsFiniteLinear Φ) {u : Field} (S : Finset Site) (hS : ∀ x, x ∉ S → u x = 0) : Φ u = ∑ x ∈ S, u x * Φ (Pi.single x 1) := by
  have e : u = ∑ x ∈ S, u x • (Pi.single x (1 : ℝ) : Field) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hy
    exacts [rfl, hS y hy]
  have hf (x : Site) (_ : x ∈ S) : (u x • (Pi.single x (1 : ℝ) : Field)).support.Finite := (finite_single' x).subset (Function.support_const_smul_subset _ _)
  conv_lhs => rw [e]
  rw [h.sum S hf]
  exact sum_congr rfl fun x _ => h.smul _ (finite_single' x)

theorem two_expand (hT : IsSourceJet T) {u v : Field} (S S' : Finset Site) (hS : ∀ x, x ∉ S → u x = 0) (hS' : ∀ x, x ∉ S' → v x = 0) :
    T 2 0 ![u, v] = ∑ x ∈ S, ∑ y ∈ S', u x * v y * T 2 0 ![Pi.single x 1, Pi.single y 1] := by
  have hv : v.support.Finite := S'.finite_toSet.subset fun x hx => by_contra fun h => hx (hS' x h)
  have h1 := finite_linear_expand ((bilinear_two hT).left v hv) S hS
  refine h1.trans ?_
  refine sum_congr rfl fun x _ => ?_
  have h2 := finite_linear_expand ((bilinear_two hT).right (Pi.single x 1) (finite_single' x)) S' hS'
  refine (congrArg (u x * ·) h2).trans ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

theorem two_shift (hT : IsInvariantJet T) (x y : Site) : T 2 0 ![Pi.single x 1, Pi.single y 1] = T 2 0 ![Pi.single 0 1, Pi.single (y - x) 1] := by
  have h := hT x 2 one_le_two 0 isSource_zero ![Pi.single 0 1, Pi.single (y - x) 1] fun i => by
    fin_cases i
    · exact finite_single' 0
    · exact finite_single' (y - x)
  have e : (fun (i : Fin 2) z => (![Pi.single 0 1, Pi.single (y - x) 1] : Fin 2 → Field) i (z - x)) = ![Pi.single x 1, Pi.single y 1] := by
    have e1 (a : Site) : (fun z => (Pi.single a 1 : Field) (z - x)) = Pi.single (a + x) 1 := by
      funext z
      simp only [Pi.single_apply, sub_eq_iff_eq_add]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (e1 0).trans (congrArg (fun a => (Pi.single a 1 : Field)) (zero_add x))
    · exact (e1 (y - x)).trans (congrArg (fun a => (Pi.single a 1 : Field)) (sub_add_cancel y x))
  rw [e] at h
  exact h

/-- At zero source the first derivative of an even function vanishes. -/
theorem formNormZero_one (hR : 0 < R) (hT : IsEvenJet T) : formNormZero (jetForm ε R T 1) = 0 := by
  refine le_antisymm (iSup_le fun a => iSup_le fun q => iSup_le fun hq => ?_) zero_le
  have h1 := hT 1 le_rfl 0 isSource_zero (fun i => unitSource ε R (q i)) fun i => Derivatives.probe_finite (unitSource_probe hR (hq i))
  have h2 : unitSource ε R 0 = 0 := funext fun x => mul_zero _
  rw [neg_zero, pow_one] at h1
  have h3 : T 1 0 (fun i => unitSource ε R (q i)) = 0 := by linarith
  rw [jetForm, h2, h3, abs_zero, ENNReal.ofReal_zero]

/-- The second derivative at zero source of a translation invariant function, at two unit probes. -/
theorem abs_two_le (hR : 1 ≤ R) (hT : IsSourceJet T) (hi : IsInvariantJet T) {S : ℝ} (hS : ∀ F : Finset Site, ∑ x ∈ F, |T 2 0 ![Pi.single 0 1, Pi.single x 1]| ≤ S) {a b : Space} {u v : Field} (hu : IsUnitProbe ε R a u) (hv : IsUnitProbe ε R b v) :
    |T 2 0 ![u, v]| ≤ 27 * R ^ (-alphaExp ε) * S := by
  classical
  have hR0 : 0 < R := by linarith
  set ν := R ^ (-((3 + alphaExp ε) / 2)) with hν
  have hν0 : 0 < ν := Real.rpow_pos_of_pos hR0 _
  have hS0 : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans (hS ∅)
  have huf := Derivatives.probe_finite hu
  have hvf := Derivatives.probe_finite hv
  rw [two_expand hT huf.toFinset hvf.toFinset (fun x hx => by simpa using hx) fun x hx => by simpa using hx]
  have h1 (x : Site) : ∑ y ∈ hvf.toFinset, |u x * v y * T 2 0 ![Pi.single x 1, Pi.single y 1]| ≤ ν * ν * S := by
    calc _ ≤ ∑ y ∈ hvf.toFinset, ν * ν * |T 2 0 ![Pi.single 0 1, Pi.single (y - x) 1]| := sum_le_sum fun y _ => by
          rw [abs_mul, abs_mul, two_shift hi]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hu.1 x) (hv.1 y) (abs_nonneg _) hν0.le) (abs_nonneg _)
      _ = ν * ν * ∑ z ∈ hvf.toFinset.image (· - x), |T 2 0 ![Pi.single 0 1, Pi.single z 1]| := by
          rw [sum_image fun _ _ _ _ h => sub_left_injective h, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS _) (by positivity)
  have h2 : (#huf.toFinset : ℝ) ≤ 27 * R ^ 3 := Derivatives.card_le_of_ball hR a _ fun z hz => by
    by_contra h
    exact (huf.mem_toFinset.1 hz) (hu.2 z (not_le.1 h))
  have h3 : R ^ 3 * (ν * ν) = R ^ (-alphaExp ε) := by
    rw [hν, ← Real.rpow_add hR0, ← Real.rpow_natCast R 3, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  calc _ ≤ ∑ x ∈ huf.toFinset, ∑ y ∈ hvf.toFinset, |u x * v y * T 2 0 ![Pi.single x 1, Pi.single y 1]| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _x ∈ huf.toFinset, ν * ν * S := sum_le_sum fun x _ => h1 x
    _ = #huf.toFinset * (ν * ν * S) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 27 * R ^ 3 * (ν * ν * S) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 27 * (R ^ 3 * (ν * ν)) * S := by ring
    _ = _ := by rw [h3]

/-- `‖T‖₀ ≤ C R^{-α} ∑_x |∂²T(0)(0,x)|` for the second derivative. -/
theorem formNormZero_two_le (hR : 1 ≤ R) (hT : IsSourceJet T) (hi : IsInvariantJet T) {S : ℝ} (hS : ∀ F : Finset Site, ∑ x ∈ F, |T 2 0 ![Pi.single 0 1, Pi.single x 1]| ≤ S) :
    formNormZero (jetForm ε R T 2) ≤ ENNReal.ofReal (27 * R ^ (-alphaExp ε) * S) := by
  have hR0 : 0 < R := by linarith
  refine iSup_le fun a => iSup_le fun q => iSup_le fun hq => ENNReal.ofReal_le_ofReal ?_
  have h2 : unitSource ε R 0 = 0 := funext fun x => mul_zero _
  have h3 : (fun i => unitSource ε R (q i)) = ![unitSource ε R (q 0), unitSource ε R (q 1)] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [jetForm, h2, h3]
  exact abs_two_le hR hT hi hS (unitSource_probe hR0 (hq 0)) (unitSource_probe hR0 (hq 1))

end Phi44Eps.Proofs.SourceFlow
