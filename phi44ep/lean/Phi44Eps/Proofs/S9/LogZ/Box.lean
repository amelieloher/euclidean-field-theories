module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Pair
import Phi44Eps.Proofs.S7.FiniteFlow.Proof
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Interpolation
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# Decay of the cumulants at a source in boxes, uniformly in the box

Paper `paper/phi44eps.tex`, lines 2820–2824 and 3171: "For `R` in a compact interval the cumulants at a source decay uniformly …, by (e.ferro.decay) and the proof of Proposition 9.3". The paper uses tori; here
the volumes are boxes with free boundary, whose two-point functions are at most those on `ℤ³`. `KernelDecay g b J c D` is the exponential decay of the two-point function at zero source. All constants depend only
on `c`, `D` and the fixed directions, not on the parameters, the box and the source. Only the mean depends on a bound of the source, and it grows at most like `e^{κ|x|}` for every `κ > 0`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LogZ

open GrowingSource

/-- `J` is an interaction kernel and the two-point function at zero source decays exponentially, with the constants `c` and `D`. -/
@[expose] def KernelDecay (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (c D : ℝ) : Prop :=
  IsFerroParam g b ∧ IsInteractionKernel J ∧ ∀ x z : Site, pairMoment (freeState g b J 0) x z ≤ D * Real.exp (c * siteNorm z) * Real.exp (-(c * siteNorm x))

/-- `∑_x |u(x)| e^{c|x|}`, for `u` with finite support. -/
@[expose] noncomputable def expNorm (c : ℝ) (u : Field) : ℝ := ∑' x, |u x| * Real.exp (c * siteNorm x)

theorem expNorm_nonneg (c : ℝ) (u : Field) : 0 ≤ expNorm c u := tsum_nonneg fun _ => by positivity

theorem expNorm_single (c : ℝ) (x : Site) : expNorm c (Pi.single x 1) = Real.exp (c * siteNorm x) := by
  rw [expNorm, tsum_eq_single x fun y hy => by simp [Pi.single_eq_of_ne hy]]
  simp

theorem finite_support_single (x : Site) : (Pi.single x (1 : ℝ) : Field).support.Finite := (Set.finite_singleton x).subset Pi.support_single_subset

private theorem sum_le_expNorm (Λ : Finset Site) {u : Field} (hu : u.support.Finite) (c : ℝ) : ∑ x : Λ, |u x| * Real.exp (c * siteNorm x) ≤ expNorm c u := by
  rw [sum_coe_sort Λ fun x => |u x| * Real.exp (c * siteNorm x)]
  refine Summable.sum_le_tsum Λ (fun x _ => by positivity) (summable_of_hasFiniteSupport (hu.subset fun x hx => ?_))
  exact abs_ne_zero.1 (left_ne_zero_of_mul hx)

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {Λ : Finset Site} {c D : ℝ}

/-! ### Cumulants in a box as cumulants of a finite ferromagnet -/

theorem jointCumulant_boxLaw (h : Field) {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Field → ℝ} (hF : ∀ k, Measurable (F k)) :
    jointCumulant (boxLaw g b J Λ h) F = jointCumulant (ferroLaw g b (kernelMatrix J Λ) fun x => h x) fun k φ => F k (extendZero Λ φ) := by
  unfold jointCumulant
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
  exact FreeState.integral_boxLaw g b J Λ h (Finset.measurable_fun_prod _ fun k _ => hF k)

theorem fieldPairing_extendZero (q : Field) (φ : Λ → ℝ) : fieldPairing q (extendZero Λ φ) = fieldPairing (fun x : Λ => q x) φ := by
  rw [fieldPairing, tsum_eq_sum (s := Λ) fun x hx => by simp [extendZero, hx], ← sum_coe_sort Λ, fieldPairing, tsum_fintype]
  exact sum_congr rfl fun x _ => by simp [extendZero]

theorem logZDeriv_boxLaw (h : Field) {n : ℕ} {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    logZDeriv (boxLaw g b J Λ h) q = logZDeriv (ferroLaw g b (kernelMatrix J Λ) fun x => h x) fun i (x : Λ) => q i x := by
  rw [logZDeriv, jointCumulant_boxLaw h fun i => (isLocal_fieldPairing (hq i)).continuous.measurable]
  simp only [fieldPairing_extendZero]
  rfl

/-! ### The numbers `⟨|u|, G|v|⟩` -/

private theorem absForm_le (H : KernelDecay g b J c D) (hD : 0 ≤ D) {u v : Field} (hu : u.support.Finite) (hv : v.support.Finite) :
    absForm (ferroLaw g b (kernelMatrix J Λ) 0) (fun x : Λ => u x) (fun x : Λ => v x) ≤ D * expNorm (-c) u * expNorm c v := by
  obtain ⟨hgb, hJ, H⟩ := H
  have h1 (x y : Λ) : |u x| * pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) x y * |v y| ≤
      D * (|u x| * Real.exp (-c * siteNorm x)) * (|v y| * Real.exp (c * siteNorm y)) := by
    have h2 := (Sources.pairMoment_boxLaw_le hgb hJ Λ x y).trans (H x y)
    rw [Sources.pairMoment_boxLaw_of_mem g b J x.2 y.2] at h2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    rw [neg_mul]
    ring
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y).trans ?_
  simp only [← mul_sum, ← sum_mul]
  have h3 (w : Field) (c : ℝ) : 0 ≤ ∑ x : Λ, |w x| * Real.exp (c * siteNorm x) := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sum_le_expNorm Λ hu (-c)) hD) (sum_le_expNorm Λ hv c) (h3 v c) (mul_nonneg hD (expNorm_nonneg _ _))

/-- The cumulants in a box at any source, with two of the entries. -/
private theorem exists_core (hD : 0 ≤ D) (c M : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D →
    ∀ q : Fin (n + 2) → Field, (∀ i, (q i).support.Finite) → (∀ i, D * expNorm (-c) (q i) * expNorm c (q i) ≤ M) → ∀ i j, i ≠ j →
      |logZDeriv (boxLaw g b J Λ h) q| ≤ C * (D * expNorm (-c) (q i) * expNorm c (q j)) ^ ((1 / 2 : ℝ) ^ n) := by
  obtain ⟨C, hC, H⟩ := exists_bound M n
  refine ⟨C, hC, fun g b J Λ h hK q hq hM i j hij => ?_⟩
  have hF := isFerromagnetic_kernelMatrix hK.2.1 Λ
  rw [logZDeriv_boxLaw h hq]
  refine (H Λ g b _ _ hK.1 hF (fun i (x : Λ) => q i x) (fun k => (absForm_le hK hD (hq k) (hq k)).trans (hM k)) i j hij).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (absForm_nonneg hK.1 hF _ _) (absForm_le hK hD (hq i) (hq j)) (by positivity)) hC

private theorem rpow_form (hD : 0 ≤ D) {W : ℝ} (hW : 0 ≤ W) (x : Site) (θ : ℝ) :
    (D * expNorm (-c) (Pi.single x 1) * W) ^ θ = (D * W) ^ θ * Real.exp (-(c * θ * siteNorm x)) := by
  rw [expNorm_single, mul_right_comm, Real.mul_rpow (mul_nonneg hD hW) (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

private theorem self_single (c D : ℝ) (x : Site) : D * expNorm (-c) (Pi.single x 1) * expNorm c (Pi.single x 1) = D := by
  rw [expNorm_single, expNorm_single, mul_assoc, ← Real.exp_add]
  simp

/-- A bound of `⟨|u_i|, G|u_i|⟩` for a family and for the unit functions of single sites. -/
private noncomputable def familyBound (c D : ℝ) {m : ℕ} (u : Fin m → Field) : ℝ := D + ∑ i, D * expNorm (-c) (u i) * expNorm c (u i)

private theorem self_nonneg (hD : 0 ≤ D) (c : ℝ) (u : Field) : 0 ≤ D * expNorm (-c) u * expNorm c u :=
  mul_nonneg (mul_nonneg hD (expNorm_nonneg _ _)) (expNorm_nonneg _ _)

private theorem le_familyBound (hD : 0 ≤ D) (c : ℝ) {m : ℕ} (u : Fin m → Field) (i : Fin m) : D * expNorm (-c) (u i) * expNorm c (u i) ≤ familyBound c D u :=
  (single_le_sum (f := fun i => D * expNorm (-c) (u i) * expNorm c (u i)) (fun i _ => self_nonneg hD c (u i)) (mem_univ i)).trans (le_add_of_nonneg_left hD)

private theorem single_le_familyBound (hD : 0 ≤ D) (c : ℝ) {m : ℕ} (u : Fin m → Field) (x : Site) :
    D * expNorm (-c) (Pi.single x 1) * expNorm c (Pi.single x 1) ≤ familyBound c D u := by
  rw [self_single]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => self_nonneg hD c (u i))

theorem forall_snoc {P : Field → Prop} {m : ℕ} {u : Fin m → Field} (hu : ∀ i, P (u i)) {v : Field} (hv : P v) (i : Fin (m + 1)) :
    P ((Fin.snoc (α := fun _ => Field) u v : Fin (m + 1) → Field) i) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rwa [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    exact hu i

/-! ### The three bounds -/

/-- **Decay with one more entry**: `|cum(u_1,…,u_m,φ(x))| ≤ C e^{-κ|x|}` for `m ≥ 1`. -/
theorem exists_decay_one (hc : 0 < c) (hD : 0 ≤ D) {m : ℕ} (hm : 1 ≤ m) {u : Fin m → Field} (hu : ∀ i, (u i).support.Finite) :
    ∃ κ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → ∀ x : Site,
      |logZDeriv (boxLaw g b J Λ h) (Fin.snoc (α := fun _ => Field) u (Pi.single x 1))| ≤ C * Real.exp (-(κ * siteNorm x)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, H⟩ := exists_core hD c (familyBound c D u) n
  refine ⟨c * (1 / 2) ^ n, by positivity, C * (D * expNorm c (u 0)) ^ ((1 / 2 : ℝ) ^ n), by have := expNorm_nonneg c (u 0); positivity,
    fun g b J Λ h hK x => ?_⟩
  have key := H g b J Λ h hK (Fin.snoc (α := fun _ => Field) u (Pi.single x 1)) (forall_snoc (P := fun v => v.support.Finite) hu (finite_support_single x))
    (forall_snoc (P := fun v => D * expNorm (-c) v * expNorm c v ≤ familyBound c D u) (le_familyBound hD c u) (single_le_familyBound hD c u x))
    (Fin.last _) (Fin.castSucc 0) (Fin.castSucc_lt_last _).ne'
  rw [Fin.snoc_last, Fin.snoc_castSucc, rpow_form hD (expNorm_nonneg _ _), ← mul_assoc] at key
  exact key

/-- **Decay with two more entries**: `|cum(u_1,…,u_m,φ(x),φ(y))| ≤ C e^{-κ|x|} e^{-κ|y|}` for `m ≥ 1`. -/
theorem exists_decay_two (hc : 0 < c) (hD : 0 ≤ D) {m : ℕ} (hm : 1 ≤ m) {u : Fin m → Field} (hu : ∀ i, (u i).support.Finite) :
    ∃ κ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → ∀ x y : Site,
      |logZDeriv (boxLaw g b J Λ h) (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) u (Pi.single x 1)) (Pi.single y 1))| ≤
        C * (Real.exp (-(κ * siteNorm x)) * Real.exp (-(κ * siteNorm y))) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, H⟩ := exists_core hD c (familyBound c D u) (n + 1)
  set θ : ℝ := (1 / 2) ^ (n + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  set A := C * (D * expNorm c (u 0)) ^ θ with hA
  have hA0 : 0 ≤ A := by have := expNorm_nonneg c (u 0); positivity
  refine ⟨c * θ / 2, by positivity, A, hA0, fun g b J Λ h hK x y => ?_⟩
  have h2 := H g b J Λ h hK (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) u (Pi.single x 1)) (Pi.single y 1))
    (forall_snoc (P := fun v => v.support.Finite) (forall_snoc (P := fun v => v.support.Finite) hu (finite_support_single x)) (finite_support_single y))
    (forall_snoc (P := fun v => D * expNorm (-c) v * expNorm c v ≤ familyBound c D u)
      (forall_snoc (P := fun v => D * expNorm (-c) v * expNorm c v ≤ familyBound c D u) (le_familyBound hD c u) (single_le_familyBound hD c u x))
      (single_le_familyBound hD c u y))
  have hy := h2 (Fin.last _) (Fin.castSucc (Fin.castSucc 0)) (Fin.castSucc_lt_last _).ne'
  have hx := h2 (Fin.castSucc (Fin.last _)) (Fin.castSucc (Fin.castSucc 0)) fun e => (Fin.castSucc_lt_last _).ne' (Fin.castSucc_injective _ e)
  rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, rpow_form hD (expNorm_nonneg _ _), ← mul_assoc] at hy
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc, rpow_form hD (expNorm_nonneg _ _), ← mul_assoc] at hx
  rw [← Real.exp_add]
  have h0x : 0 ≤ siteNorm x := norm_nonneg _
  have h0y : 0 ≤ siteNorm y := norm_nonneg _
  have hcθ : 0 < c * θ := by positivity
  rcases le_total (siteNorm x) (siteNorm y) with hxy | hxy
  · refine hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0)
    have := mul_le_mul_of_nonneg_left hxy hcθ.le
    linarith
  · refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0)
    have := mul_le_mul_of_nonneg_left hxy hcθ.le
    linarith

/-- The decay with a smaller rate, in the direction that the mean needs. -/
private theorem pairMoment_le_rate (H : KernelDecay g b J c D) (hD : 0 ≤ D) {κ : ℝ} (hκ : 0 ≤ κ) (hκc : κ ≤ c) (x z : Site) :
    pairMoment (freeState g b J 0) x z ≤ D * Real.exp (κ * siteNorm x) * Real.exp (-(κ * siteNorm z)) := by
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total (siteNorm z) (siteNorm x) with h | h
  · refine (H.2.2 x z).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD
    have h1 := mul_le_mul_of_nonneg_left h hκ
    have h2 := mul_le_mul_of_nonneg_left h (hκ.trans hκc)
    linarith
  · rw [pairMoment_comm]
    refine (H.2.2 z x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD
    have h1 := mul_le_mul_of_nonneg_right hκc (sub_nonneg.2 h)
    linarith

/-- **The mean at a source** (line 2820): `|E_h[φ(x)]| ≤ (G(0)|h|)(x) ≤ C e^{κ|x|}` for every `κ > 0`. -/
theorem exists_mean_bound (hD : 0 ≤ D) {κ : ℝ} (hκ : 0 < κ) (hκc : κ ≤ c) (a : ℝ) {m : ℕ} (hm : m = 0) (u : Fin m → Field) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → HasGrowth a 1 h → ∀ x : Site,
      |logZDeriv (boxLaw g b J Λ h) (Fin.snoc (α := fun _ => Field) u (Pi.single x 1))| ≤ C * Real.exp (κ * siteNorm x) := by
  subst hm
  have hs := SourceLimit.summable_exp_mul_pow hκ 1
  set S := ∑' z : Site, Real.exp (-(κ * siteNorm z)) * (1 + siteNorm z) ^ 1 with hS
  have hn (z : Site) : 0 ≤ siteNorm z := norm_nonneg _
  have hS0 : 0 ≤ S := tsum_nonneg fun z => by have := hn z; positivity
  refine ⟨D * |a| * S, by positivity, fun g b J Λ h hK hh x => ?_⟩
  have e (k : Field) : logZDeriv (boxLaw g b J Λ k) (Fin.snoc (α := fun _ => Field) u (Pi.single x 1)) = ∫ φ, φ x ∂boxLaw g b J Λ k := by
    rw [logZDeriv, jointCumulant_fin_one]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    have h0 : (Fin.snoc (α := fun _ => Field) u (Pi.single x 1) : Fin (0 + 1) → Field) 0 = Pi.single x 1 := Fin.snoc_last (α := fun _ => Field) _ _
    simp only [h0, fieldPairing_single]
  rw [e]
  by_cases hx : x ∈ Λ
  swap
  · rw [FreeState.integral_boxLaw g b J Λ h (measurable_pi_apply x)]
    simp only [extendZero, hx, dite_false, integral_zero, abs_zero]
    positivity
  have key := abs_integral_boxLaw_sub_le hK.1 hK.2.1 (s := {x}) (singleton_subset_iff.2 hx) h 0 (F := fun φ => φ x) (l := fun _ => 1) fun φ φ' => by simp
  have h0 : ∫ φ, φ x ∂boxLaw g b J Λ 0 = 0 := by
    rw [FreeState.integral_boxLaw g b J Λ 0 (measurable_pi_apply x)]
    have h1 := FiniteFlow.integral_prod_eq_zero_of_odd hK.1.1 b (kernelMatrix J Λ) (fun _ : Unit => (⟨x, hx⟩ : Λ)) {()} (by simp)
    simp only [prod_singleton] at h1
    simp only [extendZero, hx, dite_true]
    exact h1
  rw [h0, sub_zero, sum_singleton] at key
  refine key.trans ((sum_le_sum fun z _ => ?_ : _ ≤ ∑ z ∈ Λ, D * |a| * Real.exp (κ * siteNorm x) * (Real.exp (-(κ * siteNorm z)) * (1 + siteNorm z) ^ 1)).trans ?_)
  · have h1 := (Sources.pairMoment_boxLaw_le hK.1 hK.2.1 Λ x z).trans (pairMoment_le_rate hK hD hκ.le hκc x z)
    have h2 : |h z| ≤ |a| * (1 + siteNorm z) ^ 1 := (hh z).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (by have := hn z; positivity))
    rw [one_mul, Pi.zero_apply, sub_zero]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hs.sum_le_tsum Λ fun z _ => by have := hn z; positivity) (by positivity)).trans_eq ?_
    ring

end Phi44Eps.Proofs.LogZ
