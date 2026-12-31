module

public import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.Split
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.BoxPath
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S9.LogZ.Box
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# The Ising model in a box: the derivative in `b`

Paper `paper/phi44eps.tex`, lines 5404–5418. The spins of the Ising model are `√b σ(x)` with signs `σ(x)`. So `log Z(h)` for the parameter `b` is the function `log Z` of signs with the interaction `bJ` at the source `√b h`, and
its derivative in `b` is `b⁻¹ E_h[½⟨φ,Jφ⟩] + (2b)⁻¹ E_h[⟨h,φ⟩]`. Here this is stated for the derivatives in the source (`ising_hasDerivAt`). The diagonal of `J` does not change the law (`boxLaw_diagonal`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SpecificHeat.IsingMass

open GrowingSource LogZ

variable {n : ℕ} {b : ℝ} {Λ : Finset Site}

/-- A cumulant is homogeneous in every entry. -/
private theorem cum_const_mul {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (w : κ → ℝ) (F : κ → Ω → ℝ) :
    jointCumulant μ (fun k ω => w k * F k ω) = (∏ k, w k) * jointCumulant μ F := by
  unfold jointCumulant
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  have h1 (Q : Finset κ) : ∫ ω, ∏ i ∈ Q, w i * F i ω ∂μ = (∏ i ∈ Q, w i) * ∫ ω, ∏ i ∈ Q, F i ω ∂μ := by
    simp only [prod_mul_distrib, integral_const_mul]
  have h2 : ∏ Q ∈ π.parts, ∏ i ∈ Q, w i = ∏ k, w k := by
    have h3 := prod_biUnion (s := π.parts) (t := id) (f := w) π.disjoint
    rw [← sup_eq_biUnion, π.sup_parts] at h3
    exact h3.symm
  rw [prod_congr rfl fun Q _ => h1 Q, prod_mul_distrib, h2]
  ring

/-- The law with the parameter `b` in terms of the law of signs. -/
private theorem integral_ising (hb : 0 < b) (P : Site → ℝ) (Λ : Finset Site) (h : Field) {F : Field → ℝ} (hF : Measurable F) :
    ∫ φ, F φ ∂boxLaw ⊤ b P Λ h = ∫ φ, F (√b • φ) ∂boxLaw ⊤ 1 (b • P) Λ (√b • h) := by
  have hm : Measurable fun φ : Field => F (√b • φ) := hF.comp (measurable_const_smul _)
  rw [FreeState.integral_boxLaw _ _ _ _ _ hF, FreeState.integral_boxLaw _ _ _ _ _ hm, finiteLaw, (isingNormalisation Λ b hb (kernelMatrix P Λ) fun x => h x).2, integral_map]
  · refine integral_congr_ae (.of_forall fun φ => congrArg F (funext fun x => ?_))
    by_cases hx : x ∈ Λ <;> simp [extendZero, hx]
  · exact (Measurable.of_eval fun x => (measurable_pi_apply x).const_mul _).aemeasurable
  · exact (hF.comp ((continuous_extendZero Λ).measurable)).aestronglyMeasurable

private theorem cum_ising {κ : Type*} [Fintype κ] [DecidableEq κ] (hb : 0 < b) (P : Site → ℝ) (Λ : Finset Site) (h : Field) {F : κ → Field → ℝ} (hF : ∀ k, Measurable (F k)) (w : κ → ℝ)
    (hw : ∀ k φ, F k (√b • φ) = w k * F k φ) : jointCumulant (boxLaw ⊤ b P Λ h) F = (∏ k, w k) * jointCumulant (boxLaw ⊤ 1 (b • P) Λ (√b • h)) F := by
  rw [← cum_const_mul]
  unfold jointCumulant
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
  rw [integral_ising hb P Λ h (Finset.measurable_fun_prod _ fun k _ => hF k)]
  simp only [hw]

theorem fieldPairing_smul_right (q : Field) (c : ℝ) (φ : Field) : fieldPairing q (c • φ) = c * fieldPairing q φ := by
  rw [fieldPairing, fieldPairing, ← tsum_mul_left]
  exact tsum_congr fun x => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem logZDeriv_ising (hb : 0 < b) (P : Site → ℝ) (Λ : Finset Site) (h : Field) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    logZDeriv (boxLaw ⊤ b P Λ h) q = √b ^ n * logZDeriv (boxLaw ⊤ 1 (b • P) Λ (√b • h)) q := by
  have key := cum_ising hb P Λ h (fun i => (isLocal_fieldPairing (hq i)).continuous.measurable) (fun _ => √b) fun i φ => fieldPairing_smul_right (q i) _ φ
  rwa [prod_const, card_univ, Fintype.card_fin] at key

private theorem pairCum_ising (hb : 0 < b) (P : Site → ℝ) (Λ : Finset Site) (h : Field) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (y z : Site) :
    pairCum (boxLaw ⊤ b P Λ h) y z q = b * √b ^ n * pairCum (boxLaw ⊤ 1 (b • P) Λ (√b • h)) y z q := by
  have key := cum_ising hb P Λ h (F := Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun i φ => fieldPairing (q i) φ)
    (Fin.cases ((measurable_pi_apply y).mul (measurable_pi_apply z)) fun i => (isLocal_fieldPairing (hq i)).continuous.measurable) (Fin.cons (α := fun _ => ℝ) b fun _ => √b)
    (Fin.cases (fun φ => by simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul]; linear_combination φ y * φ z * Real.mul_self_sqrt hb.le) fun i φ => by
      simp only [Fin.cons_succ]
      exact fieldPairing_smul_right (q i) _ φ)
  rwa [Fin.prod_univ_succ, Fin.cons_zero, prod_congr rfl fun i _ => Fin.cons_succ (α := fun _ => ℝ) _ _ i, prod_const, card_univ, Fintype.card_fin] at key

/-- The diagonal of the interaction does not change the law of the Ising model. -/
theorem boxLaw_diagonal (hb : 0 < b) {P P' : Site → ℝ} (hP : ∀ x, x ≠ 0 → P' x = P x) (Λ : Finset Site) (h : Field) : boxLaw ⊤ b P' Λ h = boxLaw ⊤ b P Λ h := by
  rw [boxLaw, boxLaw, finiteLaw, finiteLaw, (isingNormalisation Λ b hb (kernelMatrix P Λ) fun x => h x).1 (kernelMatrix P' Λ) fun x y hxy => hP _ (sub_ne_zero.2 fun e => hxy (Subtype.ext e))]

/-- **The derivative in `b` of the cumulants of the Ising model in a box.** -/
theorem ising_hasDerivAt (hb : 0 < b) (P : Site → ℝ) (Λ : Finset Site) (h : Field) (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun b => logZDeriv (boxLaw ⊤ b P Λ h) q)
      (b⁻¹ * ((1 / 2) * ∑' p : Site × Site, P (p.1 - p.2) * pairCum (boxLaw ⊤ b P Λ h) p.1 p.2 q) +
        (2 * b)⁻¹ * (n * logZDeriv (boxLaw ⊤ b P Λ h) q + ∑' x, h x * logZDeriv (boxLaw ⊤ b P Λ h) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)))) b := by
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  have hsb : √b * √b = b := Real.mul_self_sqrt hb.le
  have hsd := Real.hasDerivAt_sqrt hb.ne'
  have key := box_hasDerivAt (J := fun t => t • P) (h := fun t => √t • h) (K := P) (u := (1 / (2 * √b)) • h) (t₀ := b) (g := ⊤) (b := 1) ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩
    (fun z => by simpa using (hasDerivAt_id b).mul_const (P z)) (fun x => by simpa using hsd.mul_const (h x)) Λ hn hq
  have key2 := (hsd.pow n).mul key
  refine (key2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hb] with t ht
    exact logZDeriv_ising ht P Λ h hq
  · have e1 (p : Site × Site) : P (p.1 - p.2) * pairCum (boxLaw ⊤ b P Λ h) p.1 p.2 q = b * √b ^ n * (P (p.1 - p.2) * pairCum (boxLaw ⊤ 1 (b • P) Λ (√b • h)) p.1 p.2 q) := by
      rw [pairCum_ising hb P Λ h hq]
      ring
    have e2 (x : Site) : h x * logZDeriv (boxLaw ⊤ b P Λ h) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) =
        2 * √b * √b ^ (n + 1) * ((1 / (2 * √b)) • h) x * logZDeriv (boxLaw ⊤ 1 (b • P) Λ (√b • h)) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) := by
      rw [logZDeriv_ising hb P Λ h (forall_snoc (P := fun v => v.support.Finite) hq (finite_support_single x)), Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [e1, e2, logZDeriv_ising hb P Λ h hq, tsum_mul_left, mul_assoc]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Pi.pow_apply]
    generalize logZDeriv (boxLaw ⊤ 1 (b • P) Λ (√b • h)) q = L
    generalize ∑' p : Site × Site, P (p.1 - p.2) * pairCum (boxLaw ⊤ 1 (b • P) Λ (√b • h)) p.1 p.2 q = T
    generalize ∑' x, ((1 / (2 * √b)) • h) x * logZDeriv (boxLaw ⊤ 1 (b • P) Λ (√b • h)) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) = U
    generalize √b = s at hs hsb
    subst hsb
    field_simp
    ring

end Phi44Eps.Proofs.SpecificHeat.IsingMass
