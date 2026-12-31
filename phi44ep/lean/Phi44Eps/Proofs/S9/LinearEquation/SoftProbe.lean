module

public import Phi44Eps.Statements.S9.Amplitude
public import Phi44Eps.Proofs.S9.LinearEquation.KernelSplit
import Phi44Eps.Proofs.S9.Derivatives.Sites

/-!
# Functionals on functions that decay exponentially

Paper `paper/phi44eps.tex`, lines 3281–3282. A linear functional that is bounded on unit probes is bounded on functions of the size `M^{-(3+α)/2} e^{-|z/M-y|}`: they are sums over the cells of side `M/2` of multiples of unit probes (`exists_soft_probe`). A bilinear functional is
then bounded on the products in `KernelSplit`, and so is its pairing with a kernel that is a sum of products (`IsProductSum.pairing_le`).
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.LinearEq

/-- Linear on the functions with finite support. -/
@[expose] def IsFiniteLinear (Φ : Field → ℝ) : Prop :=
  ∀ (u v : Field) (a b : ℝ), u.support.Finite → v.support.Finite → Φ (a • u + b • v) = a * Φ u + b * Φ v

theorem IsFiniteLinear.zero {Φ : Field → ℝ} (h : IsFiniteLinear Φ) : Φ 0 = 0 := by simpa using h 0 0 0 0 (by simp) (by simp)

theorem IsFiniteLinear.smul {Φ : Field → ℝ} (h : IsFiniteLinear Φ) (a : ℝ) {u : Field} (hu : u.support.Finite) : Φ (a • u) = a * Φ u := by simpa using h u 0 a 0 hu (by simp)

private theorem finite_sum {ι : Type*} (s : Finset ι) {u : ι → Field} (hu : ∀ i ∈ s, (u i).support.Finite) : (∑ i ∈ s, u i).support.Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact ((hu i (mem_insert_self _ _)).union (ih fun j hj => hu j (mem_insert_of_mem hj))).subset (Function.support_add _ _)

theorem IsFiniteLinear.sum {Φ : Field → ℝ} (h : IsFiniteLinear Φ) {ι : Type*} (s : Finset ι) {u : ι → Field} (hu : ∀ i ∈ s, (u i).support.Finite) : Φ (∑ i ∈ s, u i) = ∑ i ∈ s, Φ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih =>
    have h1 := h (u i) (∑ j ∈ s, u j) 1 1 (hu i (mem_insert_self _ _)) (finite_sum s fun j hj => hu j (mem_insert_of_mem hj))
    rw [one_smul, one_smul, one_mul, one_mul] at h1
    rw [sum_insert hi, sum_insert hi, h1, ih fun j hj => hu j (mem_insert_of_mem hj)]

/-- **Functionals on functions that decay exponentially.** -/
theorem exists_soft_probe {D : ℝ} (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε M : ℝ}, 1 ≤ M → ∀ {Φ : Field → ℝ}, IsFiniteLinear Φ → ∀ {L : Space → ℝ}, (∀ x p, IsUnitProbe ε M (M • x) p → |Φ p| ≤ L x) →
    (∀ x y, L x ≤ D * Real.exp (‖x - y‖ / 2) * L y) → ∀ (y : Space) {A : Field}, A.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * Real.exp (-‖scaledSite M z - y‖)) → |Φ A| ≤ C * L y := by
  classical
  obtain ⟨S, hS, hs⟩ := Derivatives.exists_cell_sum (c := 1 / 2) (by norm_num)
  refine ⟨Real.exp 1 * D * S, by positivity, fun {ε M} hM {Φ} hΦ {L} hL hslow y {A} hfin hA => ?_⟩
  have hM0 : 0 < M := by linarith
  have hν : 0 < M ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hM0 _
  set ν := M ^ (-((3 + alphaExp ε) / 2)) with hνd
  have hLy : 0 ≤ L y := by
    refine (abs_nonneg (Φ 0)).trans (hL y 0 ⟨fun z => ?_, fun z _ => rfl⟩)
    rw [Pi.zero_apply, abs_zero]
    exact hν.le
  let pt (m : Site) : Space := M⁻¹ • Derivatives.cellPoint M m
  have hpt (m : Site) : M • pt m = Derivatives.cellPoint M m := smul_inv_smul₀ hM0.ne' _
  let s (m : Site) : ℝ := Real.exp 1 * Real.exp (-‖pt m - y‖)
  have hs0 (m : Site) : 0 < s m := by positivity
  let p (m : Site) : Field := fun z => if Derivatives.cell M z = m then (s m)⁻¹ * A z else 0
  have hp (m : Site) : IsUnitProbe ε M (M • pt m) (p m) := by
    refine ⟨fun z => ?_, fun z hz => ?_⟩
    · simp only [p]
      split_ifs with hm
      · rw [abs_mul, abs_of_pos (inv_pos.2 (hs0 m)), inv_mul_le_iff₀ (hs0 m), mul_comm]
        refine (hA z).trans (mul_le_mul_of_nonneg_left ?_ hν.le)
        rw [show s m = Real.exp (1 + -‖pt m - y‖) from (Real.exp_add _ _).symm]
        refine Real.exp_le_exp.2 ?_
        have h1 := Derivatives.norm_sub_cellPoint_le hM0 z
        have h2 : ‖scaledSite M z - pt m‖ ≤ 1 := by
          have h3 : scaledSite M z - pt m = M⁻¹ • (siteToSpace z - Derivatives.cellPoint M (Derivatives.cell M z)) := by rw [hm, smul_sub]; rfl
          rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_le_iff₀ hM0, mul_one]
          exact h1
        have h4 := norm_sub_le_norm_sub_add_norm_sub (pt m) (scaledSite M z) y
        rw [norm_sub_rev (pt m) (scaledSite M z)] at h4
        linarith
      · rw [abs_zero]
        exact hν.le
    · simp only [p]
      refine ite_eq_right fun hm => ?_
      rw [hpt, ← hm] at hz
      exact absurd (Derivatives.norm_sub_cellPoint_le hM0 z) (not_le.2 hz)
  have hpf (m : Site) : (p m).support.Finite := hfin.subset fun z hz hz0 => hz (by simp only [p, hz0, mul_zero, ite_self])
  let F := hfin.toFinset.image (Derivatives.cell M)
  have hsum : A = ∑ m ∈ F, s m • p m := by
    funext z
    rw [Finset.sum_apply]
    by_cases hz : A z = 0
    · rw [hz]
      exact (sum_eq_zero fun m _ => by simp only [Pi.smul_apply, p, hz, mul_zero, ite_self, smul_zero]).symm
    · have hzF : Derivatives.cell M z ∈ F := mem_image_of_mem _ (hfin.mem_toFinset.2 hz)
      rw [sum_eq_single_of_mem _ hzF fun m _ hm => by simp only [Pi.smul_apply, p, ite_eq_right hm.symm, smul_zero]]
      simp only [Pi.smul_apply, p, ite_true, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (hs0 _).ne']
  rw [hsum, hΦ.sum F fun m _ => (hpf m).subset (Function.support_const_smul_subset _ _)]
  calc |∑ m ∈ F, Φ (s m • p m)| ≤ ∑ m ∈ F, |Φ (s m • p m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ F, Real.exp 1 * D * L y * Real.exp (-(1 / 2 * ‖Derivatives.cellPoint M m - M • y‖ / M)) := by
        refine sum_le_sum fun m _ => ?_
        rw [hΦ.smul _ (hpf m), abs_mul, abs_of_pos (hs0 m)]
        have h1 : ‖Derivatives.cellPoint M m - M • y‖ / M = ‖pt m - y‖ := by
          rw [← hpt, ← smul_sub, norm_smul, Real.norm_of_nonneg hM0.le, mul_div_cancel_left₀ _ hM0.ne']
        have h2 : Real.exp (-‖pt m - y‖) * Real.exp (‖pt m - y‖ / 2) = Real.exp (-(1 / 2 * ‖pt m - y‖)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [mul_div_assoc, h1, ← h2]
        calc _ ≤ s m * (D * Real.exp (‖pt m - y‖ / 2) * L y) := mul_le_mul_of_nonneg_left ((hL _ _ (hp m)).trans (hslow _ _)) (hs0 m).le
          _ = _ := by
            simp only [s]
            ring
    _ = Real.exp 1 * D * L y * ∑ m ∈ F, Real.exp (-(1 / 2 * ‖Derivatives.cellPoint M m - M • y‖ / M)) := (mul_sum _ _ _).symm
    _ ≤ Real.exp 1 * D * L y * S := mul_le_mul_of_nonneg_left (hs M hM0 _ _) (by positivity)
    _ = _ := by ring

/-! ### Bilinear functionals -/

/-- Bilinear on the functions with finite support. -/
structure IsFiniteBilinear (Ψ : Field → Field → ℝ) : Prop where
  left : ∀ v : Field, v.support.Finite → IsFiniteLinear fun u => Ψ u v
  right : ∀ u : Field, u.support.Finite → IsFiniteLinear (Ψ u)

private theorem cut_eq (S : Finset Site) (A : Field) : (∑ z ∈ S, A z • (Pi.single z 1 : Field)) = fun z => if z ∈ S then A z else 0 := by
  funext z
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

private theorem finite_single (z : Site) (a : ℝ) : (a • (Pi.single z 1 : Field)).support.Finite :=
  ((Set.finite_singleton z).subset Pi.support_single_subset).subset (Function.support_const_smul_subset _ _)

private theorem IsFiniteBilinear.expand {Ψ : Field → Field → ℝ} (h : IsFiniteBilinear Ψ) (S : Finset Site) (A B : Field) :
    Ψ (fun z => if z ∈ S then A z else 0) (fun z => if z ∈ S then B z else 0) = ∑ z ∈ S, ∑ z' ∈ S, A z * B z' * Ψ (Pi.single z 1) (Pi.single z' 1) := by
  have h1 (z : Site) : (Pi.single z 1 : Field).support.Finite := (Set.finite_singleton z).subset Pi.support_single_subset
  rw [← cut_eq, ← cut_eq]
  rw [(h.left _ (finite_sum S fun z _ => finite_single z _)).sum S fun z _ => finite_single z _]
  refine sum_congr rfl fun z _ => ?_
  rw [(h.left _ (finite_sum S fun z _ => finite_single z _)).smul _ (h1 z), (h.right _ (h1 z)).sum S fun z _ => finite_single z _, mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  rw [(h.right _ (h1 z)).smul _ (h1 z')]
  ring

/-- The pairing of a bilinear functional with a sum of products, over a finite set of sites. -/
theorem IsProductSum.pairing_le {ε M κ : ℝ} (hM : 0 < M) (hκ : 0 ≤ κ) {E : Site → Site → ℝ} (hE : IsProductSum M κ E) {Ψ : Field → Field → ℝ} (hΨ : IsFiniteBilinear Ψ) {P : Site → ℝ} {Q : ℝ}
    (hP : ∀ (y : Site) (A B : Field), A.support.Finite → B.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → (∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → |Ψ A B| ≤ P y)
    (hQ : ∀ F : Finset Site, ∑ y ∈ F, P y ≤ Q) (S : Finset Site) :
    |∑ z ∈ S, ∑ z' ∈ S, E z z' * Ψ (Pi.single z 1) (Pi.single z' 1)| ≤ κ * M ^ (3 + alphaExp ε) * Q := by
  obtain ⟨A, B, hA, hB, hs⟩ := hE
  set ν := M ^ (-((3 + alphaExp ε) / 2)) with hνd
  have hν : 0 < ν := Real.rpow_pos_of_pos hM _
  have hν2 : M ^ (3 + alphaExp ε) * (ν * ν) = 1 := by
    rw [hνd, ← Real.rpow_add hM, ← Real.rpow_add hM]
    convert Real.rpow_zero M using 2
    ring
  have hMp : 0 < M ^ (3 + alphaExp ε) := Real.rpow_pos_of_pos hM _
  let a (y : Site) : Field := fun z => if z ∈ S then ν * A y z else 0
  let b (y : Site) : Field := fun z => if z ∈ S then ν * B y z else 0
  have h1 : HasSum (fun y => κ * M ^ (3 + alphaExp ε) * Ψ (a y) (b y)) (∑ z ∈ S, ∑ z' ∈ S, E z z' * Ψ (Pi.single z 1) (Pi.single z' 1)) := by
    refine (hasSum_sum (s := S) fun z _ => hasSum_sum (s := S) fun z' _ => (hs z z').mul_right (Ψ (Pi.single z 1) (Pi.single z' 1))).congr_fun fun y => ?_
    simp only [a, b]
    rw [hΨ.expand S (fun z => ν * A y z) (fun z => ν * B y z), mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z' _ => ?_
    linear_combination (κ * A y z * B y z' * Ψ (Pi.single z 1) (Pi.single z' 1)) * hν2
  have hcut (f : Site → Site → ℝ) (hf : ∀ y z, |f y z| ≤ siteDecay M (z - y)) (y : Site) : (fun z => if z ∈ S then ν * f y z else 0 : Field).support.Finite ∧ ∀ z, |if z ∈ S then ν * f y z else 0| ≤ ν * siteDecay M (z - y) := by
    refine ⟨S.finite_toSet.subset fun z hz => ?_, fun z => ?_⟩
    · by_contra h
      exact hz (ite_eq_right h)
    · split_ifs
      · rw [abs_mul, abs_of_pos hν]
        exact mul_le_mul_of_nonneg_left (hf y z) hν.le
      · rw [abs_zero]
        exact mul_nonneg hν.le (siteDecay_pos _ _).le
  have hκM : 0 ≤ κ * M ^ (3 + alphaExp ε) := mul_nonneg hκ hMp.le
  refine le_of_tendsto ((continuous_abs.tendsto _).comp h1) (.of_forall fun F => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y ∈ F, κ * M ^ (3 + alphaExp ε) * P y := sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg hκM]
        exact mul_le_mul_of_nonneg_left (hP y _ _ (hcut A hA y).1 (hcut B hB y).1 (hcut A hA y).2 (hcut B hB y).2) hκM
    _ = κ * M ^ (3 + alphaExp ε) * ∑ y ∈ F, P y := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hQ F) hκM

/-- **The pairing of a bilinear functional with the error of the heat kernel.** -/
theorem exists_pairing_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε M : ℝ}, 1 ≤ M → ∀ {Ψ : Field → Field → ℝ}, IsFiniteBilinear Ψ → ∀ {P : Site → ℝ} {Q : ℝ},
    (∀ (y : Site) (A B : Field), A.support.Finite → B.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → (∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → |Ψ A B| ≤ P y) →
    (∀ F : Finset Site, ∑ y ∈ F, P y ≤ Q) → Summable (fun p : Site × Site => heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) →
    |∑' p : Site × Site, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)| ≤ C * M⁻¹ ^ 8 * M ^ (3 + alphaExp ε) * Q := by
  obtain ⟨C, hC, h⟩ := exists_kernel_split
  let c : ℝ := Fintype.card (Option (Option (Fin 3 → Fin 2)))
  refine ⟨c * C, by positivity, fun {ε M} hM {Ψ} hΨ {P Q} hP hQ hs => ?_⟩
  have hM0 : 0 < M := by linarith
  obtain ⟨E, hE, hE'⟩ := h M hM
  have h0 : Tendsto (fun S : Finset (Site × Site) => ∑ p ∈ S, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) atTop (𝓝 (∑' p : Site × Site, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1))) := hs.hasSum
  have h1 : Tendsto (fun S : Finset Site => ∑ p ∈ S ×ˢ S, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) atTop (𝓝 (∑' p : Site × Site, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1))) :=
    h0.comp (tendsto_finsetProd_atTop.comp tendsto_atTop_diagonal)
  refine le_of_tendsto ((continuous_abs.tendsto _).comp h1) (.of_forall fun S => ?_)
  have h2 : ∑ p ∈ S ×ˢ S, heatError M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1) = ∑ τ, ∑ z ∈ S, ∑ z' ∈ S, E τ z z' * Ψ (Pi.single z 1) (Pi.single z' 1) := by
    rw [sum_product]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z' _ => ?_
    rw [hE', sum_mul]
  rw [Function.comp_apply, h2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C * M⁻¹ ^ 8 * M ^ (3 + alphaExp ε) * Q) fun τ _ => (hE τ).pairing_le hM0 (by positivity) hΨ hP hQ S).trans_eq ?_)
  rw [nsmul_eq_mul, card_univ]
  ring

end Phi44Eps.Proofs.LinearEq
