module

public import Phi44Eps.Proofs.S7.Smooth.Calculus
public import Phi44Eps.Proofs.S7.Smooth.Majorant
import Phi44Eps.Proofs.S7.Flow.Box

/-!
# Families of smooth functions with summable derivatives, and the right side of e.flow.insertion

Paper `paper/phi44eps.tex`, lines 1742–1744: "The right side is a sum of products of such functions, and it can be differentiated again in the same way."

* `SmoothFamily K c k F`: the functions `F v`, `v` a family of sites, are of class `C^k` on `K`, with derivatives up to the order `k` bounded by a majorant whose norms (e.flow.norm) are finite.
* `SmoothKernel K c k q`: the same for the functions `q z` of one site, with the norm `|q|_c`.
* `smoothFamily_insertionDeriv`: the right side of e.flow.insertion is a smooth family if the kernel and the cumulants are.
* `enorm_insertionDeriv_le`: the bound of the right side without derivatives.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowSmooth

open FlowSeries

variable {ι κ : Type} {K : Set (ℝ × ℝ)} {c : ℝ} {k : ℕ}

/-- The functions `F v` are of class `C^k` on `K`, and their derivatives have a majorant with finite norms. -/
@[expose] def SmoothFamily (K : Set (ℝ × ℝ)) (c : ℝ) (k : ℕ) (F : (κ → Site) → ℝ × ℝ → ℝ) : Prop :=
  ∃ M : (κ → Site) → ℝ≥0∞, (∀ k₀, majNorm c M k₀ ≠ ⊤) ∧ ∀ v, BoundedSmooth K k (F v) (M v)

/-- The functions `q z` are of class `C^k` on `K`, and their derivatives have a majorant with a finite sum with the weight `e^{c|z|}`. -/
@[expose] def SmoothKernel (K : Set (ℝ × ℝ)) (c : ℝ) (k : ℕ) (q : Site → ℝ × ℝ → ℝ) : Prop :=
  ∃ u : Site → ℝ≥0∞, ∑' z, u z * expWeight c z ≠ ⊤ ∧ ∀ z, BoundedSmooth K k (q z) (u z)

theorem SmoothFamily.comp_equiv {F : (ι → Site) → ℝ × ℝ → ℝ} (h : SmoothFamily K c k F) (e : ι ≃ κ) : SmoothFamily K c k fun v : κ → Site => F (v ∘ e) := by
  obtain ⟨M, hM, hF⟩ := h
  exact ⟨fun v => M (v ∘ e), fun k₀ => by
    rw [majNorm_comp_equiv]
    exact hM _, fun v => hF _⟩

theorem SmoothFamily.mul_fun (hd : UniqueDiffOn ℝ K) {F : (κ → Site) → ℝ × ℝ → ℝ} (h : SmoothFamily K c k F) {φ : ℝ × ℝ → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hφ : BoundedSmooth K k φ C) : SmoothFamily K c k fun v p => φ p * F v p := by
  obtain ⟨M, hM, hF⟩ := h
  refine ⟨fun v => 2 ^ k * C * M v, fun k₀ => ?_, fun v => (hφ.mul hd (hF v)).mono (mul_assoc _ _ _).ge⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC) (hM k₀)) (majNorm_const_mul_le _ _ _)

variable [Fintype ι] [DecidableEq ι]

/-- **The right side of e.flow.insertion** is a smooth family if the kernel and the cumulants are. -/
theorem smoothFamily_insertionDeriv [Nonempty ι] (hK : Convex ℝ K) (hd : UniqueDiffOn ℝ K) (hc : 0 ≤ c) (h2 : Even (Fintype.card ι)) {μ : ℝ × ℝ → Measure Field}
    {q : Site → ℝ × ℝ → ℝ} (hq : SmoothKernel K c k q) (hB : ∀ B : Finset ι, Odd #B → SmoothFamily K c k fun (v : Option B → Site) p => signedCumulant (μ p) v)
    (hL : SmoothFamily K c k fun (v : Option (Option ι) → Site) p => signedCumulant (μ p) v) :
    SmoothFamily K c k fun (x : ι → Site) p => insertionDeriv (fun a b => q (a - b) p) (μ p) x := by
  obtain ⟨u, hu, hq⟩ := hq
  obtain ⟨L, hLn, hL⟩ := hL
  have hB' (B : Finset ι) : ∃ M : (Option B → Site) → ℝ≥0∞, Odd #B → (∀ j, majNorm c M j ≠ ⊤) ∧ ∀ v, BoundedSmooth K k (fun p => signedCumulant (μ p) v) (M v) := by
    by_cases h : Odd #B
    · obtain ⟨M, hM⟩ := hB B h
      exact ⟨M, fun _ => hM⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose M hM using hB'
  have hN (i₀ : ι) := insertionMajorant_ne_top hc h2 hu (fun B h => (hM B h).1) hLn i₀
  have hterm (x : ι → Site) (t : Site × Site) : BoundedSmooth K k
      (fun p => q (t.1 - t.2) p * (insertionPairs (μ p) x t.1 t.2 - signedCumulant (μ p) (attachSite (attachSite x t.1) t.2))) (2 ^ k * 2 ^ k * insertionTerm u M L x t) := by
    have h1 := BoundedSmooth.sum hd ({B | Odd #B} : Finset (Finset ι)) fun B hB =>
      ((hM B (mem_filter.1 hB).2).2 (attachSite (fun i : B => x i) t.1)).mul hd
        ((hM Bᶜ (FlowEquations.odd_compl h2 (mem_filter.1 hB).2)).2 (attachSite (fun i : (Bᶜ : Finset ι) => x i) t.2))
    have h3 := (boundedSmooth_const K k (-1)).mul hd (hL (attachSite (attachSite x t.1) t.2))
    refine (((hq (t.1 - t.2)).mul hd (h1.add hd h3)).mono (le_of_eq ?_)).congr fun p _ => ?_
    · rw [← mul_sum, enorm_neg, enorm_one, one_mul, insertionTerm]
      ring
    · rw [insertionPairs]
      ring
  refine ⟨fun x => 2 ^ k * (‖(1 / 2 : ℝ)‖ₑ * (2 ^ k * 2 ^ k)) * insertionMajorant u M L x, fun k₀ => ?_, fun x => ?_⟩
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ (hN k₀)) (majNorm_const_mul_le _ _ _)
    exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))
  · have hx : ∑' t, 2 ^ k * 2 ^ k * insertionTerm u M L x t = 2 ^ k * 2 ^ k * insertionMajorant u M L x := ENNReal.tsum_mul_left
    have h1 := BoundedSmooth.tsum hK hd (hterm x) (by
      rw [hx]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (ne_top_of_le_ne_top (hN (Classical.arbitrary ι)) (le_majNorm hc _ _ x)))
    rw [hx] at h1
    refine ((boundedSmooth_const K k (1 / 2)).mul hd h1).mono (le_of_eq ?_)
    ring

/-- The bound of the right side of e.flow.insertion by the majorant. -/
theorem enorm_insertionDeriv_le (h2 : Even (Fintype.card ι)) {μ : Measure Field} {q : Site → ℝ} {u : Site → ℝ≥0∞} {M : ∀ B : Finset ι, (Option B → Site) → ℝ≥0∞}
    {L : (Option (Option ι) → Site) → ℝ≥0∞} (hq : ∀ z, ‖q z‖ₑ ≤ u z) (hM : ∀ B, Odd #B → ∀ v, ‖signedCumulant μ v‖ₑ ≤ M B v) (hL : ∀ v, ‖signedCumulant μ v‖ₑ ≤ L v)
    (x : ι → Site) : ‖insertionDeriv (fun a b => q (a - b)) μ x‖ₑ ≤ insertionMajorant u M L x := by
  have h1 : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    norm_num
  rw [insertionDeriv, enorm_mul]
  refine (mul_le_of_le_one_left' h1).trans (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun t => ?_))
  rw [enorm_mul, insertionTerm]
  refine mul_le_mul' (hq _) (enorm_sub_le.trans (add_le_add ?_ (hL _)))
  rw [insertionPairs]
  refine (enorm_sum_le _ _).trans (sum_le_sum fun B hB => ?_)
  rw [enorm_mul]
  exact mul_le_mul' (hM B (mem_filter.1 hB).2 _) (hM Bᶜ (FlowEquations.odd_compl h2 (mem_filter.1 hB).2) _)

end Phi44Eps.Proofs.FlowSmooth
