module

public import SigmaModel.Proofs.Grad.HistoryCoupling.Bounds
public import SigmaModel.Proofs.Grad.HistoryCoupling.Moments

/-!
# The metric along a coupling with a regular field (P2:L3562–3569)

A field `(q, v)` on a space `Ω` which is close in `L²` to the lift by `π : Ω → E` of a regular
field `(q', v')` on `E`, with `v'` in `L⁴`, has expected metric at most that of `(q', v')` plus an
error of the size of the two distances.  This is the comparison step of `GradHistoryCoupling`,
before any pairing with the gradient.
-/

public section

open MeasureTheory
open SigmaModel.Compact

namespace SigmaModel.GradHistoryCoupling

open Grad

variable {R n : ℕ} [NeZero R] {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **The metric along a coupling.** The moments of `(q', v')` are taken on `E`, the distances to
`(q, v)` on `Ω`. -/
theorem integral_metric_coupled_le (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Measure E) [IsProbabilityMeasure μ] (π : Ω → E) (hπ : MeasurePreserving π P μ)
    {Kvel aW BW : ℝ} (hK : 0 ≤ Kvel) (haW : 0 < aW) (hBW : 0 ≤ BW)
    (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ x, ∑ y, Real.exp (aW * siteDist x y) * |W x y| ≤ BW)
    (q : Ω → Config (Site R R) n) (q' : E → Config (Site R R) n)
    (v : Ω → Site R R → Amb n) (v' : E → Site R R → Amb n)
    (hq : AEStronglyMeasurable q P) (hq' : AEStronglyMeasurable q' μ)
    (hv : AEStronglyMeasurable v P)
    (H : Site R R → ℝ) (hH : ∀ x, 0 ≤ H x) {T : ℝ} (hT : ∑ x, H x ^ 2 ≤ T)
    {A₁ A₂ B ε : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hv'4 : ∀ x, MemLp (fun y => v' y x) 4 μ)
    (hv'b : ∀ x, euclidLp μ 4 (fun y => v' y x) ≤ B * H x)
    (hdv : ∀ x, MemLp (fun z => v z x - v' (π z) x) 2 P ∧
      euclidLp P 2 (fun z => v z x - v' (π z) x) ≤ A₁ * ε * H x)
    (hdq : ∀ x, MemLp (fun z => (q z x : Amb n) - q' (π z) x) 2 P ∧
      euclidLp P 2 (fun z => (q z x : Amb n) - q' (π z) x) ≤ A₂ * ε) :
    Integrable (fun z => metric Kvel W (q z) (v z)) P ∧
      ∫ z, metric Kvel W (q z) (v z) ∂P ≤
        ∫ y, metric Kvel W (q' y) (v' y) ∂μ +
          (4 * Kvel + 3000) * ((2 * A₁ * (A₁ + 2 * B) + 2 * B ^ 2 * A₂) *
            (2 * (BW * expSum aW + BW + 49) * T)) * ε := by
  set N := A₁ + 2 * B with hN
  set Λ := BW * expSum aW + BW + 49 with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ expSum aW := sq_nonneg _
    positivity
  have hv2 : ∀ x, MemLp (fun y => v' y x) 2 μ ∧ euclidLp μ 2 (fun y => v' y x) ≤ B * H x :=
    fun x => memLp_two_of_four (hv'4 x) (hv'b x)
  have hvJ : ∀ x, MemLp (fun z => v' (π z) x) 2 P ∧
      euclidLp P 2 (fun z => v' (π z) x) ≤ B * H x := fun x =>
    ⟨(memLp_two_comp hπ (hv2 x).1).1, (memLp_two_comp hπ (hv2 x).1).2.le.trans (hv2 x).2⟩
  have hnn : ∀ x, MemLp (fun z => ‖v z x‖ + ‖v' (π z) x‖) 2 P ∧
      euclidLp P 2 (fun z => ‖v z x‖ + ‖v' (π z) x‖) ≤ N * H x := by
    intro x
    have h1 := memLp_two_norm_add_norm (hvJ x).1 (hdv x).1 (hdv x).2 (hvJ x).2
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h2 : A₁ * ε * H x ≤ A₁ * H x :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA₁ hε1) (hH x)
    rw [hN]
    linarith
  have hsqv : ∀ x, MemLp (fun z => ‖v' (π z) x‖ ^ 2) 2 P ∧
      euclidLp P 2 (fun z => ‖v' (π z) x‖ ^ 2) ≤ B ^ 2 * H x ^ 2 := by
    intro x
    have h1 := memLp_two_norm_sq (hv'4 x) (hv'b x)
    have h2 := memLp_two_comp hπ h1.1
    exact ⟨h2.1, h2.2.le.trans (h1.2.trans (le_of_eq (mul_pow _ _ _)))⟩
  have hker := sum_kap_le haW hBW hW
  have hqJ : AEStronglyMeasurable (fun z => q' (π z)) P := hq'.comp_measurePreserving hπ
  have hGμ : Integrable (fun y => metric Kvel W (q' y) (v' y)) μ :=
    integrable_metric hK W hq' fun x => (hv2 x).1
  have hGJ : Integrable (fun z => metric Kvel W (q' (π z)) (v' (π z))) P :=
    integrable_metric hK W hqJ fun x => (hvJ x).1
  have hcoef : 0 ≤ (2 * A₁ * N + 2 * B ^ 2 * A₂) * ε := by
    have : 0 ≤ N := by positivity
    positivity
  have hmain := integral_metric_le (μ := P) hK W H q (fun z => q' (π z)) v (fun z => v' (π z))
    (A := A₁) (N := N) (M := B ^ 2) (A' := A₂) (ε := ε) (Λ := Λ) hq hv
    (fun x => ⟨(memLp_two_norm (hdv x).1).1, (memLp_two_norm (hdv x).1).2.le.trans (hdv x).2⟩)
    hnn hsqv
    (fun x => ⟨(memLp_two_norm (hdq x).1).1, (memLp_two_norm (hdq x).1).2.le.trans (hdq x).2⟩)
    hker.1 hker.2 hGJ hcoef
  have hRHS : ∫ z, metric Kvel W (q' (π z)) (v' (π z)) ∂P =
      ∫ y, metric Kvel W (q' y) (v' y) ∂μ := by
    have h := hGμ.aestronglyMeasurable
    rw [← hπ.map_eq] at h ⊢
    exact (integral_map hπ.measurable.aemeasurable h).symm
  refine ⟨hmain.1, hmain.2.trans (add_le_add hRHS.le ?_)⟩
  have h1 : (2 * A₁ * N + 2 * B ^ 2 * A₂) * ε * (2 * Λ * ∑ x, H x ^ 2) ≤
      (2 * A₁ * N + 2 * B ^ 2 * A₂) * ε * (2 * Λ * T) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hΛ0)) hcoef
  exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq (by ring))

end SigmaModel.GradHistoryCoupling
