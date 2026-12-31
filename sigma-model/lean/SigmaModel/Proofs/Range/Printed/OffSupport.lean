module

public import SigmaModel.Statements.Range.Printed
import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import SigmaModel.Proofs.Bg.Laws.Tower.Tower
import SigmaModel.Proofs.Model.Closable.PlaneGibbs
import SigmaModel.Proofs.Point.HeatPlane.Proof
import SigmaModel.Proofs.Range.Weight.ModelOffSupport

/-!
# The estimate off the support for all laws of p.range.weight

The second bound of p.range.heat (P2:L840–843), for the weight `e^{α r_x} - 1`, on a torus with two periods,
in a finite conditional law and in the plane, with one numerical constant.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RangePrinted

open Bg FormCalc

local instance {t w n : ℕ} (μ : Measure (Config (Site t w) n)) (S : Set (Site t w)) :
    CompleteSpace (partialGraph μ S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The bound off the support for one law, with the constant `K`. -/
@[expose] def OffSupport {ι : Type} [Countable ι] [MeasurableSpace ι] {n t w : ℕ} (site : ι → Site t w)
    (μ : Measure (Config ι n)) (β K : ℝ) : Prop :=
  ∀ (A : Finset ι) (f : FunL2 μ), RangeSupported A f → ∀ U, IsRelaxHeatOrbit f U →
    ∀ α τ : ℝ, 0 ≤ α → α ≤ 1 → 0 < τ →
      rangeWeightedNorm (fun x => Real.exp (α * rangeRadius (A.image site) (site x)) - 1) (U τ) ^ 2 ≤
        ENNReal.ofReal (K * β * α ^ 2 * Real.exp (K * β * α ^ 2 * τ) * ‖f‖ ^ 2)

private theorem rate {C β α : ℝ} (hC : 0 < C) (hβ : 0 < β) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    C * β * (Real.exp α - 1) ^ 2 ≤ 4 * C * β * α ^ 2 := by
  have habs := Real.abs_exp_sub_one_le (show |α| ≤ 1 by rwa [abs_of_nonneg hα])
  rw [abs_of_nonneg hα] at habs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow] at hsq
  norm_num at hsq
  calc
    _ ≤ (C * β) * (4 * α ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

private theorem graphHeat_congr {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} (G H : Submodule ℂ (WithLp 2 (FunL2 μ × FormL2 μ)))
    [G.HasOrthogonalProjection] [H.HasOrthogonalProjection] (e : G = H) (t : ℝ) :
    graphHeat G t = graphHeat H t := by
  subst H
  rfl

private theorem OffSupport.mono {ι : Type} [Countable ι] [MeasurableSpace ι] {n t w : ℕ}
    {site : ι → Site t w} {μ : Measure (Config ι n)} {β K K' : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hKK : K ≤ K') (h : OffSupport site μ β K) : OffSupport site μ β K' := by
  intro A f hf U hU α τ hα hα1 hτ
  refine (h A f hf U hU α τ hα hα1 hτ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hK' : 0 < K' := hK.trans_le hKK
  gcongr

private theorem torus : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
    ∀ μ : Measure (Config (Site t w) n), IsGibbsLaw β μ →
      OffSupport (id : Site t w → Site t w) μ β K := by
  obtain ⟨C, hC, hfin⟩ := HeatPlane.conditional_bound RangeConditionalHeat.proof
  refine ⟨4 * C, by positivity, ?_⟩
  intro n hn β hβ t w _ _ ht hw μ hμ A f hf U hU α τ hα hα1 hτ
  have := hμ.1
  have hclosed := PartialGraphClosed.proof n t w (by omega) β μ hμ
  have he : partialGraph μ ((Finset.univ : Finset (Site t w)) : Set _) = gradGraph μ := by
    simpa only [Finset.coe_univ] using hclosed.1
  have hp : WithLp.toLp 2
      (graphHeat (partialGraph μ ((Finset.univ : Finset (Site t w)) : Set _)) τ f, U τ) ∈
        partialGraph μ ((Finset.univ : Finset (Site t w)) : Set _) := by
    rw [graphHeat_congr _ _ he, he]
    exact hU.2 τ hτ
  rw [Finset.image_id]
  refine (hfin n t w hn (Or.inr ht) (Or.inr hw) β hβ μ hμ A Finset.univ
    (Finset.subset_univ _) α τ hα hτ f (U τ) hf hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have hrate := rate hC hβ hα hα1
  gcongr

private theorem conditional : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ t w : ℕ, (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) → ∀ (Q : Finset (Site t w)) (η : Config (Site t w) n),
      OffSupport (Subtype.val : Q → Site t w) (condLaw β Q η) β K := by
  obtain ⟨C, hC, hoff⟩ := RangeHeatOffSupport.proof
  refine ⟨4 * C, by positivity, ?_⟩
  intro n hn β hβ t w ht hw Q η
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w (by omega) β).1 Q η
  have he : condLaw β Q η = expLaw (fun u =>
      pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η) u + c) := by
    simpa [withDensity_one] using hc (fun _ => 0) continuous_const
  rw [he]
  intro A f hf U hU α τ hα hα1 hτ
  have hA : A.image (Subtype.val : Q → Site t w) ⊆ Q := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact y.2
  have hin : (Finset.univ.filter fun x : Q =>
      (x : Site t w) ∈ A.image (Subtype.val : Q → Site t w)) = A := by
    ext x
    simp
  refine (hoff n t w hn ht hw β hβ Q _ hA (exteriorField Q η) c α τ hα hτ f (U τ)
    (hin.symm ▸ hf) (hU.2 τ hτ)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hrate := rate hC hβ hα hα1
  gcongr

/-- The bound off the support holds with one numerical constant for all the laws. -/
theorem offSupport : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ForRangeLaws n β fun site μ => OffSupport site μ β K := by
  obtain ⟨K₁, hK₁, h₁⟩ := torus
  obtain ⟨K₂, hK₂, h₂⟩ := conditional
  obtain ⟨K₃, hK₃, h₃⟩ := RelaxModelOffSupport.proof
  refine ⟨max K₁ (max K₂ K₃), hK₁.trans_le (le_max_left _ _), fun n hn β hβ => ⟨?_, ?_, ?_⟩⟩
  · intro t w _ _ ht hw
    exact (h₁ n hn β hβ t w ht hw _ (TorusDisintegration.proof n (by omega) β t w)).mono hβ hK₁
      (le_max_left _ _)
  · intro t w ht hw Q η
    exact (h₂ n hn β hβ t w ht hw Q η).mono hβ hK₂ ((le_max_left _ _).trans (le_max_right _ _))
  · intro μ hμ
    have hG := PlaneGibbs.proof n hn β hβ μ hμ
    have := hG.1
    have h : OffSupport (id : Site 0 0 → Site 0 0) μ β K₃ := by
      intro A f hf U hU α τ hα hα1 hτ
      rw [Finset.image_id]
      exact h₃ n 0 hn (Or.inl rfl) β hβ μ hG A f hf U hU α τ hα hα1 hτ
    exact h.mono hβ hK₃ ((le_max_right _ _).trans (le_max_right _ _))

end SigmaModel.RangePrinted
