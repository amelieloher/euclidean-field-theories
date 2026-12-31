module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.LocalizedEnergy
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakUnique
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy

/-!
# Energy of separated profiles

Separated profiles have no cross terms in their field gradients,
nearest-neighbor bonds, or diagonal terms. This is the summation
used when replacing local resolvents by correctors in Step 5.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem zero_on_row {μ : Measure (TorusField L)} :
    IsWeakGrad μ (0 : TorusField L → ℂ) (0 : TorusField L → TorusSite L → ℂ) := by
  refine ⟨MemLp.zero, fun _ => MemLp.zero, ?_⟩
  intro ψ hs hc i
  simp [Integrable, aestronglyMeasurable_const]

private theorem hVecDomain_zero (μ : Measure (TorusField L)) :
    HVecDomain μ 0 0 := by
  intro i
  refine ⟨zero_on_row, ?_⟩
  change MemLp (fun φ => (φ i : ℂ) * 0) 2 μ
  simp only [mul_zero]
  exact MemLp.zero

private theorem hVecDomain_sum {ι : Type*} (S : Finset ι) {μ : Measure (TorusField L)}
    (u : ι → TorusField L → TorusSite L → ℂ) (U : ι → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : ∀ i ∈ S, HVecDomain μ (u i) (U i)) :
    HVecDomain μ (fun φ x => ∑ i ∈ S, u i φ x) (fun x φ y => ∑ i ∈ S, U i x φ y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hVecDomain_zero μ
  | insert i S hi ih =>
    have h := hVecDomain_lincomb (hu i (Finset.mem_insert_self _ _))
        (ih fun j hj => hu j (Finset.mem_insert_of_mem hj)) 1 1
    simpa only [Finset.sum_insert hi, one_mul] using h

/-- If at most one summand is nonzero, its squared norm is additive. -/
public theorem norm_sq_sum_separated {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (h : ∀ i j, i ≠ j → z i = 0 ∨ z j = 0) :
    ‖∑ i, z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  classical
  by_cases hn : ∃ i, z i ≠ 0
  · obtain ⟨i, hi⟩ := hn
    have hh (j : ι) (hj : j ≠ i) : z j = 0 := (h i j hj.symm).resolve_left hi
    have hsum : ∑ i, z i = z i := Finset.sum_eq_single i (fun j _ hj => hh j hj)
      (fun hi' => (hi' (Finset.mem_univ _)).elim)
    have hsum' : ∑ i, ‖z i‖ ^ 2 = ‖z i‖ ^ 2 := Finset.sum_eq_single i
      (fun j _ hj => by simp [hh j hj]) (fun hi' => (hi' (Finset.mem_univ _)).elim)
    rw [hsum, hsum']
  · have hh (i : ι) : z i = 0 := not_ne_iff.mp (fun h => hn ⟨i,h⟩)
    simp [hh]

private theorem cutoff_gradient_outside {H : TorusField L → ℝ}
    (hH : Continuous H) (hD : HasGibbsDensity H)
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain (gibbsLaw H) u U) (x : TorusSite L) (hx : ∀ φ, u φ x = 0) :
    ∀ᵐ φ ∂gibbsLaw H, ∀ y, U x φ y = 0 := by
  have hh : IsWeakGrad (gibbsLaw H) (fun φ => u φ x) (0 : TorusField L → TorusSite L → ℂ) := by
    rw [funext hx]
    exact zero_on_row
  exact ae_all_iff.mpr fun y => weakGrad_unique_gibbs hH hD (hu x).1 hh y

private theorem sum_three_comm {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z := by
  calc
    _ = ∑ x, ∑ z, ∑ y, f x y z := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Summing fields with separated spatial supports adds their
one-form energies. Their weak derivatives are automatically zero
off the row support almost everywhere. -/
public theorem separated_form_sum (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy L mass g)) {ι : Type*} [Fintype ι]
    (S : ι → Set (TorusSite L))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, x ∉ S j ∧ ∀ k : Fin 4, x + unitSite k ∉ S j)
    (u : ι → TorusField L → TorusSite L → ℂ) (U : ι → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hs : ∀ i x, x ∉ S i → ∀ φ, u i φ x = 0) (hu : ∀ i, HVecDomain (torusGibbs L mass g) (u i) (U i)) :
    let μ := torusGibbs L mass g
    let u' (φ : TorusField L) (x : TorusSite L) := ∑ i, u i φ x
    let U' (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := ∑ i, U i x φ y
    HVecDomain μ u' U' ∧ (hForm μ mass g u' U' u' U').re =
      ∑ i, (hForm μ mass g (u i) (U i) (u i) (U i)).re := by
  intro μ u' U'
  have hu' : HVecDomain μ u' U' := hVecDomain_sum Finset.univ u U (fun i _ => hu i)
  refine ⟨hu', ?_⟩
  have hp (i : ι) (x : TorusSite L) :
      ∀ᵐ φ ∂μ, x ∉ S i → ∀ y, U i x φ y = 0 := by
    by_cases h : x ∈ S i
    · exact ae_of_all _ fun _ hn => (hn h).elim
    · exact (cutoff_gradient_outside (smoothGibbsEnergy mass g).continuous hD (hu i) x (hs i x h)).mono
        fun _ hh _ => hh
  have hU₀ := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hp i))
  have hPoint : ∀ᵐ φ ∂μ, energyAt mass g u' U' φ = ∑ i, energyAt mass g (u i) (U i) φ := by
    filter_upwards [hU₀] with φ hφ
    have hh (x : TorusSite L) (f : ι → ℂ) (hf : ∀ i, x ∉ S i → f i = 0) :
        ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
      apply norm_sq_sum_separated
      intro i j hij
      by_cases hx : x ∈ S i
      · exact Or.inr (hf j (hsep i j hij x hx).1)
      · exact Or.inl (hf i hx)
    have hb (x : TorusSite L) (k : Fin 4) :
        ‖u' φ (x + unitSite k) - u' φ x‖ ^ 2 = ∑ i, ‖u i φ (x + unitSite k) - u i φ x‖ ^ 2 := by
      dsimp only [u']
      rw [← Finset.sum_sub_distrib]
      apply norm_sq_sum_separated
      intro i j hij
      by_cases hx : x ∈ S i
      · have hj := hsep i j hij x hx
        exact Or.inr (by rw [hs j x hj.1, hs j _ (hj.2 k), sub_self])
      · by_cases hx' : x + unitSite k ∈ S i
        · by_cases hy : x ∈ S j
          · exact ((hsep j i hij.symm x hy).2 k hx').elim
          · exact Or.inr (by rw [hs j x hy, hs j _ (hsep i j hij _ hx').1, sub_self])
        · exact Or.inl (by rw [hs i x hx, hs i _ hx', sub_self])
    have hd (x y : TorusSite L) : ‖U' x φ y‖ ^ 2 = ∑ i, ‖U i x φ y‖ ^ 2 :=
      hh x _ (fun i hi => hφ i x hi y)
    have hq (x : TorusSite L) : ‖u' φ x‖ ^ 2 = ∑ i, ‖u i φ x‖ ^ 2 :=
      hh x _ (fun i hi => hs i x hi φ)
    simp only [energyAt, hd, hb, hq, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact sum_three_comm (fun x y i => ‖U i x φ y‖ ^ 2)
    · congr 1
      · exact sum_three_comm (fun x k i => ‖u i φ (x + unitSite k) - u i φ x‖ ^ 2)
      · exact Finset.sum_comm
  have hh := energyAt_integrable hOne mass g hg hu'
  have he (i) := energyAt_integrable hOne mass g hg (hu i)
  rw [hh.2, integral_congr_ae hPoint, integral_finsetSum _ (fun i _ => (he i).1)]
  exact Finset.sum_congr rfl fun i _ => (he i).2.symm

end Phi44.Proofs.TwoGrad
