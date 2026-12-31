module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Dominated convergence for sums over expanding tori

We view a torus sum as a lattice sum over the lifted sites, extended
by zero. This applies to both the contractions of the reference
kernels and the totals in paper line 2952.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Sums over finite sets of representatives converge to the lattice
sum under an eventually uniform summable majorant. -/
public theorem criticalFlow_sum_over_lifts {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {A : ℕ → Type*} [∀ n, Fintype (A n)] (lift : ∀ n, A n → ι) (reduce : ∀ n, ι → A n)
    (hl : ∀ n, Function.LeftInverse (reduce n) (lift n))
    (hr : ∀ i, ∀ᶠ n in atTop, lift n (reduce n i) = i)
    {F : ∀ n, A n → E} {f : ι → E} (hF : ∀ i, Tendsto (fun n => F n (reduce n i)) atTop (𝓝 (f i)))
    {B : ι → ℝ} (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (hBound : ∀ᶠ n in atTop, ∀ a, ‖F n a‖ ≤ B (lift n a)) :
    Summable (fun i => ‖f i‖) ∧ Tendsto (fun n => ∑ a, F n a) atTop (𝓝 (∑' i, f i)) := by
  classical
  let G (n : ℕ) (i : ι) := if lift n (reduce n i) = i then F n (reduce n i) else 0
  have hG (i : ι) : Tendsto (fun n => G n i) atTop (𝓝 (f i)) :=
    (hF i).congr' ((hr i).mono fun n hn => (ite_eq_left hn).symm)
  have hGbound : ∀ᶠ n in atTop, ∀ i, ‖G n i‖ ≤ B i := by
    filter_upwards [hBound] with n hn i
    unfold G
    split_ifs with h
    · exact (hn (reduce n i)).trans_eq (congrArg B h)
    · rw [norm_zero]
      exact hB0 i
  have hfb (i : ι) : ‖f i‖ ≤ B i :=
    le_of_tendsto ((hG i).norm) (hGbound.mono fun n hn => hn i)
  refine ⟨hB.of_nonneg_of_le (fun _ => norm_nonneg _) hfb, ?_⟩
  have ht := tendsto_tsum_of_dominated_convergence hB hG hGbound
  refine ht.congr fun n => ?_
  have hsum : (∑' i, G n i) = ∑ i ∈ Finset.univ.image (lift n), G n i := by
    apply tsum_eq_sum
    intro i hi
    have hh : lift n (reduce n i) ≠ i := fun e => hi (Finset.mem_image.mpr
      ⟨reduce n i, Finset.mem_univ _, e⟩)
    exact ite_eq_right hh
  rw [hsum, Finset.sum_image (hl n).injective.injOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : reduce n (lift n a) = a := hl n a
  simp only [G, he, ite_true]

end Phi44.Proofs
