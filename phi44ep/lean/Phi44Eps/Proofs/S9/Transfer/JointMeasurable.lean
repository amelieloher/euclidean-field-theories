module

public import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.FunctionalBounds

/-!
# Values along a random path are random variables

The value `∂ⁿT_u(k)[δ_{x₁},…,δ_{x_n}]` is a measurable function of the parameter, if the length `u` and the values of the source `k` are measurable functions of the parameter (`measurable_value`): for the truncated sources it is a continuous function of the length and of
finitely many values of the source.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {T : ℝ → SourceJet} {a b : ℝ} {n₀ N n : ℕ} {ψ : ℕ → Site → ℝ}

theorem measurable_value (hT : TameFamily T a b n₀ N) (hψ : IsCutSeq ψ) (hloc : ∀ r ∈ Set.Icc a b, ∀ h, IsSource h → ∀ x : Fin n → Site, Tendsto (fun j => T r n (cutField (ψ j) h) (deltas x)) atTop (𝓝 (T r n h (deltas x))))
    (hn : 1 ≤ n) (hn' : n + 1 ≤ n₀) (hN : 4 * (n + 1) ≤ N) {S : Type} [MeasurableSpace S] {u : S → ℝ} (hu : Measurable u) (hu' : ∀ s, u s ∈ Set.Icc a b) {k : S → Field} (hk : ∀ x, Measurable fun s => k s x) (hs : ∀ s, IsSource (k s))
    (x : Fin n → Site) : Measurable fun s => T (u s) n (k s) (deltas x) := by
  refine measurable_of_tendsto_metrizable (f := fun j s => T (u s) n (cutField (ψ j) (k s)) (deltas x)) (fun j => ?_) (tendsto_pi_nhds.2 fun s => hloc _ (hu' s) _ (hs s) x)
  let Λ : Finset Site := (hψ.finite j).toFinset
  let z : S → Coord 0 Λ → ℝ := fun s c => ψ j c.2 * k s c.2
  have hz : Measurable z := Measurable.of_eval fun c => (hk _).const_mul _
  have he (s : S) : embed (z s) none = cutField (ψ j) (k s) := by
    funext y
    by_cases hy : y ∈ Λ
    · simp only [embed, hy, dite_true, z, cutField]
    · have h0 : ψ j y = 0 := by simpa [Λ] using hy
      simp only [embed, hy, dite_false, cutField, h0, zero_mul]
  have hG := good_jetFun (Λ := Λ) (l := 0) hT hn hn' hN (s := fun i => Sum.inr (x i)) fun i i' j => j.elim0
  have hc := continuousOn_iff_continuous_domRestrict.1 hG.cont
  have h1 : Measurable fun s => (⟨(u s, z s), ⟨hu' s, Set.mem_univ _⟩⟩ : (Set.Icc a b ×ˢ Set.univ : Set (ℝ × (Coord 0 Λ → ℝ)))) := (hu.prodMk hz).subtype_mk
  have h2 : (fun s => T (u s) n (cutField (ψ j) (k s)) (deltas x)) = fun s => jetFun (T (u s)) n (fun i => Sum.inr (x i)) (z s) := by
    funext s
    rw [← he]
    rfl
  rw [h2]
  exact hc.measurable.comp h1

end Phi44Eps.Proofs.Transfer
