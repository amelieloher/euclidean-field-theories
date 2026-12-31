module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # A comparison for uniform good placements with a negligible exceptional set -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

/-- A tested sum over good placements is squeezed between the common value
on the safe placements and that value plus the contribution allowed by the
uniform test bound on the other placements. -/
public theorem test_sum_comparison {X : Type} [Fintype X] (good safe : X → Prop)
    (hsub : ∀ x, safe x → good x) (F : X → ℝ≥0∞) (c D T C : ℝ≥0∞)
    (hgood : ∀ x, good x → F x ≤ D * C) (hsafe : ∀ x, safe x → F x = D * T) :
    by
      classical
      let S := Finset.univ.filter safe
      let G := Finset.univ.filter good
      exact c * D * (S.card : ℝ≥0∞) * T ≤ c * ∑ x ∈ G, F x ∧
        c * ∑ x ∈ G, F x ≤ c * D * (S.card : ℝ≥0∞) * T +
          c * D * ((G.card - S.card : ℕ) : ℝ≥0∞) * C := by
  classical
  let S := Finset.univ.filter safe
  let G := Finset.univ.filter good
  have hSG : S ⊆ G := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub x (Finset.mem_filter.mp hx).2⟩
  have hS : c * ∑ x ∈ S, F x = c * D * (S.card : ℝ≥0∞) * T := by
    rw [Finset.sum_congr rfl fun x hx => hsafe x (Finset.mem_filter.mp hx).2,
      Finset.sum_const, nsmul_eq_mul]
    ac_rfl
  change _ ≤ c * ∑ x ∈ G, F x ∧ c * ∑ x ∈ G, F x ≤ _
  constructor
  · rw [← hS]
    gcongr
  · have hD : c * ∑ x ∈ G \ S, F x ≤ c * D * ((G.card - S.card : ℕ) : ℝ≥0∞) * C := by
      calc
        _ ≤ c * ∑ _x ∈ G \ S, D * C := by
          gcongr with x hx
          exact hgood x (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hSG]
          ac_rfl
    rw [← Finset.sum_sdiff hSG (f := F), mul_add, add_comm, hS]
    gcongr

/-- Rewrite the safe-placement contribution as a proportion of the full
good mass. -/
public theorem safe_proportion {G S : ℕ} (hG : 0 < G) (L : ℝ≥0∞) :
    L * (S : ℝ≥0∞) = (L * (G : ℝ≥0∞)) * ((S : ℝ≥0∞) / G) ∧
    L * ((G - S : ℕ) : ℝ≥0∞) = (L * (G : ℝ≥0∞)) * (1 - (S : ℝ≥0∞) / G) := by
  have h₀ : (G : ℝ≥0∞) ≠ 0 := by exact_mod_cast hG.ne'
  have hfin : (G : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have he (a : ℝ≥0∞) : L * a = (L * (G : ℝ≥0∞)) * (a / G) := by
    rw [mul_assoc, mul_comm (G : ℝ≥0∞), ENNReal.div_mul_cancel h₀ hfin]
  refine ⟨he _, ?_⟩
  rw [he _, ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => h₀), ENNReal.div_self h₀ hfin]

/-- A negligible exceptional proportion does not change the limit of the
tested masses. -/
public theorem tendsto_tested_squeeze {ι : Type} {l : Filter ι}
    {M R T E : ι → ℝ≥0∞} {m t C : ℝ≥0∞}
    (hm : Tendsto M l (𝓝 m)) (hm' : m < ⊤)
    (hr : Tendsto R l (𝓝 1)) (ht : Tendsto T l (𝓝 t)) (ht' : t < ⊤)
    (hC : C < ⊤)
    (hlo : ∀ᶠ i in l, M i * R i * T i ≤ E i)
    (hhi : ∀ᶠ i in l, E i ≤ M i * R i * T i + M i * (1 - R i) * C) :
    Tendsto E l (𝓝 (m * t)) := by
  have hmr := ENNReal.Tendsto.mul hm (Or.inr ENNReal.one_ne_top) hr (Or.inr hm'.ne)
  rw [mul_one] at hmr
  have hmt := ENNReal.Tendsto.mul hmr (Or.inr ht'.ne) ht (Or.inr hm'.ne)
  have hz : Tendsto (fun i => 1 - R i) l (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hr (Or.inl ENNReal.one_ne_top)
  have herror := ENNReal.Tendsto.mul
    (ENNReal.Tendsto.mul hm (Or.inr ENNReal.zero_ne_top) hz (Or.inr hm'.ne))
    (Or.inr hC.ne) (tendsto_const_nhds (x := C)) (Or.inr (by simp))
  simp only [mul_zero, zero_mul] at herror
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmt _ hlo hhi
  simpa only [add_zero] using hmt.add herror

end Phi44.Proofs.GPPS.Switch
