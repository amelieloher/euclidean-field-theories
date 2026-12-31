module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Limits of sums over tori

* `tendsto_tsum_of_l1`: dominated convergence for sums, with majorants that converge in `ℓ¹`.
* `sum_eq_tsum_cube`: a sum over the torus as a sum over its cube in `ℤ³`.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

/-- Dominated convergence for sums, with majorants `m_i → m` in `ℓ¹`. -/
theorem tendsto_tsum_of_l1 {ι β : Type*} {l : Filter ι} [l.NeBot] {f m : ι → β → ℝ} {F M : β → ℝ} (hM : Summable M) (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (F x)))
    (hm : Tendsto (fun i => ∑' x, ENNReal.ofReal |m i x - M x|) l (𝓝 0)) (hfm : ∀ᶠ i in l, ∀ x, |f i x| ≤ m i x) :
    Summable F ∧ Tendsto (fun i => ∑' x, f i x) l (𝓝 (∑' x, F x)) := by
  have hfin : ∀ᶠ i in l, ∑' x, ENNReal.ofReal |m i x - M x| < ⊤ := hm.eventually_lt_const ENNReal.zero_lt_top
  have hmx (x : β) : Tendsto (fun i => m i x) l (𝓝 (M x)) := by
    have h1 : Tendsto (fun i => ENNReal.ofReal |m i x - M x|) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => zero_le) fun i => ENNReal.le_tsum (f := fun x => ENNReal.ofReal |m i x - M x|) x
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [ENNReal.toReal_zero] at h2
    refine tendsto_iff_norm_sub_tendsto_zero.2 (h2.congr fun i => ?_)
    rw [Function.comp_apply, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  have hFM (x : β) : |F x| ≤ M x := le_of_tendsto_of_tendsto (hf x).abs (hmx x) (hfm.mono fun i h => h x)
  have hM0 (x : β) : 0 ≤ M x := (abs_nonneg _).trans (hFM x)
  refine ⟨Summable.of_norm_bounded hM hFM, ?_⟩
  -- the truncation at the level `M`
  set c : ι → β → ℝ := fun i x => max (-M x) (min (f i x) (M x)) with hc
  have hcM (i : ι) (x : β) : |c i x| ≤ M x := abs_le.2 ⟨le_max_left _ _, max_le (by linarith [hM0 x]) (min_le_right _ _)⟩
  have hcF (x : β) : Tendsto (fun i => c i x) l (𝓝 (F x)) := by
    have h := (tendsto_const_nhds (x := -M x)).max ((hf x).min (tendsto_const_nhds (x := M x)))
    rwa [min_eq_left (abs_le.1 (hFM x)).2, max_eq_right (abs_le.1 (hFM x)).1] at h
  have h1 : Tendsto (fun i => ∑' x, c i x) l (𝓝 (∑' x, F x)) := tendsto_tsum_of_dominated_convergence hM hcF (.of_forall fun i x => hcM i x)
  have hd {i : ι} (hi : ∀ x, |f i x| ≤ m i x) (x : β) : |f i x - c i x| ≤ |m i x - M x| := by
    have h2 := abs_le.1 (hi x)
    have h3 := le_abs_self (m i x - M x)
    have h4 := abs_nonneg (m i x - M x)
    simp only [hc]
    rcases le_total (f i x) (M x) with h | h
    · rw [min_eq_left h]
      rcases le_total (-M x) (f i x) with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]
        exact h4
      · rw [max_eq_left h', abs_of_nonpos (by linarith)]
        linarith
    · rw [min_eq_right h, max_eq_right (by linarith [hM0 x]), abs_of_nonneg (by linarith)]
      linarith
  have h2 : Tendsto (fun i => ∑' x, (f i x - c i x)) l (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    simp only [ENNReal.toReal_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hfm, hfin] with i hi hi'
    have hs : Summable fun x => |m i x - M x| := by
      have h := ENNReal.summable_toReal hi'.ne
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
    rw [Function.comp_apply, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hs, ENNReal.toReal_ofReal (tsum_nonneg fun _ => abs_nonneg _)]
    exact tsum_of_norm_bounded hs.hasSum fun x => hd hi x
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hfm, hfin] with i hi hi'
  have hs : Summable fun x => |m i x - M x| := by
    have h := ENNReal.summable_toReal hi'.ne
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have hsd : Summable fun x => f i x - c i x := Summable.of_norm_bounded hs fun x => hd hi x
  have hsc : Summable fun x => c i x := Summable.of_norm_bounded hM fun x => hcM i x
  rw [← hsc.tsum_add hsd]
  exact tsum_congr fun x => by ring

/-- A sum over the torus is a sum over the cube. -/
theorem hasSum_cube {N : ℕ} [NeZero N] (f : TorusSite N → ℝ) : HasSum (fun z : Site => open Classical in if InTorusCube N z then f (torusProj N z) else 0) (∑ x, f x) := by
  classical
  have hinj : Function.Injective (torusRep : TorusSite N → Site) := fun x y h => by rw [← torusProj_torusRep x, h, torusProj_torusRep]
  refine (hinj.hasSum_iff fun z hz => ite_eq_right fun h => hz ⟨torusProj N z, h⟩).1 ?_
  refine (hasSum_fintype f).congr_fun fun x => ?_
  simp only [Function.comp_apply, ite_true, torusProj_torusRep]

theorem sum_eq_tsum_cube {N : ℕ} [NeZero N] (f : TorusSite N → ℝ) : ∑ x, f x = ∑' z : Site, open Classical in if InTorusCube N z then f (torusProj N z) else 0 :=
  (hasSum_cube f).tsum_eq.symm

end Phi44Eps.Proofs.SpecificHeat
