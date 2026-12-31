module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuity of compactly supported smooth Schwartz families

All spatial derivatives of a jointly smooth family vary continuously.
Common compact spatial support turns this into continuity in every
Schwartz seminorm.
-/

open Filter Set Topology
open scoped SchwartzMap ContDiff

namespace Phi44.Proofs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint continuity of the spatial derivatives of a smooth family.
The spatial slice is a translation followed by the linear inclusion. -/
public theorem ou_spatial_jet_continuous (f : ℝ × E → F) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Continuous (fun z : ℝ × E => iteratedFDeriv ℝ n (fun x => f (z.1, x)) z.2) := by
  let L : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin n => L)
  have he (z : ℝ × E) :
      iteratedFDeriv ℝ n (fun x => f (z.1, x)) z.2 =
        C (iteratedFDeriv ℝ n f z) := by
    let a : ℝ × E := (z.1, 0)
    let g : ℝ × E → F := fun w => f (a + w)
    have hc : ContDiff ℝ ∞ (fun _ : ℝ × E => a) := contDiff_const
    have hg : ContDiff ℝ ∞ g := hf.comp (hc.add contDiff_id)
    have h := L.iteratedFDeriv_comp_right hg z.2 (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    change _ = _
    have hl : (fun x => f (z.1, x)) = g ∘ L := by
      funext x
      simp [g, a, L]
    rw [hl, h]
    change (iteratedFDeriv ℝ n (fun w => f (a + w)) (L z.2)).compContinuousLinearMap _ = _
    rw [iteratedFDeriv_comp_add_left]
    have hz : a + L z.2 = z := by simp [a, L]
    rw [hz]
    rfl
  simp_rw [he]
  exact C.continuous.comp (hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))

/-- A jointly smooth family of Schwartz functions with common compact
spatial support is continuous in the Schwartz topology. -/
public theorem ou_compact_schwartz_family_continuous (v : ℝ → 𝓢(E, F))
    (hv : ContDiff ℝ ∞ (fun z : ℝ × E => v z.1 z.2))
    (S : Set E) (hS : IsCompact S) (hzero : ∀ t x, x ∉ S → v t x = 0) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro t
  refine ((schwartz_withSeminorms ℝ E F).tendsto_nhds v (v t)).mpr ?_
  rintro ⟨k, n⟩ ε hε
  let J := fun z : ℝ × E => ‖z.2‖ ^ k • iteratedFDeriv ℝ n (v z.1) z.2
  have hJ : Continuous J := (continuous_norm.comp continuous_snd |>.pow k).smul
    (ou_spatial_jet_continuous _ hv n)
  let A := Icc (t - 1) (t + 1) ×ˢ S
  have hA : IsCompact A := isCompact_Icc.prod hS
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hA.uniformContinuousOn_of_continuous hJ.continuousOn) (ε / 2) (half_pos hε)
  have ht : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hT : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [Metric.ball_mem_nhds t hδ, hT] with u hu huT
  change SchwartzMap.seminorm ℝ k n (v u - v t) < ε
  refine ((v u - v t).seminorm_le_bound ℝ k n (half_pos hε).le fun x => ?_).trans_lt (half_lt_self hε)
  have hh (s : ℝ) : ContDiff ℝ ∞ (v s : E → F) := (v s).smooth ⊤
  have hSub : (⇑(v u - v t) : E → F) = (v u : E → F) - (v t : E → F) := rfl
  have hN : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [hSub, iteratedFDeriv_sub_apply ((hh u).of_le hN).contDiffAt ((hh t).of_le hN).contDiffAt]
  by_cases hx : x ∈ S
  · have hdist : dist (u, x) (t, x) < δ := by rwa [dist_prod_same_right]
    have hd := (hmod (u, x) ⟨huT, hx⟩ (t, x) ⟨ht, hx⟩ hdist).le
    rw [dist_eq_norm] at hd
    change ‖‖x‖ ^ k • iteratedFDeriv ℝ n (v u) x -
      ‖x‖ ^ k • iteratedFDeriv ℝ n (v t) x‖ ≤ ε / 2 at hd
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hd
  · have he (s : ℝ) : iteratedFDeriv ℝ n (v s) x = 0 := by
      have hh : (v s : E → F) =ᶠ[𝓝 x] (0 : E → F) :=
        Filter.Eventually.mono (hS.isClosed.isOpen_compl.mem_nhds hx) (hzero s)
      simpa only [Pi.zero_def, iteratedFDeriv_fun_zero] using
        Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hh n)
    rw [he u, he t, sub_self, norm_zero, mul_zero]
    positivity

end Phi44.Proofs
