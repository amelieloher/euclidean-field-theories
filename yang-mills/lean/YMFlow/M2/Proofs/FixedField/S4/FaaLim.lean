module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# l.fixedfield, helper: continuity of Faà di Bruno

If `G` is `C^n` at `c(0)`, curves `c_L` (`C^n` at `0`) converge to `c` at `0` with all
their derivatives of order `≤ n` in the unit directions, then the `n`-th derivatives at `0` of `G ∘ c_L` in the
unit directions converge to that of `G ∘ c` (`faa_tendsto`): by Mathlib's `iteratedFDeriv_comp` both are the
finite sums `Σ_c D^{|c|}G(c(0))[D^{|c_j|}c(0)[…]]` (`faa_sum`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Faà di Bruno in the unit directions. -/
theorem faa_sum {G : E → ℝ} {f : (Fin n → ℝ) → E} (hf : ContDiffAt ℝ n f 0) (hG : ContDiffAt ℝ n G (f 0)) :
    iteratedFDeriv ℝ n (G ∘ f) 0 (fun i => Pi.single i 1) =
      ∑ oc : OrderedFinpartition n, iteratedFDeriv ℝ oc.length G (f 0)
        (fun j => iteratedFDeriv ℝ (oc.partSize j) f 0 (fun r => Pi.single (oc.emb j r) 1)) := by
  rw [iteratedFDeriv_comp hG hf le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun oc _ => ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  rfl

theorem partSize_le' (oc : OrderedFinpartition n) (j : Fin oc.length) : oc.partSize j ≤ n := by
  simpa using Fintype.card_le_of_injective _ (oc.emb_strictMono j).injective

/-- **Continuity of Faà di Bruno.** -/
theorem faa_tendsto {ι : Type} {l : Filter ι} {G : E → ℝ} {c : (Fin n → ℝ) → E} {cs : ι → (Fin n → ℝ) → E}
    (hG : ContDiffAt ℝ n G (c 0)) (hc : ContDiffAt ℝ n c 0)
    (hcL : ∀ᶠ L in l, ContDiffAt ℝ n (cs L) 0) (h0 : Tendsto (fun L => cs L 0) l (𝓝 (c 0)))
    (hd : ∀ k ≤ n, ∀ v : Fin k → Fin n,
      Tendsto (fun L => iteratedFDeriv ℝ k (cs L) 0 (fun i => Pi.single (v i) 1)) l
        (𝓝 (iteratedFDeriv ℝ k c 0 (fun i => Pi.single (v i) 1)))) :
    Tendsto (fun L => iteratedFDeriv ℝ n (G ∘ cs L) 0 (fun i => Pi.single i 1)) l
      (𝓝 (iteratedFDeriv ℝ n (G ∘ c) 0 (fun i => Pi.single i 1))) := by
  have hev : ∀ᶠ L in l, ContDiffAt ℝ n G (cs L 0) :=
    h0.eventually (hG.eventually fun h => ENat.coe_ne_top n (WithTop.coe_injective h))
  rw [faa_sum hc hG]
  have hL : ∀ᶠ L in l, iteratedFDeriv ℝ n (G ∘ cs L) 0 (fun i => Pi.single i 1) =
      ∑ oc : OrderedFinpartition n, iteratedFDeriv ℝ oc.length G (cs L 0)
        (fun j => iteratedFDeriv ℝ (oc.partSize j) (cs L) 0 (fun r => Pi.single (oc.emb j r) 1)) := by
    filter_upwards [hcL, hev] with L h1 h2
    exact faa_sum h1 h2
  refine Tendsto.congr' (EventuallyEq.symm hL) ?_
  refine tendsto_finsetSum _ fun oc _ => ?_
  have hM : Tendsto (fun L => iteratedFDeriv ℝ oc.length G (cs L 0)) l
      (𝓝 (iteratedFDeriv ℝ oc.length G (c 0))) :=
    (hG.continuousAt_iteratedFDeriv (by exact_mod_cast oc.length_le)).tendsto.comp h0
  have hA : Tendsto (fun L => fun j => iteratedFDeriv ℝ (oc.partSize j) (cs L) 0
      (fun r => Pi.single (oc.emb j r) 1)) l
      (𝓝 (fun j => iteratedFDeriv ℝ (oc.partSize j) c 0 (fun r => Pi.single (oc.emb j r) 1))) :=
    tendsto_pi_nhds.2 fun j => hd _ (partSize_le' oc j) _
  exact (continuous_eval.tendsto _).comp (hM.prodMk_nhds hA)

end YMFlow.M2.Proofs.FixedField.S4
