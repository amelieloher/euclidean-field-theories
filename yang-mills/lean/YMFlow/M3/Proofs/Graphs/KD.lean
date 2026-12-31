module

public import YMFlow.Lib.Ward.RM1
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.M3.Proofs.Graphs.Cov2

/-!
# x.graphs, stage 4i: `𝒦𝒟 = 0`

The action at the fixed coarse field is invariant under the gauge transformations equal to `1` on `bℤ⁴` (`ActOk` of the two parts of
the action, `actOk_one` and `FRA.actOk`) and stationary at `U^{(t/b²)}`; hence `mK_mD`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The entries of `𝒟` at an internal point. -/
theorem mD_int (H : HaarChart N) {b : ℕ} (k : FLab N) {φ : GLab N} (hφ : ¬ InCoarseZ b φ.1) :
    (mD b X).m k φ = tT (vD0 (vL (fineX b X)) k φ) := by
  have h1 := dV_one (fineX b X) ![] k φ
  have e : vDl (vL (fineX b X)) (List.ofFn (![] : Fin 0 → FLab N)) k φ = vD0 (vL (fineX b X)) k φ :=
    funext fun t => (gaugeV_one H (fineX b X)).dD0 k φ t
  rw [e] at h1
  rw [← h1]
  refine T3.ext fun n => ?_
  show (fineD b X) n k.1 φ.1 k.2 φ.2 = _
  rw [fineD, if_neg hφ]
  rfl

/-- The identity of invariance at order one, for small `t`. -/
theorem inv_one (H : HaarChart N) (hX : ‖X‖ = 1) : ∃ τ, CpTau K X τ ∧ ∀ (i : FLab N) (φ : GLab N), ¬ InCoarseZ K.b φ.1 →
    ∀ᶠ t in 𝓝 (0 : ℝ), ∑ k ∈ YMFlow.Lib.Misc.sL φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      PhJ K X W0 τ [jl i, jl k] t * vD0 (vL (fineX K.b X)) k φ t = 0 := by
  obtain ⟨t₀, ht₀, him⟩ := YMFlow.Lib.Torus.part_one K
  obtain ⟨τ, hτ⟩ := cpTau_exists K X ht₀ (him X hX)
  have a1 := actOk_one W0.toLocalTerms (fineX K.b X) (Eventually.of_forall fun t e Y =>
    YMFlow.Lib.Torus.part_two W0 (fineX K.b X) t e Y)
  have g1 := gaugeV_one H (fineX K.b X)
  have g2 := gaugeV_joint H K.b X
  have a2 := (fra_cp K X hτ).actOk g2
  refine ⟨τ, hτ, fun i φ hφ => ?_⟩
  have hc : ¬ CoP K.b φ.1 := fun h => hφ fun j => ⟨_, (congrFun h j).symm⟩
  have hsJ : sJ K.b φ.1 = (YMFlow.Lib.Misc.sL φ.1).disjSum ∅ := by rw [sJ, if_neg hc]
  have z1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k ∈ YMFlow.Lib.Misc.sL φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      PhL W0.toLocalTerms (fineX K.b X) [k] t = 0 := (Finset.eventually_all _).2 fun k _ => a1.st k
  have z2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k ∈ YMFlow.Lib.Misc.sL φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      PhF (cpT K X) τ [jl k] t = 0 := (Finset.eventually_all _).2 fun k _ => a2.st (jl k)
  filter_upwards [z1, z2] with t h1 h2
  have s1 := a1.s1 g1 φ i t
  have s2 := a2.s1 g2 φ (jl i) t
  rw [hsJ, Finset.sum_product, Finset.sum_disjSum, Finset.sum_empty, add_zero, ← Finset.sum_product'] at s2
  have e : ∀ k ∈ YMFlow.Lib.Misc.sL φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      PhJ K X W0 τ [jl i, jl k] t * vD0 (vL (fineX K.b X)) k φ t =
        (PhL W0.toLocalTerms (fineX K.b X) [i, k] t * vD0 (vL (fineX K.b X)) k φ t +
          PhL W0.toLocalTerms (fineX K.b X) [k] t * vD1 (vL (fineX K.b X)) i k φ t) +
        (PhF (cpT K X) τ [jl i, jl k] t * vD0 (vJ K.b X) (jl k) φ t +
          PhF (cpT K X) τ [jl k] t * vD1 (vJ K.b X) (jl i) (jl k) φ t) := fun k hk => by
    have e1 : PhJ K X W0 τ [jl i, jl k] t = PhL W0.toLocalTerms (fineX K.b X) [i, k] t + PhF (cpT K X) τ [jl i, jl k] t := by
      unfold PhJ emb
      rw [if_pos (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> rfl)]
      rfl
    rw [e1, h1 k hk, h2 k hk, zero_mul, zero_mul, add_zero, add_zero, add_mul]
    rfl
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, s1, zero_add]
  exact s2

/-- **`𝒦𝒟 = 0`** on the fine lattice at the fixed coarse field. -/
theorem mK_mD (H : HaarChart N) (hX : ‖X‖ = 1) : mK K W0 X ≫ mD K.b X = 0 := hom_ext (funext fun i => funext fun φ => by
  show ∑' k, eK K W0 X i k * (mD K.b X).m k φ = 0
  by_cases hφ : InCoarseZ K.b φ.1
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    have : (mD K.b X).m k φ = 0 := T3.ext fun n => by
      show (fineD K.b X) n k.1 φ.1 k.2 φ.2 = _
      rw [fineD, if_pos hφ]; rfl
    rw [this, mul_zero]
  · obtain ⟨τ, hτ, h⟩ := inv_one K W0 X H hX
    have hoff : ∀ k ∉ YMFlow.Lib.Misc.sL φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), eK K W0 X i k * (mD K.b X).m k φ = 0 := fun k hk => by
      have e0 : vD0 (vL (fineX K.b X)) k φ = fun _ => 0 := funext fun t => by
        rw [vD0, (gaugeV_one H (fineX K.b X)).off _ _ t fun q => hk (Finset.mem_product.2 ⟨q, Finset.mem_univ _⟩), inner_zero_right]
      rw [mD_int X H k hφ, e0, tT_const, zero_smul, mul_zero]
    rw [tsum_eq_sum hoff]
    have hcd : ∀ k, ContDiffAt ℝ 2 (PhJ K X W0 τ [jl i, jl k]) 0 := fun k =>
      (emb_cd W0.toLocalTerms (fineX K.b X) ![jl i, jl k]).add ((fra_cp K X hτ).cd (jl i) [jl k])
    have hcD : ∀ k, ContDiffAt ℝ 2 (vD0 (vL (fineX K.b X)) k φ) 0 := fun k => (gaugeT_one H (fineX K.b X)).c0 k φ
    have e1 : ∀ k, eK K W0 X i k = tT (PhJ K X W0 τ [jl i, jl k]) := fun k => by
      unfold eK
      rw [fine_joint]
      have e2 := phiV_joint K X W0 hτ (m := 2) (by norm_num) fun r => jl ((![i, k] : Fin 2 → FLab N) r)
      refine e2.trans (congrArg (fun l => tT (PhJ K X W0 τ l)) ?_)
      simp [List.ofFn_succ]
    refine (Finset.sum_congr rfl fun k _ => (congrArg₂ (· * ·) (e1 k) (mD_int X H k hφ)).trans (tT_mul (hcd k) (hcD k)).symm).trans ?_
    rw [← tT_sum _ _ fun k => (hcd k).mul (hcD k), tT_congr (h i φ hφ), tT_const, zero_smul])

end YMFlow.M3.Proofs.Graphs
