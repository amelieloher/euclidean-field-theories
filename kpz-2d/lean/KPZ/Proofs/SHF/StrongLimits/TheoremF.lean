module

public import KPZ.Statements.SHF.StrongLimits
import KPZ.Proofs.SHF.StrongLimits.Diagonal
import KPZ.Proofs.SHF.StrongLimits.Extend
import KPZ.Proofs.SHF.StrongLimits.Theta
import KPZ.Proofs.SHF.StrongLimits.Variance

/-!
# Theorem F of the SHF paper: limits of the flow at large times are strong limits

Source: `paper-shf/sections/01-introduction.tex:302-310` (statement), `07-polymer.tex:160-178`
(proof). Assembly:

* `exists_strongLimit_rational` (`Diagonal.lean`): a subsequence and a strong limit, convergence at
  the rational lists;
* the subsequence is shifted so that `T_{φ k} > 0` for all `k`;
* `flow_tendsto_of_rational` (`Extend.lean`): convergence at all lists (Lemma 7.4, Billingsley);
* `theta_tendsto` (`Theta.lean`): the flow at times of order one;
* `size_ratio_tendsto` (`Variance.lean`): part (b), with the evaluation at `(0,0)` of the list
  `((0,t))`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF

open StrongLimitsProof

/-- **Theorem F (Limits of the flow at large times are strong limits)** (`t.lim`,
`paper-shf/sections/01-introduction.tex:302`). -/
public theorem TheoremF.proof : TheoremF.Stmt := by
  intro η Ω _ P _ Z₀ hZ T hT
  obtain ⟨φ₀, hφ₀, Ω', mΩ', P', hP', W, hW, hrat⟩ :=
    exists_strongLimit_rational η Ω P Z₀ hZ T hT
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((hT.comp hφ₀.tendsto_atTop).eventually_gt_atTop 0)
  let φ : ℕ → ℕ := fun k => φ₀ (k + K₀)
  have hφ : StrictMono φ := fun a b h => hφ₀ (Nat.add_lt_add_right h K₀)
  have hTφ : Tendsto (fun k => T (φ k)) atTop atTop :=
    (hT.comp hφ₀.tendsto_atTop).comp (tendsto_add_atTop_nat K₀)
  have hpos : ∀ k, 0 < T (φ k) := fun k => hK₀ _ (Nat.le_add_left _ _)
  have hWm : Measurable W := by
    obtain ⟨S, hS⟩ := hW
    exact hS.2.1
  have hrat' : ∀ m : ℕ, TendstoInDistribution
      (fun k ω (i : Fin m) => flowLandscape P Z₀ (T (φ k)) (ratPair i) ω) atTop
      (fun ω i => kernelSlice (W ω).1 (ratPair i)) (fun _ => P) P' := fun m =>
    ⟨fun k => (hrat m).forall_aemeasurable _, (hrat m).aemeasurable_limit,
      (hrat m).tendsto.comp (tendsto_add_atTop_nat K₀)⟩
  have hall := flow_tendsto_of_rational η hZ (fun k => T (φ k)) hTφ hWm hrat'
  refine ⟨φ, hφ, Ω', mΩ', P', hP', W, hW, fun n st =>
    ⟨hall n st, theta_tendsto η hZ (fun k => T (φ k)) hTφ hpos (hall n st)⟩, fun t ht => ?_⟩
  have h1 := (hall 1 (fun _ => ⟨(0, t), ht⟩)).continuous_comp
    (g := fun f : Fin 1 → KernelSlice => f 0 (0, 0))
    ((continuous_eval_const _).comp (continuous_apply 0))
  exact size_ratio_tendsto η hZ (fun k => T (φ k)) hTφ ht h1

end KPZ.SHF
