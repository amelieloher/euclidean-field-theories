module

public import SigmaModel.Proofs.Loc.History.Transition
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pointwise recursion for the normalized history marginals (L2721, L2765, L3046–L3049). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)

private theorem gibbs_continuous : Continuous (X.gibbs (n := n) β) := by
  unfold TorusChain.gibbs periodEnergy
  fun_prop

private theorem integral_pos_of_pointwise_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hf]
  have hs : Function.support f = Set.univ := Set.eq_univ_of_forall fun x => (hp x).ne'
  simp [hs]

private theorem partition_pos (hn : 0 < n) : 0 < periodPartition (X.per 0).proj n β := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X.Grp 0) n) := by unfold productUnif; infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  change 0 < ∫ q, X.gibbs β q ∂productUnif (X.Grp 0) n
  exact integral_pos_of_pointwise_pos
    ((gibbs_continuous (n := n) X β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun _ => Real.exp_pos _)

theorem density_succ (i : ℕ) (V : Config (X.Grp (i + 1)) n) :
    X.locDensity g b β (i + 1) V =
      ∫ q, X.locDensity g b β i q * X.locTransition g b i q V ∂productUnif (X.Grp i) n := by
  unfold TorusChain.locDensity
  rw [TorusChain.observed]
  change (∫ q, X.observed g b (X.gibbs β) i q * X.locTransition g b i q V
    ∂productUnif (X.Grp i) n) / periodPartition (X.per 0).proj n β = _
  simp_rw [div_mul_eq_mul_div, integral_div]

theorem density_zero (hn : 0 < n) :
    Continuous (X.locDensity (n := n) g b β 0) ∧
      (∀ q, 0 < X.locDensity (n := n) g b β 0 q) ∧
      ∫⁻ q, ENNReal.ofReal (X.locDensity g b β 0 q) ∂productUnif (X.Grp 0) n = 1 := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X.Grp 0) n) := by unfold productUnif; infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hP := partition_pos (n := n) X β hn
  have hc : Continuous (X.locDensity (n := n) g b β 0) :=
    (gibbs_continuous X β).div_const _
  have hp (q : Config (X.Grp 0) n) : 0 < X.locDensity g b β 0 q :=
    div_pos (Real.exp_pos _) hP
  have hint := hc.integrable_of_hasCompactSupport
    (μ := productUnif (X.Grp 0) n) (HasCompactSupport.of_compactSpace _)
  refine ⟨hc, hp, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun q => (hp q).le)]
  change ENNReal.ofReal ((∫ q, X.gibbs β q / periodPartition (X.per 0).proj n β
    ∂productUnif (X.Grp 0) n)) = 1
  rw [integral_div]
  change ENNReal.ofReal (periodPartition (X.per 0).proj n β / _) = 1
  rw [div_self hP.ne', ENNReal.ofReal_one]

theorem density_regularity (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i ≤ J) :
    Continuous (X.locDensity (n := n) g b β i) ∧
      ∀ q, 0 < X.locDensity (n := n) g b β i q := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction i with
  | zero =>
      obtain ⟨hc, hp, _⟩ := density_zero (n := n) X g b β (by omega)
      exact ⟨hc, hp⟩
  | succ i ih =>
      obtain ⟨hc, hp⟩ := ih (by omega)
      obtain ⟨hg, hb⟩ := hr i (by omega)
      have ht := transition_continuous (n := n) X g b hBlock A hn i hg hb
      let f (V : Config (X.Grp (i + 1)) n) (q : Config (X.Grp i) n) :=
        X.locDensity g b β i q * X.locTransition g b i q V
      have hs : Continuous (Prod.snd : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → _) :=
        continuous_snd
      have hswap : Continuous
          (Prod.swap : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → _) := continuous_swap
      have hf := (hc.comp hs).mul (ht.comp hswap)
      change Continuous (Function.uncurry f) at hf
      have hparam := continuous_parametric_integral_of_continuous
        (μ := productUnif (X.Grp i) n) hf isCompact_univ
      have heq (V : Config (X.Grp (i + 1)) n) :
          X.locDensity g b β (i + 1) V = ∫ q, f V q ∂productUnif (X.Grp i) n :=
        density_succ X g b β i V
      refine ⟨(by simpa only [← heq, Measure.restrict_univ] using hparam), fun V => ?_⟩
      rw [heq]
      have hpair : Continuous (fun q : Config (X.Grp i) n => (V, q)) :=
        continuous_const.prodMk continuous_id
      have hslice := hf.comp hpair
      change Continuous (f V) at hslice
      exact integral_pos_of_pointwise_pos
        (hslice.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun q => mul_pos (hp q) (transition_pos X g b hBlock A hn i hg hb q V))

theorem density_lintegral_succ (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (i : ℕ) (hi : i < J)
    (V : Config (X.Grp (i + 1)) n) :
    ENNReal.ofReal (X.locDensity g b β (i + 1) V) =
      ∫⁻ q, ENNReal.ofReal (X.locDensity g b β i q) *
        ENNReal.ofReal (X.locTransition g b i q V) ∂productUnif (X.Grp i) n := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure (productUnif (X.Grp i) n) := by unfold productUnif; infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨hc, hp⟩ := density_regularity (n := n) X g b β hBlock A hn hr i hi.le
  obtain ⟨hg, hb⟩ := hr i hi
  have ht := transition_continuous (n := n) X g b hBlock A hn i hg hb
  have hpair : Continuous (fun q : Config (X.Grp i) n => (q, V)) :=
    continuous_id.prodMk continuous_const
  have hprod := hc.mul (ht.comp hpair)
  change Continuous (fun q => X.locDensity g b β i q * X.locTransition g b i q V) at hprod
  have hint := hprod.integrable_of_hasCompactSupport
    (μ := productUnif (X.Grp i) n) (HasCompactSupport.of_compactSpace _)
  have hpos (q : Config (X.Grp i) n) : 0 ≤ X.locDensity g b β i q * X.locTransition g b i q V :=
    (mul_pos (hp q) (transition_pos X g b hBlock A hn i hg hb q V)).le
  rw [density_succ, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos)]
  exact lintegral_congr fun q => ENNReal.ofReal_mul (hp q).le

end SigmaModel.LocHistoryProof
