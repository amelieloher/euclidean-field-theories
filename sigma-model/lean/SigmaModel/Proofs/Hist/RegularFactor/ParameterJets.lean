module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# Continuity of spin derivatives in a parameter

Composition of parameter-dependent Taylor coefficients and integration of a dominated
family of partial derivatives, as used in P2:L1878 and L3011.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.HistoryTrialRegular

variable {P E F G : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuity of the derivatives of a composition at parameter-dependent base points. -/
theorem continuousOn_iterated_comp {T : Set P} {a : P → E} {f : P → E → F}
    {g : P → F → G}
    (hf : ∀ θ ∈ T, ContDiffAt ℝ (⊤ : ℕ∞) (f θ) (a θ))
    (hg : ∀ θ ∈ T, ContDiffAt ℝ (⊤ : ℕ∞) (g θ) (f θ (a θ)))
    (hF : ∀ j : ℕ, ContinuousOn (fun θ => iteratedFDeriv ℝ j (f θ) (a θ)) T)
    (hG : ∀ j : ℕ, ContinuousOn (fun θ => iteratedFDeriv ℝ j (g θ) (f θ (a θ))) T)
    (j : ℕ) : ContinuousOn (fun θ => iteratedFDeriv ℝ j (g θ ∘ f θ) (a θ)) T := by
  have hc (c : OrderedFinpartition j) :
      ContinuousOn (fun θ => (ftaylorSeries ℝ (g θ) (f θ (a θ))).compAlongOrderedFinpartition
        (ftaylorSeries ℝ (f θ) (a θ)) c) T := by
    let L := c.compAlongOrderedFinpartitionL ℝ E F G
    have hinner : ContinuousOn
        (fun θ i => iteratedFDeriv ℝ (c.partSize i) (f θ) (a θ)) T :=
      continuousOn_pi.mpr fun i => hF (c.partSize i)
    refine (L.continuous_uncurry_of_multilinear.comp_continuousOn
      ((hG c.length).prodMk hinner)).congr ?_
    intro θ _
    rfl
  refine (continuousOn_finsetSum Finset.univ fun c _ => hc c).congr ?_
  intro θ hθ
  exact iteratedFDeriv_comp (hg θ hθ) (hf θ hθ) (by simp)


/-- Multiplying two families preserves continuity of their spin derivatives. -/
theorem continuousOn_iterated_mul {T : Set P} {a : P → E} {f g : P → E → ℝ}
    (hf : ∀ θ ∈ T, ContDiffAt ℝ (⊤ : ℕ∞) (f θ) (a θ))
    (hg : ∀ θ ∈ T, ContDiffAt ℝ (⊤ : ℕ∞) (g θ) (a θ))
    (hF : ∀ j : ℕ, ContinuousOn (fun θ => iteratedFDeriv ℝ j (f θ) (a θ)) T)
    (hG : ∀ j : ℕ, ContinuousOn (fun θ => iteratedFDeriv ℝ j (g θ) (a θ)) T)
    (j : ℕ) : ContinuousOn (fun θ => iteratedFDeriv ℝ j (fun x => f θ x * g θ x) (a θ)) T := by
  let M : ℝ × ℝ → ℝ := fun z => z.1 * z.2
  have hm : ContDiff ℝ (⊤ : ℕ∞) M := contDiff_fst.mul contDiff_snd
  have hp (k : ℕ) : ContinuousOn
      (fun θ => iteratedFDeriv ℝ k (fun x => (f θ x, g θ x)) (a θ)) T := by
    let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) ℝ ℝ
    exact (L.continuous.comp_continuousOn ((hF k).prodMk (hG k))).congr fun θ hθ =>
      iteratedFDeriv_prodMk (hf θ hθ) (hg θ hθ) (by simp)
  have h0 (v : P) : (f v (a v), g v (a v)) =
      iteratedFDeriv ℝ 0 (fun x => (f v x, g v x)) (a v) (fun _ => 0) :=
    by rw [iteratedFDeriv_zero_apply]
  have hpair : ContinuousOn (fun θ => (f θ (a θ), g θ (a θ))) T :=
    ((continuous_eval_const (fun _ => 0)).comp_continuousOn (hp 0)).congr (fun θ _ => h0 θ)
  exact continuousOn_iterated_comp (fun θ hθ => (hf θ hθ).prodMk (hg θ hθ))
    (fun _ _ => hm.contDiffAt) hp
    (fun k => (hm.continuous_iteratedFDeriv
      (by simp : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp_continuousOn hpair) j

/-- A locally uniform derivative envelope permits differentiation and continuity in
a second parameter on any set. -/
theorem continuousOn_iterated_integral [FirstCountableTopology P]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Set P} {U : Set E} {H : P → E → Ω → F}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) (j : ℕ) {B : ℝ}
    (hs : ∀ θ ∈ T, ∀ᵐ z ∂μ, ContDiffOn ℝ j (fun y => H θ y z) U ∧
      ∀ y ∈ U, ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun v => H θ v z) y‖ ≤ B)
    (hm : ∀ θ ∈ T, ∀ y ∈ U, AEStronglyMeasurable (H θ y) μ)
    (hc : ∀ᵐ z ∂μ, ContinuousOn (fun θ => iteratedFDeriv ℝ j (fun y => H θ y z) x) T) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ j (fun y => ∫ z, H θ y z ∂μ) x) T := by
  have hM (θ : P) (hθ : θ ∈ T) :=
    Bg.IteratedFDerivMeasurable.proof μ j U (H θ) hU (hm θ hθ)
      ((hs θ hθ).mono fun _ hz => hz.1)
  have hI (θ : P) (hθ : θ ∈ T) :=
    Bg.ParametricIntegralJet.proof μ j U (H θ) (fun _ => B) hU
      (integrable_const B) (hM θ hθ) (hs θ hθ)
  exact (MeasureTheory.continuousOn_of_dominated (fun θ hθ => hM θ hθ x hx j le_rfl)
    (fun θ hθ => (hs θ hθ).mono fun _ hz => hz.2 x hx j le_rfl)
    (integrable_const B) hc).congr (fun θ hθ => ((hI θ hθ).2 x hx).1 j le_rfl |>.2)


/-- Joint continuity of the partial derivatives supplies a uniform envelope on
a compact integration fibre and on a compact parameter set. -/
theorem continuousOn_compact_integral_jet [FirstCountableTopology P]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Set P} {U : Set E} {H : P → E → Ω → F}
    (hT : IsCompact T) (hU : IsOpen U)
    (hs : ∀ θ ∈ T, ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => H θ y z) U)
    (hc : ∀ k : ℕ, ContinuousOn
      (fun p : P × (E × Ω) => iteratedFDeriv ℝ k (fun y => H p.1 y p.2.2) p.2.1)
      (T ×ˢ (U ×ˢ univ))) (j : ℕ) (x : E) (hx : x ∈ U) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ j (fun y => ∫ z, H θ y z ∂μ) x) T := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hball : Metric.ball x ε ⊆ U := Metric.ball_subset_closedBall.trans hεU
  have hK := hT.prod ((isCompact_closedBall x ε).prod (isCompact_univ (X := Ω)))
  have hsub : T ×ˢ (Metric.closedBall x ε ×ˢ (univ : Set Ω)) ⊆ T ×ˢ (U ×ˢ univ) :=
    Set.prod_mono Subset.rfl (Set.prod_mono hεU Subset.rfl)
  choose C hC using fun k : ℕ => hK.exists_bound_of_continuousOn ((hc k).mono hsub)
  let B : ℝ := ∑ k ∈ Finset.range (j + 1), max 0 (C k)
  have hBound (θ : P) (hθ : θ ∈ T) (y : E) (hy : y ∈ Metric.ball x ε)
      (z : Ω) (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k (fun v => H θ v z) y‖ ≤ B := by
    exact (hC k (θ, y, z) ⟨hθ, Metric.ball_subset_closedBall hy, mem_univ z⟩).trans
      ((le_max_right _ _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (C i))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))
  apply continuousOn_iterated_integral Metric.isOpen_ball (Metric.mem_ball_self hε) j
    (B := B)
  · exact fun θ hθ => ae_of_all _ fun z => ⟨((hs θ hθ z).mono hball).of_le (by simp),
      fun y hy k hk => hBound θ hθ y hy z k hk⟩
  · intro θ hθ y hy
    have h := (hc 0).comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)).continuousOn
      (fun z (_ : z ∈ univ) => ⟨hθ, hball hy, mem_univ z⟩)
    have he := (continuous_eval_const (fun _ => 0)).comp (continuousOn_univ.mp h)
    have hEq : ((fun (f : E [×0]→L[ℝ] F) => f (fun _ => 0)) ∘
        (fun p : P × (E × Ω) => iteratedFDeriv ℝ 0 (fun v => H p.1 v p.2.2) p.2.1) ∘
        (fun z => (θ, y, z))) = H θ y := by
      funext z
      change iteratedFDeriv ℝ 0 (fun v : E => H θ v z) y (fun _ => 0) = H θ y z
      rw [iteratedFDeriv_zero_apply]
    rw [← hEq]
    exact he.aestronglyMeasurable
  · exact ae_of_all _ fun z => (hc j).comp
      (continuous_id.prodMk (continuous_const (y := (x, z)))).continuousOn
      (fun θ hθ => ⟨hθ, hx, mem_univ z⟩)

end SigmaModel.HistoryTrialRegular
