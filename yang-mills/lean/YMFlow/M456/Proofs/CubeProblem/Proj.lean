module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import YMFlow.M456.Proofs.CubeProblem.Form

/-!
# x.cubeproblem: the orthogonal projection onto `𝔡_R` (13:119-121)

"The two conditions which define~$\fd_R$ are closed in~$L^2$, so $\fd_R$ is a closed subspace" (13:119):
the classes of the triples `(𝖷, ∂*𝖷, d𝖷)` with `𝖷` vanishing outside `S` and depending only on the links
of `S` form a closed subspace `Wsub μ S` of `L²(μ; ℝ^J)`. A limit has a representative with both
properties everywhere: the pointwise limit, on the links of `S`, of an almost everywhere convergent
subsequence. The energy form is coercive on it (x.hsform, library `coercive_S`), so by the Lax–Milgram
theorem the functional `⟨𝖷_F, ·⟩_𝓗` is represented on `𝔡_R` by an element `𝖷_{F,R}` (13:121).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `𝖷` vanishes outside `S` and depends only on the links of `S` (13:117). -/
def OnS (S : Set ι) (X : (ι → SU N) → (ι → Lie N)) : Prop :=
  (∀ U e, e ∉ S → X U e = 0) ∧ ∀ U U' : ι → SU N, (∀ e ∈ S, U e = U' e) → X U = X U'

omit [Fintype ι] [DecidableEq ι] in
theorem OnS.add {S : Set ι} {X X' : (ι → SU N) → (ι → Lie N)} (h : OnS S X) (h' : OnS S X') :
    OnS S (X + X') :=
  ⟨fun U e he => by simp [h.1 U e he, h'.1 U e he],
    fun U U' hU => by simp only [Pi.add_apply, h.2 U U' hU, h'.2 U U' hU]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem OnS.smul {S : Set ι} {X : (ι → SU N) → (ι → Lie N)} (r : ℝ) (h : OnS S X) :
    OnS S (r • X) :=
  ⟨fun U e he => by simp [h.1 U e he], fun U U' hU => by simp only [Pi.smul_apply, h.2 U U' hU]⟩

/-- The classes of the triples of the fields of `𝔡_S`. -/
def Wset (μ : Measure (ι → SU N)) (S : Set ι) : Set (Lp (Fx ι N) 2 μ) :=
  {u | ∃ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → HS.TwoForm ι N),
    Measurable X ∧ HS.IsDivergence μ X g ∧ HS.IsExtDeriv X G ∧ MemLp G 2 μ ∧ OnS S X ∧
      (u : (ι → SU N) → Fx ι N) =ᵐ[μ] emb X g G}

/-- The subspace of the triples of the fields of `𝔡_S`. -/
def Wsub (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] (S : Set ι) :
    Submodule ℝ (Lp (Fx ι N) 2 μ) where
  carrier := Wset μ S
  add_mem' := by
    rintro u v ⟨X, g, G, hm, hd, he, hG, hS, hu⟩ ⟨X', g', G', hm', hd', he', hG', hS', hv⟩
    exact ⟨X + X', g + g', G + G', hm.add hm', YMFlow.Lib.Taylor.isDiv_add hd hd',
      YMFlow.Lib.Taylor.isExt_add he he', hG.add hG', hS.add hS', ae_emb_add hu hv⟩
  zero_mem' := by
    refine ⟨0, 0, 0, measurable_const, YMFlow.Lib.Taylor.isDiv_zero μ, YMFlow.Lib.Taylor.isExt_zero,
      MemLp.zero, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero (Fx ι N) 2 μ] with U h
    rw [h, emb_zero]
    rfl
  smul_mem' := by
    rintro r u ⟨X, g, G, hm, hd, he, hG, hS, hu⟩
    exact ⟨r • X, r • g, r • G, hm.const_smul r, YMFlow.Lib.Taylor.isDiv_smul r hd,
      YMFlow.Lib.Taylor.isExt_smul r he, hG.const_smul r, hS.smul r, ae_emb_smul r hu⟩

omit [DecidableEq ι] in
theorem emb_congr {X X' : (ι → SU N) → (ι → Lie N)} {μ : Measure (ι → SU N)} (g : (ι → SU N) → ℝ)
    (G : (ι → SU N) → HS.TwoForm ι N) (h : X =ᵐ[μ] X') : emb X g G =ᵐ[μ] emb X' g G := by
  filter_upwards [h] with U hU
  unfold emb
  rw [hU]

/-- The divergence does not see null sets. -/
theorem isDivergence_congr {μ : Measure (ι → SU N)} {X X' : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} (h : HS.IsDivergence μ X g) (he : X =ᵐ[μ] X') : HS.IsDivergence μ X' g := by
  refine ⟨h.1.ae_eq he, h.2.1, fun F hF => ?_⟩
  rw [← h.2.2 F hF]
  refine integral_congr_ae ?_
  filter_upwards [he] with U hU
  rw [hU]

/-- The exterior derivative does not see Haar null sets. -/
theorem isExtDeriv_congr {X X' : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}
    (h : HS.IsExtDeriv X G) (he : X =ᵐ[HS.haar ι N] X') : HS.IsExtDeriv X' G := by
  refine ⟨h.1.congr he, h.2.1, fun φ hφ a b => ?_⟩
  rw [h.2.2 φ hφ a b]
  refine integral_congr_ae ?_
  filter_upwards [he] with U hU
  rw [hU]

omit [DecidableEq ι] in
/-- An almost everywhere limit of fields of `OnS` agrees almost everywhere with a measurable field
of `OnS`. -/
theorem exists_onS_limit {μ : Measure (ι → SU N)} {S : Set ι} {Xs : ℕ → (ι → SU N) → (ι → Lie N)}
    {X₀ : (ι → SU N) → (ι → Lie N)} (hm : ∀ n, Measurable (Xs n)) (hS : ∀ n, OnS S (Xs n))
    (hlim : ∀ᵐ U ∂μ, Tendsto (fun n => Xs n U) atTop (𝓝 (X₀ U))) :
    ∃ X', Measurable X' ∧ OnS S X' ∧ X' =ᵐ[μ] X₀ := by
  classical
  let X' : (ι → SU N) → (ι → Lie N) := fun U e =>
    if e ∈ S then limUnder atTop (fun n => Xs n U) e else 0
  refine ⟨X', ?_, ⟨fun U e he => ?_, fun U U' hU => ?_⟩, ?_⟩
  · refine measurable_pi_lambda _ fun e => ?_
    by_cases he : e ∈ S
    · simp only [X', he, if_true]
      exact (measurable_pi_apply e).comp
        (StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
    · simp only [X', he, if_false]
      exact measurable_const
  · simp only [X', he, if_false]
  · have hc : (fun n => Xs n U) = fun n => Xs n U' := funext fun n => (hS n).2 U U' hU
    funext e
    simp only [X', hc]
  · filter_upwards [hlim] with U hU
    funext e
    by_cases he : e ∈ S
    · simp only [X', he, if_true, hU.limUnder_eq]
    · simp only [X', he, if_false]
      have h1 : Tendsto (fun n => Xs n U e) atTop (𝓝 (X₀ U e)) :=
        ((continuous_apply e).tendsto _).comp hU
      have h0 : (fun n => Xs n U e) = fun _ => 0 := funext fun n => (hS n).1 U e he
      rw [h0] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1

/-- `𝔡_S` is closed (13:119). -/
theorem isClosed_Wset {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) (S : Set ι) :
    IsClosed (Wset μ S) := by
  haveI := hμ.1
  obtain ⟨d⟩ := IsLaw.data hμ
  refine isSeqClosed_iff_isClosed.1 fun us u hus hlim => ?_
  choose Xs gs Gs hm hd he hG hS hu using hus
  have hSset : u ∈ Sset μ := (isClosed_Sset hμ).mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨Xs n, gs n, Gs n, hm n, hd n, he n, hG n, hu n⟩)
  obtain ⟨X₀, g, G, hm₀, hd₀, he₀, hG₀, hu₀⟩ := hSset
  have hconv : Tendsto (fun n => eLpNorm (⇑(us n) - ⇑u) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim
  have cX : Tendsto (fun n => eLpNorm (Xs n - X₀) 2 μ) atTop (𝓝 0) :=
    tendsto_of_le_eLpNorm (fun n => by
      filter_upwards [hu n, hu₀] with U h1 h2
      have h3 := norm_X_le (Xs n - X₀) (gs n - g) (Gs n - G) U
      rwa [← emb_sub, ← h1, ← h2] at h3) hconv
  have hti : TendstoInMeasure μ Xs atTop X₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hm n).aestronglyMeasurable)
      hm₀.aestronglyMeasurable cX
  obtain ⟨ns, -, hns⟩ := hti.exists_seq_tendsto_ae
  obtain ⟨X', hm', hS', hae⟩ := exists_onS_limit (fun k => hm (ns k)) (fun k => hS (ns k)) hns
  exact ⟨X', g, G, hm', isDivergence_congr hd₀ hae.symm, isExtDeriv_congr he₀ (d.ac' hae.symm), hG₀,
    hS', hu₀.trans (emb_congr g G hae.symm)⟩

/-- The Lax–Milgram step: the projection of `u₀` onto `Wsub μ S` for the energy form. -/
theorem exists_proj {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) (S : Set ι)
    (u₀ : Lp (Fx ι N) 2 μ) :
    ∃ w ∈ (haveI := hμ.1; Wsub μ S), ∀ z ∈ (haveI := hμ.1; Wsub μ S), Bfull μ (u₀ - w) z = 0 := by
  haveI := hμ.1
  haveI : CompleteSpace (Wsub μ S) := (isClosed_Wset hμ S).completeSpace_coe
  let B : Wsub μ S →L[ℝ] Wsub μ S →L[ℝ] ℝ :=
    (Bfull μ).bilinearComp (Wsub μ S).subtypeL (Wsub μ S).subtypeL
  have hB : IsCoercive B := by
    obtain ⟨C, hC, h⟩ := coercive_S hμ
    refine ⟨C, hC, fun w => ?_⟩
    have hw : (w : Lp (Fx ι N) 2 μ) ∈ Ssub μ := by
      obtain ⟨X, g, G, hm, hd, he, hG, -, hu⟩ := w.2
      exact ⟨X, g, G, hm, hd, he, hG, hu⟩
    exact h ⟨w, hw⟩
  let ℓ : StrongDual ℝ (Wsub μ S) := (Bfull μ u₀).comp (Wsub μ S).subtypeL
  let w := hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ (Wsub μ S)).symm ℓ)
  refine ⟨w, w.2, fun z hz => ?_⟩
  have h1 := hB.continuousLinearEquivOfBilin_apply w ⟨z, hz⟩
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at h1
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, sub_eq_zero]
  exact h1

end YMFlow.M456.Proofs.CubeProblem
