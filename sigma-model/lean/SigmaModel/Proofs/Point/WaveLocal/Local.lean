module

public import SigmaModel.Proofs.Point.WaveLocal.GibbsAE
public import SigmaModel.Proofs.Point.WaveLocal.CountingSlice
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality
public import SigmaModel.Proofs.Bg.Oper.Wave.Group
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Statements.Point.Wave

/-! # RangeWaveLocal (L7407, L7421)
The regional wave has finite-patch representatives by conditional orbit identification. -/

public section

open MeasureTheory

namespace SigmaModel

namespace WaveLocal

open Bg FormCalc

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)}

local notation "Ω" => Config (Site t w) n

private def FibreOrbit (I : Finset (Site t w)) (F : Config I n → ℂ)
    (z : RangeState μ) (s : ℝ) (η : Ω) (ν : Measure (Config I n)) : Prop :=
  ∃ fI : FunL2 ν, fI =ᵐ[ν] F ∧
    ∀ WI, IsWaveGroup (gradGraph ν) WI →
      let zI := WI s (WithLp.toLp 2 (fI, 0))
      (zI.fst =ᵐ[ν] fun q => z.fst (glue I q η)) ∧
      (zI.snd =ᵐ[ν.prod Measure.count] fun a =>
        z.snd (glue I a.1 η, (a.2 : Site t w)))

private theorem restrict_glue (I : Finset (Site t w)) (q : Config I n) (η : Ω) :
    I.restrict (glue I q η) = q := by
  funext x
  exact glue_of_mem q η x.property

private theorem orbit_ae [IsProbabilityMeasure μ] (hc : RangeConditionalWave.Stmt)
    (hn : 3 ≤ n) (hμ : IsGibbsLaw β μ) (I : Finset (Site t w))
    (W : ℝ → RangeState μ →L[ℂ] RangeState μ)
    (hW : IsWaveGroup (partialGraph μ (I : Set _)) W)
    (f : FunL2 μ) (F : Config I n → ℂ) (hF : f =ᵐ[μ] fun q => F (I.restrict q))
    (s : ℝ) :
    ∀ᵐ η ∂μ, FibreOrbit I F (W s (WithLp.toLp 2 (f, 0))) s η (condLaw β I η) := by
  have hf := gibbs_ae_resample (by omega : 0 < n) I (hμ.2 I) hF
  filter_upwards [hc n t w hn β μ hμ I W hW f s, hf] with η hη hfη
  obtain ⟨fI, hI, hWI⟩ := hη
  refine ⟨fI, hI.trans ?_, hWI⟩
  filter_upwards [hfη] with q hq
  simpa only [restrict_glue] using hq

private theorem fibre_compare (hn : 3 ≤ n) (hβ : 0 < β) (I : Finset (Site t w))
    (F : Config I n → ℂ) (z : RangeState μ) (s : ℝ) (η η' : Ω)
    (hν : condLaw β I η' = condLaw β I η)
    (h : FibreOrbit I F z s η (condLaw β I η))
    (h' : FibreOrbit I F z s η' (condLaw β I η')) :
    (∀ᵐ q ∂condLaw β I η, z.fst (glue I q η) = z.fst (glue I q η')) ∧
      ∀ x : I, ∀ᵐ q ∂condLaw β I η,
        z.snd (glue I q η, (x : Site t w)) = z.snd (glue I q η', (x : Site t w)) := by
  rw [hν] at h'
  obtain ⟨f, hf, hW⟩ := h
  obtain ⟨f', hf', hW'⟩ := h'
  have he : f = f' := Lp.ext (hf.trans hf'.symm)
  subst f'
  let ν := condLaw β I η
  have hG : Spectrum.IsClosedGraph (gradGraph ν) :=
    ((ModelClosable.proof.1 n hn β hβ).2 t w I η)
  obtain ⟨W, h0, hadd, hiso, hcont, hd⟩ :=
    SpectrumWaveGroup.proof (FunL2 ν) (FormL2 ν) (gradGraph ν) hG
  have hgroup : IsWaveGroup (gradGraph ν) W := ⟨h0, hadd, hiso, hcont, hd⟩
  obtain ⟨ha, hb⟩ := hW W hgroup
  obtain ⟨ha', hb'⟩ := hW' W hgroup
  refine ⟨ha.symm.trans ha', fun x => ?_⟩
  have hform := Measure.ae_ae_of_ae_prod (hb.symm.trans hb')
  filter_upwards [hform] with q hq
  exact Measure.ae_count_iff.mp hq x

private theorem patch_glue (I J : Finset (Site t w)) (hIJ : I ⊆ J)
    (ξ η : Ω) (q : Config I n) :
    glue J (J.restrict (glue I q η)) ξ = glue I q (glue J (J.restrict η) ξ) := by
  funext x
  by_cases hx : x ∈ I
  · simp [glue, hx, hIJ hx, Finset.restrict]
  · by_cases hxJ : x ∈ J <;> simp [glue, hx, hxJ, Finset.restrict]

private theorem patch_local (hn : 3 ≤ n) (hβ : 0 < β) [IsProbabilityMeasure μ]
    (hμ : IsGibbsLaw β μ) (I N : Finset (Site t w))
    (hN : (N : Set (Site t w)) = exteriorNeighbours I)
    (F : Config I n → ℂ) (z : RangeState μ) (s : ℝ)
    (h : ∀ᵐ η ∂μ, FibreOrbit I F z s η (condLaw β I η)) :
    ∃ ξ : Ω,
      (z.fst =ᵐ[μ] fun q => z.fst (glue (I ∪ N) ((I ∪ N).restrict q) ξ)) ∧
      ∀ x : I, (fun q => z.snd (q, (x : Site t w))) =ᵐ[μ]
        fun q => z.snd (glue (I ∪ N) ((I ∪ N).restrict q) ξ, (x : Site t w)) := by
  classical
  let J := I ∪ N
  have hIJ : I ⊆ J := Finset.subset_union_left
  have hn' : 0 < n := by omega
  obtain ⟨ξ, hξ⟩ := gibbs_ae_section hn' J (hμ.2 J) h
  let patch (η : Ω) := glue J (J.restrict η) ξ
  have hm : Measurable patch := (continuous_glue J ξ).measurable.comp J.measurable_restrict
  have hν (η : Ω) : condLaw β I (patch η) = condLaw β I η := by
    apply CondLawLocality.proof n t w β I
    intro x hx
    have hxN : x ∈ N := by rw [← hN] at hx; exact hx
    exact glue_of_mem (J.restrict η) ξ (Finset.mem_union_right I hxN)
  have hf : ∀ᵐ η ∂μ,
      (∀ᵐ q ∂condLaw β I η, z.fst (glue I q η) = z.fst (patch (glue I q η))) ∧
      ∀ x : I, ∀ᵐ q ∂condLaw β I η,
        z.snd (glue I q η, (x : Site t w)) =
          z.snd (patch (glue I q η), (x : Site t w)) := by
    filter_upwards [h, hξ] with η hη hη'
    obtain ⟨ha, hb⟩ := fibre_compare hn hβ I F z s η (patch η) (hν η) hη hη'
    refine ⟨ha.mono fun q hq => ?_, fun x => (hb x).mono fun q hq => ?_⟩
    · simpa only [patch, patch_glue I J hIJ ξ η q] using hq
    · simpa only [patch, patch_glue I J hIJ ξ η q] using hq
  refine ⟨ξ, ?_, fun x => ?_⟩
  · exact gibbs_ae_of_resample hn' I (hμ.2 I)
      (measurableSet_eq_fun (Lp.stronglyMeasurable z.fst).measurable
        ((Lp.stronglyMeasurable z.fst).measurable.comp hm))
      (hf.mono fun _ h => h.1)
  · have hmV : Measurable fun q : Ω => z.snd (q, (x : Site t w)) :=
      (Lp.stronglyMeasurable z.snd).measurable.comp (measurable_id.prodMk measurable_const)
    exact gibbs_ae_of_resample hn' I (hμ.2 I)
      (measurableSet_eq_fun hmV (hmV.comp hm)) (hf.mono fun _ h => h.2 x)

end WaveLocal

/-- Locality of the regional wave on the support and its exterior neighbours. -/
theorem RangeWaveLocal.proof_of (hc : RangeConditionalWave.Stmt) : RangeWaveLocal.Stmt := by
  classical
  intro n t w hn _ _ β hβ μ _ hμ I N hN W hW f hf u
  obtain ⟨F, _, hF⟩ := hf
  let s := u / Real.sqrt β
  let z := W s (WithLp.toLp 2 (f, 0))
  obtain ⟨ξ, hz, hV⟩ := WaveLocal.patch_local hn hβ hμ I N hN F z s
    (WaveLocal.orbit_ae hc hn hμ I W hW f F hF s)
  have hm : Measurable (fun q : Config ↥(I ∪ N) n => glue (I ∪ N) q ξ) :=
    (continuous_glue (I ∪ N) ξ).measurable
  have hL (x : I) (i : Fin n) :
      MemLp (fun q => z.snd (q, (x : Site t w)) i) 2 μ := by
    let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj i
    exact L.comp_memLp' (countingSlice_memLp (x : Site t w) (Lp.memLp z.snd))
  let a (x : I) (i : Fin n) : FunL2 μ := (hL x i).toLp _
  refine ⟨⟨fun q => z.fst (glue (I ∪ N) q ξ),
    (Lp.stronglyMeasurable z.fst).measurable.comp hm, hz⟩,
    a, fun x i => (hL x i).coeFn_toLp, fun x i => ?_⟩
  refine ⟨fun q => z.snd (glue (I ∪ N) q ξ, (x : Site t w)) i, ?_, ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable.comp
      ((Lp.stronglyMeasurable z.snd).measurable.comp (hm.prodMk measurable_const))
  · exact (hL x i).coeFn_toLp.trans ((hV x).mono fun q hq => congrArg (fun v => v i) hq)

end SigmaModel
