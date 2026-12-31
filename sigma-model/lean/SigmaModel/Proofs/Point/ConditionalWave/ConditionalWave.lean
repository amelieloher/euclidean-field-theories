module

public import SigmaModel.Proofs.Point.ConditionalWave.ScalarRestriction
public import SigmaModel.Proofs.Point.ConditionalWave.WaveSymbols
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential

/-!
# RangeConditionalWave, L7407 and L7421–L7426

The scalar cosine and the integrated scalar sine multiplier restrict to the finite conditional
laws. Exactness and single-valuedness of the conditional gradient identify the one-form orbit.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology InnerProductSpace

namespace SigmaModel.ConditionalWave

open Bg Spectrum FormCalc

variable {n t w : ℕ}

private theorem closed_of_expLaw {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) :
    IsClosedGraph (gradGraph (expLaw U)) := by
  let ν := expLaw U
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  obtain ⟨hsingle, hdense, _⟩ := ExtGraphClosed.proof ℂ ι n 0 U hU (fun _ => 1)
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_, ?_⟩
  · intro d hd
    obtain ⟨T, rfl, hT⟩ := (Penalty.gradient_mem_iff (μ := ν) 0 d).mp hd
    rw [map_zero] at hT
    rw [hsingle T hT, map_zero]
  · let J : FunL2 ν ≃ₗᵢ[ℂ] FormSp ℂ ν 0 := Penalty.functionIso
    apply (J.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr hdense).mono
    rintro f ⟨T, hT⟩
    exact ⟨Penalty.siteEmbedding T, (Penalty.gradient_mem_iff f _).mpr ⟨T, rfl, hT⟩⟩

/-- The conditional degree-zero gradient is closed with dense domain, for any real coupling. -/
theorem conditional_closed (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) : IsClosedGraph (gradGraph (condLaw β Q η)) := by
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 Q η
  let U := pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η)
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := Tools.pairPotential_contDiff _ _ _
  have he : condLaw β Q η = expLaw (fun u => U u + c) := by
    simpa [U, withDensity_one] using hc (fun _ => 0) continuous_const
  rw [he]
  exact closed_of_expLaw _ (hU.add contDiff_const)

private theorem gradient_unique {ι : Type*} [MeasurableSpace ι]
    {μ : Measure (Config ι n)} (hG : IsClosedGraph (gradGraph μ))
    (f : FunL2 μ) (a b : FormL2 μ)
    (ha : WithLp.toLp 2 (f, a) ∈ gradGraph μ)
    (hb : WithLp.toLp 2 (f, b) ∈ gradGraph μ) : a = b := by
  have h := (gradGraph μ).sub_mem ha hb
  have h' : WithLp.toLp 2 ((0 : FunL2 μ), a - b) ∈ gradGraph μ := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using h
  exact sub_eq_zero.mp (hG.single_valued _ h')

variable {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "ν" => condLaw β Q
local notation "G" => FormCalc.partialGraph μ (Q : Set (Site t w))

private theorem conditional_orbit (hPF : FormCalc.PartialFibre.Stmt)
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (hG : IsClosedGraph G)
    (W : ℝ → RangeState μ →L[ℂ] RangeState μ) (hW : IsWaveGroup G W)
    (f : FunL2 μ) (u : ℝ) :
    let z := W u (WithLp.toLp 2 (f, 0))
    ∀ᵐ η ∂μ, let m := ν η
      ∃ fI : FunL2 m, (fI =ᵐ[m] fun q => f (glue Q q η)) ∧
        ∀ WI, IsWaveGroup (gradGraph m) WI →
          let zI := WI u (WithLp.toLp 2 (fI, 0))
          (zI.fst =ᵐ[m] fun q => z.fst (glue Q q η)) ∧
          (zI.snd =ᵐ[m.prod Measure.count] fun a =>
            z.snd (glue Q a.1 η, (a.2 : Site t w))) := by
  dsimp only
  obtain ⟨P, hP⟩ := SpectrumCalculus.proof (FunL2 μ) (FormL2 μ) G hG
  let cosM (r : ℝ≥0) := Real.cos (u * Real.sqrt r)
  let sinM (r : ℝ≥0) := waveSine r u
  let z := W u (WithLp.toLp 2 (f, (0 : FormL2 μ)))
  let g := Complex.I • P (fun r => (sinM r : ℂ)) f
  have hz : z.fst = P (fun r => (cosM r : ℂ)) f :=
    congrFun (scalar_cosine hP hW f) u
  have hg : WithLp.toLp 2 (g, z.snd) ∈ G := sine_exact hP hW f u
  have hc := symbol_restrict Q hPF hn hμ P hP cosM (by fun_prop) 1
    (fun r => Real.abs_cos_le_one _) f
  obtain ⟨C, hC⟩ := ((WaveCalculus.proof (FunL2 μ) (FormL2 μ) G P hP).1 u).2.1.2
  have hs := symbol_restrict Q hPF hn hμ P hP sinM (continuous_waveSine u) C
    (fun r => by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact hC r) f
  have hgraph := ((hPF n t w hn β μ Q hμ g z.snd).mp hg).2
  have hsmul := read_smul Q hn hμ Complex.I (P (fun r => (sinM r : ℂ)) f)
  filter_upwards [scalarRead_ae Q hn hμ f, scalarRead_ae Q hn hμ z.fst,
    hc, hs, hgraph, hsmul] with η hF hZ hcos hsin hgraph hsmul
  let fI := scalarRead Q (β := β) f η
  let : IsProbabilityMeasure (ν η) := isProbabilityMeasure_condLaw hn β Q η
  have hGI := conditional_closed hn β Q η
  obtain ⟨PI, hPI⟩ := SpectrumCalculus.proof (FunL2 (ν η)) (FormL2 (ν η)) _ hGI
  refine ⟨fI, hF, fun WI hWI => ?_⟩
  have hcosI : (WI u (WithLp.toLp 2 (fI, (0 : FormL2 (ν η))))).fst =
      scalarRead Q z.fst η := by
    rw [congrFun (scalar_cosine hPI hWI fI) u, hz]
    exact hcos PI hPI
  refine ⟨hcosI.symm ▸ hZ, ?_⟩
  have hpot : Complex.I • PI (fun r => (waveSine r u : ℂ)) fI = scalarRead Q g η := by
    rw [show PI (fun r => (waveSine r u : ℂ)) fI =
      scalarRead Q (P (fun r => (sinM r : ℂ)) f) η from hsin PI hPI]
    exact hsmul.symm
  have hI := sine_exact hPI hWI fI u
  rw [hpot] at hI
  let T := cls (ν η) (fun q => oneArr fun x i => z.snd (glue Q q η, (x : Site t w)) i)
  have hT : WithLp.toLp 2 (scalarRead Q g η, Penalty.siteEmbedding T) ∈ gradGraph (ν η) := by
    apply (Penalty.gradient_mem_iff _ _).mpr
    refine ⟨T, rfl, ?_⟩
    rw [scalarRead, LinearIsometryEquiv.apply_symm_apply]
    exact hgraph.2.2
  rw [gradient_unique hGI _ _ _ hI hT]
  exact form_rep hgraph.2.1

end SigmaModel.ConditionalWave

namespace SigmaModel

/-- Identification of the regional wave on almost every conditional fibre. -/
theorem RangeConditionalWave.proof_of
    (hPF : FormCalc.PartialFibre.Stmt) (hPC : FormCalc.PartialGraphClosed.Stmt) :
    RangeConditionalWave.Stmt := by
  intro n t w hn β μ _ hμ I W hW f u
  have hn' : 0 < n := by omega
  exact ConditionalWave.conditional_orbit I hPF hn' (hμ.2 I)
    ((hPC n t w hn' β μ hμ).2 (I : Set (Site t w))).1 W hW f u

end SigmaModel
