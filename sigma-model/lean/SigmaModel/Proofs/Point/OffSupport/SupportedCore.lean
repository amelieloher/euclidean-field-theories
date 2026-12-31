module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Model.Closable.Core

/-! Approximation within the support of a local observable, L7488. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RangeOffSupport

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure μ] in
private noncomputable def marginalPolynomial (B : Finset ι) (I : Finset B)
    (p : MvPolynomial (I × Fin n) ℂ) : LocalFun ι n where
  sites := B
  toFun u := p.eval (fun j : I × Fin n => (((u j.1.val) j.2 : ℝ) : ℂ))
  smooth := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
    | add p r hp hr => simpa only [map_add] using hp.add hr
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (Complex.ofRealCLM.contDiff.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j.2).contDiff.comp
          (show (B → Amb n) →L[ℝ] Amb n from ContinuousLinearMap.proj j.1.val).contDiff))

private theorem local_grad_memLp (F : LocalFun ι n) :
    MemLp (fun z : Config ι n × ι => F.grad z.1 z.2) 2 (μ.prod Measure.count) := by
  have hm : Measurable (fun z : Config ι n × ι => F.grad z.1 z.2) :=
    measurable_from_prod_countable_left fun x => (ModelClosable.continuous_grad F x).measurable
  have hc : Continuous (fun q : Config ι n => ∑ x, ‖F.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad F x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun z => ?_)
  exact (Finset.single_le_sum (fun x _ => norm_nonneg (F.grad z.1 x))
    (Finset.mem_univ z.2)).trans ((le_abs_self _).trans (hC z.1 trivial))

/-- Each supported scalar is approximable by graph-domain scalars whose gradients
vanish off the same finite support. -/
theorem supported_core_closure (B : Finset ι) (f : FunL2 μ) (hf : RangeSupported B f) :
    f ∈ closure {g : FunL2 μ | ∃ d : FormL2 μ,
      WithLp.toLp 2 (g, d) ∈ gradGraph μ ∧
        ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ B → d z = 0} := by
  classical
  obtain ⟨F, hF, hf⟩ := hf
  let ν := μ.map (B.restrict : Config ι n → Config B n)
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  have hr : MeasurePreserving (B.restrict : Config ι n → Config B n) μ ν :=
    ⟨Finset.measurable_restrict B, rfl⟩
  have hFL : MemLp F 2 ν := (memLp_map_measure_iff hF.aestronglyMeasurable
    hr.measurable.aemeasurable).2 ((Lp.memLp f).ae_eq hf)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨I, p, hp⟩ := Bg.PolyDense.proof B ℂ n ν F hFL ε hε
  let G := marginalPolynomial B I p
  have hG : MemLp G.val 2 μ :=
    (ModelClosable.continuous_val G).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g := hG.toLp G.val
  let d := (local_grad_memLp (μ := μ) G).toLp _
  refine ⟨g, ⟨d, ?_, ?_⟩, ?_⟩
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨G, hG.coeFn_toLp, (local_grad_memLp (μ := μ) G).coeFn_toLp⟩)
  · filter_upwards [(local_grad_memLp (μ := μ) G).coeFn_toLp] with z hz hB
    rw [show d z = G.grad z.1 z.2 from hz]
    ext i
    simp [LocalFun.grad, LocalFun.ambGrad, G, marginalPolynomial, hB]
  · rw [dist_comm, dist_eq_norm, Lp.norm_def]
    apply ENNReal.toReal_lt_of_lt_ofReal
    have he : (fun q => g q - f q) =ᵐ[μ]
        (fun q => Bg.spinPolynomial I p q - F q) ∘ B.restrict := by
      filter_upwards [hG.coeFn_toLp, hf] with q hg hq
      rw [show g q = G.val q from hg, hq]
      rfl
    rw [eLpNorm_congr_ae ((Lp.coeFn_sub g f).trans he),
      eLpNorm_comp_measurePreserving _ hr]
    · exact hp
    · exact ((Bg.PolyDense.continuous_spinPolynomial I p).measurable.sub hF).aestronglyMeasurable

end SigmaModel.RangeOffSupport
