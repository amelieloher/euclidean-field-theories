module

public import SigmaModel.Statements.Point.Wave
public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import SigmaModel.Proofs.Model.Closable.Core
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth source approximation in L² for RangeWaveLayer, L7423 and L7441.
The polynomial extension and gradient bounds adapt Model/Closable/Core.lean. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.WaveLayer

open Bg

variable {ι : Type} [Countable ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private noncomputable def polynomialOn (S : Finset ι) (J : Finset S)
    (p : MvPolynomial (J × Fin n) ℂ) : LocalFun ι n where
  sites := S
  toFun u := p.eval fun j => ((u j.1.val) j.2 : ℂ)
  smooth := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
    | add p r hp hr => simpa only [map_add] using hp.add hr
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (Complex.ofRealCLM.contDiff.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j.2).contDiff.comp
          (show (S → Amb n) →L[ℝ] Amb n from ContinuousLinearMap.proj j.1.val).contDiff))

private theorem approximate_local (S : Finset ι) (f : FunL2 ν) (hf : RangeSupported S f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : LocalFun ι n, a.sites = S ∧ eLpNorm (fun q => a.val q - f q) 2 ν <
      ENNReal.ofReal ε := by
  obtain ⟨F, hF, he⟩ := hf
  let π := S.restrict (π := fun _ => Sph n)
  have hπ : Measurable π := S.measurable_restrict
  let νS := ν.map π
  have hFS : MemLp F 2 νS :=
    (memLp_map_measure_iff hF.aestronglyMeasurable hπ.aemeasurable).mpr
      ((memLp_congr_ae he).mp (Lp.memLp f))
  obtain ⟨J, p, hp⟩ := PolyDense.proof S ℂ n νS F hFS ε hε
  let a := polynomialOn S J p
  refine ⟨a, rfl, ?_⟩
  have hmeas : Measurable (fun q => spinPolynomial J p q - F q) :=
    (PolyDense.continuous_spinPolynomial J p).measurable.sub hF
  rw [eLpNorm_map_measure hmeas.aestronglyMeasurable hπ.aemeasurable] at hp
  refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hp
  filter_upwards [he] with q hq
  rw [hq]
  rfl

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Cylinder gradients are square integrable for every finite spin law. -/
theorem local_gradient_memLp (a : LocalFun ι n) :
    MemLp (fun z : Config ι n × ι => a.grad z.1 z.2) 2 (ν.prod Measure.count) := by
  classical
  let S : Set (Config ι n × ι) := Set.univ ×ˢ (a.sites : Set ι)
  have hS : MeasurableSet S := MeasurableSet.univ.prod a.sites.measurableSet
  have hmass : (ν.prod Measure.count) S < ∞ := by
    rw [show S = Set.univ ×ˢ (a.sites : Set ι) from rfl, Measure.prod_prod,
      Measure.count_apply_finset]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.natCast_lt_top _)
  let : IsFiniteMeasure ((ν.prod Measure.count).restrict S) := ⟨by simpa using hmass⟩
  have hm : Measurable (fun z : Config ι n × ι => a.grad z.1 z.2) :=
    measurable_from_prod_countable_left fun x => (ModelClosable.continuous_grad a x).measurable
  have hc : Continuous (fun q => ∑ x ∈ a.sites, ‖a.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad a x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hz (q : Config ι n) (x : ι) (hx : x ∉ a.sites) : a.grad q x = 0 := by
    ext i
    simp [LocalFun.grad, LocalFun.ambGrad, hx]
  have hbound (q : Config ι n) (x : ι) : ‖a.grad q x‖ ≤ |C| := by
    by_cases hx : x ∈ a.sites
    · exact (Finset.single_le_sum (fun y _ => norm_nonneg (a.grad q y)) hx).trans
        ((le_abs_self _).trans ((hC q trivial).trans (le_abs_self _)))
    · simp [hz _ _ hx]
  have hLp := MemLp.of_bound
    (μ := (ν.prod Measure.count).restrict S) (p := 2)
    hm.aestronglyMeasurable |C| (.of_forall fun p => hbound p.1 p.2)
  have hInd := (memLp_indicator_iff_restrict hS).2 hLp
  refine (memLp_congr_ae (.of_forall fun z => ?_)).mp hInd
  by_cases h : z.2 ∈ a.sites
  · exact Set.indicator_of_mem (show z ∈ S from ⟨trivial, h⟩) _
  · rw [Set.indicator_of_notMem (show z ∉ S from fun he => h he.2), hz _ _ h]

/-- A supported scalar in a finite system is approximated by graph-domain scalars
whose gradients vanish away from its support. -/
theorem supported_gradient_dense (S : Finset ι) (f : FunL2 ν) (hf : RangeSupported S f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : FunL2 ν) (d : FormL2 ν), ‖g-f‖ < ε ∧
      WithLp.toLp 2 (g,d) ∈ gradGraph ν ∧ RangeSupported S g ∧
      ∀ᵐ z ∂ν.prod Measure.count, z.2 ∉ S → d z = 0 := by
  obtain ⟨a, ha, happrox⟩ := approximate_local S f hf ε hε
  subst S
  have hg := (ModelClosable.continuous_val a).memLp_of_hasCompactSupport (μ := ν) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  have hd := local_gradient_memLp (ν := ν) a
  let g := hg.toLp a.val
  let d := hd.toLp _
  refine ⟨g, d, ?_, Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨a, hg.coeFn_toLp, hd.coeFn_toLp⟩), ?_, ?_⟩
  · rw [Lp.norm_def]
    apply ENNReal.toReal_lt_of_lt_ofReal
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) happrox
    filter_upwards [Lp.coeFn_sub g f, hg.coeFn_toLp] with q hq hgq
    rw [hq, Pi.sub_apply, hgq]
  · refine ⟨fun q => a.toFun (fun x => (q x : Amb n)), ?_, hg.coeFn_toLp⟩
    exact (a.smooth.continuous.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x))).measurable
  · filter_upwards [hd.coeFn_toLp] with z hz hS
    rw [hz]
    apply PiLp.ext
    intro i
    simp [LocalFun.grad, LocalFun.ambGrad, hS]

end SigmaModel.WaveLayer

