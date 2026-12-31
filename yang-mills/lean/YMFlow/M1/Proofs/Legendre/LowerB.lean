module

public import YMFlow.M1.Proofs.Legendre.LowerA
public import YMFlow.M1.Proofs.Legendre.L2Var
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate Classical

namespace YMFlow.M1.Legendre

open YMFlow

variable {FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2} {η : ℝ} {K : Kern}

/-- The inversion clause of Fact 2.1. -/
def InvClause (FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2) : Prop :=
  ∀ (a : FourierSeq) (x : Pt ℤ), a x = ∫ k, FT a k * ewave k x ∂fourierMeasure

theorem conj_eq_of_symm (hI : InvClause FT) (a : FourierSeq) (g : (Dir → ℝ) → ℂ)
    (hg : (FT a : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] g) (hs : ∀ k, g (-k) = conj (g k))
    (x : Pt ℤ) : conj (a x) = a x := by
  have e1 : a x = ∫ k, g k * ewave k x ∂fourierMeasure := by
    rw [hI a x]
    refine integral_congr_ae ?_
    filter_upwards [hg] with k hk
    rw [hk]
  have hmeas : MeasurableEmbedding fun k : Dir → ℝ => -k := (Homeomorph.neg (Dir → ℝ)).measurableEmbedding
  have e2 := neg_mp.integral_comp hmeas (fun k => g k * ewave k x)
  calc conj (a x) = conj (∫ k, g k * ewave k x ∂fourierMeasure) := by rw [← e1]
    _ = ∫ k, conj (g k * ewave k x) ∂fourierMeasure := integral_conj.symm
    _ = ∫ k, g (-k) * ewave (-k) x ∂fourierMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        simp only [map_mul, hs, Lib.Torus.ewave_neg_left]
    _ = ∫ k, g k * ewave k x ∂fourierMeasure := e2
    _ = a x := e1.symm

theorem exists_field (hI : InvClause FT) (S : Setup η K) {f : Field ℤ ℝ} (hf : IsTestField f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Field ℤ ℝ) (hA : Memℓ2 A), ∀ᵐ k ∂fourierMeasure, hat FT A hA k = gδ K f δ k := by
  have hmem : ∀ i, MemLp (fun k => gδ K f δ k i) 2 fourierMeasure := fun i =>
    MemLp.of_bound (measurable_gδ S hf δ i).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun k => gδ_bound S hf hδ k i)
  set a : Dir → FourierSeq := fun i => FT.symm ((hmem i).toLp _) with ha
  have hFTa : ∀ i, (FT (a i) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => gδ K f δ k i := by
    intro i
    rw [ha]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact (hmem i).coeFn_toLp
  have hre : ∀ i x, ((a i x).re : ℂ) = a i x := by
    intro i x
    have := conj_eq_of_symm hI (a i) _ (hFTa i) (fun k => gδ_neg S f δ k i) x
    exact (Complex.conj_eq_iff_re.1 this)
  let A : Field ℤ ℝ := fun e => (a e.2 e.1).re
  have hseq : ∀ hA : Memℓ2 A, ∀ i, seq A hA i = a i := by
    intro hA i
    exact Subtype.ext (funext fun x => hre i x)
  have hA : Memℓ2 A := by
    refine Lib.Torus.summable_link_of_fiber _ (fun _ => sq_nonneg _) fun i => ?_
    have := (memℓp_gen_iff (by norm_num)).1 (a i).2
    refine this.congr fun x => ?_
    rw [← hre i x]
    simp [A, Complex.norm_real]
  refine ⟨A, hA, ?_⟩
  have : ∀ i, ∀ᵐ k ∂fourierMeasure, hat FT A hA k i = gδ K f δ k i := by
    intro i
    simp only [hat, hseq hA i]
    exact hFTa i
  filter_upwards [ae_all_iff.2 this] with k hk
  funext i
  exact hk i

end YMFlow.M1.Legendre
