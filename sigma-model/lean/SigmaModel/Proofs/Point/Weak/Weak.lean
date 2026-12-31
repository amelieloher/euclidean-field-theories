module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Point.Weak.TestCore
public import SigmaModel.Proofs.FormCalc.PartialFibre.ExteriorDensity
public import SigmaModel.Proofs.FormCalc.PartialFibre.Tests
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! Proof of PointWeak, L7559–L7566. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointWeakAux

open Bg FormCalc.PartialFibre

variable {n t w : ℕ} {β : ℝ} (Q : Finset (Site t w))
    {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n

private theorem star_spinPolynomial {ι : Type} (S : Finset ι)
    (p : MvPolynomial (S × Fin n) ℂ) (q : Config ι n) :
    spinPolynomial S (MvPolynomial.map (starRingEnd ℂ) p) q =
      star (spinPolynomial S p q) := by
  unfold spinPolynomial
  rw [MvPolynomial.eval_map]
  change p.eval₂ (starRingEnd ℂ) _ = starRingEnd ℂ (p.eval₂ (RingHom.id ℂ) _)
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  exact (Complex.conj_ofReal _).symm

private theorem restrict_glue (η : Ω) (q : Config Q n) : Q.restrict (glue Q q η) = q := by
  funext x
  exact glue_of_mem q η x.property

/-- A measurable scalar and one coefficient per interior derivative. -/
private structure WeakData where
  F : Ω → ℂ
  B : Ω → Q → Fin n → ℂ
  measurable_F : Measurable F
  measurable_B : ∀ x k, Measurable (fun q => B q x k)
  memLp_F : MemLp F 2 μ
  memLp_B : ∀ x k, MemLp (fun q => B q x k) 2 μ

private noncomputable def residual (D : WeakData Q (μ := μ)) (G : LocalFun Q n) (q : Ω) : ℂ :=
  D.F q * G.val (Q.restrict q) - ∑ x, ∑ k, D.B q x k * G.grad (Q.restrict q) x k

private theorem residual_memLp (D : WeakData Q (μ := μ)) (G : LocalFun Q n) :
    MemLp (residual Q D G) 2 μ := by
  have hc := Q.continuous_restrict (A := fun _ => Sph n)
  exact (memLp_mul_continuous D.memLp_F ((PointDual.continuous_val G).comp hc)).sub
    (memLp_finsetSum _ fun x _ => memLp_finsetSum _ fun k _ =>
      memLp_mul_continuous (D.memLp_B x k)
        (((PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad G x)).comp hc))

omit [IsProbabilityMeasure μ] in
private theorem residual_measurable (D : WeakData Q (μ := μ)) (G : LocalFun Q n) :
    Measurable (residual Q D G) := by
  have hc := Q.continuous_restrict (A := fun _ => Sph n)
  exact (D.measurable_F.mul ((PointDual.continuous_val G).comp hc).measurable).sub
    (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun k _ =>
      (D.measurable_B x k).mul
        (((PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad G x)).comp hc).measurable)

private theorem conditional_weak (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (D : WeakData Q (μ := μ))
    (hpoly : ∀ (G : LocalFun Q n) (S : Finset {x : Site t w // x ∉ Q})
      (p : MvPolynomial (S × Fin n) ℂ),
      (∫ q, spinPolynomial S p (exterior Q q) * residual Q D G q ∂μ) = 0) :
    ∀ᵐ η ∂μ, ∀ G : LocalFun Q n,
      (∫ q, D.F (glue Q q η) * G.val q ∂condLaw β Q η) =
      ∫ q, ∑ x, ∑ k, D.B (glue Q q η) x k * G.grad q x k ∂condLaw β Q η := by
  classical
  obtain ⟨A, hAc, hA⟩ := exists_test_core Q n
  let := hAc.to_subtype
  have hzero := ae_all_iff.2 fun G : A =>
    conditional_integral_zero_of_exterior_polynomials Q hn β hμ (residual Q D G.val)
      (residual_measurable Q D G.val) (residual_memLp Q D G.val) (fun S p => by
        simpa only [star_spinPolynomial] using hpoly G.val S (MvPolynomial.map (starRingEnd ℂ) p))
  have hF := ConditionalWave.ae_memLp_glue hn Q hμ D.F D.measurable_F D.memLp_F
  have hB := ae_all_iff.2 fun x : Q => ae_all_iff.2 fun k : Fin n =>
    ConditionalWave.ae_memLp_glue hn Q hμ _ (D.measurable_B x k) (D.memLp_B x k)
  filter_upwards [hzero, hF, hB] with η hη hf hb
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw hn β Q η
  apply weak_eq_of_core (ν := ν) _ _ hf hb hA
  intro G hG
  have hz := hη ⟨G, hG⟩
  simp only [residual, restrict_glue] at hz
  rw [integral_sub] at hz
  · exact sub_eq_zero.mp hz
  · exact (memLp_mul_continuous hf (PointDual.continuous_val G)).integrable (by norm_num)
  · exact (memLp_finsetSum _ fun x _ => memLp_finsetSum _ fun k _ =>
      memLp_mul_continuous (hb x k)
        ((PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad G x))).integrable
          (by norm_num)

section Torus

variable {R : ℕ} [NeZero R] (Q₀ : Finset (Site R R))

local notation "Ω₀" => Config (Site R R) n

private theorem polynomial_gradient_sum (V : Ω₀ → Site R R → Amb n)
    (hSupport : ∀ q x, x ∉ Q₀ → V q x = 0)
    (G : LocalFun Q₀ n) (S : Finset {x : Site R R // x ∉ Q₀})
    (p : MvPolynomial (S × Fin n) ℂ) (q : Ω₀) :
    (∑ x, ∑ k, (V q x k : ℂ) * (productTest Q₀ G S p).grad q x k) =
      spinPolynomial S p (exterior Q₀ q) *
        ∑ x : Q₀, ∑ k, (V q x k : ℂ) * G.grad (Q₀.restrict q) x k := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ Q₀) (fun x _ hx => by simp [hSupport q x hx])]
  rw [Finset.sum_subtype Q₀ (fun _ => Iff.rfl), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [productTest_grad Q₀ G S p q x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private theorem weak_torus (hn : 0 < n) (β : ℝ)
    (f e : Ω₀ → ℝ) (V : Ω₀ → Site R R → Amb n)
    (hf : Measurable f) (he : Measurable e) (hV : Measurable V)
    (hfL : MemLp f 2 (torusLaw β R R n)) (heL : MemLp e 2 (torusLaw β R R n))
    (hVL : MemLp V 2 (torusLaw β R R n))
    (hSupport : ∀ q x, x ∉ Q₀ → V q x = 0)
    (hWeak : ∀ G : LocalFun (Site R R) n,
      (∫ q, (f q : ℂ) * G.val q ∂torusLaw β R R n) =
        (∫ q, ∑ x, ∑ k, (V q x k : ℂ) * G.grad q x k ∂torusLaw β R R n) -
          ∫ q, (e q : ℂ) * G.val q ∂torusLaw β R R n) :
    PointWeakIdentity β Q₀ (torusLaw β R R n) f e V := by
  let μ := torusLaw β R R n
  obtain ⟨hP, hInv⟩ := TorusDisintegration.proof n hn β R R
  let : IsProbabilityMeasure μ := hP
  have hfC : MemLp (fun q => (f q : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' hfL
  have heC : MemLp (fun q => (e q : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' heL
  let L (x : Site R R) (k : Fin n) : (Site R R → Amb n) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : Fin n => ℝ) k).comp
      (ContinuousLinearMap.proj x))
  have hVC (x : Site R R) (k : Fin n) : MemLp (fun q => (V q x k : ℂ)) 2 μ :=
    (L x k).comp_memLp' hVL
  let D : WeakData Q₀ (μ := μ) :=
    ⟨fun q => (f q : ℂ) + (e q : ℂ), fun q x k => (V q x k : ℂ),
      (Complex.continuous_ofReal.measurable.comp hf).add
        (Complex.continuous_ofReal.measurable.comp he),
      fun x k => (L x k).continuous.measurable.comp hV,
      hfC.add heC, fun x k => hVC x k⟩
  have hpoly (G : LocalFun Q₀ n) (S : Finset {x : Site R R // x ∉ Q₀})
      (p : MvPolynomial (S × Fin n) ℂ) :
      (∫ q, spinPolynomial S p (exterior Q₀ q) * residual Q₀ D G q ∂μ) = 0 := by
    let T := productTest Q₀ G S p
    have hiF := (memLp_mul_continuous hfC (PointDual.continuous_val T)).integrable (by norm_num)
    have hiE := (memLp_mul_continuous heC (PointDual.continuous_val T)).integrable (by norm_num)
    have hiV : Integrable (fun q => ∑ x, ∑ k, (V q x k : ℂ) * T.grad q x k) μ :=
      integrable_finsetSum Finset.univ fun x _ =>
        integrable_finsetSum Finset.univ fun k _ =>
        (memLp_mul_continuous (hVC x k)
          ((PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad T x))).integrable
          (by norm_num)
    have hz : (∫ q, ((f q : ℂ) * T.val q + (e q : ℂ) * T.val q) -
        (∑ x, ∑ k, (V q x k : ℂ) * T.grad q x k) ∂μ) = 0 := by
      have hiFE : Integrable (fun q => (f q : ℂ) * T.val q + (e q : ℂ) * T.val q) μ :=
        hiF.add hiE
      rw [integral_sub hiFE hiV, integral_add hiF hiE]
      change (∫ q, (f q : ℂ) * T.val q ∂torusLaw β R R n) +
        (∫ q, (e q : ℂ) * T.val q ∂torusLaw β R R n) -
        (∫ q, ∑ x, ∑ k, (V q x k : ℂ) * T.grad q x k ∂torusLaw β R R n) = 0
      rw [hWeak T]
      ring
    refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) hz
    simp only [residual, D, T, productTest_val, polynomial_gradient_sum Q₀ V hSupport]
    ring
  have hCond := conditional_weak Q₀ hn (hInv Q₀) D hpoly
  have hF := ConditionalWave.ae_memLp_glue hn Q₀ (hInv Q₀) f hf hfL
  have hE := ConditionalWave.ae_memLp_glue hn Q₀ (hInv Q₀) e he heL
  unfold PointWeakIdentity
  filter_upwards [hCond, hF, hE] with η hη hfη heη
  intro G
  let ν := condLaw β Q₀ η
  let := isProbabilityMeasure_condLaw hn β Q₀ η
  have hiF : Integrable (fun q => (f (glue Q₀ q η) : ℂ) * G.val q) ν :=
    (memLp_mul_continuous (Complex.ofRealCLM.comp_memLp' hfη)
      (PointDual.continuous_val G)).integrable (by norm_num)
  have hiE : Integrable (fun q => (e (glue Q₀ q η) : ℂ) * G.val q) ν :=
    (memLp_mul_continuous (Complex.ofRealCLM.comp_memLp' heη)
      (PointDual.continuous_val G)).integrable (by norm_num)
  have hh := hη G
  simp only [D, add_mul] at hh
  rw [integral_add hiF hiE] at hh
  exact eq_sub_of_add_eq hh

end Torus

end SigmaModel.PointWeakAux

namespace SigmaModel

theorem PointWeak.proof : PointWeak.Stmt := by
  intro n R _ hn _ β _ μ Q f e V hf he hV hfL heL hVL hs hw
  exact PointWeakAux.weak_torus Q (by omega) β f e V hf he hV hfL heL hVL hs hw

end SigmaModel
