module

public import SigmaModel.Proofs.FormCalc.PartialFibre.Tests
public import SigmaModel.Proofs.Point.WaveLayer.SiteMask
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.Arrays

/-!
# Pairing smooth interior tests with ambient graph pairs (L7407–L7412)

With a polynomial exterior coefficient this pairing is the global Hilbert-space
pairing against a member of the partial graph.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SigmaModel.FormCalc.PartialFibre

open Bg FormCalc

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
  (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "V" => WithLp 2 (FunL2 μ × FormL2 μ)

@[expose] noncomputable def testPairing (a : LocalFun Q n) (r : V) (q : Ω) : ℂ :=
  ⟪a.val (Q.restrict q), r.fst q⟫_ℂ +
    ∑ x : Q, ⟪a.grad (Q.restrict q) x, r.snd (q, (x : Site t w))⟫_ℂ

omit [IsProbabilityMeasure μ] in
theorem measurable_testPairing (a : LocalFun Q n) (r : V) :
    Measurable (testPairing Q a r) := by
  have hr := Q.continuous_restrict (A := fun _ => Sph n)
  refine (((ModelClosable.continuous_val a).comp hr).stronglyMeasurable.inner
    (Lp.stronglyMeasurable r.fst)).measurable.add ?_
  exact Finset.measurable_sum _ fun x _ =>
    (((ModelClosable.continuous_grad a x).comp hr).stronglyMeasurable.inner
      ((Lp.stronglyMeasurable r.snd).comp_measurable
        (measurable_id.prodMk measurable_const))).measurable

omit [IsProbabilityMeasure μ] in
private theorem memLp_inner_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f g : Ω → E} (hf : Continuous f)
    (hg : MemLp g 2 μ) (hgm : StronglyMeasurable g) :
    MemLp (fun q => ⟪f q, g q⟫_ℂ) 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_smul C).mono'
    (hf.stronglyMeasurable.inner hgm).aestronglyMeasurable (.of_forall fun q => ?_)
  change ‖⟪f q, g q⟫_ℂ‖ ≤ C * ‖g q‖
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC q trivial) (norm_nonneg _))

theorem testPairing_memLp (a : LocalFun Q n) (r : V) : MemLp (testPairing Q a r) 2 μ := by
  have hr := Q.continuous_restrict (A := fun _ => Sph n)
  have hs (x : Q) : StronglyMeasurable (fun q : Ω => r.snd (q, (x : Site t w))) :=
    (Lp.stronglyMeasurable r.snd).comp_measurable (measurable_id.prodMk measurable_const)
  have hL (x : Q) : MemLp (fun q : Ω => r.snd (q, (x : Site t w))) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hs x).aestronglyMeasurable).mpr
      (countingSlice_sq_integral (Lp.memLp r.snd) (x : Site t w)).1
  exact (memLp_inner_continuous ((ModelClosable.continuous_val a).comp hr)
    (Lp.memLp r.fst) (Lp.stronglyMeasurable r.fst)).add
      (memLp_finsetSum _ fun x _ => memLp_inner_continuous
        ((ModelClosable.continuous_grad a x).comp hr) (hL x) (hs x))

private theorem polynomial_pair (a : LocalFun Q n)
    (S : Finset {x : Site t w // x ∉ Q}) (p : MvPolynomial (S × Fin n) ℂ) :
    ∃ b : V, b ∈ partialGraph μ (Q : Set (Site t w)) ∧
      b.fst =ᵐ[μ] (productTest Q a S p).val ∧
      b.snd =ᵐ[μ.prod Measure.count] fun z =>
        if z.2 ∈ Q then (productTest Q a S p).grad z.1 z.2 else 0 := by
  classical
  let F := productTest Q a S p
  have hF := (ModelClosable.continuous_val F).memLp_of_hasCompactSupport
    (μ := μ) (p := 2) (HasCompactSupport.of_compactSpace _)
  have hD := WaveLayer.local_gradient_memLp (ν := μ) F
  let d := hD.toLp _
  let b : V := WithLp.toLp 2 (hF.toLp _, WaveLayer.siteMask (Q : Set (Site t w)) d)
  have hd : b.snd =ᵐ[μ.prod Measure.count] fun z =>
      if z.2 ∈ Q then F.grad z.1 z.2 else 0 := by
    filter_upwards [WaveLayer.siteMask_ae (Q : Set (Site t w)) d, hD.coeFn_toLp]
      with z hz hdz
    change WaveLayer.siteMask (Q : Set (Site t w)) d z = _
    rw [hz, hdz]
    by_cases h : z.2 ∈ Q <;> simp [h]
  refine ⟨b, Submodule.le_topologicalClosure _ (Submodule.subset_span ?_),
    hF.coeFn_toLp, hd⟩
  exact ⟨F, hF.coeFn_toLp, hd.mono fun z hz => by
    by_cases h : z.2 ∈ Q <;> simpa [h] using hz⟩

omit [IsProbabilityMeasure μ] in
private theorem count_pairing (a : LocalFun Q n)
    (S : Finset {x : Site t w // x ∉ Q}) (p : MvPolynomial (S × Fin n) ℂ)
    (b r : V) (q : Ω)
    (hb : ∀ x : Site t w, b.snd (q, x) =
      if x ∈ Q then (productTest Q a S p).grad q x else 0)
    (hi : Integrable (fun x : Site t w => ⟪b.snd (q, x), r.snd (q, x)⟫_ℂ)
      Measure.count) :
    (∫ x : Site t w, ⟪b.snd (q, x), r.snd (q, x)⟫_ℂ ∂Measure.count) =
      star (spinPolynomial S p (exterior Q q)) *
        ∑ x : Q, ⟪a.grad (Q.restrict q) x, r.snd (q, (x : Site t w))⟫_ℂ := by
  classical
  rw [integral_countable hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hsupport : Function.support (fun x : Site t w =>
      ⟪b.snd (q, x), r.snd (q, x)⟫_ℂ) ⊆ (Q : Set (Site t w)) := by
    intro x hx
    by_contra hn
    have hn' : x ∉ Q := hn
    exact hx (by simp [hb x, hn'])
  rw [← tsum_subtype_eq_of_support_subset hsupport, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hx : (x : Site t w) ∈ Q := x.property
  rw [hb x, ite_eq_left hx, productTest_grad Q a S p q x, inner_smul_left]
  rfl

/-- Orthogonality to the partial graph annihilates every exterior polynomial multiple
of a smooth interior pairing. -/
theorem integral_polynomial_pairing_zero (a : LocalFun Q n)
    (r : V) (hr : r ∈ (partialGraph μ (Q : Set (Site t w)))ᗮ)
    (S : Finset {x : Site t w // x ∉ Q}) (p : MvPolynomial (S × Fin n) ℂ) :
    (∫ q, star (spinPolynomial S p (exterior Q q)) * testPairing Q a r q ∂μ) = 0 := by
  classical
  obtain ⟨b, hb, hF, hD⟩ := polynomial_pair (μ := μ) Q a S p
  have ho := (Submodule.mem_orthogonal _ _).mp hr b hb
  rw [WithLp.prod_inner_apply] at ho
  change ⟪b.fst, r.fst⟫_ℂ + ⟪b.snd, r.snd⟫_ℂ = 0 at ho
  rw [L2.inner_def, L2.inner_def] at ho
  have hi := L2.integrable_inner (𝕜 := ℂ) b.snd r.snd
  rw [integral_prod _ hi, ← integral_add (L2.integrable_inner b.fst r.fst)
    hi.integral_prod_left] at ho
  refine Eq.trans (integral_congr_ae ?_) ho
  filter_upwards [hF, Measure.ae_ae_of_ae_prod hD, hi.prod_right_ae] with q hq hdq hqi
  rw [count_pairing Q a S p b r q (Measure.ae_count_iff.mp hdq) hqi, hq,
    productTest_val Q a S p, testPairing, mul_add]
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul]
  simp only [starRingEnd_apply]
  ring

end SigmaModel.FormCalc.PartialFibre
