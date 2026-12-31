module

public import SigmaModel.Proofs.Mass.Cylinder.Moments
public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense

/-! Density on the row carrier for L6578. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal Topology

namespace SigmaModel.MassCylinderProof

variable {n w : ℕ} {μ : Measure (Config (Fin w) n)} [IsFiniteMeasure μ]

theorem polynomial_memLp (P : MvPolynomial (Fin w × Fin n) ℝ) :
    MemLp (massRowPolynomial P) 2 μ :=
  (continuous_massRowPolynomial P).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The real row polynomials are dense in L² for any finite law on the row. -/
theorem dense_row_polynomials :
    DenseRange (fun P : MvPolynomial (Fin w × Fin n) ℝ =>
      (polynomial_memLp (μ := μ) P).toLp (massRowPolynomial P)) := by
  intro g
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases he : ε = ∞
    · exact ⟨1, zero_lt_one, by simp [he]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' he,
        (ENNReal.ofReal_toReal he).le⟩
  obtain ⟨I, p, hp⟩ := Bg.PolyDense.proof (Fin w) ℝ n μ g (Lp.memLp g) δ hδ
  let P := MvPolynomial.rename (fun i : I × Fin n => (i.1.val, i.2)) p
  have hP (q : Config (Fin w) n) : massRowPolynomial P q = Bg.spinPolynomial I p q := by
    simp [P, massRowPolynomial, Bg.spinPolynomial, MvPolynomial.eval_rename,
      RCLike.ofReal_real_eq_id, Function.comp_def]
  refine ⟨_, ⟨P, rfl⟩, ?_⟩
  rw [edist_comm, Lp.edist_def]
  refine lt_of_lt_of_le ?_ hδε
  refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hp
  filter_upwards [(polynomial_memLp (μ := μ) P).coeFn_toLp] with q hq
  change (polynomial_memLp (μ := μ) P).toLp (massRowPolynomial P) q - g q =
    Bg.spinPolynomial I p q - g q
  rw [hq, hP]

/-- A square-integrable real function with all polynomial moments zero vanishes. -/
theorem ae_zero_of_polynomial_integrals {g : Config (Fin w) n → ℝ}
    (hg : MemLp g 2 μ) (h : ∀ P : MvPolynomial (Fin w × Fin n) ℝ,
      ∫ q, massRowPolynomial P q * g q ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  let v := hg.toLp g
  let S : Set (Lp ℝ 2 μ) := {f | ⟪v, f⟫_ℝ = 0}
  have hclosed : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : Set.range (fun P : MvPolynomial (Fin w × Fin n) ℝ =>
      (polynomial_memLp (μ := μ) P).toLp (massRowPolynomial P)) ⊆ S := by
    rintro _ ⟨P, rfl⟩
    change ⟪v, (polynomial_memLp (μ := μ) P).toLp (massRowPolynomial P)⟫_ℝ = 0
    rw [L2.inner_def, ← h P]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, (polynomial_memLp (μ := μ) P).coeFn_toLp] with q hq hp
    change inner ℝ (v q) ((polynomial_memLp (μ := μ) P).toLp (massRowPolynomial P) q) = _
    rw [show v q = g q from hq, hp]
    simp [mul_comm, RCLike.inner_apply]
  have hv : v ∈ S := closure_minimal hsub hclosed (dense_row_polynomials (μ := μ) v)
  change ⟪v, v⟫_ℝ = 0 at hv
  have hv0 : v = 0 := inner_self_eq_zero.mp hv
  filter_upwards [hg.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with q hq hz
  change g q = 0
  rw [← hq]
  exact (congrArg (fun f : Lp ℝ 2 μ => f q) hv0).trans hz

/-- Real polynomial tests also separate complex square-integrable functions. -/
theorem ae_zero_of_complex_polynomial_integrals {g : Config (Fin w) n → ℂ}
    (hg : MemLp g 2 μ) (h : ∀ P : MvPolynomial (Fin w × Fin n) ℝ,
      ∫ q, (massRowPolynomial P q : ℂ) * g q ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  have hmem (P : MvPolynomial (Fin w × Fin n) ℝ) :
      Integrable (fun q => (massRowPolynomial P q : ℂ) * g q) μ := by
    have hp : MemLp (fun q => (massRowPolynomial P q : ℂ)) 2 μ :=
      (Complex.continuous_ofReal.comp (continuous_massRowPolynomial P)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact hp.integrable_mul hg
  have hre : (fun q => (g q).re) =ᵐ[μ] 0 := by
    apply ae_zero_of_polynomial_integrals (Complex.reCLM.comp_memLp' hg)
    intro P
    have he := congrArg Complex.re (h P)
    change RCLike.re (∫ q, (massRowPolynomial P q : ℂ) * g q ∂μ) = 0 at he
    rw [← integral_re (hmem P)] at he
    change (∫ q, ((massRowPolynomial P q : ℂ) * g q).re ∂μ) = 0 at he
    change (∫ q, massRowPolynomial P q * (g q).re ∂μ) = 0
    simpa only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using he
  have him : (fun q => (g q).im) =ᵐ[μ] 0 := by
    apply ae_zero_of_polynomial_integrals (Complex.imCLM.comp_memLp' hg)
    intro P
    have he := congrArg Complex.im (h P)
    change RCLike.im (∫ q, (massRowPolynomial P q : ℂ) * g q ∂μ) = 0 at he
    rw [← integral_im (hmem P)] at he
    change (∫ q, ((massRowPolynomial P q : ℂ) * g q).im ∂μ) = 0 at he
    change (∫ q, massRowPolynomial P q * (g q).im ∂μ) = 0
    simpa only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using he
  filter_upwards [hre, him] with q hr hi
  exact Complex.ext hr hi

end SigmaModel.MassCylinderProof
