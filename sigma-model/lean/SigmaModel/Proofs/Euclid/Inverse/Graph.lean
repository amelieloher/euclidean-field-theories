module

public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Euclid.Inverse.LpMultiplier
public import SigmaModel.Proofs.Euclid.Inverse.PolynomialCore
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Closed weak derivative graph, P2:L2493, L3169–3177. -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace SigmaModel.EuclidInverse

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}

abbrev JetSpace (μ : Measure (EuclidCoords ι d)) (j : ℕ) :=
  PiLp 2 (fun _ : EuclidIndex ι d j ⊕ (EuclidIndex ι d j × EuclidCoord ι d) =>
    Lp ℝ 2 μ)

variable {μ : Measure (EuclidCoords ι d)}

def value (U : JetSpace μ j) : EuclidCoords ι d → EuclidTensor ι d j :=
  fun z A => U.ofLp (Sum.inl A) z

def derivative (U : JetSpace μ j) : EuclidCoords ι d → EuclidIndex ι d j →
    EuclidCoord ι d → ℝ :=
  fun z A c => U.ofLp (Sum.inr (A,c)) z

def projection (i : EuclidIndex ι d j ⊕ (EuclidIndex ι d j × EuclidCoord ι d)) :
    JetSpace μ j →L[ℝ] Lp ℝ 2 μ := PiLp.proj 2 _ i

omit [DecidableEq ι] [Fintype ι] in
theorem projection_apply (U : JetSpace μ j)
    (i : EuclidIndex ι d j ⊕ (EuclidIndex ι d j × EuclidCoord ι d)) :
    projection i U = U.ofLp i := rfl

def ofJet (u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (hu : ∀ A, MemLp (fun z => u z A) 2 μ)
    (hdu : ∀ A c, MemLp (fun z => du z A c) 2 μ) : JetSpace μ j :=
  WithLp.toLp 2 (Sum.elim (fun A => (hu A).toLp _) (fun p => (hdu p.1 p.2).toLp _))

omit [DecidableEq ι] in
theorem value_ofJet u du hu hdu :
    value (ofJet (μ := μ) (j := j) u du hu hdu) =ᵐ[μ] u := by
  apply (ae_all_iff.mpr fun A => (hu A).coeFn_toLp).mono
  intro z hz
  funext A
  exact hz A

omit [DecidableEq ι] in
theorem derivative_ofJet u du hu hdu :
    derivative (ofJet (μ := μ) (j := j) u du hu hdu) =ᵐ[μ] du := by
  apply (ae_all_iff.mpr fun A => ae_all_iff.mpr fun c => (hdu A c).coeFn_toLp).mono
  intro z hz
  funext A c
  exact hz A c

/-- Smooth potential and its normalizing measure, bundled for form estimates. -/
structure FormData (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  b : ℝ
  γ : ℝ
  W : EuclidCoords ι d → ℝ
  hb : 0 < b
  hW : EuclidPotential W γ

namespace FormData

variable (D : FormData ι d)

abbrev law := euclidLaw D.b D.W

theorem polynomial_mem (f : EuclidCoords ι d → ℝ) (hf : Bg.HasPolynomialJets f) :
    MemLp f 2 D.law :=
  (EuclidNormalize.proof d D.γ D.b D.W D.hb D.hW).2.2.2 f hf 2

theorem deriv_polynomial {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f)
    (c : EuclidCoord ι d) : Bg.HasPolynomialJets (Bg.coordDeriv c f) :=
  (Bg.HasPolynomialJetsAlgebra.proof f f hf hf).2.2.2.2 c

def adjTest (c : EuclidCoord ι d) (φ : EuclidCoords ι d → ℝ) :
    EuclidCoords ι d → ℝ :=
  fun z => D.b * euclidGrad D.W z c * φ z - Bg.coordDeriv c φ z

theorem adjTest_mem (c : EuclidCoord ι d) {φ : EuclidCoords ι d → ℝ}
    (hφ : Bg.HasPolynomialJets φ) : MemLp (D.adjTest c φ) 2 D.law := by
  have hg := deriv_polynomial D.hW.2.1 c
  have hd := deriv_polynomial hφ c
  have h := ((D.polynomial_mem _ ((Bg.HasPolynomialJetsAlgebra.proof _ _ hg hφ).2.1)).const_mul
    D.b).sub (D.polynomial_mem _ hd)
  convert h using 1
  funext z
  simp [adjTest, euclidGrad, mul_assoc]

def constraint (A : EuclidIndex ι d j) (c : EuclidCoord ι d)
    (φ : {φ : EuclidCoords ι d → ℝ // EuclidCoreTest φ}) :
    JetSpace D.law j →L[ℝ] ℝ :=
  (innerSL ℝ ((D.polynomial_mem _ (compact_polynomial φ.2.1 φ.2.2)).toLp _)).comp
      (projection (Sum.inr (A,c))) -
    (innerSL ℝ ((D.adjTest_mem c (compact_polynomial φ.2.1 φ.2.2)).toLp _)).comp
      (projection (Sum.inl A))

theorem constraint_apply (U : JetSpace D.law j) A c φ :
    D.constraint A c φ U =
      (∫ z, derivative U z A c * φ.1 z ∂D.law) -
        ∫ z, value U z A * D.adjTest c φ.1 z ∂D.law := by
  simp only [constraint, sub_apply, ContinuousLinearMap.comp_apply,
    projection_apply, innerSL_apply_apply, L2.inner_def, Real.inner_apply]
  congr 1 <;> apply integral_congr_ae
  · filter_upwards [(D.polynomial_mem _ (compact_polynomial φ.2.1 φ.2.2)).coeFn_toLp]
      with z hz
    rw [hz, mul_comm]
    rfl
  · filter_upwards [(D.adjTest_mem c (compact_polynomial φ.2.1 φ.2.2)).coeFn_toLp]
      with z hz
    rw [hz, mul_comm]
    rfl

def graph (j : ℕ) : Submodule ℝ (JetSpace D.law j) :=
  ⨅ A, ⨅ c, ⨅ φ, (D.constraint A c φ).ker

theorem graph_closed : IsClosed (D.graph j : Set (JetSpace D.law j)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun A => isClosed_iInter fun c => isClosed_iInter fun φ =>
    (D.constraint A c φ).isClosed_ker

theorem mem_graph (U : JetSpace D.law j) :
    U ∈ D.graph j ↔ EuclidWeakJet D.b D.W (value U) (derivative U) := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    constraint_apply, sub_eq_zero]
  refine ⟨fun h => ⟨fun A => Lp.memLp _, fun A c => Lp.memLp _, ?_⟩,
    fun h A c φ => h.2.2 A c φ.1 φ.2⟩
  intro A c φ hφ
  exact h A c ⟨φ,hφ⟩

theorem graph_ofJet u du (h : EuclidWeakJet (j := j) D.b D.W u du) :
    ofJet u du h.1 h.2.1 ∈ D.graph j := by
  unfold EuclidWeakJet at h
  apply (D.mem_graph _).mpr
  refine ⟨fun A => Lp.memLp _, fun A c => Lp.memLp _, ?_⟩
  intro A c φ hφ
  rw [integral_congr_ae (show (fun z => derivative (ofJet u du h.1 h.2.1) z A c * φ z) =ᵐ[D.law]
    (fun z => du z A c * φ z) from
      (derivative_ofJet u du h.1 h.2.1).mono fun z hz => by simp only [hz])]
  rw [integral_congr_ae (show (fun z => value (ofJet u du h.1 h.2.1) z A *
    (D.b * euclidGrad D.W z c * φ z - Bg.coordDeriv c φ z)) =ᵐ[D.law]
    (fun z => u z A * (D.b * euclidGrad D.W z c * φ z - Bg.coordDeriv c φ z)) from
      (value_ofJet u du h.1 h.2.1).mono fun z hz => by simp only [hz])]
  exact h.2.2 A c φ hφ

private theorem polynomial_weak_scalar (v φ : EuclidCoords ι d → ℝ)
    (hv : Bg.HasPolynomialJets v) (hφ : Bg.HasPolynomialJets φ) (c : EuclidCoord ι d) :
    (∫ z, Bg.coordDeriv c v z * φ z ∂D.law) =
      ∫ z, v z * D.adjTest c φ z ∂D.law := by
  have hm := (Bg.HasPolynomialJetsAlgebra.proof v φ hv hφ).2.1
  have h := (EuclidIBP.proof d D.γ D.b D.W (v * φ) D.hb D.hW hm c).2.2
  have hi := (D.polynomial_mem _ (deriv_polynomial hv c)).integrable_mul
    (D.polynomial_mem _ hφ)
  have hj := (D.polynomial_mem _ hv).integrable_mul
    (D.polynomial_mem _ (deriv_polynomial hφ c))
  have hk := (D.polynomial_mem _ hm).integrable_mul
    (D.polynomial_mem _ (deriv_polynomial D.hW.2.1 c))
  have he (z : EuclidCoords ι d) : Bg.coordDeriv c (v * φ) z =
      Bg.coordDeriv c v z * φ z + v z * Bg.coordDeriv c φ z := by
    unfold Bg.coordDeriv
    rw [fderiv_mul (hv.1.differentiable (by simp) z)
      (hφ.1.differentiable (by simp) z)]
    simp [mul_comm, add_comm]
  change (∫ z, Bg.coordDeriv c (v * φ) z ∂D.law) =
    D.b * ∫ z, (v * φ) z * euclidGrad D.W z c ∂D.law at h
  simp_rw [he] at h
  rw [integral_add (f := fun z => Bg.coordDeriv c v z * φ z)
    (g := fun z => v z * Bg.coordDeriv c φ z) hi hj] at h
  have he' (z : EuclidCoords ι d) :
      v z * D.adjTest c φ z =
        D.b * ((v * φ) z * euclidGrad D.W z c) - v z * Bg.coordDeriv c φ z := by
    simp [adjTest]
    ring
  simp_rw [he']
  rw [integral_sub (f := fun z => D.b * ((v * φ) z * euclidGrad D.W z c))
    (g := fun z => v z * Bg.coordDeriv c φ z) (hk.const_mul D.b) hj,
    integral_const_mul]
  linarith

theorem polynomial_weak (v : EuclidCoords ι d → EuclidTensor ι d j)
    (hv : ∀ A, Bg.HasPolynomialJets (fun z => v z A)) :
    EuclidWeakJet D.b D.W v (fun z A c => Bg.coordDeriv c (fun t => v t A) z) := by
  refine ⟨fun A => D.polynomial_mem _ (hv A),
    fun A c => D.polynomial_mem _ (deriv_polynomial (hv A) c), ?_⟩
  intro A c φ hφ
  exact D.polynomial_weak_scalar _ _ (hv A) (compact_polynomial hφ.1 hφ.2) c

end FormData
end
end SigmaModel.EuclidInverse

