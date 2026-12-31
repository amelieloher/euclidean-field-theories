module

public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Defs.Euclid.Flow
public import SigmaModel.Statements.Euclid.Inverse
public import SigmaModel.Proofs.Euclid.Weighted.Tests

/-!
# Smooth tests in the weak tensor domain
For EuclidResponseRepresentation, P2:L2584, L2616–2624.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

open Bg.Homotopy

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}
variable {W : EuclidCoords ι d → ℝ} {γ b : ℝ}

private theorem coord_mul (f g : EuclidCoords ι d → ℝ)
    (hf : Bg.HasPolynomialJets f) (hg : Bg.HasPolynomialJets g) (c : EuclidCoord ι d) (z) :
    Bg.coordDeriv c (fun z => f z * g z) z =
      Bg.coordDeriv c f z * g z + f z * Bg.coordDeriv c g z := by
  unfold Bg.coordDeriv
  change fderiv ℝ (f * g) z (Pi.single c 1) = _
  rw [fderiv_mul (hf.1.differentiable (by simp) z) (hg.1.differentiable (by simp) z)]
  simp [mul_comm, add_comm]

theorem polynomial_ibp_pair (hb : 0 < b) (hW : EuclidPotential W γ)
    {u v : EuclidCoords ι d → ℝ} (hu : Bg.HasPolynomialJets u) (hv : Bg.HasPolynomialJets v)
    (c : EuclidCoord ι d) :
    (∫ z, Bg.coordDeriv c u z * v z ∂euclidLaw b W) =
      ∫ z, u z * (b * euclidGrad W z c * v z - Bg.coordDeriv c v z) ∂euclidLaw b W := by
  let μ := euclidLaw b W
  have hi {f : EuclidCoords ι d → ℝ} (h : Bg.HasPolynomialJets f) : Integrable f μ :=
    EuclidGibbs.polynomial_integrable hb hW h
  have hu' := jets_coordDeriv hu c
  have hv' := jets_coordDeriv hv c
  have hg := jets_coordDeriv hW.2.1 c
  have h1 : Integrable (fun z => Bg.coordDeriv c u z * v z) μ := hi (jets_mul hu' hv)
  have h2 : Integrable (fun z => u z * Bg.coordDeriv c v z) μ := hi (jets_mul hu hv')
  have h3 : Integrable (fun z => b * (u z * v z * euclidGrad W z c)) μ :=
    (hi (jets_mul (jets_mul hu hv) hg)).const_mul b
  have h := (EuclidIBP.proof d γ b W (fun z => u z * v z) hb hW (jets_mul hu hv) c).2.2
  simp_rw [coord_mul u v hu hv c] at h
  rw [integral_add h1 h2] at h
  change _ = ∫ z, _ ∂μ
  simp_rw [show ∀ z, u z * (b * euclidGrad W z c * v z - Bg.coordDeriv c v z) =
    b * (u z * v z * euclidGrad W z c) - u z * Bg.coordDeriv c v z by intro z; ring]
  rw [integral_sub h3 h2, integral_const_mul]
  linarith

theorem smooth_weak_jet (hb : 0 < b) (hW : EuclidPotential W γ)
    {u : EuclidCoords ι d → EuclidTensor ι d j}
    (hu : ∀ A, Bg.HasPolynomialJets (fun z => u z A)) :
    EuclidWeakJet b W u (fun z A c => Bg.coordDeriv c (fun t => u t A) z) := by
  refine ⟨fun A => EuclidGibbs.polynomial_memLp hb hW (hu A) 2,
    fun A c => EuclidGibbs.polynomial_memLp hb hW (jets_coordDeriv (hu A) c) 2, ?_⟩
  intro A c φ hφ
  exact polynomial_ibp_pair hb hW (hu A) (EuclidWeighted.compact_polynomialJets hφ.1 hφ.2) c

private theorem generator_pair (hb : 0 < b) (hW : EuclidPotential W γ)
    {u v : EuclidCoords ι d → ℝ} (hu : Bg.HasPolynomialJets u) (hv : Bg.HasPolynomialJets v) :
    (∫ z, b⁻¹ * (∑ c, Bg.coordDeriv c u z * Bg.coordDeriv c v z) ∂euclidLaw b W) =
      ∫ z, euclidGenerator b W u z * v z ∂euclidLaw b W := by
  let μ := euclidLaw b W
  have hi {f : EuclidCoords ι d → ℝ} (h : Bg.HasPolynomialJets f) : Integrable f μ :=
    EuclidGibbs.polynomial_integrable hb hW h
  have h1 (c : EuclidCoord ι d) :
      Integrable (fun z => Bg.coordDeriv c u z * Bg.coordDeriv c v z) μ :=
    hi (jets_mul (jets_coordDeriv hu c) (jets_coordDeriv hv c))
  have h2 (c : EuclidCoord ι d) : Integrable (fun z =>
      (euclidGrad W z c * euclidGrad u z c - b⁻¹ * Bg.coordDeriv c (Bg.coordDeriv c u) z) *
        v z) μ :=
    hi (jets_mul (jets_sub (jets_mul (jets_coordDeriv hW.2.1 c) (jets_coordDeriv hu c))
      (jets_mul (jets_const _) (jets_coordDeriv (jets_coordDeriv hu c) c))) hv)
  rw [integral_const_mul, integral_finsetSum _ (fun c _ => h1 c)]
  simp only [euclidGenerator, sum_mul]
  rw [integral_finsetSum _ (fun c _ => h2 c), mul_sum]
  apply sum_congr rfl
  intro c _
  have h := polynomial_ibp_pair hb hW (jets_coordDeriv hu c) hv c
  have h3 : Integrable (fun z => Bg.coordDeriv c (Bg.coordDeriv c u) z * v z) μ :=
    hi (jets_mul (jets_coordDeriv (jets_coordDeriv hu c) c) hv)
  have h4 : Integrable (fun z => b * (euclidGrad W z c * euclidGrad u z c * v z)) μ :=
    (hi (jets_mul (jets_mul (jets_coordDeriv hW.2.1 c) (jets_coordDeriv hu c)) hv)).const_mul _
  have h5 : Integrable (fun z => euclidGrad W z c * euclidGrad u z c * v z) μ :=
    hi (jets_mul (jets_mul (jets_coordDeriv hW.2.1 c) (jets_coordDeriv hu c)) hv)
  have h6 : Integrable (fun z => b⁻¹ * (Bg.coordDeriv c (Bg.coordDeriv c u) z * v z)) μ :=
    h3.const_mul _
  simp_rw [show ∀ z, Bg.coordDeriv c u z *
      (b * euclidGrad W z c * v z - Bg.coordDeriv c v z) =
      b * (euclidGrad W z c * euclidGrad u z c * v z) -
        Bg.coordDeriv c u z * Bg.coordDeriv c v z by intro z; unfold euclidGrad; ring] at h
  rw [integral_sub h4 (h1 c), integral_const_mul] at h
  simp_rw [show ∀ z, (euclidGrad W z c * euclidGrad u z c -
      b⁻¹ * Bg.coordDeriv c (Bg.coordDeriv c u) z) * v z =
      euclidGrad W z c * euclidGrad u z c * v z -
        b⁻¹ * (Bg.coordDeriv c (Bg.coordDeriv c u) z * v z) by intro z; ring]
  rw [integral_sub h5 h6, integral_const_mul]
  field_simp [hb.ne']
  linarith

/-- A smooth polynomial tensor satisfying the pointwise equation also satisfies
the weak equation. -/
theorem smooth_solves (hb : 0 < b) (hW : EuclidPotential W γ)
    {u f : EuclidCoords ι d → EuclidTensor ι d j}
    (hu : ∀ A, Bg.HasPolynomialJets (fun z => u z A))
    (hf : ∀ A, Bg.HasPolynomialJets (fun z => f z A))
    (he : ∀ z A, euclidGenerator b W (fun t => u t A) z +
      euclidMass W z (u z) A = f z A) :
    EuclidSolves b W f u (fun z A c => Bg.coordDeriv c (fun t => u t A) z) := by
  refine ⟨smooth_weak_jet hb hW hu,
    fun A => EuclidGibbs.polynomial_memLp hb hW (hf A) 2, ?_⟩
  intro v hv
  let μ := euclidLaw b W
  have hi {g : EuclidCoords ι d → ℝ} (hg : Bg.HasPolynomialJets g) : Integrable g μ :=
    EuclidGibbs.polynomial_integrable hb hW hg
  have hmass (A : EuclidIndex ι d j) : Bg.HasPolynomialJets
      (fun z => euclidMass W z (u z) A) := by
    unfold euclidMass
    have h : Bg.HasPolynomialJets (∑ k : Fin j, ∑ c : EuclidCoord ι d,
      (fun z => euclidHess W z (A k) c * u z (Function.update A k c))) :=
      jets_sum _ fun k _ => jets_sum _ fun c _ =>
        jets_mul (jets_coordDeriv (jets_coordDeriv hW.2.1 _) _) (hu _)
    convert h using 1
    funext z
    simp only [Finset.sum_apply]
  have hgen (A : EuclidIndex ι d j) : Bg.HasPolynomialJets
      (fun z => euclidGenerator b W (fun t => u t A) z) := by
    have h : Bg.HasPolynomialJets (∑ c : EuclidCoord ι d, (fun z =>
        euclidGrad W z c * euclidGrad (fun t => u t A) z c -
        b⁻¹ * Bg.coordDeriv c (Bg.coordDeriv c (fun t => u t A)) z)) :=
      jets_sum _ fun c _ => jets_sub (jets_mul (jets_coordDeriv hW.2.1 c)
        (jets_coordDeriv (hu A) c))
        (jets_mul (jets_const _) (jets_coordDeriv (jets_coordDeriv (hu A) c) c))
    convert h using 1
    funext z
    simp [euclidGenerator, Finset.sum_apply]
  have h1 (A : EuclidIndex ι d j) : Integrable (fun z =>
      b⁻¹ * ∑ c, Bg.coordDeriv c (fun t => u t A) z *
        Bg.coordDeriv c (fun t => v t A) z) μ :=
    (integrable_finsetSum _ fun c _ => hi
      (jets_mul (jets_coordDeriv (hu A) c) (jets_coordDeriv (hv A) c))).const_mul _
  have h2 (A : EuclidIndex ι d j) :
      Integrable (fun z => euclidMass W z (u z) A * v z A) μ :=
    hi (jets_mul (hmass A) (hv A))
  have h3 (A : EuclidIndex ι d j) :
      Integrable (fun z => euclidGenerator b W (fun t => u t A) z * v z A) μ :=
    hi (jets_mul (hgen A) (hv A))
  rw [show (fun z => b⁻¹ * (∑ A, ∑ c, Bg.coordDeriv c (fun t => u t A) z *
        Bg.coordDeriv c (fun t => v t A) z) +
        ∑ A, euclidMass W z (u z) A * v z A) =
      (fun z => ∑ A, (b⁻¹ * (∑ c, Bg.coordDeriv c (fun t => u t A) z *
        Bg.coordDeriv c (fun t => v t A) z) + euclidMass W z (u z) A * v z A)) by
    funext z
    rw [sum_add_distrib, ← Finset.mul_sum]]
  have h12 (A : EuclidIndex ι d j) : Integrable (fun z =>
      b⁻¹ * (∑ c, Bg.coordDeriv c (fun t => u t A) z *
        Bg.coordDeriv c (fun t => v t A) z) + euclidMass W z (u z) A * v z A) μ :=
    (h1 A).add (h2 A)
  have hfv (A : EuclidIndex ι d j) : Integrable (fun z => f z A * v z A) μ :=
    hi (jets_mul (hf A) (hv A))
  rw [integral_finsetSum _ (fun A _ => h12 A),
    integral_finsetSum _ (fun A _ => hfv A)]
  apply sum_congr rfl
  intro A _
  rw [integral_add (h1 A) (h2 A), generator_pair hb hW (hu A) (hv A),
    ← integral_add (h3 A) (h2 A)]
  congr 1
  funext z
  rw [← add_mul, he]

/-- The weak equation is linear, including its distributional derivative. -/
theorem sub_solves (hb : 0 < b) (hW : EuclidPotential W γ)
    {f g u v : EuclidCoords ι d → EuclidTensor ι d j}
    {du dv : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ}
    (hu : EuclidSolves b W f u du) (hv : EuclidSolves b W g v dv) :
    EuclidSolves b W (fun z A => f z A - g z A) (fun z A => u z A - v z A)
      (fun z A c => du z A c - dv z A c) := by
  let μ := euclidLaw b W
  have hp {q : EuclidCoords ι d → ℝ} (hq : Bg.HasPolynomialJets q) : MemLp q 2 μ :=
    EuclidGibbs.polynomial_memLp hb hW hq 2
  refine ⟨⟨fun A => (hu.1.1 A).sub (hv.1.1 A),
    fun A c => (hu.1.2.1 A c).sub (hv.1.2.1 A c), ?_⟩,
    fun A => (hu.2.1 A).sub (hv.2.1 A), ?_⟩
  · intro A c φ hφ
    have hφ' := EuclidWeighted.compact_polynomialJets hφ.1 hφ.2
    have htest : MemLp (fun z => b * euclidGrad W z c * φ z - Bg.coordDeriv c φ z) 2 μ :=
      hp (jets_sub (jets_mul (jets_mul (jets_const _) (jets_coordDeriv hW.2.1 c)) hφ')
        (jets_coordDeriv hφ' c))
    simp_rw [sub_mul]
    have hai : Integrable (fun z => du z A c * φ z) μ :=
      (hu.1.2.1 A c).integrable_mul (hp hφ')
    have hbi : Integrable (fun z => dv z A c * φ z) μ :=
      (hv.1.2.1 A c).integrable_mul (hp hφ')
    have hci : Integrable (fun z => u z A *
        (b * euclidGrad W z c * φ z - Bg.coordDeriv c φ z)) μ :=
      (hu.1.1 A).integrable_mul htest
    have hdi : Integrable (fun z => v z A *
        (b * euclidGrad W z c * φ z - Bg.coordDeriv c φ z)) μ :=
      (hv.1.1 A).integrable_mul htest
    rw [integral_sub hai hbi, integral_sub hci hdi,
      hu.1.2.2 A c φ hφ, hv.1.2.2 A c φ hφ]
  · intro w hw
    let L (a : EuclidCoords ι d → EuclidTensor ι d j)
        (da : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ) z :=
      b⁻¹ * (∑ A, ∑ c, da z A c * Bg.coordDeriv c (fun t => w t A) z) +
        ∑ A, euclidMass W z (a z) A * w z A
    let R (a : EuclidCoords ι d → EuclidTensor ι d j) z := ∑ A, a z A * w z A
    have hL {a q : EuclidCoords ι d → EuclidTensor ι d j}
        {da : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ}
        (h : EuclidSolves b W q a da) : Integrable (L a da) μ := by
      unfold L
      apply Integrable.add
      · apply Integrable.const_mul
        apply integrable_finsetSum
        intro A _
        apply integrable_finsetSum
        intro c _
        exact (h.1.2.1 A c).integrable_mul (hp (jets_coordDeriv (hw A) c))
      · apply integrable_finsetSum
        intro A _
        exact (EuclidWeighted.mass_memLp hW h.1.1 A).integrable_mul (hp (hw A))
    have hR {a : EuclidCoords ι d → EuclidTensor ι d j}
        (h : ∀ A, MemLp (fun z => a z A) 2 μ) : Integrable (R a) μ := by
      unfold R
      apply integrable_finsetSum
      intro A _
      exact (h A).integrable_mul (hp (hw A))
    have hl : L (fun z A => u z A - v z A) (fun z A c => du z A c - dv z A c) =
        (fun z => L u du z - L v dv z) := by
      funext z
      simp only [L, euclidMass, sub_mul, mul_sub, sum_sub_distrib]
      ring
    have hr : R (fun z A => f z A - g z A) = (fun z => R f z - R g z) := by
      funext z
      simp [R, sub_mul, sum_sub_distrib]
    change (∫ z, L (fun z A => u z A - v z A) (fun z A c => du z A c - dv z A c) z ∂μ) =
      ∫ z, R (fun z A => f z A - g z A) z ∂μ
    have hhu : (∫ z, L u du z ∂μ) = ∫ z, R f z ∂μ := hu.2.2 w hw
    have hhv : (∫ z, L v dv z ∂μ) = ∫ z, R g z ∂μ := hv.2.2 w hw
    rw [show (fun z => L (fun z A => u z A - v z A)
        (fun z A c => du z A c - dv z A c) z) = (fun z => L u du z - L v dv z) from hl,
      show (fun z => R (fun z A => f z A - g z A) z) =
        (fun z => R f z - R g z) from hr,
      integral_sub (hL hu) (hL hv), integral_sub (hR hu.2.1) (hR hv.2.1), hhu, hhv]

end
end SigmaModel.EuclidVectorHeatTools

