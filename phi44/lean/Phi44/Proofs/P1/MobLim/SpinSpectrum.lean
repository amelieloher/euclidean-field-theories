module

public import Phi44.Proofs.P1.MobLim.KernelResponse
public import Phi44.Defs.S1011.Spectral
public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Proofs.S1011.Cov.SpinLimit
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Phi44.Proofs.P1.Couple.SpectralQuotient

/-!
# Critical spin covariances on the momentum torus

The two-point spectral density of Theorem 9.4 is the Gram density of the
coordinate spins, as used in Theorem E at paper line 5017.
-/

open Filter MeasureTheory UnitAddTorus Complex
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.MobLim

private theorem spinSet_eq_range {μ : Measure Field}
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ) :
    spinSet μ = Set.range (fun x => (spinInSpan (hspin x) : L2 μ)) := by
  ext F
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change (spinInSpan (hspin x) : L2 μ) = F
    rw [spinInSpan_val]
    exact Lp.ext ((hspin x).coeFn_toLp.trans hx.symm)
  · rintro ⟨x, rfl⟩
    change (spinInSpan (hspin x) : L2 μ) ∈ spinSet μ
    rw [spinInSpan_val]
    exact ⟨x, (hspin x).coeFn_toLp⟩

/-- The coordinate spins generate a dense subspace of the spin span. -/
public theorem spinInSpan_dense {μ : Measure Field}
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ) :
    (Submodule.span ℝ (Set.range fun x => spinInSpan (hspin x))).topologicalClosure = ⊤ := by
  apply top_unique
  intro F _
  change F ∈ closure (Submodule.span ℝ (Set.range fun x => spinInSpan (hspin x)) : Set (spinSpan μ))
  rw [closure_subtype]
  have hmap : (Submodule.span ℝ (Set.range fun x => spinInSpan (hspin x))).map
      (spinSpan μ).toSubmodule.subtype = Submodule.span ℝ (spinSet μ) := by
    rw [Submodule.map_span, ← Set.range_comp, spinSet_eq_range hspin]
    rfl
  change (F : L2 μ) ∈ closure (((Submodule.span ℝ (Set.range fun x => spinInSpan (hspin x))).map
    (spinSpan μ).toSubmodule.subtype : Submodule ℝ (L2 μ)) : Set (L2 μ))
  rw [hmap]
  exact F.property

private theorem spin_inner_eq_twoPoint {g : ℝ} (hμ : IsTranslationInvariant (criticalLaw g))
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 (criticalLaw g)) (x y : Site) :
    ⟪spinInSpan (hspin x), spinInSpan (hspin y)⟫_ℝ = twoPoint g (y - x) := by
  let μ := criticalLaw g
  let f (φ : Field) := φ 0 * φ (y - x)
  have ha : MeasurePreserving (shiftField x) μ μ :=
    ⟨Measurable.of_eval fun z => measurable_pi_apply (z + x), hμ x⟩
  have hf : Measurable f := (measurable_pi_apply 0).mul (measurable_pi_apply _)
  have he := integral_map ha.measurable.aemeasurable (μ := μ) hf.aestronglyMeasurable
  rw [ha.map_eq] at he
  change ⟪(spinInSpan (hspin x) : L2 μ), (spinInSpan (hspin y) : L2 μ)⟫_ℝ = _
  rw [spinInSpan_val, spinInSpan_val, L2.inner_def, twoPoint, show (∫ φ, φ 0 * φ (y - x) ∂μ) =
    ∫ φ, f (shiftField x φ) ∂μ from he]
  apply integral_congr_ae
  filter_upwards [(hspin x).coeFn_toLp, (hspin y).coeFn_toLp] with φ hx hy
  rw [hx, hy, RCLike.inner_apply', conj_trivial]
  simp only [f, shiftField, zero_add, sub_add_cancel]

/-- The spectral density pulled back from Haar gives the Gram coefficients
of the critical spin span. -/
public theorem spin_gram_torus {g : ℝ} (hμ : IsTranslationInvariant (criticalLaw g))
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 (criticalLaw g))
    {G : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g G)
    {H : UnitAddTorus (Fin 4) → ℝ} (hH : Measurable H)
    (he : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p)
    (x y : Site) :
    (⟪spinInSpan (hspin x), spinInSpan (hspin y)⟫_ℝ : ℂ) =
      ∫ p, (H p : ℂ) * mFourier (y - x) p := by
  rw [spin_inner_eq_twoPoint hμ hspin, hG.2.2]
  let F (p : UnitAddTorus (Fin 4)) := (H p : ℂ) * mFourier (y - x) p
  have hf : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp hH).mul (mFourier (y - x)).continuous.measurable
  rw [coupling_integral_quotient F hf.aestronglyMeasurable, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with p hp
  simp only [F, hp, coupling_fourier_quotient, mul_comm]

/-- Boundedness of the lattice dispersion and the infrared lower bound
give an almost-everywhere positive uniform lower bound for the density. -/
public theorem spectral_bound_below {G : (Fin 4 → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < G p)
    (hIR : ∀ᵐ p : Fin 4 → ℝ, c / latticeSymbol p ≤ G p ∧ G p ≤ 1 / latticeSymbol p) :
    ∀ᵐ p ∂volume.restrict brillouinZone, c / 16 ≤ G p := by
  filter_upwards [hpos, ae_restrict_of_ae hIR] with p hp hp'
  have hl : 0 < latticeSymbol p := one_div_pos.mp (hp.trans_le hp'.2)
  have hu : latticeSymbol p ≤ 16 := by
    unfold latticeSymbol
    have hh : ∑ i : Fin 4, (1 - Real.cos (p i)) ≤ ∑ _ : Fin 4, (2 : ℝ) :=
      Finset.sum_le_sum fun i _ => by linarith only [Real.neg_one_le_cos (p i)]
    calc
      _ ≤ 2 * ∑ _ : Fin 4, (2 : ℝ) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by norm_num
  exact (div_le_div_of_nonneg_left hc.le hl hu).trans hp'.1

end Phi44.Proofs.MobLim
