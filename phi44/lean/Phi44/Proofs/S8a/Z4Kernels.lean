module

public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Phi44.Proofs.S8a.Z4Kernels.Periodization
import Phi44.Proofs.S8a.Z4Kernels.SymbolCalculus
import Phi44.Proofs.S8a.Z4Kernels.FourierInversion
import Phi44.Proofs.S8a.Z4Kernels.MeanDerivative
import Phi44.Proofs.S8a.Z4Kernels.GammaDerivative
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Lattice reference precision and mass derivatives

The positive-mass precision symbols are periodic. Their cosine series
extend to zero mass by the exponential bounds and continuity of the
regularized symbols and their integral coefficients.
-/

open Filter Set
open scoped Topology ContDiff

namespace Phi44.Proofs

open Z4Kernels

private theorem series_on_mass_interval {K : ℝ → Site → ℝ} {S : ℝ → ℝ} {M : Site → ℝ}
    (hM : Summable M) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖K t x‖ ≤ M x)
    (hc : ∀ x, ContinuousOn (fun t => K t x) (Icc (0 : ℝ) 1))
    (hS : ContinuousAt S 0)
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, HasSum (K t) (S t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : HasSum (K t) (S t) := by
  by_cases h : 0 < t
  · exact hpos t ⟨h, ht.2⟩
  have ht0 : t = 0 := le_antisymm (le_of_not_gt h) ht.1
  subst t
  have hnear : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u h₀ h₁
    exact ⟨h₀, h₁.le⟩
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hnear.mono fun _ hu => ⟨hu.1.le, hu.2⟩))
  have hs := tendsto_tsum_of_dominated_convergence hM
    (fun x => (hc x 0 ⟨le_rfl, zero_le_one⟩).mono_left hle)
    (hnear.mono fun u hu => hb u ⟨hu.1.le, hu.2⟩)
  have he := tendsto_nhds_unique_of_eventuallyEq hs (hS.mono_left nhdsWithin_le_nhds)
    (hnear.mono fun u hu => (hpos u hu).tsum_eq)
  rw [← he]
  exact (hM.of_norm_bounded (hb 0 ⟨le_rfl, zero_le_one⟩)).hasSum

/-- The precision and mass derivative on the lattice have the symbols in the
Fourier-series statement, including at the massless origin. -/
public theorem referenceKernelsFourierSeries_of (_h1 : Phi44.ReferenceZ4.limit.Stmt)
    (h2 : Phi44.ReferenceSymbols.Stmt) (h3 : Phi44.GaussianReference.onZ4.Stmt) :
    Phi44.ReferenceKernels.fourierSeries.Stmt := by
  intro b _ hb ho m ν hν t ht
  have hGau := h3
  have hSym := h2
  obtain ⟨a, ha, K, _, hG⟩ := hGau
  obtain ⟨c, hc, _, _, hS⟩ := hSym
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  refine ⟨(hG b hb ho m ν hν t ht).1, ?_, ?_⟩
  · intro x
    have hh := ((hG b hb ho m ν hν t ht).2.2.2.2.2.2.2.2.2.1 x 0).2
    rw [sub_zero] at hh
    exact hh.differentiableWithinAt
  · intro q hq
    let w (x : Site) := Real.cos (∑ j, q j * (x j : ℝ))
    let M (x : Site) := K * Real.exp (-a * siteNorm x)
    have hM : Summable M := by simpa only [M, sub_zero] using (refZ4_exp_summable ha 0).mul_left K
    have bi (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site) : ‖refInvZ4 b m ν u x‖ ≤ M x := by
      rw [Real.norm_eq_abs]
      have h := (hG b hb ho m ν hν u hu).2.2.2.2.1 x
      exact le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_right (abs_nonneg _))) h
    have bd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site) : ‖refInvDerivTZ4 b m ν u x‖ ≤ M x := by
      rw [Real.norm_eq_abs, refInvDerivTZ4]
      exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        ((hG b hb ho m ν hν u hu).2.2.2.2.1 x)
    have hline : Continuous (fun u : ℝ => (ν, u)) := continuous_const.prodMk continuous_id
    have hmap : MapsTo (fun u : ℝ => (ν, u)) (Icc 0 1) (Icc (1 / 2) 2 ×ˢ Icc 0 1) :=
      fun _ hu => ⟨hν, hu⟩
    have hcompare (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :=
      positiveMassSymbols ho m hν₀ hu.1 (b := b)
    have hp0 := (hS b hb ho m ν hν).2.1 0 ⟨le_rfl, zero_le_one⟩ q hq
    constructor
    · refine series_on_mass_interval hM (K := fun u x => refInvZ4 b m ν u x * w x)
        (S := fun u => aliasA (b ^ m) ν u q 0 / refSymbolD b m ν u q)
        (fun u hu x => ?_) (fun x => ?_) ?_ ?_ ht
      · rw [norm_mul, Real.norm_eq_abs (w x)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (bi u hu x)
      · exact (((kernelsContinuous h2 h3 hb ho m x).2.1).comp hline.continuousOn hmap).mul continuousOn_const
      · have hA : Continuous (fun u => aliasA (b ^ m) ν u q 0) := by unfold aliasA; fun_prop
        exact hA.continuousAt.div (hp0.1.continuousAt.comp hline.continuousAt) (hc.trans_le hp0.2.2.1).ne'
      · intro u hu
        have h := hcompare u hu
        rw [← (h.2.2 q).1]
        exact cosineInversion _ _ h.1
          (fun p j => congrArg Inv.inv (refSymbol_periodic b m ho ν u p j))
          (fun p => congrArg Inv.inv (refSymbol_neg b ho m ν u p))
          (fun _ => rfl) (hM.of_nonneg_of_le (fun _ => norm_nonneg _) (bi u ⟨hu.1.le, hu.2⟩)) q
    · refine series_on_mass_interval hM (K := fun u x => refInvDerivTZ4 b m ν u x * w x)
        (S := fun u => ∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν u q k ^ 2)
        (fun u hu x => ?_) (fun x => ?_) ?_ ?_ ht
      · rw [norm_mul, Real.norm_eq_abs (w x)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (bd u hu x)
      · exact (((kernelsContinuous h2 h3 hb ho m x).2.2).comp hline.continuousOn hmap).mul continuousOn_const
      · exact tendsto_finsetSum _ (fun k _ => (((hp0.2.1 k).continuousAt.comp
          hline.continuousAt).pow 2))
      · intro u hu
        have h := hcompare u hu
        let F (p : Fin 4 → ℝ) := ∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν u p k ^ 2
        have hf (p) : F p = deriv (fun v => (refSymbol b m ν v p)⁻¹) u := (h.2.2 p).2.symm
        refine cosineInversion F _ h.2.1 ?_ ?_ (fun x => invDerivativeIntegral h2 h3 hb ho m hν
          ⟨hu.1.le, hu.2⟩ x) (hM.of_nonneg_of_le (fun _ => norm_nonneg _) (bd u ⟨hu.1.le, hu.2⟩)) q
        · intro p j
          simp_rw [hf, refSymbol_periodic b m ho ν _ p j]
        · intro p
          simp_rw [hf, refSymbol_neg b ho m ν _ p]

/-- The two conditional kernels have the lattice mass derivatives and bounds
of Step 4 of Proposition 8.12. -/
public theorem referenceKernelsMassDerivative_of (h1 : Phi44.ReferenceZ4.limit.Stmt)
    (h2 : Phi44.ReferenceSymbols.Stmt) (h3 : Phi44.GaussianReference.onZ4.Stmt)
    (_h4 : Phi44.ReferenceKernels.fourierSeries.Stmt) : Phi44.ReferenceKernels.massDerivative.Stmt := by
  obtain ⟨C, hC, hmean⟩ := meanDerivativeBound h1 h2
  refine ⟨C, hC, ?_⟩
  intro b _ hb ho
  obtain ⟨Cb, hCb, hgamma⟩ := gammaDerivativeBound h1 h2 h3 b hb ho
  refine ⟨Cb, hCb, ?_⟩
  intro m ν hν t ht
  exact ⟨(h1 b hb ho m ν hν).1 t ht, hmean b hb ho m ν hν t ht, hgamma m ν hν t ht⟩

/-- The torus precision derivative periodises, and the lattice kernels are
jointly continuous in stiffness and mass. -/
public theorem referenceKernelsMassDerivativePeriodized_of (h1 : Phi44.ReferenceZ4.limit.Stmt)
    (h2 : Phi44.ReferenceSymbols.Stmt) (h3 : Phi44.GaussianReference.onZ4.Stmt)
    (h4 : Phi44.ReferenceKernels.fourierSeries.Stmt) (h5 : Phi44.ReferenceMatrices.contDiff.Stmt) :
    Phi44.ReferenceKernels.massDerivativePeriodized.Stmt := by
  intro b _ hb ho m
  refine ⟨?_, ?_, kernelsContinuous h2 h3 hb ho m⟩
  · intro ν hν t ht
    exact ⟨(h4 b hb ho m ν hν t ht).1, (h4 b hb ho m ν hν t ht).2.1⟩
  · intro N _ hN ν hν t ht x y
    exact periodizedDerivative h1 h3 h5 hb ho hN m hν ht x y

end Phi44.Proofs
