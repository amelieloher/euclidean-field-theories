module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.KTorus.KernelWalk
import Phi44.Proofs.S1314.KTorus.Correlation
import Phi44.Proofs.S1314.KTorus.CorrelationDerivative
import Phi44.Proofs.S1314.KTorus.Symmetry
import Phi44.Proofs.S1314.KTorus.MassBound
import Phi44.Proofs.S1314.KTorus.Laplace
import Phi44.Proofs.S1314.KTorus.SectorEnergy
import Phi44.Proofs.S1314.KTorus.Screening
import Phi44.Proofs.S1314.KTorus.ResponseMinimum
import Phi44.Proofs.S1314.KTorus.FormBounds

/-! Lemma 13.3 (i) and (ii) on the torus, paper lines 4509–4544. -/

public section

open MeasureTheory Set

namespace Phi44.Proofs

open KTorus

theorem kernelTorus_of (h1 : Phi44.WalkBounds.Stmt)
    (h2 : Phi44.TorusLangevinStationaryReversible.Stmt)
    (h3 : Phi44.TorusLangevinUniqueLaw.Stmt) (h4 : Phi44.OneFormIdentity.Stmt)
    (h5 : Phi44.ResponseFamily.ExistsUnique.Stmt) : Phi44.KernelTorus.Stmt := by
  intro L _ m g hg Ω _ P _ ξ φ hsol
  obtain ⟨hWalk, hZero, hBounds⟩ := torusKernel_eq_mean_walkSolution h1 h2 hg hsol
  have hmass (t : ℝ) (ht : 0 ≤ t) : ∑ x, torusDynKernel φ P t x ≤ 1 :=
    sum_torusDynKernel_le_one h2 h3 hg hsol hZero t ht
  refine ⟨hWalk, ?_, hZero, ?_, ?_, ?_⟩
  · intro t ht x
    have hd := torusCorrelation_hasDerivWithinAt h2 hg hsol t ht x
    refine ⟨torusCorrelation_integrable h2 hg hsol ht x, ?_⟩
    rw [torusDynKernel, hd.derivWithin (uniqueDiffOn_Ici 0 t ht), neg_neg]
    exact hd
  · exact fun t ht => ⟨fun x => ⟨(hBounds t ht x).1,
      torusDynKernel_even h3 hg hsol h2 ht x, (hBounds t ht x).2⟩, hmass t ht⟩
  · exact fun p _ _ h => hpForm_absFun_le h4 m g hg p h
  · have hResp (R : ℝ) (hR : 0 < R) (j : TorusSite L) :
        ∃ A : ℝ, ∃ Z G, IsResponse (torusGibbs L m g) (wave j) (waveCoeff j) R A Z G ∧
          torusDynSymbol φ P R j = (A : ℂ) := by
      obtain ⟨_, _, ⟨A, Z, G, hF⟩, _⟩ := h5 L m g hg j
      exact ⟨A R, Z R, G R, hF R hR,
        torusDynSymbol_eq_response h2 h4 hg hsol hR j (hF R hR)⟩
    have hMin (R : ℝ) (hR : 0 < R) (j : TorusSite L) :
        IsLeast (formValues (L := L) m g (R ^ 2)⁻¹ (torusMomentum j))
          (torusDynSymbol φ P R j).re := by
      obtain ⟨A, Z, G, hZ, hEq⟩ := hResp R hR j
      rw [hEq, Complex.ofReal_re]
      exact response_isLeast h4 m g hg hR j hZ
    intro R hR j
    have hRinv : 0 ≤ (R ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have hmin := hMin R hR j
    have hbounds := torus_formMinimum_bounds h4 m g hg hRinv (torusMomentum j) hmin
    have hm₀ : torusMomentum (0 : TorusSite L) = 0 := by
      funext k
      simp only [torusMomentum, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div]
    have hmin₀ := hMin R hR 0
    rw [hm₀] at hmin₀
    obtain ⟨A, Z, G, hZ, hEq⟩ := hResp R hR j
    refine ⟨torusLaplaceIntegrand_integrable φ P hR j
      (fun t ht x => (hBounds t ht.le x).1) (fun t ht => hmass t ht.le),
      by rw [hEq, Complex.ofReal_im], hmin, hbounds.1, hbounds.2,
      torus_formMinimum_le_momentum h4 m g hg hRinv (torusMomentum j) hmin₀ hmin, ?_, ?_⟩
    · intro R' hRR'
      have hR' := hR.trans_le hRR'
      have hle : (R' ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hRR' 2)
      exact torus_formMinimum_mono_rate m g hle (torusMomentum j) hmin (hMin R' hR' j)
    · rw [hEq, Complex.ofReal_re]
      exact ⟨Z, G, hZ⟩

end Phi44.Proofs
