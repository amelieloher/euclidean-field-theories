module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.TwoGrad.CorrectorInsertion
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.CutEnergy
import Phi44.Proofs.S1314.TwoGrad.CutEnergySum

/-!
# The two estimates for the localized correctors

Combining the per-block bounds of (5203) gives the pairing
error of (5210) and the energy estimate of (5219).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private abbrev Vec (L : ℕ) := TorusField L → TorusSite L → ℂ
private abbrev Jac (L : ℕ) := TorusSite L → TorusField L → TorusSite L → ℂ

/-- Assemble the Step 4 and Step 5 estimates for the common
profile family. The local bounds are uniform over its blocks. -/
public theorem localized_correctors_le (hOne : OneFormIdentity.Stmt) (hRes : HResolventExistsUnique.Stmt)
    {L : ℕ} [NeZero L] {I : Type*} [Fintype I] [Nonempty I]
    (mass g s r t : ℝ) (hg : 0 < g) (hr : 0 < r)
    (hsr : s ^ 2 ≤ r ^ 2) (hrt : 2 * r ^ 2 ≤ t ^ 2)
    (hD : HasGibbsDensity (gibbsEnergy L mass g))
    (u : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain (torusGibbs L mass g) u U)
    (Ns Nr : TorusField L → TorusSite L → ℂ)
    (v : I → TorusField L → TorusSite L → ℂ)
    (χ : I → TorusSite L → ℝ) (D : ℝ) (hD' : 0 ≤ D)
    (hval : ∀ i x, χ i x ∈ Set.Icc (0 : ℝ) 1)
    (hχ : ∀ i j, i ≠ j → ∀ x, χ i x = 0 ∨ χ j x = 0)
    (hχv : ∀ i x, χ i x ≠ 1 → ∀ φ, v i φ x = 0)
    (hLip : ∀ i x k, |χ i (x + unitSite k) - χ i x| ≤ D)
    (S : I → Set (TorusSite L))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, x ∉ S j ∧ ∀ k : Fin 4, x + unitSite k ∉ S j)
    (hs : ∀ i x, x ∉ S i → ∀ φ, v i φ x = 0)
    (Ps Pr Pt : I → TorusField L → TorusSite L → ℂ)
    (Gs Gr Gt Js Jr : I → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hPs : ∀ i, IsHResolvent (torusGibbs L mass g) mass g s (v i) (Ps i) (Gs i))
    (hPr : ∀ i, IsHResolvent (torusGibbs L mass g) mass g r (v i) (Pr i) (Gr i))
    (hPt : ∀ i, IsHResolvent (torusGibbs L mass g) mass g t (v i) (Pt i) (Gt i))
    (ms mt Es Er Ds Dt : ℝ) :
    let μ := torusGibbs L mass g
    let ns (i : I) (φ : TorusField L) (x : TorusSite L) := Ns φ x * v i φ x
    let nr (i : I) (φ : TorusField L) (x : TorusSite L) := Nr φ x * v i φ x
    (∀ i, HVecDomain μ (ns i - Ps i) (Js i)) →
    (∀ i, HVecDomain μ (nr i - Pr i) (Jr i)) →
    (∀ i, rNormSq μ mass g s (ns i - Ps i) (Js i) ≤ Es) →
    (∀ i, rNormSq μ mass g r (nr i - Pr i) (Jr i) ≤ Er) →
    (∀ i, ‖l2InnerField μ (v i) (Ps i) - (ms : ℂ) * l2InnerField μ (v i) (v i)‖ ≤ Ds) →
    (∀ i, ‖l2InnerField μ (v i) (Pt i) - (mt : ℂ) * l2InnerField μ (v i) (v i)‖ ≤ Dt) →
    let V (φ : TorusField L) (x : TorusSite L) := ∑ i, v i φ x
    let NS (φ : TorusField L) (x : TorusSite L) := Ns φ x * V φ x
    let NR (φ : TorusField L) (x : TorusSite L) := Nr φ x * V φ x
    ‖l2InnerField μ (V - NR) u‖ ≤
      r * Real.sqrt (sqNormField μ V).toReal *
        Real.sqrt (2 * (hForm μ mass g u U u U).re + 24 * D ^ 2 * (sqNormField μ u).toReal) +
        Real.sqrt ((Fintype.card I : ℝ) * Er) * Real.sqrt (sqNormField μ u).toReal ∧
    ∃ NRD, HVecDomain μ NR NRD ∧
      r ^ 2 * (sqNorm μ (spinDivergence mass g NR NRD)).toReal + (sqNormField μ (NS - NR)).toReal ≤
        8 * (ms - mt) * (sqNormField μ V).toReal +
          (Fintype.card I : ℝ) * (8 * (Ds + Dt) + 4 * (Es + Er)) := by
  classical
  intro μ ns nr hNs hNr hEs hEr hDs hDt V NS NR
  have hdom (i : I) (p : Vec L) (P : Jac L) (a : Vec L) (A : Jac L)
      (hp : HVecDomain μ p P) (ha : HVecDomain μ (a - p) A) :
      ∀ x, MemLp (fun φ => a φ x) 2 μ := by
    intro x
    have hh := ((ha x).1.1).add (hp x).1.1
    have he : (fun φ => a φ x) = (fun φ => (a - p) φ x) + fun φ => p φ x :=
      funext fun _ => (sub_add_cancel _ _).symm
    rw [he]
    exact hh
  have hns (i) := hdom i _ _ _ _ (hPs i).2.2.1 (hNs i)
  have hnr (i) := hdom i _ _ _ _ (hPr i).2.2.1 (hNr i)
  have hlocal (i : I) := local_cut_energy_le hOne mass g hg hsr hrt (hPs i) (hPr i) (hPt i)
    (hNs i) (hNr i) (ms) (mt) (hEs i) (hEr i) (hDs i) (hDt i)
  have hsV : (sqNormField μ V).toReal = ∑ i, (sqNormField μ (v i)).toReal :=
    separated_field_sq v (fun i => (hPs i).2.1) (fun φ x i j hij =>
      if hx : x ∈ S i then Or.inr (hs j x (hsep i j hij x hx).1 φ) else Or.inl (hs i x hx φ))
  constructor
  · have h := corrector_insertion_le hOne hRes mass g r hg hr u U hu Nr v χ D hD' hval hχ hχv
      hLip Pr Gr hPr hnr
    have hdiff (i : I) : (sqNormField μ (fun φ x => Pr i φ x - Nr φ x * v i φ x)).toReal ≤ Er := by
      have hQ := corrector_form_nonneg hOne mass g hg _ _ (hNr i)
      have hh := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg r) hQ)).trans (hEr i)
      refine le_trans (le_of_eq ?_) hh
      unfold sqNormField
      congr 1
      apply lintegral_congr
      intro φ
      exact Finset.sum_congr rfl fun x _ => by
        change ‖Pr i φ x - nr i φ x‖ₑ ^ 2 = ‖nr i φ x - Pr i φ x‖ₑ ^ 2
        rw [enorm_sub_rev]
    have hsum : (∑ i, (sqNormField μ (fun φ x => Pr i φ x - Nr φ x * v i φ x)).toReal) ≤
        (Fintype.card I : ℝ) * Er :=
      (Finset.sum_le_sum fun i _ => hdiff i).trans_eq (by simp)
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)))
  · let Q (i : I) := 8 * ((ms - mt) * (sqNormField μ (v i)).toReal + Ds + Dt) + 4 * (Es + Er)
    have h₃ := global_cut_energy_le hOne mass g hg hD S hsep nr ns (fun i => Gr i + Jr i)
      (fun i x hx φ => by simp only [nr, ns, hs i x hx φ, mul_zero, and_self])
      (fun i => (hlocal i).1) hns r Q (fun i => (hlocal i).2)
    have hsum : (∑ i, Q i) = 8 * (ms - mt) * (sqNormField μ V).toReal +
        (Fintype.card I : ℝ) * (8 * (Ds + Dt) + 4 * (Es + Er)) := by
      simp only [Q, hsV, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring_nf
    let NRD (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := ∑ i, (Gr i + Jr i) x φ y
    have hNR : (fun φ x => ∑ i, nr i φ x) = NR := by funext φ x; exact (Finset.mul_sum ..).symm
    have hNS : (fun φ x => ∑ i, ns i φ x) = NS := by funext φ x; exact (Finset.mul_sum ..).symm
    change HVecDomain μ (fun φ x => ∑ i, nr i φ x) NRD ∧ r ^ 2 * (sqNorm μ
      (spinDivergence mass g (fun φ x => ∑ i, nr i φ x) NRD)).toReal +
      (sqNormField μ ((fun φ x => ∑ i, ns i φ x) - (fun φ x => ∑ i, nr i φ x))).toReal ≤ _ at h₃
    rw [hNR, hNS, hsum] at h₃
    exact ⟨NRD,h₃⟩

end Phi44.Proofs.TwoGrad
