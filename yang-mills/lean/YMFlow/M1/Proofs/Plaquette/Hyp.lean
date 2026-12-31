module

public import YMFlow.M1.Proofs.Plaquette.Prod
public import YMFlow.M1.Statements.Local
import YMFlow.Lib.Gaussian.PJ1
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Taylor.Taylor09

/-!
# Plaquette, helper: the hypotheses of Statement 8.8 for `F_0`, `F_R` and `F_0 F_R`

Each is a smooth gauge invariant function of the links of `X`, vanishing at the flat field with its
first derivative (`F_j`), or with its first three derivatives (`F_0 F_R`). The gauge invariance is
copied from the proof of Normal.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Plaquette

open YMFlow

variable {N : ℕ}

theorem gauge_mul (p q : Plaq ℤ) :
    GaugeInv (fun U => wilsonCoverTerm (N := N) p U * wilsonCoverTerm q U) := by
  intro g U
  simp only [Lib.OneStep.gauge_wilsonCoverTerm p g U, Lib.OneStep.gauge_wilsonCoverTerm q g U]

theorem dependsOn_mul (p q : Plaq ℤ) (X : Finset (Link ℤ)) (hp : ∀ s, p.links s ∈ X)
    (hq : ∀ s, q.links s ∈ X) :
    DependsOn (fun U => wilsonCoverTerm (N := N) p U * wilsonCoverTerm q U) (X : Set (Link ℤ)) := by
  intro U U' hU
  simp only [Lib.Gaussian.dependsOn_wil p X hp U U' hU, Lib.Gaussian.dependsOn_wil q X hq U U' hU]

theorem isCk_mul (p q : Plaq ℤ) (X : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (fun U => wilsonCoverTerm (N := N) p U * wilsonCoverTerm q U) X :=
  fun U => ((Lib.Gaussian.contDiff_chart_wil p X U).mul (Lib.Gaussian.contDiff_chart_wil q X U)).contDiffAt

theorem wil_one (hN : N ≠ 0) (p : Plaq ℤ) : wilsonCoverTerm (N := N) p 1 = 0 := by
  unfold wilsonCoverTerm
  have h2 : hol (1 : Field ℤ (SU N)) p = 1 := by simp [hol]
  rw [h2, Lib.Taylor.rho_one_Plaquette hN]

theorem derivForm_zero_of {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {j : ℕ}
    (h : iteratedFDeriv ℝ j (chart G X 1) 0 = 0) : derivForm G X j = 0 := by
  funext es
  unfold derivForm
  split_ifs
  · unfold derivX
    rw [h]
    rfl
  · rfl

theorem derivForm_wil_one (hN : N ≠ 0) (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    derivForm (wilsonCoverTerm (N := N) p) X 1 = 0 :=
  derivForm_zero_of (iFD_one_zero hN p X)

theorem derivForm_mul_low (hN : N ≠ 0) (p q : Plaq ℤ) (X : Finset (Link ℤ)) (j : ℕ) (hj : j < 4) :
    derivForm (fun U => wilsonCoverTerm (N := N) p U * wilsonCoverTerm q U) X j = 0 :=
  derivForm_zero_of (iFD_mul_low (Lib.Gaussian.contDiff_chart_one p X) (Lib.Gaussian.contDiff_chart_one q X)
    (chart_one_zero hN p X) (chart_one_zero hN q X) (iFD_one_zero hN p X) (iFD_one_zero hN q X) j
    (by omega))

end YMFlow.M1.Plaquette
