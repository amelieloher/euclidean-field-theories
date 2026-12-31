module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Haar.RJ1

/-!
# YMFlow.Lib.Haar.RJ2

Library subject `Haar`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.CondExp.Setup`
- `YMFlow.M1.Proofs.CondExp.Parts`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar.Setup

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

/-- The balls around `ℓ_M · 0` and `ℓ_M R e_4` of radius `rad` are disjoint. -/
theorem disjoint (S : Setup F M hM R h) :
    Disjoint (ball (centre F M 0) (rad K M)) (ball (centre F M R) (rad K M)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h3 : pdist (centre F M R) (centre F M 0) ≤ 2 * rad K M := by
    have a := YMFlow.Lib.LatticeSym.pdist_triangle_Realise (centre F M R) z (centre F M 0)
    have b : pdist (centre F M R) z = pdist z (centre F M R) := YMFlow.Lib.LatticeSym.pdist_comm _ _
    have c : pdist z (centre F M 0) ≤ rad K M := hz1
    have d : pdist z (centre F M R) ≤ rad K M := hz2
    omega
  have h4 : K.b ^ M * R ≤ pdist (centre F M R) (centre F M 0) := by
    refine le_trans ?_ (YMFlow.Lib.LatticeSym.cabs_le_pdist _ _ (3 : Dir))
    have e : centre F M R 3 - centre F M 0 3 = ((K.b ^ M * R : ℕ) : Torus (F.side 0)) := by
      simp [centre]
    rw [e, cabs_torus_natCast_of_le_half]
    have := S.hs0
    have := S.hsM
    have hl : 2 * (K.b ^ M * R) ≤ K.b ^ M * F.side M :=
      calc 2 * (K.b ^ M * R) = K.b ^ M * (2 * R) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this.le
    omega
  have := S.rad_le.2
  nlinarith

end YMFlow.Lib.Haar.Setup

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
open YMFlow.InfVol (restr GaugeInvY)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

/-- Part (c). -/
theorem part_c (S : Setup F M hM R h) :
    covariance (Fbar F M hM 0) (Fbar F M hM R) (wilsonLaw (F.side 0) (F.βs 0)) =
      covM F M hM (plaqFn 0) (plaqFn R) := by
  haveI := isProbabilityMeasure_wilsonLaw N (F.side 0) (F.βs 0)
  have hmem : ∀ j, MemLp (Fbar F M hM j) 2 (wilsonLaw (F.side 0) (F.βs 0)) := fun j =>
    MemLp.of_bound (measurable_Fbar F M hM j).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun U => by
        obtain ⟨h0, h2⟩ := Fbar_mem F M hM S.hG j U
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h2)
  rw [covariance_eq_sub (hmem 0) (hmem R)]
  have e1 : ∀ j, expM F M hM (plaqFn j) =
      ∫ U, Fbar F M hM j U ∂wilsonLaw (F.side 0) (F.βs 0) := by
    intro j
    rw [expM_integral F M hM S.hJ S.hG (plaqFn j) (isBounded_plaq F M hM j)
      (measurable_plaqFn_periodic (F.side M) j)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => (Fbar_eq F M hM S.hG j U).symm)
  have e2 : expM F M hM (fun U => plaqFn 0 U * plaqFn R U) =
      ∫ U, Fbar F M hM 0 U * Fbar F M hM R U ∂wilsonLaw (F.side 0) (F.βs 0) := by
    rw [expM_integral F M hM S.hJ S.hG (fun U => plaqFn 0 U * plaqFn R U)
      (mulBB (isBounded_plaq F M hM 0) (isBounded_plaq F M hM R))
      ((measurable_plaqFn_periodic (F.side M) 0).mul (measurable_plaqFn_periodic (F.side M) R))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
      Fbar_mul S.hL F M hM S.hG 0 R S.one_lt S.R_lt S.disjoint U)
  unfold covM
  rw [e1 0, e1 R, e2]
  rfl

end YMFlow.Lib.Haar
