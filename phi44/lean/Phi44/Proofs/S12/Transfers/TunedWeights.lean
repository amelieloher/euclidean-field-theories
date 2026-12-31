module

public import Phi44.Proofs.S12.Transfers.Conjugation
public import Phi44.Proofs.S12.Transfers.TunedUnweighted
public import Phi44.Statements.S12.ConditionalLinkBounds
import Phi44.Proofs.S12.RevDom.Levels
import Phi44.Proofs.S12.RevDom.Spin
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# Weighted arrays on the tuned torus

The first bound of (T2) in Proposition 12.3, paper line 4043.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal Matrix Topology

namespace Phi44.Proofs.Transfers

private theorem castField_cancel {N N' : ℕ} (h : N = N') (x : TorusField N) :
    castField h.symm (castField h x) = x := by subst N'; rfl

private theorem castSite_cancel {N N' : ℕ} (h : N = N') (x : TorusSite N) :
    castSite h.symm (castSite h x) = x := by subst N'; rfl

private theorem linkUp_row (Ch : ObservationChain) (J : Ch.LinkFamily) {κ : Type}
    (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide e) → κ → TorusSite (Ch.extSide e) → ℂ) (x : κ)
    (φ : TorusField (Ch.extSide (e + d))) (y : TorusSite (Ch.extSide (e + d))) :
    Ch.linkUp J e d h F φ x y = Ch.linkUp J e d h (fun ψ (_ : Unit) => F ψ x) φ () y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ObservationChain.linkUp, ObservationChain.linkUp, ObservationChain.linkStepExt,
      ObservationChain.linkStepExt]
    exact integral_congr_ae (ae_of_all _ fun ψ => sum_congr rfl fun u _ =>
      congrArg ((J (e + d) φ ψ u y : ℂ) * ·) (ih (by omega) ψ u))

private theorem first_link_bound (Ch : ObservationChain) (J : Ch.LinkFamily)
    (hJ : Ch.IsLinkFamily J) (j : ℕ) (hj : j < Ch.M) {c C : ℝ}
    (h : ∀ (Jl : TorusField (Ch.side (j + 1)) → TorusField (Ch.b * Ch.side (j + 1)) →
        Matrix (TorusSite (Ch.b * Ch.side (j + 1))) (TorusSite (Ch.side (j + 1))) ℝ),
      IsLink Ch.b (Ch.stepEnergy j hj) Jl →
        ∀ z u y x, |Jl z x u y| ≤ C * Real.exp (-c * torusDist u (scaleSite Ch.b y) / Ch.b)) :
    ∀ z x u y, |J (j + 1) z x u y| ≤ C *
      Real.exp (-(c / (Ch.b : ℝ)) * torusDist (castSite (Ch.side_step j hj) u) (scaleSite Ch.b y)) := by
  intro z x u y
  let p := Ch.side_step j hj
  let Jl := fun z x => Matrix.of fun u y => J (j + 1) z (castField p.symm x) (castSite p.symm u) y
  have hh := h Jl (hJ.2 j hj) z (castSite p u) y (castField p x)
  have he : Jl z (castField p x) (castSite p u) y = J (j + 1) z x u y :=
    congrArg₂ (fun x u => J (j + 1) z x u y) (castField_cancel p x) (castSite_cancel p u)
  rw [he] at hh
  convert hh using 3
  ring

/-- The weighted array estimate of (T2), with the rate chosen from
the one-link decay before the coupling or the tori are fixed. -/
public theorem tuned_weighted (hMetric : TransferMeanSquare.Stmt) (hLink : ConditionalLinkBounds.Stmt)
    (hBounds : BoundsAtEveryField.Stmt) (hSchur : SchurTest.Stmt) (hTune : TunedMass.Stmt)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hSpin : SpinPotential.Regular.Stmt)
    (hDom : ChainDomination.Stmt) (hCons : ChainConsistency.Stmt)
    (hRev : ReverseLinkDomain.Stmt) (hFlow : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
        let Ch := depthChain D.b D.Q M (T.lam M) g
        ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J → ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1),
          ∀ (κ : Type) [Fintype κ] (w : κ → TorusSite (levelSide D.Q D.b M 0) → ℝ), (∀ x y, 0 < w x y) →
            (∀ x y y', |Real.log (w x y) - Real.log (w x y')| ≤
              c * torusDist y y' / Ch.extEll (e + (d + 1))) →
            ∀ Mr : TorusField (Ch.extSide e) → κ → TorusSite (Ch.extSide e) → ℂ,
              (∀ x u, MemLp (fun ψ => Mr ψ x u) 2 (Ch.extLaw e)) →
              ∀ φ : TorusField (levelSide D.Q D.b M (e + d)),
                ∑ x, ∑ y, ‖(Ch.weightAt w (e + (d + 1)) x y : ℂ) * Ch.linkUp J e (d + 1) h Mr φ x y‖ₑ ^ 2 ≤
                  ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2) *
                    Ch.condSqUp e (d + 1) h (fun ψ => ∑ x, ∑ u, ‖(Ch.weightAt w e x u : ℂ) * Mr ψ x u‖ₑ ^ 2) φ := by
  have hU := tuned_unweighted hMetric hBounds hTune hSite hSpin hDom hCons hRev hFlow
  have hCurv := tuned_curvature hBounds hTune
  have hMeas := RevDom.measurable_levels hTune hFlow
  obtain ⟨cl, hcl, hLink⟩ := hLink
  unfold TunedSetup.Eventually at hU hCurv hMeas hLink ⊢
  filter_upwards [hU, hCurv, hMeas, hLink] with kap hU hCurv hMeas hLink
  filter_upwards [hU, hCurv, hMeas, hLink, eventually_ge_atTop (2 : ℕ)]
    with b hU hCurv hMeas hLink hb₂
  intro hb hodd
  let : NeZero b := ⟨hb.ne'⟩
  let r := cl / (b : ℝ)
  have hr : 0 < r := div_pos hcl (by positivity)
  filter_upwards [hU hb hodd, hCurv hb hodd, hMeas hb hodd, hLink hb hodd]
    with θ hU hCurv hMeas hLink
  intro Q hQ hratio
  let : NeZero Q := ⟨hQ.ne'⟩
  filter_upwards [hU Q hQ hratio, hCurv Q hQ hratio, hMeas Q hQ hratio, hLink Q hQ hratio]
    with Cbar hU hCurv hMeas hLink
  filter_upwards [hU, hCurv, hMeas, hLink] with K' hU hCurv hMeas hLink
  obtain ⟨K, hK, hU⟩ := hU
  obtain ⟨B, _, a, _, hCurv⟩ := hCurv
  obtain ⟨C, hC, hLink⟩ := hLink
  let L := 2 * C * coerciveExpMass (r / 4)
  have hL : 0 < L := mul_pos (by positivity) (coerciveExpMass_pos (by positivity))
  let Cw := (Real.sqrt K * Real.exp (2 * Real.sqrt K * L)) ^ 2
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hCw : 0 < Cw := by dsimp [Cw]; positivity
  refine ⟨r / 4, by positivity, Cw, hCw, ?_⟩
  filter_upwards [hU, hCurv, hMeas, hLink] with g hU hCurv hMeas hLink
  obtain ⟨hg, _, hCurv⟩ := hCurv
  intro T M hM Ch J hJ e d h κ _ w hw hlog F hF φ
  have hDom' (i n : ℕ) (h : i + (n + 1) ≤ Ch.M + 1) z :
      IsProbabilityMeasure (Ch.stepLawUp i (n + 1) h z) ∧
        ∃ B : ℝ≥0∞, B < ∞ ∧ Ch.stepLawUp i (n + 1) h z ≤ B • Ch.extLaw i :=
    hDom b Q M (T.lam M) g hg i n h z
  have hBack : BackwardKernels Ch := by
    refine ⟨fun i hi => (TwoGrad.backward_step_marginal hCons b Q M (T.lam M) g hg i hi).1,
      fun i hi => (TwoGrad.backward_step_marginal hCons b Q M (T.lam M) g hg i hi).2, ?_⟩
    intro i hi z
    have hh := hDom' i 0 (by omega) z
    change IsProbabilityMeasure ((Ch.stepLaw i hi z).bind Measure.dirac) ∧
      ∃ B : ℝ≥0∞, B < ∞ ∧ (Ch.stepLaw i hi z).bind Measure.dirac ≤ B • Ch.extLaw i at hh
    rwa [Measure.bind_dirac] at hh
  have hmass : 0 < 64 + Ch.mass := (by norm_num : (0 : ℝ) < 63).trans_le (hCurv T M hM).1
  have hSpinData := RevDom.spin_link_data hSite hSpin hg hmass (J 0) hJ.1
  have hFine (j : ℕ) (hj : j < Ch.M) (z : TorusField (Ch.extSide (j + 2)))
      (x : TorusField (Ch.extSide (j + 1))) u y :
      |J (j + 1) z x u y| ≤ C *
        Real.exp (-r * torusDist (castSite (Ch.side_step j hj) u) (scaleSite Ch.b y)) := by
    apply first_link_bound Ch J hJ j hj (c := cl) (C := C) _ z x u y
    intro Jl hJl z u y x
    exact (hLink T M hM j hj Jl hJl z u u y y).1 x
  have hData : BoundedLink Ch J := by
    constructor
    · intro i hi u v
      cases i with
      | zero => exact hSpinData.2 u v
      | succ j => exact hMeas T M hM J hJ j (Nat.lt_of_succ_le hi) u v
    · intro i hi
      cases i with
      | zero => exact ⟨64 / (64 + Ch.mass), by positivity, hSpinData.1⟩
      | succ j =>
        refine ⟨C, hC.le, fun z x u y => ?_⟩
        refine (hFine j (Nat.lt_of_succ_le hi) z x u y).trans (mul_le_of_le_one_right hC.le ?_)
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (coercive_dist_nonneg _ _)
  have hDiag (z x : TorusField (Ch.side 0)) (u v : TorusSite (Ch.side 0)) (huv : u ≠ v) :
      J 0 z x u v = 0 := by
    let V (u : TorusSite (Ch.side 0)) (t : ℝ) :=
      (32 + Ch.mass / 2) * t ^ 2 + Ch.g / 4 * t ^ 4 - 64 * t * z u
    exact ((hSite _ V _ 64 hmass (by norm_num) (hSpin _ _ _ hg z).1 (hSpin _ _ _ hg z).2).2
      (J 0 z) (hJ.1 z)).2 x u v huv
  rw [inv_div]
  let α := ENNReal.ofReal (Cw * (Ch.extEll (e + (d + 1)) / Ch.extEll e) ^ 2)
  let G (x : κ) (ψ : TorusField (Ch.extSide e)) := vectorSq (fun u => (rowWeight Ch (w x) e u : ℂ) * F ψ x u)
  have hRow (x : κ) :
      vectorSq (fun y => (rowWeight Ch (w x) (e + (d + 1)) y : ℂ) *
        Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => F ψ x) φ () y) ≤
          α * Ch.condSqUp e (d + 1) h (G x) φ := by
    refine weighted_row_memLp Ch hBack J hData hDom' hK'.le hL.le hb₂
      (fun p n hp f hf z => hU T M hM J hJ p n hp f hf z) (w x) (hw x)
      e d h ?_ (fun ψ => F ψ x) (hF x) φ
    intro i hi z ψ v
    cases i with
    | zero =>
      rw [weightedLink_spin Ch J (w x) (hw x) hDiag, sub_self]
      simp only [act, Matrix.transpose_zero, Matrix.zero_apply, Complex.ofReal_zero, zero_mul,
        sum_const_zero, vectorSq, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_le]
    | succ j =>
      have hn : e + (d + 1) ≤ Ch.M + 1 := h
      have hj : j < Ch.M := by omega
      simpa only [L, mul_pow] using weightedLink_sq Ch J hSchur hr hC.le (e + (d + 1)) j hj hi.le
        z ψ (hFine j hj z ψ) (w x) (hw x) (hlog x) v
  have hG (x : κ) : AEMeasurable (G x) (Ch.extLaw e) := by
    refine (Finset.aemeasurable_sum univ fun u _ =>
      ((hF x u).const_mul (rowWeight Ch (w x) e u : ℂ)).aestronglyMeasurable.aemeasurable.enorm.pow_const
        (2 : ℕ)).congr (ae_of_all _ fun ψ => ?_)
    rw [Finset.sum_apply]
    rfl
  have hsum : (∑ x, Ch.condSqUp e (d + 1) h (G x) φ) =
      Ch.condSqUp e (d + 1) h (fun ψ => ∑ x, G x ψ) φ := by
    have hGsum : AEMeasurable (fun ψ => ∑ x, G x ψ) (Ch.extLaw e) := by
      exact (Finset.aemeasurable_sum univ fun x _ => hG x).congr
        (ae_of_all _ fun ψ => Finset.sum_apply ψ _ _)
    rw [condSq_eq_posterior Ch hBack.measurable hDom' e (d + 1) h hGsum φ]
    rw [lintegral_finsetSum' _ fun x _ => posterior_aemeasurable Ch hDom' e d h (hG x) φ]
    exact sum_congr rfl fun x _ => condSq_eq_posterior Ch hBack.measurable hDom' e (d + 1) h (hG x) φ
  calc
    _ ≤ ∑ x, α * Ch.condSqUp e (d + 1) h (G x) φ := by
      refine sum_le_sum fun x _ => ?_
      exact (le_of_eq (sum_congr rfl fun y _ => congrArg (fun z : ℂ => ‖_ * z‖ₑ ^ 2)
        (linkUp_row Ch J e (d + 1) h F x φ y))).trans (hRow x)
    _ = _ := by rw [← mul_sum, hsum]; rfl

end Phi44.Proofs.Transfers
