module

public import SigmaModel.Proofs.Field.Reverse.ShortStep
public import SigmaModel.Statements.FieldLimit.Mesh
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import all SigmaModel.Proofs.Bg.Process.Gibbs.SpinGibbsHeat
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth transition expansion for FieldMeshCovariance (L8205–L8234).

The generator on continuous tests is recovered from its L² representative by
integrating the continuous semigroup orbit. -/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {n R : ℕ} [NeZero R] {β : ℝ}
local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "π" => torusLaw β R R n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

variable [IsProbabilityMeasure (torusLaw β R R n)]

private theorem transition_injective (hn : 3 ≤ n) :
    Function.Injective (continuousToL2 π) := by
  intro f g he
  let V := TorusProcessExists.torusAmbientEnergy β R n
  have hV := TorusProcessExists.torusAmbientEnergy_smooth β R n
  have hπ := TorusProcessExists.torusLaw_eq_gibbs β R n
  have : IsProbabilityMeasure (spinEnergyLaw V) := hπ ▸ inferInstance
  have h1 := (continuousToL2_coe (β := β) f).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun z : FunL2 π => (z : State → ℂ)) he)).trans
      (continuousToL2_coe (β := β) g))
  rw [hπ] at h1
  have h2 : (f : State → ℝ) =ᵐ[productUnif (Site R R) n] g := by
    filter_upwards [(SpinGibbsHeat.ac_energy V hV.continuous).ae_le h1] with q hq
    exact Complex.ofReal_injective hq
  let := SpinGibbsHeat.productUnif_openPos (ι := Site R R) (by omega : 0 < n)
  exact DFunLike.coe_injective ((Continuous.ae_eq_iff_eq _ f.continuous g.continuous).mp h2)

variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}

/-- Integrated generator equation on continuous tests, in microscopic time. -/
theorem transition_integral_eq (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (f b : C(State, ℝ))
    (hgen : HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
      (continuousToL2 π f) (continuousToL2 π b)) (h : ℝ≥0) :
    Q h f - f = ∫ t in (0 : ℝ)..(h : ℝ), Q t.toNNReal b := by
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  let J := continuousToL2 π
  have hcont (a : C(State, ℝ)) : Continuous (fun t : ℝ => Q t.toNNReal a) :=
    (hF.c0.continuous a).comp continuous_real_toNNReal
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun u => J (Q u.toNNReal f))
        (J (Q t.toNNReal b)) (Set.Ici t) t := by
    obtain ⟨hC0, -⟩ := TorusProcessExists.closedHeat_semigroup π hcl
    have he := SpinGibbsHeat.c0_deriv hC0 hgen ht
    change HasDerivWithinAt (fun u => heat π u.toNNReal (J f))
      (heat π t.toNNReal (J b)) (Set.Ici t) t at he
    simpa only [J, hQ] using he
  apply transition_injective (β := β) hn
  change J (Q h f - f) = J (∫ t in (0 : ℝ)..(h : ℝ), Q t.toNNReal b)
  rw [map_sub, ← J.intervalIntegral_comp_comm ((hcont b).intervalIntegrable 0 (h : ℝ))]
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h.2
    (J.continuous.comp (hcont f)).continuousOn
    (fun t ht => (hd t ht.1.le).mono Set.Ioi_subset_Ici_self)
    ((J.continuous.comp (hcont b)).intervalIntegrable 0 (h : ℝ))
  change (∫ t in (0 : ℝ)..(h : ℝ), J (Q t.toNNReal b)) =
    J (Q (h : ℝ).toNNReal f) - J (Q (0 : ℝ).toNNReal f) at he
  rw [Real.toNNReal_coe, Real.toNNReal_zero, hF.c0.zero, one_apply_eq_self] at he
  exact he.symm

/-- The first-order transition bound. -/
theorem transition_first_bound (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (f b : C(State, ℝ))
    (hgen : HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
      (continuousToL2 π f) (continuousToL2 π b)) (h : ℝ≥0) :
    ‖Q h f - f‖ ≤ (h : ℝ) * ‖b‖ := by
  rw [transition_integral_eq hn hR hβ hF hQ f b hgen h]
  simpa [abs_of_nonneg h.2, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (h : ℝ))
    (f := fun t => Q t.toNNReal b) (C := ‖b‖) (fun t _ =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hF.contractive _)))

/-- The second-order transition remainder is uniform in the starting spin. -/
theorem transition_second_bound (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (f b c : C(State, ℝ))
    (hgen : HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
      (continuousToL2 π f) (continuousToL2 π b))
    (hgen' : HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
      (continuousToL2 π b) (continuousToL2 π c)) (h : ℝ≥0) :
    ‖Q h f - f - (h : ℝ) • b‖ ≤ (h : ℝ) ^ 2 * ‖c‖ := by
  rw [transition_integral_eq hn hR hβ hF hQ f b hgen h]
  have hc : Continuous (fun t : ℝ => Q t.toNNReal b) :=
    (hF.c0.continuous b).comp continuous_real_toNNReal
  rw [← show (∫ _t in (0 : ℝ)..(h : ℝ), b) = (h : ℝ) • b by simp,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (h : ℝ))
    (f := fun t => Q t.toNNReal b - b) (C := (h : ℝ) * ‖c‖)
    (fun t ht => by
      have ht' : t ∈ Set.Ioc (0 : ℝ) (h : ℝ) := by
        simpa only [Set.uIoc_of_le (show (0 : ℝ) ≤ (h : ℝ) from h.2)] using ht
      exact (transition_first_bound hn hR hβ hF hQ b c hgen' t.toNNReal).trans
        (mul_le_mul_of_nonneg_right (Real.toNNReal_le_iff_le_coe.mpr ht'.2) (norm_nonneg _)))
  simpa [abs_of_nonneg h.2, pow_two, mul_assoc, mul_left_comm, mul_comm] using he

end

end SigmaModel.FieldMeshCovarianceProof


