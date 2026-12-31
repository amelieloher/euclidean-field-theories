module

public import Phi44.Proofs.S12.Transfers.Centered
public import Phi44.Proofs.S12.Transfers.Cross
public import Phi44.Proofs.S12.Transfers.MatrixBounds
public import Phi44.Proofs.S12.Transfers.MetricComplex
public import Phi44.Proofs.S12.Transfers.NativeUnweighted

/-!
# Pointwise centered estimate for (T1)

Combine the conditional Gram, cross term and block contraction in
paper lines 4057–4066 before integrating the terminal field.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

/-- The factor in the conditional square bound once the common shift is fixed. -/
@[expose] public noncomputable def centeredFactor (B C L : ℝ) : ℝ :=
  C + 2 * (2 * Real.sqrt (B + L) + 2 * L)

variable (Ch : ObservationChain) (J : Ch.LinkFamily)
variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hp : ∀ i (hi : i ≤ Ch.M) z, IsProbabilityMeasure (Ch.stepLaw i hi z))
  (hJ : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))
  (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e)

include hK hp hJ hDom in
/-- The weak gradient needs only a square-integrable representative. -/
public theorem pointwise_transfer (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (φ : TorusField (Ch.extSide (e + (d + 1))))
    (H S : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide (e + (d + 1)))) ℝ)
    (hH : H.IsSymm) (hS : S.PosSemidef)
    (hSle : ∀ u, u ⬝ᵥ (S *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    {B C L g : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hCL : C ≤ L) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hLow : ∀ u, -(L - 1) * g * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u))
    (hHigh : ∀ u, u ⬝ᵥ (H *ᵥ u) ≤ B * (u ⬝ᵥ u))
    (hμ : IsProbabilityMeasure (Ch.extLaw e))
    (hb : Odd Ch.b) (hSide : ∀ j, 1 < Ch.side j)
    (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hG : ∀ i, MemLp (fun ψ => G ψ i) 2 (Ch.extLaw e))
    (hI : ∀ (V : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      (∀ i, MemLp (fun ψ => V ψ i) 2 (Ch.extLaw e)) →
      ∀ n (hn : e + (n + 1) ≤ Ch.M + 1) z j,
        Integrable (fun ψ => ∑ i, (J (e + n) z ψ i j : ℂ) *
          Ch.linkUp J e n (by omega) (fun η (_ : Unit) => V η) ψ () i)
          (Ch.stepLaw (e + n) (by omega) z))
    (v : TorusSite (Ch.extSide (e + (d + 1))) → ℂ) :
    let r := Ch.extEll e / Ch.extEll (e + (d + 1))
    let A := Ch.blockSum e (d + 1) h
    (∀ i j, Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) k => (r * A i k : ℝ)) φ () j =
      ((1 - S * H) i j : ℝ)) →
    (∀ u : TorusSite (Ch.extSide (e + (d + 1))) → ℝ,
      let n := ∑ x, u x ^ 2
      let q := u ⬝ᵥ (H *ᵥ u) + C * g * n
      0 ≤ q ∧ ENNReal.ofReal (r ^ 2) * Ch.transferSq J e (d + 1) h u φ ≤
        ENNReal.ofReal (n + C * Real.sqrt n * Real.sqrt q)) →
    ‖pairing (fun j => (r : ℂ) * v j) (Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => G ψ) φ ()) -
        pairing v (Ch.condExpUpField e (d + 1) h (fun ψ => act A (G ψ)) φ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (centeredFactor B C L * (Real.sqrt (energy v) *
          Real.sqrt (quadratic H v + L * g * energy v))) *
        Ch.condSqUp e (d + 1) h (fun ψ => vectorSq (G ψ)) φ := by
  intro r A hRows hMetric
  let : IsProbabilityMeasure (Ch.extLaw e) := hμ
  let G' (ψ : TorusField (Ch.extSide e)) (i : TorusSite (Ch.extSide e)) :=
    (hG i).aestronglyMeasurable.mk (fun ψ => G ψ i) ψ
  have hG' (i : TorusSite (Ch.extSide e)) : (fun ψ => G ψ i) =ᵐ[Ch.extLaw e] fun ψ => G' ψ i :=
    (hG i).aestronglyMeasurable.ae_eq_mk
  have hGp (i : TorusSite (Ch.extSide e)) : MemLp (fun ψ => G' ψ i) 2 (Ch.extLaw e) := (hG i).ae_eq (hG' i)
  have hGm (i : TorusSite (Ch.extSide e)) : Measurable (fun ψ => G' ψ i) :=
    (hG i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGG : G =ᵐ[Ch.extLaw e] G' := (ae_all_iff.2 hG').mono fun _ hh => funext hh
  have hGG' : (fun ψ (_ : Unit) => G ψ) =ᵐ[Ch.extLaw e] (fun ψ (_ : Unit) => G' ψ) :=
    hGG.mono fun _ hx => funext fun _ => hx
  have hSq : (fun ψ => vectorSq (G ψ)) =ᵐ[Ch.extLaw e] fun ψ => vectorSq (G' ψ) :=
    hGG.mono fun _ hx => congrArg vectorSq hx
  have hUp : Ch.condExpUpField e (d + 1) h (fun ψ => act A (G ψ)) φ =
      Ch.condExpUpField e (d + 1) h (fun ψ => act A (G' ψ)) φ := by
    funext j
    have hV : MemLp (fun ψ => act A (G ψ) j) 2 (Ch.extLaw e) :=
      memLp_finsetSum _ fun i _ => (hG i).const_mul _
    have hV' : MemLp (fun ψ => act A (G' ψ) j) 2 (Ch.extLaw e) :=
      memLp_finsetSum _ fun i _ => (hGp i).const_mul _
    simp only [ObservationChain.condExpUpField]
    rw [condExp_eq_posterior Ch hK hDom e (d + 1) h hV, condExp_eq_posterior Ch hK hDom e (d + 1) h hV']
    obtain ⟨K, _, hle⟩ := (hDom e d h φ).2
    exact integral_congr_ae (((Measure.absolutelyContinuous_of_le hle).trans
      Measure.smul_absolutelyContinuous).ae_eq (hGG.mono fun _ hx => congrArg (fun w => act A w j) hx))
  rw [(linkUp_congr_ae Ch hDom J e hGG' (d + 1) h).2 (by omega), hUp,
    (condSqUp_congr_ae Ch hDom e hSq (d + 1) h).2 (by omega)]
  have hr : 0 < r := div_pos (extEll_pos Ch _) (extEll_pos Ch _)
  let q := quadratic H v + L * g * energy v
  let k := energy v + C * Real.sqrt (energy v) * Real.sqrt q
  have hk : 0 ≤ k := add_nonneg (energy_nonneg _) (mul_nonneg
    (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hGram := metric_complex Ch J hK hJ hp e d h φ H hr.le hC hCL hg hMetric v
  have hCross := cross_from_rows Ch J hK hp hJ e d h φ v hr A (S * H)
    (hGram.trans_lt ENNReal.ofReal_lt_top) (fun b => hI _ (fun _ => memLp_const _)) hRows
  have hBlock := blockSum_adjoint_energy Ch hb hSide e d h v
  have hCov := (covariance_cross H S hH hS hSle hB (hC.trans hCL) hg hg1 hLow hHigh v).2
  have hN : k + energy (act Aᵀ v) -
      2 * (pairing (fun j => (r : ℂ) * v j) (Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) => act Aᵀ v) φ ())).re ≤
      centeredFactor B C L * (Real.sqrt (energy v) * Real.sqrt q) := by
    rw [hCross, centeredFactor]
    have hCov' := (le_abs_self _).trans hCov
    change quadratic (S * H) v ≤ _ * Real.sqrt (energy v) * Real.sqrt q at hCov'
    dsimp only [k]
    linarith only [hCov', hBlock]
  exact centered_transfer_bound Ch J hK hp hJ hDom e d h (φ, fun j => (r : ℂ) * v j)
    G' hGm hGp hI A v hμ hk hGram hN

end Phi44.Proofs.Transfers
