module

public import SigmaModel.Proofs.Step.LowExpansion.HighParts
public import SigmaModel.Proofs.Step.LowExpansion.NumeratorJets

/-! Uniform joint derivative majorants for the higher numerator (L2061). -/

public section

namespace SigmaModel.LowExpansionAux.FormalInput

open Classical LiftFlatScore

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : ParameterData (r := 16) I φ τ x R)
  (hO : OriginStencils I) (hB : OriginMass I R)

include D in
theorem tangentHigh_jet (U : E → X → ℝ → Amb n) {a : ℕ}
    (hU : ∀ i, LiftFlatScore.JetAt 16 (fun z => U z i (τ z)) x (R^a)) (i : X) :
    LiftFlatScore.JetAt 16 (fun z => tangentHigh I (φ z) (U z) i (τ z)) x (R^(2*a+540)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hpre (w : X) := jet_pow_inner (ref_jet I φ τ x R D w) (hU i) hR D.composition.binom
  have hs (w : X) := jet_pow_mul (hpre w) (radial_mixed_jet I φ τ x R D U hU w)
    hR D.composition.binom
  have hh := jet_pow_kernel I.prec D.stencil.prec i _ (D.mass.prec i) hs hR
  exact jet_pow_mono hh hR (by omega)

include D hO hB in
theorem oldHigh_jet (Y : X') :
    LiftFlatScore.JetAt 16 (fun z => oldHigh I (φ z) Y (τ z)) x (R^18000036) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  let S := polyOrders.filter (·.1 = 2)
  have hh (p : ℕ × ℕ) (hp : p ∈ S) :
      LiftFlatScore.JetAt 16 (fun z => (τ z)^(2+2*p.1-2*p.2) *
        ∑' o, I.siteWeight Y o • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
          I.poly p.1 p.2 r • pathPoly I (φ z) o r (τ z)) x (R^18000035) := by
    have hp' := (Finset.mem_filter.mp hp).1
    have hk : 2+2*p.1-2*p.2 ≤ 4 := by
      simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
    have h := jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
      (old_template_jet I φ τ x R D hO hB p (Finset.mem_filter.mp hp).1) hR
    exact jet_pow_mono (jet_pow_mul (time_pow_jet I φ τ x R D _) h hR D.composition.binom) hR
      (by omega)
  have h := LiftFlatScore.JetAt.sum S hh
  apply h.mono
  rw [Finset.sum_const,nsmul_eq_mul,show S.card = 3 by decide]
  have hb := D.composition.binom
  norm_num at hb
  calc
    _ ≤ R*R^18000035 := mul_le_mul_of_nonneg_right
      ((show (3:ℝ) ≤ 65536 by norm_num).trans hb) (by positivity)
    _ = R^18000036 := by rw [mul_comm]; exact (pow_succ R 18000035).symm

include D hO hB in
theorem highNumerator_jet (Y : X') :
    LiftFlatScore.JetAt 16 (fun z => highNumerator I (φ z) Y (τ z)) x (R^18000050) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have htrace := jet_pow_mul (time_pow_jet I φ τ x R D 2)
    (jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
      (trace_square_jet I φ τ x R D) hR) hR D.composition.binom
  have ht := jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
    (fun i => jet_pow_sub
      (tangentHigh_jet I φ τ x R D (fun z => pathChart I (φ z)) (chart_jet I φ τ x R D) i)
      (tangentHigh_jet I φ τ x R D (fun z => pathMean I (φ z)) (mean_jet I φ τ x R D) i)
      D.composition.two) hR
  have hscale {f : E → ℝ} {a : ℕ} (hf : LiftFlatScore.JetAt 16 f x (R^a)) (c : ℝ)
      (hc : ‖c‖ ≤ 1) : LiftFlatScore.JetAt 16 (fun z => c * f z) x (R^a) :=
    (hf.smul c).mono (mul_le_of_le_one_left (by positivity) hc)
  have hh := jet_pow_add (jet_pow_sub (hscale htrace (-1/4) (by norm_num))
    (oldHigh_jet I φ τ x R D hO hB Y) D.composition.two)
    (hscale ht (1/2) (by norm_num)) D.composition.two
  apply (jet_pow_mono hh hR (by decide)).congr
  filter_upwards [] with z
  unfold highNumerator traceHigh
  ring

end SigmaModel.LowExpansionAux.FormalInput
