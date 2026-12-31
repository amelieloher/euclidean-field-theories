module

public import SigmaModel.Statements.Range.Tests
import SigmaModel.Proofs.Range.Tests.Laplace
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkGradient
import SigmaModel.Proofs.Bg.Forms.Penalty.PenaltySpeed
import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
import SigmaModel.Proofs.FormCalc.Response.Graph
import SigmaModel.Proofs.Screen.Decrease.GraphScale
import SigmaModel.Proofs.FieldLimit.Coupling.FieldTest

/-! # RelaxMassPairingBridge
P2:L6353–6355, L774–782 and P1:L6273–6281.
The mass pairing is the scalar resolvent pairing by the scaled graph projection.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace SigmaModel
open Bg Spectrum FormCalc

namespace RangeTestsBridge

variable {ι : Type} [Fintype ι] {n : ℕ} {μ : Measure (Config ι n)}
variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- Adapted from FormCalc.Response.function_class_eq (within sigma-model). -/
private theorem function_class_eq (J : FunL2 μ ≃ₗᵢ[ℂ] FormSp ℂ μ 0)
    (u : FunL2 μ) {X : Config ι n → ℂ} (hX : u =ᵐ[μ] X)
    (hJ : ∀ᵐ q ∂μ, ∀ I, (J u : Config ι n → Arr ℂ ι n 0) q I = u q) :
    J u = funCls μ X := by
  have hval : ⇑(J u).val =ᵐ[μ] fun q => arr (funArr (X q)) := by
    filter_upwards [hJ, hX] with q hq hx
    ext I
    change (J u : Config ι n → Arr ℂ ι n 0) q I = _
    rw [hq, hx]
    simp [arr, funArr]
  have hmem₀ : MemLp (⇑(J u).val) 2 μ := Lp.memLp _
  have hmem := MemLp.ae_eq hval hmem₀
  have hLp : hmem.toLp _ = (J u).val := Lp.ext (hmem.coeFn_toLp.trans hval.symm)
  unfold funCls cls
  rw [dite_eq_left hmem, hLp, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem scaled_projection
    (P : (ℝ≥0 → ℂ) → FormSp ℂ μ 0 →L[ℂ] FormSp ℂ μ 0)
    (hP : IsFormCalculus (extGraph ℂ μ (fun _ => 1) 0) P)
    (f : FormSp ℂ μ 0) {v : ℝ} (hv : 0 < v) :
    (minPair (extGraph ℂ μ (fun _ => (√v)⁻¹) 0) f).fst =
      P (resolventSymbol v⁻¹) f := by
  obtain ⟨u, ⟨hu, heq⟩, _⟩ := hP.resolvent v⁻¹ (inv_pos.mpr hv) f
  let T : FormSp ℂ μ 1 := ((v⁻¹ : ℝ) : ℂ) • u.snd
  have hscale : (v : ℂ) • T = u.snd := by
    dsimp only [T]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv.ne',
      Complex.ofReal_one, one_smul]
  have hres : HilbertResidual.IsResidual (extGraph ℂ μ (fun _ => 1) 0) v f u.fst T := by
    constructor
    · change WithLp.toLp 2 (u.fst, (v : ℂ) • T) ∈ _
      rw [hscale]
      exact hu.1
    · intro w hw
      have h := hu.2 w hw
      change ⟪f - u.fst, w.fst⟫_ℂ = ⟪T, w.snd⟫_ℂ
      rw [inner_sub_left]
      have ht : ⟪T, w.snd⟫_ℂ = ((v⁻¹ : ℝ) : ℂ) * ⟪u.snd, w.snd⟫_ℂ := by
        change ⟪((v⁻¹ : ℝ) : ℂ) • u.snd, w.snd⟫_ℂ = _
        simpa only [Complex.conj_ofReal] using
          (inner_smul_left (𝕜 := ℂ) u.snd w.snd ((v⁻¹ : ℝ) : ℂ))
      rw [ht]
      exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))
  exact ((PenaltySpeed.proof ℂ ι n 0 μ v hv f).2 _ _ |>.1 hres).1.symm.trans heq

variable [MeasurableSpace ι]

omit [Fintype ι] [MeasurableSpace ι] in
private theorem inner_one_eq_integral (f : FunL2 μ) :
    ⟪Lp.const 2 μ (1 : ℂ), f⟫_ℂ = ∫ q, f q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with q hq
  rw [hq]
  simp

private theorem zero_shift (J : FunL2 μ ≃ₗᵢ[ℂ] FormSp ℂ μ 0)
    (hJ : ∀ F, ∀ᵐ q ∂μ, ∀ I, (J F : Config ι n → Arr ℂ ι n 0) q I = F q)
    (g f : FunL2 μ) (v : ℝ) (hv : ¬ 0 < v) :
    massPairing μ v (J g) (J f) = relaxScalarPairing v g f := by
  have he : J (Lp.const 2 μ (1 : ℂ)) = funCls μ (fun _ => (1 : ℂ)) :=
    function_class_eq J (Lp.const 2 μ (1 : ℂ)) (Lp.coeFn_const ..)
      (hJ (Lp.const 2 μ (1 : ℂ)))
  have hconst : Lp.const 2 μ (∫ q, f q ∂μ) =
      (∫ q, f q ∂μ) • Lp.const 2 μ (1 : ℂ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (∫ q, f q ∂μ),
      Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ),
      Lp.coeFn_smul (∫ q, f q ∂μ) (Lp.const 2 μ (1 : ℂ))] with q h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2]
    simp
  rw [massPairing, relaxScalarPairing, ite_eq_right hv, ite_eq_right hv, ← he,
    J.inner_map_map, J.inner_map_map, J.inner_map_map, inner_one_eq_integral,
    hconst, inner_sub_right, inner_smul_right]
  ring

private theorem positive_shift (J : FunL2 μ ≃ₗᵢ[ℂ] FormSp ℂ μ 0)
    (P : (ℝ≥0 → ℂ) → FormSp ℂ μ 0 →L[ℂ] FormSp ℂ μ 0)
    (hP : IsFormCalculus (extGraph ℂ μ (fun _ => 1) 0) P)
    (hheat : ∀ t (F : FunL2 μ), J (SigmaModel.heat μ t F) = P (Spectrum.heatSymbol t) (J F))
    (g f : FunL2 μ) (v : ℝ) (hv : 0 < v) :
    massPairing μ v (J g) (J f) = relaxScalarPairing v g f := by
  have hpair (t : ℝ) : ⟪g, SigmaModel.heat μ t f⟫_ℂ =
      ⟪J g, Spectrum.heat P t (J f)⟫_ℂ := by
    rw [Spectrum.heat, ← hheat, J.inner_map_map]
  have hLap := (laplace_heat_resolvent P hP.calculus v hv (J f) (J g)).2
  rw [massPairing, relaxScalarPairing, ite_eq_left hv, ite_eq_left hv, scaled_projection P hP _ hv,
    inner_sub_right, J.inner_map_map]
  simp_rw [hpair]
  rw [hLap]

end RangeTestsBridge

theorem RelaxMassPairingBridge.proof : RelaxMassPairingBridge.Stmt := by
  intro n R _ hn _ β _
  dsimp only
  intro hprob F G f g hf hg _ _ v _
  let μ := torusLaw β R R n
  obtain ⟨J, _, hJ, _, _, _, hheat⟩ := LinkGradient.proof (Site R R) n μ
  rw [← RangeTestsBridge.function_class_eq J f.fst hf (hJ f.fst),
    ← RangeTestsBridge.function_class_eq J g.fst hg (hJ g.fst)]
  by_cases hv : 0 < v
  · obtain ⟨U, hU, hμ⟩ :=
      FieldCouplingProof.torus_normalized_potential n R (by omega) β
    have hclosed : IsClosedGraph (extGraph ℂ μ (fun _ => 1) 0) := by
      change IsClosedGraph (extGraph ℂ (torusLaw β R R n) (fun _ => 1) 0)
      rw [hμ]
      exact ScreenDecrease.closed_ext hU _ _
    obtain ⟨P, hP⟩ := SpectrumCalculus.proof _ _ _ hclosed
    exact RangeTestsBridge.positive_shift J P hP (hheat P hP) g.fst f.fst v hv
  · exact RangeTestsBridge.zero_shift J hJ g.fst f.fst v hv

end SigmaModel
