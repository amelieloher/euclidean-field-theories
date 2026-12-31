module

public import SigmaModel.Statements.FormCalc.Operators
import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.FormCalc.Response.Graph
import Mathlib.Tactic.Ring

/-!
# Finite-volume zero-mass limit

The fixed-volume gradient gap controls the resolvent projection onto constants
and hence the limit of the pairing in L6277–L6281.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal

namespace SigmaModel.FormCalc.Mass

open Bg

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

theorem one_inner [IsProbabilityMeasure ν] :
    ⟪funCls ν (fun _ => (1 : ℂ)), funCls ν (fun _ => (1 : ℂ))⟫_ℂ = 1 := by
  let e : FormSp ℂ ν 0 := funCls ν (fun _ => 1)
  have he : IsClass e (fun _ => funArr 1) :=
    FiniteGap.funCls_isClass (F := fun _ => (1 : ℂ)) contDiff_const
  change ⟪e.val, e.val⟫_ℂ = 1
  rw [L2.inner_def]
  calc
    _ = ∫ _ : Config ι n, (1 : ℂ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [he] with q hq
      change e.val q = arr (funArr 1) at hq
      rw [hq, PiLp.inner_apply]
      simp [arr, funArr]
    _ = _ := by simp

private theorem scalar_projection_gap [IsProbabilityMeasure ν]
    (C : ℝ≥0)
    (hgap : ∀ (u : FormSp ℂ ν 0) (d : FormSp ℂ ν 1),
      WithLp.toLp 2 (u, d) ∈ extGraph ℂ ν (fun _ => 1) 0 →
      ⟪funCls ν (fun _ => (1 : ℂ)), u⟫_ℂ = 0 → ‖u‖ ≤ C * ‖d‖)
    (f : FormSp ℂ ν 0) {s : ℝ} (hs : 0 < s) :
    let e : FormSp ℂ ν 0 := funCls ν (fun _ => 1)
    let m := minPair (extGraph ℂ ν (fun _ => s⁻¹) 0) f
    ‖m.fst - ⟪e, f⟫_ℂ • e‖ ≤ (C : ℝ) * s * ‖f‖ := by
  intro e m
  let G := extGraph ℂ ν (fun _ => 1) 0
  let K := extGraph ℂ ν (fun _ => s⁻¹) 0
  have heG : WithLp.toLp 2 (e, (0 : FormSp ℂ ν 1)) ∈ G := FiniteGap.const_graph 1
  have heK : WithLp.toLp 2 (e, (0 : FormSp ℂ ν 1)) ∈ K := by
    simpa only [smul_zero] using
      (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') e (0 : FormSp ℂ ν 1)).1 heG
  have ha := Response.minPair_adj K f _ heK
  change ⟪f - m.fst, e⟫_ℂ = ⟪m.snd, (0 : FormSp ℂ ν 1)⟫_ℂ at ha
  have hm : ⟪e, m.fst⟫_ℂ = ⟪e, f⟫_ℂ := by
    have h := congrArg (starRingEnd ℂ) ha
    simp only [inner_conj_symm, inner_zero_left, inner_sub_right, sub_eq_zero] at h
    exact h.symm
  have hmem : WithLp.toLp 2 (m.fst, (s : ℂ) • m.snd) ∈ G := by
    apply (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') _ _).2
    have hscale : ((s⁻¹ : ℝ) : ℂ) • ((s : ℂ) • m.snd) = m.snd := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
    change WithLp.toLp 2 (m.fst, ((s⁻¹ : ℝ) : ℂ) • ((s : ℂ) • m.snd)) ∈ K
    rw [hscale]
    exact Response.minPair_mem K f
  have hcent : WithLp.toLp 2 (m.fst - ⟪e, f⟫_ℂ • e, (s : ℂ) • m.snd) ∈ G := by
    have h := G.sub_mem hmem (G.smul_mem ⟪e, f⟫_ℂ heG)
    change WithLp.toLp 2 (m.fst - ⟪e, f⟫_ℂ • e,
      (s : ℂ) • m.snd - ⟪e, f⟫_ℂ • (0 : FormSp ℂ ν 1)) ∈ G at h
    simpa only [smul_zero, sub_zero] using h
  have ho : ⟪e, m.fst - ⟪e, f⟫_ℂ • e⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right (𝕜 := ℂ) e e ⟪e, f⟫_ℂ, hm,
      show ⟪e, e⟫_ℂ = 1 from one_inner,
      mul_one, sub_self]
  have hnorm : ‖m.snd‖ ≤ ‖f‖ := by
    refine (WithLp.norm_snd_le (FormSp ℂ ν 0) m).trans ?_
    exact (K.norm_starProjection_apply_le (WithLp.toLp 2 (f, 0))).trans_eq
      (WithLp.norm_toLp_fst 2 (FormSp ℂ ν 0) (FormSp ℂ ν 1) f)
  calc
    _ ≤ C * ‖(s : ℂ) • m.snd‖ := hgap _ _ hcent ho
    _ = (C : ℝ) * s * ‖m.snd‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (mul_nonneg C.coe_nonneg hs.le)

theorem pairing_limit [IsProbabilityMeasure ν]
    (C : ℝ≥0)
    (hgap : ∀ (u : FormSp ℂ ν 0) (d : FormSp ℂ ν 1),
      WithLp.toLp 2 (u, d) ∈ extGraph ℂ ν (fun _ => 1) 0 →
      ⟪funCls ν (fun _ => (1 : ℂ)), u⟫_ℂ = 0 → ‖u‖ ≤ C * ‖d‖)
    (g f : FormSp ℂ ν 0) :
    Tendsto (fun z => massPairing ν z g f) (𝓝[>] 0) (𝓝 (massPairing ν 0 g f)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (a := fun z : ℝ => ‖g‖ * ((C : ℝ) * √z * ‖f‖))
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with z hz
    have hz' : 0 < z := hz
    let e : FormSp ℂ ν 0 := funCls ν (fun _ => 1)
    let m := minPair (extGraph ℂ ν (fun _ => (√z)⁻¹) 0) f
    have heq : massPairing ν z g f - massPairing ν 0 g f =
        -⟪g, m.fst - ⟪e, f⟫_ℂ • e⟫_ℂ := by
      simp only [massPairing, ite_eq_left hz', ite_eq_right (lt_irrefl (0 : ℝ))]
      change ⟪g, f - m.fst⟫_ℂ - (⟪g, f⟫_ℂ - ⟪g, e⟫_ℂ * ⟪e, f⟫_ℂ) = _
      rw [inner_sub_right, inner_sub_right, inner_smul_right (𝕜 := ℂ) g e ⟪e, f⟫_ℂ]
      ring
    rw [heq, norm_neg]
    exact (norm_inner_le_norm g _).trans
      (mul_le_mul_of_nonneg_left (scalar_projection_gap C hgap f (Real.sqrt_pos.2 hz'))
        (norm_nonneg _))
  · have h : Tendsto (fun z : ℝ => √z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using ((h.const_mul (C : ℝ)).mul_const ‖f‖).const_mul ‖g‖

end SigmaModel.FormCalc.Mass
