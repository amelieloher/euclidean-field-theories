module

public import SigmaModel.Statements.Join.Variation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Jointly smooth variation curves for JoinStepTaylor
Lemma B, replacing P2:L4162–4171.
A smooth ambient extension agrees with the normalized curve at unit inputs.
-/

public section

namespace SigmaModel.JoinTaylor

open Set

noncomputable section

abbrev Params := Amb 3 × Amb 3 × ℝ

@[expose] def params (c w : Sph 3) (X : ℝ) : Params := (c, w, X)

theorem params_center (c w : Sph 3) (X : ℝ) :
    (params c w X).1 = (c : Amb 3) := rfl

def paramSet : Set Params :=
  Metric.sphere 0 1 ×ˢ (Metric.sphere 0 1 ×ˢ Icc 0 1)

theorem compact_params : IsCompact paramSet :=
  (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)

theorem params_mem (c w : Sph 3) {X : ℝ} (hX : X ∈ Icc 0 1) :
    params c w X ∈ paramSet :=
  ⟨c.property, w.property, hX⟩

private def raw (a : Fin 3) (p : Params × ℝ) : Amb 3 :=
  let c := p.1.1
  let w := p.1.2.1
  let X := p.1.2.2
  let t := p.2
  w + (t * X) • (joinBond c w • EuclideanSpace.single a (1 : ℝ) -
    w a • (w - c)) +
    (t ^ 2 * X ^ 2 / 2) • (((1 + joinBond c w) / 3) •
      (c - inner ℝ c w • w))

private theorem raw_agrees (c w : Sph 3) (a : Fin 3) (X t : ℝ) :
    raw a (params c w X, t) = joinRaw c w a X t := rfl

private theorem inner_raw (c w : Sph 3) (a : Fin 3) (X t : ℝ) :
    inner ℝ (w : Amb 3) (joinRaw c w a X t) = 1 := by
  have hw : inner ℝ (w : Amb 3) (w : Amb 3) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  have hc : inner ℝ (w : Amb 3) (c : Amb 3) = inner ℝ (c : Amb 3) (w : Amb 3) :=
    real_inner_comm _ _
  simp only [joinRaw, joinVector, joinDrift, joinDefect, joinBond, inner_add_right,
    inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right, hw, hc,
    RCLike.conj_to_real]
  ring

theorem curve_norm (c w : Sph 3) (a : Fin 3) (X t : ℝ) :
    ‖joinCurve c w a X t‖ = 1 := by
  have hn : joinRaw c w a X t ≠ 0 := by
    intro h
    have hi := inner_raw c w a X t
    rw [h, inner_zero_right] at hi
    norm_num at hi
  rw [joinCurve, Compact.hat, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem curve_zero (c w : Sph 3) (a : Fin 3) (X : ℝ) :
    joinCurve c w a X 0 = w := by
  simp [joinCurve, joinRaw, Compact.hat]

private def denom (a : Fin 3) (p : Params × ℝ) : ℝ :=
  ‖raw a p‖ ^ 2 + (1 - inner ℝ p.1.2.1 (raw a p)) ^ 2

private theorem denom_pos (a : Fin 3) (p : Params × ℝ) : 0 < denom a p := by
  unfold denom
  by_cases h : raw a p = 0
  · simp [h]
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) _) (sq_nonneg _)

def curve (a : Fin 3) (p : Params × ℝ) : Amb 3 :=
  (Real.sqrt (denom a p))⁻¹ • raw a p

theorem curve_agrees (c w : Sph 3) (a : Fin 3) (X t : ℝ) :
    curve a (params c w X, t) = joinCurve c w a X t := by
  unfold curve denom
  rw [raw_agrees]
  change (Real.sqrt (‖joinRaw c w a X t‖ ^ 2 +
    (1 - inner ℝ (w : Amb 3) (joinRaw c w a X t)) ^ 2))⁻¹ •
      joinRaw c w a X t = joinCurve c w a X t
  rw [inner_raw]
  simp [joinCurve, Compact.hat, Real.sqrt_sq (norm_nonneg _)]

private theorem raw_smooth (a : Fin 3) (k : ℕ) : ContDiff ℝ k (raw a) := by
  have hc : ContDiff ℝ k (fun p : Params × ℝ => p.1.1) := by fun_prop
  have hw : ContDiff ℝ k (fun p : Params × ℝ => p.1.2.1) := by fun_prop
  have hi := hc.inner ℝ hw
  unfold raw joinBond
  dsimp only
  fun_prop

private theorem denom_smooth (a : Fin 3) (k : ℕ) : ContDiff ℝ k (denom a) := by
  unfold denom
  have hr := raw_smooth a k
  have h := hr.norm_sq (𝕜 := ℝ)
  have hw : ContDiff ℝ k (fun p : Params × ℝ => p.1.2.1) := by fun_prop
  have hi := hw.inner ℝ hr
  exact h.add ((contDiff_const.sub hi).pow 2)

theorem curve_smooth (a : Fin 3) (k : ℕ) : ContDiff ℝ k (curve a) := by
  unfold curve
  exact (((denom_smooth a k).sqrt (fun p => (denom_pos a p).ne')).inv
    (fun p => (Real.sqrt_pos.2 (denom_pos a p)).ne')).smul (raw_smooth a k)

end

end SigmaModel.JoinTaylor
