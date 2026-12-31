module

public import KPZ.Statements.SHF.Stationary

/-!
# Proposition 4.1 of the SHF paper: the setting (e.seq)

`paper-shf/sections/04-stationary.tex:7-11`: in units of `R_*` (`θ = θ_*`, `R_* = 1`) the data of
Theorem A satisfy (e.seq): `ε_k → 0`, `v_k = 2π/|log ε_k| ≤ 1`, `L_k → ∞`, `L_k ≥ 8`.
* `IsSeq S`: the two inequalities of (e.seq) (the others are fields of `StationarySequence`);
* `eps_eq`: `ε_k = e^{-2π/v_k}`;
* `tendsto_v`: for any length `R > 0`, `ε_k e^{2π/v_k} = R` and `ε_k → 0` force `v_k → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- `R_*(θ_*) = 1`. -/
public theorem unitLength_thetaStar (η : Mollifier) : unitLength η (thetaStar η) = 1 := by
  simp [unitLength]

/-- The inequalities of (e.seq): `v_k ≤ 1` and `L_k ≥ 8`. -/
public structure IsSeq (S : StationarySequence η (unitLength η (thetaStar η))) : Prop where
  v_le : ∀ k, S.v k ≤ 1
  side_ge : ∀ k, 8 ≤ S.side k

/-- `ε_k = e^{-2π/v_k}`: the equation is in units of `R_*`. -/
public theorem eps_eq (S : StationarySequence η (unitLength η (thetaStar η))) (k : ℕ) :
    S.eps k = refCutoff (S.v k) := by
  have h : lengthOf (S.eps k) (S.v k) = 1 := (S.length_eq k).trans (unitLength_thetaStar η)
  rw [lengthOf] at h
  rw [refCutoff, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

/-- The measures in units of `R_*`: `ν^{(k)}_t = e^{H_t - F_1(H_0, 0)} dx`. -/
public theorem measure_eq (S : StationarySequence η (unitLength η (thetaStar η))) (k : ℕ)
    (t : ℝ) : S.measure k t = heightMeasure (S.H k) 1 t :=
  congrArg (fun R => heightMeasure (S.H k) R t) (unitLength_thetaStar η)

/-- The smoothing lengths are below `1`. -/
public theorem eps_lt_one (S : StationarySequence η (unitLength η (thetaStar η))) (k : ℕ) :
    S.eps k < 1 := by
  rw [eps_eq, refCutoff, Real.exp_lt_one_iff, neg_lt_zero]
  exact div_pos Real.two_pi_pos (S.v_pos k)

/-- The side of the torus is positive and finite, and the smoothing length is below it. -/
public theorem side_facts {S : StationarySequence η (unitLength η (thetaStar η))} (hS : IsSeq S)
    (k : ℕ) : 0 < ENNReal.ofReal (S.side k) ∧ ENNReal.ofReal (S.side k) < ⊤ ∧
      ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) :=
  ⟨ENNReal.ofReal_pos.2 (lt_of_lt_of_le (by norm_num) (hS.side_ge k)), ENNReal.ofReal_lt_top,
    ENNReal.ofReal_le_ofReal (by linarith [eps_lt_one S k, hS.side_ge k])⟩

/-- For any length `R > 0`, the strengths tend to zero. -/
public theorem tendsto_v {R : ℝ} (hR : 0 < R) (S : StationarySequence η R) :
    Tendsto S.v atTop (𝓝 0) := by
  have hlog : ∀ k, 2 * Real.pi / S.v k = Real.log (R / S.eps k) := by
    intro k
    have h := S.length_eq k
    rw [lengthOf] at h
    have hε := S.eps_pos k
    have h' : R / S.eps k = Real.exp (2 * Real.pi / S.v k) := by
      rw [div_eq_iff hε.ne', mul_comm]
      exact h.symm
    rw [h', Real.log_exp]
  have hε : Tendsto S.eps atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ S.tendsto_eps
      (Eventually.of_forall S.eps_pos)
  have h1 : Tendsto (fun k => R / S.eps k) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp hε).const_mul_atTop hR
  have h2 : Tendsto (fun k => 2 * Real.pi / S.v k) atTop atTop := by
    simp_rw [hlog]
    exact Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun k => 2 * Real.pi / (2 * Real.pi / S.v k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  refine h3.congr fun k => ?_
  field_simp [(S.v_pos k).ne']

end KPZ.SHF.StationaryProof
