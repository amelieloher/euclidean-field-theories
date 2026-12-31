module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionRay
public import SigmaModel.Proofs.Drift.OneStep.CorrectionLineJets
import SigmaModel.Proofs.Drift.OneStep.SchurLineTransfer

/-!
# Uniform correction derivative bounds on short rays

L2341–L2348. Each finite correction derivative, multiplied by the
exponential entry weight, is bounded by the corresponding power
of the localized coordinate budget.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity

theorem square_correction_ray_bounds (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
        ∀ {J : Type} [Fintype J] (S : CorrectionCoordinates d J h) (u v : J → ℝ),
          IsDriftScalar F h 0 (S.scalar u) →
          driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).F ≤ ENNReal.ofReal U →
          driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).G ≤ ENNReal.ofReal U →
          ∃ e : ℝ, 0 < e ∧ ∀ s m : ℕ, m = 2 ∨ m = 4 ∨ m = 6 →
            ∀ (p : Fin 2) (j : ℕ), j ≤ 3 →
            let V := squarePeriods s
            driftTensorNorm V.dist c (fun I w => iteratedDeriv j (fun t : ℝ =>
              squareCorrections φ L s (S.input (u+t • (e • v))) m p I w) 0) ≤
              ENNReal.ofReal (C * (e * S.budget v) ^ j) := by
  obtain ⟨c,h₀,hc,hh₀,line⟩ := square_line_jet_bounds hReg d hd φ hφ F
  refine ⟨c,h₀,hc,hh₀,fun h hh hr => ?_⟩
  obtain ⟨ε,hε,L₀,line⟩ := line h hh hr
  refine ⟨L₀,fun L _ hL U hU => ?_⟩
  obtain ⟨C,hC,line⟩ := line L hL (U+1) (by positivity)
  refine ⟨27*C,by positivity,?_⟩
  intro J _ S u v hk hF hG
  obtain ⟨e,he,hk',hF',hG'⟩ := S.short_ray hh hε hU.le u v hk hF hG
  let A := S.input u
  let A' := S.input (u+e • v)
  let k := S.scalar u
  let k' := S.scalar (u+e • v)
  let r := fun x y : Lattice => euclNorm (y-x)
  have hInput (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor h (A.entry m) ∧ IsDriftTensor h (A'.entry m) ∧
      driftTensorNorm r h (A.entry m) ≤ ENNReal.ofReal (U+1) ∧
      driftTensorNorm r h (A'.entry m) ≤ ENNReal.ofReal (U+1) := by
    rcases hm with rfl | rfl
    · exact ⟨(S.input_local u).1,(S.input_local (u+e • v)).1,
        hF.trans (ENNReal.ofReal_le_ofReal (by linarith)),hF'⟩
    · exact ⟨(S.input_local u).2,(S.input_local (u+e • v)).2,
        hG.trans (ENNReal.ofReal_le_ofReal (by linarith)),hG'⟩
  have hδK := S.scalar_distance hh u (e • v)
  obtain ⟨hδF,hδG⟩ := S.tensor_distance u (e • v)
  have heB : S.budget (e • v) = e * S.budget v := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos he]
  have hδ : driftStripNorm (k'-k) h + driftTensorNorm r h (A'.F-A.F) +
      driftTensorNorm r h (A'.G-A.G) ≤ ENNReal.ofReal (3*(e*S.budget v)) := by
    refine (add_le_add (add_le_add hδK hδF) hδG).trans_eq ?_
    rw [heB, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨e,he,fun s m hm p j hj => ?_⟩
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let V := squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P V
  have hEq (t : ℝ) : (S.input (u+t • (e • v))).fold P = (A.fold P).mix (A'.fold P) t := by
    rw [S.input_fold hh, correctionFamily_line]
    simp only [A,A',S.input_fold hh]
  have h := line k k' A A' (scalar_rate_mono (by linarith) hε.le hk)
    (scalar_rate_mono (by linarith) le_rfl hk') (S.input_scalar u)
    (S.input_scalar (u+e • v)) hk.1 hk'.1 m hm hInput s p j hj 0 (by simp)
  have heq (I : Fin m → Site (s+3) (s+3)) (w : Fin m → Amb d) :
      (fun t : ℝ => squareCorrections φ L s (S.input (u+t • (e • v))) m p I w) =
        fun t =>
          let D := driftFiniteCorrections Q ((A.fold P).mix (A'.fold P) t) m
          (if p = 0 then D.1 else D.2) I w := by
    funext t
    change (let D := driftFiniteCorrections Q ((S.input (u+t • (e • v))).fold P) m
      (if p = 0 then D.1 else D.2) I w) = _
    rw [hEq]
  simp_rw [heq]
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left' hδ j) zero_le).trans ?_)
  have hb : 0 ≤ e * S.budget v := mul_nonneg he.le (S.budget_nonneg v)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hC.le, mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have hthree : (3:ℝ)^j ≤ 27 := by
    calc
      _ ≤ (3:ℝ)^3 := pow_le_pow_right₀ (by norm_num) hj
      _ = 27 := by norm_num
  calc
    _ = (C*3^j)*(e*S.budget v)^j := by ring
    _ ≤ (C*27)*(e*S.budget v)^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthree hC.le) (pow_nonneg hb j)
    _ = _ := by ring

end SigmaModel.DriftMapOneStepBounds
