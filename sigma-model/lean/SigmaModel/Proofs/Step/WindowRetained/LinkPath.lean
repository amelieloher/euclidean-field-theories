module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets
public import SigmaModel.Proofs.Step.WindowRetained.AttachmentJets
public import SigmaModel.Proofs.Exp.MatrixTerms.Degree

/-! Linkwise polynomial envelopes for both spin fields moving along a path,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical ExpMatrixTerms LiftFlatScore
open scoped Matrix

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] 
  {x : D} {R : ℝ}

/-- A fixed alternating word of scalar links inherits their common entry budget. -/
theorem paired_path_jet (C N : D → Matrix I I ℝ) (a b : I)
    (hC : LiftFlatScore.JetAt 8 (fun t => C t a b) x R) (hN : LiftFlatScore.JetAt 8 (fun t => N
        t a b) x R)
    (j : ℕ) (i : Fin (2 * j)) :
    LiftFlatScore.JetAt 8 (fun t => pairedLinks (C t) (N t) j i a b) x R := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact hC
    · exact hN
    · exact ih

theorem final_path_jet (C N Z : D → Matrix I I ℝ) (a b : I)
    (hC : LiftFlatScore.JetAt 8 (fun t => C t a b) x R) (hN : LiftFlatScore.JetAt 8 (fun t => N
        t a b) x R)
    (hZ : LiftFlatScore.JetAt 8 (fun t => Z t a b) x R) (j : ℕ) (i : Fin (2 * j + 2)) :
    LiftFlatScore.JetAt 8 (fun t => finalLinks (C t) (N t) (Z t) j i a b) x R := by
  induction j with
  | zero => fin_cases i <;> assumption
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · exact hC
    · exact hN
    · exact ih

/-- The radial chord link is quadratic in the difference of the parent spins. -/
theorem radial_path_jet {n : ℕ} (p q : D → Amb n) (c K : ℝ) (hK : 1 ≤ K)
    (hR : 1 ≤ R) (hc : |c| ≤ K)
    (hp : LiftFlatScore.JetAt 8 p x R) (hq : LiftFlatScore.JetAt 8 q x R) :
    LiftFlatScore.JetAt 8 (fun t => -(c / 2) * ‖p t - q t‖ ^ 2) x
      (2 ^ 10 * K * R ^ 4) := by
  have h := (sq_difference_path_jet p q x R hp hq).smul (-(c / 2))
  apply h.mono
  simp only [Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hR' : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  calc
    _ ≤ K * (2 ^ 10 * R ^ 2) := by gcongr; linarith
    _ = (2 ^ 10 * K) * R ^ 2 := by ring
    _ ≤ 2 ^ 10 * K * R ^ 4 := mul_le_mul_of_nonneg_left hR' (by positivity)

/-- The tangent link is the inner product of a polynomial projection with a sampled
coordinate or a mean. -/
theorem endpoint_path_jet {n : ℕ} (p q z : D → Amb n) (c K : ℝ) (hK : 1 ≤ K)
    (hR : 1 ≤ R) (hc : |c| ≤ K)
    (hp : LiftFlatScore.JetAt 8 p x R) (hq : LiftFlatScore.JetAt 8 q x R) (hz :
        LiftFlatScore.JetAt 8 z x R) :
    LiftFlatScore.JetAt 8 (fun t => inner ℝ (c • tang (p t) (q t)) (z t)) x
      ((2 ^ 8 * (1 + 2 ^ 16)) * K * R ^ 4) := by
  have h := ((tangent_jet hp hq).smul c).inner hz
  apply h.mono
  rw [Real.norm_eq_abs]
  have hR' : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  calc
    _ ≤ 2 ^ 8 * (K * (R ^ 3 + 2 ^ 8 * (2 ^ 8 * R * R) * R)) * R := by gcongr
    _ = _ := by ring

end SigmaModel.WindowRetained
