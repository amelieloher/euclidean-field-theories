module

public import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Statements.Bg.Forms.Mixed

/-!
# Weak minimum-pair equations for ScreenLocalTail
The two equations of L5752–L5756 tested against the squared label cutoffs of L5788.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenLocalTail

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

theorem pair_equations (w : ι → ℝ) (U dB : FormSp ℝ ν 1)
    (B : FormSp ℝ ν 0) (dU : FormSp ℝ ν 2)
    (hU : WithLp.toLp 2 (U, dU) ∈ extGraph ℝ ν w 1)
    (hB : WithLp.toLp 2 (B, dB) ∈ extGraph ℝ ν w 0)
    (hδ : GraphAdjoint (extGraph ℝ ν w 0) U B) :
    let m := minPair (extGraph ℝ ν w 1) U
    GraphAdjoint (extGraph ℝ ν w 0) m.fst B ∧
    WithLp.toLp 2 (m.fst, m.snd) ∈ extGraph ℝ ν w 1 ∧
    GraphAdjoint (extGraph ℝ ν w 1) m.snd (U - m.fst) ∧
    WithLp.toLp 2 (m.snd, 0) ∈ extGraph ℝ ν w 2 ∧
    (∀ (Y : FormSp ℝ ν 1) (b : FormSp ℝ ν 0) (d : FormSp ℝ ν 2),
      GraphAdjoint (extGraph ℝ ν w 0) Y b →
      WithLp.toLp 2 (Y, d) ∈ extGraph ℝ ν w 1 →
      ⟪Y, m.fst⟫_ℝ + (⟪b, B⟫_ℝ + ⟪d, m.snd⟫_ℝ) = ⟪Y, U⟫_ℝ + ⟪Y, dB⟫_ℝ) ∧
    (∀ (T : FormSp ℝ ν 2) (z : FormSp ℝ ν 1),
      GraphAdjoint (extGraph ℝ ν w 1) T z →
      ⟪T, m.snd⟫_ℝ + ⟪z, U - m.fst⟫_ℝ = ⟪T, dU⟫_ℝ) := by
  let m := minPair (extGraph ℝ ν w 1) U
  have hm := (MinPairResidual.proof ℝ _ _ (extGraph ℝ ν w 1) U).1
  have hYm : WithLp.toLp 2 (m.fst, m.snd) ∈ extGraph ℝ ν w 1 := by
    simpa only [RCLike.ofReal_one, one_smul, WithLp.toLp_ofLp] using hm.1
  have hTm : GraphAdjoint (extGraph ℝ ν w 1) m.snd (U - m.fst) := hm.2
  have hdd := (ExtGraphComplex.proof ℝ ι n 1 ν w).1 _ _ hYm
  have hδδ := (ExtGraphComplex.proof ℝ ι n 0 ν w).2 _ _ hTm
  have hδY : GraphAdjoint (extGraph ℝ ν w 0) m.fst B := by
    intro Q hQ
    have h := hδδ Q hQ
    rw [inner_zero_left, inner_sub_left] at h
    exact (hδ Q hQ).trans (sub_eq_zero.mp h.symm)
  refine ⟨hδY, hYm, hTm, hdd, ?_, ?_⟩
  · intro Y b d hb hd
    have h1 := hb _ hB
    have h2 := hTm _ hd
    change ⟪b, B⟫_ℝ = ⟪Y, dB⟫_ℝ at h1
    change ⟪U - m.fst, Y⟫_ℝ = ⟪m.snd, d⟫_ℝ at h2
    rw [inner_sub_left, ← real_inner_comm U Y, ← real_inner_comm m.fst Y,
      ← real_inner_comm m.snd d] at h2
    change ⟪Y, m.fst⟫_ℝ + (⟪b, B⟫_ℝ + ⟪d, m.snd⟫_ℝ) = ⟪Y, U⟫_ℝ + ⟪Y, dB⟫_ℝ
    linarith
  · intro T z hT
    have ha := hT _ hU
    have hb := hT _ hYm
    change ⟪z, U⟫_ℝ = ⟪T, dU⟫_ℝ at ha
    change ⟪z, m.fst⟫_ℝ = ⟪T, m.snd⟫_ℝ at hb
    change ⟪T, m.snd⟫_ℝ + ⟪z, U - m.fst⟫_ℝ = ⟪T, dU⟫_ℝ
    rw [inner_sub_right]
    linarith

end SigmaModel.ScreenLocalTail
