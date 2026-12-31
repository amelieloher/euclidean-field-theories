module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.UniformLimit.Susceptibility
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Mathlib.Topology.Algebra.Order.Field

/-!
# The running mass with values in `[0,∞]`

Paper `paper/phi44eps.tex`, line 2453. The number `level = d_R χ_R` in `[0,∞]` is `y_R` if `χ_R < ∞`, and `∞` if `χ_R = ∞`. It is a continuous function of the mass and the length and decreases in the mass, and the strip
`χ_R < ∞`, `|y_R - 1| ≤ δ` is a closed interval of its values.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CriticalMassFlow

/-- `d_R χ_R` in `[0,∞]`. -/
@[expose] noncomputable def level (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ℝ≥0∞ := ENNReal.ofReal (cutMass ε R) * cutSusceptibility ε g lam R

variable {ε : ℝ} {g : ℝ≥0∞} {lam lam' R δ : ℝ}

theorem dMass_pos (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : 0 < cutMass ε R := Cutoff.cutMass_pos hε.1 hε.2 hR

theorem level_eq (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : level ε g lam R = ENNReal.ofReal (runningMass ε g lam R) := by
  rw [level, runningMass, ENNReal.ofReal_mul (dMass_pos hε hR).le, cutChi, ENNReal.ofReal_toReal hχ.ne]

theorem level_lt_top_iff (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : level ε g lam R < ⊤ ↔ cutSusceptibility ε g lam R < ⊤ := by
  refine ⟨fun h => ?_, fun h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  by_contra hn
  rw [level, not_lt_top_iff.1 hn, ENNReal.mul_top (ENNReal.ofReal_pos.2 (dMass_pos hε hR)).ne'] at h
  exact lt_irrefl _ h

/-- A positive real number `y_R` belongs to a finite susceptibility. -/
theorem chi_lt_top_of_pos (h : 0 < runningMass ε g lam R) : cutSusceptibility ε g lam R < ⊤ := by
  by_contra hn
  rw [runningMass, cutChi, not_lt_top_iff.1 hn, ENNReal.toReal_top, mul_zero] at h
  exact lt_irrefl _ h

/-- The strip is an interval of values. -/
theorem mem_strip_iff (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hδ : δ < 1) (hδ0 : 0 < δ) :
    level ε g lam R ∈ Icc (ENNReal.ofReal (1 - δ)) (ENNReal.ofReal (1 + δ)) ↔ cutSusceptibility ε g lam R < ⊤ ∧ |runningMass ε g lam R - 1| ≤ δ := by
  constructor
  · intro h
    have hχ := (level_lt_top_iff hε hR).1 (h.2.trans_lt ENNReal.ofReal_lt_top)
    rw [level_eq hε hR hχ] at h
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h.2
    have h2 := (ENNReal.ofReal_le_ofReal_iff' .. ).1 h.1
    refine ⟨hχ, abs_le.2 ⟨?_, by linarith⟩⟩
    rcases h2 with h2 | h2 <;> linarith
  · rintro ⟨hχ, h⟩
    rw [level_eq hε hR hχ]
    have h1 := abs_le.1 h
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [h1.1]), ENNReal.ofReal_le_ofReal (by linarith [h1.2])⟩

/-- `y_R` as a real number from a value of `level`. -/
theorem runningMass_eq_of_level (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a) (h : level ε g lam R = ENNReal.ofReal a) :
    cutSusceptibility ε g lam R < ⊤ ∧ runningMass ε g lam R = a := by
  have hχ := (level_lt_top_iff (g := g) (lam := lam) hε hR).1 (h ▸ ENNReal.ofReal_lt_top)
  refine ⟨hχ, ?_⟩
  rw [level_eq hε hR hχ] at h
  have h0 : 0 ≤ runningMass ε g lam R := mul_nonneg (dMass_pos hε hR).le ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff h0 ha).1 h

/-- `χ_R` decreases in the mass, and it is at most the susceptibility without cutoff. -/
theorem chi_antitone (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (h : IsFerroParam g (-lam)) (h' : IsFerroParam g (-lam')) (hle : lam ≤ lam') :
    cutSusceptibility ε g lam' R ≤ cutSusceptibility ε g lam R ∧ cutSusceptibility ε g lam R ≤ susceptibility ε g lam 0 := by
  have hR' := ENNReal.ofReal_pos.2 hR
  have h1 := ((freeLawLimitsMonotone ε hε g lam _ h hR').2.2.2.2 _ lam' hR' le_rfl hle h').1
  have h2 := ((freeLawLimitsMonotone ε hε g lam ⊤ h ENNReal.zero_lt_top).2.2.2.2 _ lam hR' le_top le_rfl h).1
  rw [chiTop_ofReal ε g lam' hR, chiTop_ofReal ε g lam hR] at h1
  rw [chiTop_ofReal ε g lam hR, chiTop_top] at h2
  exact ⟨h1, h2⟩

theorem level_antitone (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (h : IsFerroParam g (-lam)) (h' : IsFerroParam g (-lam')) (hle : lam ≤ lam') :
    level ε g lam' R ≤ level ε g lam R := mul_le_mul_right (chi_antitone hε hR h h' hle).1 _

/-- `level` is continuous in the mass and the length. -/
theorem continuousOn_level (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (g : ℝ≥0∞) : ContinuousOn (fun q : ℝ × ℝ => level ε g q.1 q.2) {q | IsFerroParam g (-q.1) ∧ 0 < q.2} := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => cutSusceptibility ε g q.1 q.2) {q | IsFerroParam g (-q.1) ∧ 0 < q.2} := by
    have h2 : Continuous fun q : ℝ × ℝ => (q.1, ENNReal.ofReal q.2) := continuous_fst.prodMk (ENNReal.continuous_ofReal.comp continuous_snd)
    exact ((susceptibilityContinuous.2 ε hε g).comp h2.continuousOn fun q hq => ⟨hq.1, ENNReal.ofReal_pos.2 hq.2⟩).congr
      fun q hq => (chiTop_ofReal ε g q.1 hq.2).symm
  intro q hq
  have h3 : ContinuousAt (fun q : ℝ × ℝ => cutMass ε q.2) q :=
    ((Real.continuousAt_rpow_const q.2 _ (.inl hq.2.ne')).comp continuousAt_snd).div_const _
  exact ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.continuousAt.comp h3).tendsto.mono_left nhdsWithin_le_nhds)
    (.inl (ENNReal.ofReal_pos.2 (dMass_pos hε hq.2)).ne') (h1 q hq) (.inr ENNReal.ofReal_ne_top)

/-- The masses of the model are an interval. -/
theorem ordConnected_masses (g : ℝ≥0∞) : OrdConnected {lam : ℝ | IsFerroParam g (-lam)} :=
  ⟨fun _ ha _ hb _ hx => ⟨ha.1, fun ht => (hb.2 ht).trans_le (neg_le_neg hx.2)⟩⟩

end Phi44Eps.Proofs.CriticalMassFlow
