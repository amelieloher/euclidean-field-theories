module

public import YMFlow.M2.Proofs.SmallBall.Group
public import Mathlib.Topology.Maps.Proper.Basic
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.SUChart.SUChart03

/-!
# SmallBall, helper: the event of Lemma 7.6 is closed (07:394)

If the condition on the logarithm forces `|W| ≤ c₁/2` (`hforce`), the event is the projection to the
field of the set of pairs `(g, U)` with `|(gU)_e| ≤ c₁/2` and the condition on `log (gU)_e`, which is
closed since the logarithm is continuous on `{|V| < c₁}`; the gauges form a compact space
(`isClosedMap_snd_of_compactSpace`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ}

theorem continuous_gaugeAct_link {L : ℕ+} (e : Link (Torus L)) :
    Continuous fun q : Gauge (Torus L) N × Field (Torus L) (SU N) => gaugeAct q.1 q.2 e := by
  unfold gaugeAct
  fun_prop

theorem isClosed_logSet {c₁ : ℝ} (hL : LogRadius N c₁) (a r : ℝ) (B : Lie N) :
    IsClosed {W : SU N | absSU W ≤ c₁ / 2 ∧ ‖a • logSU W - B‖ ≤ r} := by
  have hc₁ := hL.1
  have h1 : IsClosed {W : SU N | absSU W ≤ c₁ / 2} := isClosed_le Lib.Misc.continuous_absSU continuous_const
  have hf : Continuous fun X : Lie N => ‖a • X - B‖ :=
    ((continuous_id.const_smul a).sub continuous_const).norm
  have h2 : IsClosed {X : Lie N | ‖a • X - B‖ ≤ r} := isClosed_le hf continuous_const
  have hcont : ContinuousOn (logSU : SU N → Lie N) {W | absSU W ≤ c₁ / 2} :=
    (Lib.SUChart.continuousOn_logSU hL).mono fun W hW => lt_of_le_of_lt hW (half_lt_self hc₁)
  have h3 := hcont.preimage_isClosed_of_isClosed h1 h2
  have e : {W : SU N | absSU W ≤ c₁ / 2 ∧ ‖a • logSU W - B‖ ≤ r} =
      {W : SU N | absSU W ≤ c₁ / 2} ∩ logSU ⁻¹' {X : Lie N | ‖a • X - B‖ ≤ r} := rfl
  rw [e]
  exact h3

/-- **The event is closed.** -/
theorem isClosed_event {L : ℕ+} {c₁ : ℝ} (hL : LogRadius N c₁) (Y : Link (Torus L) → Prop)
    (B : Field (Torus L) (Lie N)) (a r : ℝ)
    (hforce : ∀ e, Y e → ∀ W : SU N, absSU W < c₁ → ‖a • logSU W - B e‖ ≤ r → absSU W ≤ c₁ / 2) :
    IsClosed {U : Field (Torus L) (SU N) | ∃ g : Gauge (Torus L) N, ∀ e, Y e →
      absSU (gaugeAct g U e) < c₁ ∧ ‖a • logSU (gaugeAct g U e) - B e‖ ≤ r} := by
  have hc₁ := hL.1
  set K : Set (Gauge (Torus L) N × Field (Torus L) (SU N)) :=
    ⋂ e, ⋂ (_ : Y e), (fun q : Gauge (Torus L) N × Field (Torus L) (SU N) => gaugeAct q.1 q.2 e) ⁻¹'
      {W : SU N | absSU W ≤ c₁ / 2 ∧ ‖a • logSU W - B e‖ ≤ r} with hK
  have hKc : IsClosed K :=
    isClosed_iInter fun e => isClosed_iInter fun _ =>
      (isClosed_logSet hL a r (B e)).preimage (continuous_gaugeAct_link e)
  have hE : {U : Field (Torus L) (SU N) | ∃ g : Gauge (Torus L) N, ∀ e, Y e →
      absSU (gaugeAct g U e) < c₁ ∧ ‖a • logSU (gaugeAct g U e) - B e‖ ≤ r} = Prod.snd '' K := by
    ext U
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨(g, U), ?_, rfl⟩
      simp only [hK, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
      exact fun e he => ⟨hforce e he _ (hg e he).1 (hg e he).2, (hg e he).2⟩
    · rintro ⟨⟨g, U'⟩, hq, rfl⟩
      simp only [hK, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq] at hq
      exact ⟨g, fun e he => ⟨lt_of_le_of_lt (hq e he).1 (half_lt_self hc₁), (hq e he).2⟩⟩
  rw [hE]
  exact isClosedMap_snd_of_compactSpace K hKc

end YMFlow.M2.Proofs.SmallBall
