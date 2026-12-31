module

public import YMFlow.M2.Proofs.SmallBall.Noise
public import YMFlow.M2.Proofs.SmallBall.Step
import YMFlow.Lib.Misc.Misc04

/-!
# SmallBall, helper: the lower bound of the law of `U_{m+1}` on the event (07:386-393)

On the event `𝒜` of `U_m`, with the gauge `g̃(U)` of Statement 5.11, every noise field with `ζ_e` in the
ball of radius `s` around `g(y)⁻¹ W₀ q_e⁻¹ g(y)` for the links `e` of `Y` gives a field of the event; these
balls have noise probability at least `haar{fd · 1 < s} e^{-P}`; so `P[E] ≥ ½ (haar{fd · 1 < s} e^{-P})^{#Y}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ} {ε : ℝ}

/-- **The lower bound for one flow.** -/
theorem law_ge (hN : 0 < N) {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def (m + 1))
    (E : Set (Field (Torus (F.side (m + 1))) (SU N))) (hE : MeasurableSet E)
    (Y : Finset (Link (Torus (F.side (m + 1)))))
    (A : Set (Field (Torus (F.side m)) (SU N))) (hAm : MeasurableSet A)
    (hA : (2 : ℝ≥0∞)⁻¹ ≤ F.law m hm.prev A)
    (gt : Field (Torus (F.side m)) (SU N) → Gauge (Torus (F.side m)) N) (Cq : ℝ)
    (hgt : ∀ U ∈ A, ∀ e ∈ Y,
      (∀ ω ω', K.Q (F.side_succ hm) (gaugeAct (gt U) U) ω e =
        K.Q (F.side_succ hm) (gaugeAct (gt U) U) ω' e) ∧
      ∀ ω, K.Q (F.side_succ hm) (gaugeAct (gt U) U) ω e =
          gt U (coarsePt (F.side_succ hm) e.1) * K.Q (F.side_succ hm) U ω e *
            (gt U (coarsePt (F.side_succ hm) e.tgt))⁻¹ ∧
        absSU (K.Q (F.side_succ hm) (gaugeAct (gt U) U) ω e) ≤ Cq)
    (W₀ : Link (Torus (F.side (m + 1))) → SU N) (s Pb : ℝ)
    (S : Link (Torus (F.side (m + 1))) → Set (SU N))
    (hS : ∀ e ∈ Y, ∀ W, fd W (W₀ e) < s → W ∈ S e)
    (hE' : ∀ V : Field (Torus (F.side (m + 1))) (SU N),
      (∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e ∈ Y, gaugeAct g V e ∈ S e) → V ∈ E)
    (hγ : 0 ≤ F.βs m)
    (hPb : ∀ e ∈ Y, F.βs m * ((s + fd (W₀ e) 1 + Real.sqrt N * Cq) ^ 2 / 2) ≤ Pb) :
    (2 : ℝ≥0∞)⁻¹ * (haarSU N {W | fd W 1 < s} * ENNReal.ofReal (Real.exp (-Pb))) ^ Y.card ≤
      F.law (m + 1) hm E := by
  set h := F.side_succ hm with hh
  haveI := isProbabilityMeasure_flowLaw K.b_pos K.βstar K.Q K.Q_meas F.n F.L' F.βs m hm.prev
  have hlaw : F.law (m + 1) hm =
      blockLaw h (K.Q h) (K.Q_meas h) (F.βs m) (F.law m hm.prev) := rfl
  rw [hlaw]
  set ω₀ : Ω (F.side (m + 1)) := fun _ => 0 with hω₀
  set P : Field (Torus (F.side m)) (SU N) → Link (Torus (F.side (m + 1))) → Set (SU N) :=
    fun U e => {ζ | fd ζ ((gt U (coarsePt h e.1))⁻¹ * W₀ e *
      (K.Q h (gaugeAct (gt U) U) ω₀ e)⁻¹ * gt U (coarsePt h e.1)) < s} with hP
  refine le_trans ?_ (blockLaw_ge h (K.Q h) (K.Q_meas h) (F.βs m) (F.law m hm.prev) E hE A hAm Y P
    (haarSU N {W | fd W 1 < s} * ENNReal.ofReal (Real.exp (-Pb))) ?_ ?_)
  · exact mul_le_mul_left hA _
  · intro U hU e he
    refine noiseLaw_ball_ge hγ _ s Pb fun ζ hζ => ?_
    obtain ⟨-, hQ⟩ := hgt U hU e he
    have hq : fd (K.Q h (gaugeAct (gt U) U) ω₀ e) 1 ≤ Real.sqrt N * Cq := by
      rw [fd_le_sqrt_absSU hN]
      exact mul_le_mul_of_nonneg_left (hQ ω₀).2 (Real.sqrt_nonneg _)
    have h1 : absSU ζ ≤ s + fd (W₀ e) 1 + Real.sqrt N * Cq := by
      refine (absSU_le_fd hN ζ).trans ((fd_triangle ζ ((gt U (coarsePt h e.1))⁻¹ * W₀ e *
        (K.Q h (gaugeAct (gt U) U) ω₀ e)⁻¹ * gt U (coarsePt h e.1)) 1).trans ?_)
      have := fd_center_le (gt U (coarsePt h e.1)) (K.Q h (gaugeAct (gt U) U) ω₀ e) (W₀ e)
      linarith [hζ.le]
    have h0 : 0 ≤ absSU ζ := Real.sqrt_nonneg _
    rw [Lib.Misc.rho_eq_absSU_sq]
    refine le_trans ?_ (hPb e he)
    refine mul_le_mul_of_nonneg_left ?_ hγ
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by norm_num)
  · intro U hU ζ hζ ω
    refine hE' _ ⟨fun y => gt U (coarsePt h y), fun e he => ?_⟩
    obtain ⟨hQ1, hQ2⟩ := hgt U hU e he
    rw [gauge_link h (K.Q h) U (gt U) e ω ω₀ (hQ1 ω ω₀) (hQ2 ω).1 ζ]
    refine hS e he _ ?_
    rw [fd_conj]
    exact hζ e he

end YMFlow.M2.Proofs.SmallBall
