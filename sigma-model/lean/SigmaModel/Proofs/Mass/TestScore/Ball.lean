module

public import SigmaModel.Statements.Mass.Rotation
public import SigmaModel.Proofs.Screen.GridScore.TileBounds
public import SigmaModel.Proofs.Screen.BallEnergy.Closed.ScreenBallEnergy
public import SigmaModel.Proofs.Lift.ResampleInitial.Moment

/-! Rotation label energies from the trace control, L6308–L6311. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.MassTestScore

open Bg FormCalc ScreenHoleLabelEnergy ScreenGridScore

private theorem trace_mean {n L j R : ℕ} [NeZero R] {β K : ℝ} {B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hβ : 0 < β) (hb : 0 < B j) (hK : 0 < K)
    (ht : MassTraceControl n L j R β 2 K B) (a : Site R R) :
    (∫ η, β * traceRatio β (L ^ j : ℕ) a (L ^ j) η ∂torusLaw β R R n) ≤
      K * B j / ((n : ℝ) - 1) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let ell := L ^ j
  have he : 0 < ell := pow_pos (by omega) _
  have he' : 0 < (ell : ℝ) := by exact_mod_cast he
  let T (η : Config (Site R R) n) :=
    traceCost (condLaw β (square a ell) η) (β / (ell : ℝ) ^ 2)
  have hn' : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht' := (ht j le_rfl a).2
  change eLpNorm T (ENNReal.ofReal 2) μ ≤ _ at ht'
  have ht2 : eLpNorm T 2 μ ≤ ENNReal.ofReal (K * B j / β) := by
    simpa using ht'
  have hmem : MemLp T 2 μ := by
    exact ht2.trans_lt ENNReal.ofReal_lt_top
  have hi := LiftInitial.integral_norm_le_of_eLpNorm_two μ T
    (hmem.integrable (by norm_num)) (by positivity) ht2
  have hmean : ∫ η, T η ∂μ ≤ K * B j / β :=
    (integral_mono (hmem.integrable (by norm_num))
      (hmem.integrable (by norm_num)).norm (fun η => le_abs_self (T η))).trans hi
  change (∫ η, β * (T η / ((n : ℝ) - 1)) ∂μ) ≤ _
  simp_rw [mul_div_assoc]
  rw [integral_const_mul, integral_div]
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn'.le
  exact (mul_le_mul_of_nonneg_left hmean hβ.le).trans_eq (by field_simp)

/-- Ball energies at the common speed, using disjoint square trials. -/
theorem ball_control (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L j R : ℕ) [NeZero R] (β K : ℝ) (B : ℕ → ℝ),
      2 ≤ L → 0 < β → 0 < B j → 0 < K → 3 ≤ R →
      MassTraceControl n L j R β 2 K B →
      ∀ (X Q : Finset (Site R R)), Tiles X (L ^ j) Q →
      ∀ (a : Fin n × Fin n), a ∈ planes n → ∀ (y : Site R R) (r : ℝ),
      (L ^ j : ℕ) ≤ r →
      let ell := L ^ j
      let V := fun η => screenRotation (condLaw β X η) β (fun _ : X => (ell : ℝ))
        Finset.univ (planeGen a.1 a.2)
      (ell : ℝ)^2 * (∫ η, ∑ x : X, if x.val ∈ screenBall X y r then
        labelCost (fun _ => (ell : ℝ) / √β) (V η) x else 0 ∂torusLaw β R R n) ≤
          C * K * B j * r^2 := by
  classical
  obtain ⟨C, hC, hball⟩ := ScreenBallEnergy.proof n hn
  refine ⟨9 * C, by positivity, ?_⟩
  intro L j R _ β K B hL hβ hb hK hR ht X Q hQ a ha y r hr ell V
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have he : 1 ≤ ell := Nat.pow_pos (by omega : 0 < L)
  have he' : (0 : ℝ) < ell := by exact_mod_cast he
  have hinv := (TorusDisintegration.proof n (by omega) β R R).2 X
  have hs := hball R R (Or.inr hR) (Or.inr hR) β ell r (9 * K * B j)
    hβ he hr (by positivity) X ∅ y (Finset.empty_subset _)
    Q (fun _ => (ell : ℝ)) (planeGen a.1 a.2) (plane_skew a)
    (fun b h => by simpa using tiles_subset hQ h) hQ.disjoint
    (fun _ => ⟨he', le_rfl⟩) (fun _ => 1) (fun _ => zero_le_one) continuous_const
    (fun _ _ _ => rfl) (fun _ => ⟨fun _ => 0, contDiff_const, fun _ _ _ => rfl,
      fun _ _ _ => rfl, by simp⟩) μ
  dsimp only at hs
  have hbound (t : ℝ) (hrt : r ≤ t) (Q' : Finset (Site R R)) (hQ' : Q' ⊆ Q)
      (hQt : Q'.biUnion (fun b => square b ell) ⊆ screenBall X y t) :
      (ell : ℝ)^2 * (∫ η, minCost (fun _ : X => (ell : ℝ) / √β)
        (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β
          (fun _ : X => (ell : ℝ)) (source X (Q'.biUnion fun b => square b ell))
          (planeGen a.1 a.2)) ∂μ) ≤ 9 * K * B j * t^2 := by
    let D := Q'.biUnion fun b => square b ell
    have hDX : D ⊆ X := hQt.trans (Finset.filter_subset _ _)
    have htiles : Tiles D ell Q' :=
      ⟨rfl, fun b hb c hc hne => hQ.disjoint b (hQ' hb) c (hQ' hc) hne⟩
    have h := integrated_tiles hn hβ ell he he' le_rfl X D Q' hDX htiles
      (fun _ => (ell : ℝ)) (fun _ _ => le_rfl) a ha μ hinv
      (fun b _ => trace_mean hn hL hβ hb hK ht b)
    have hn' : 0 < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine h.trans ?_
    have ht1 : 1 ≤ t := (show (1 : ℝ) ≤ ell by exact_mod_cast he).trans (hr.trans hrt)
    have hc : (D.card : ℝ) ≤ 9 * t^2 :=
      (by exact_mod_cast Finset.card_le_card hQt : (D.card : ℝ) ≤
        (screenBall X y t).card).trans (ball_card_le X y ht1)
    calc
      _ = (D.card : ℝ) * (K * B j) := by field_simp
      _ ≤ (9 * t^2) * (K * B j) := by gcongr
      _ = _ := by ring
  have hf := hs hbound
  rw [hQ.covers] at hf
  have hs' : (Finset.univ.filter fun x : X => x.val ∈ X) = Finset.univ := by
    ext x
    simp
  rw [hs'] at hf
  have hsingle (η : Config (Site R R) n) (x : X) :
      labelCost (fun _ : X => (ell : ℝ) / √β)
        (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β
          (fun _ => (ell : ℝ)) Finset.univ (planeGen a.1 a.2)) x =
      labelCost (fun _ => (ell : ℝ) / √β) (V η) x :=
    congrArg (fun ν : Measure (Config X n) =>
      labelCost (fun _ : X => (ell : ℝ) / √β)
        (screenRotation ν β (fun _ => (ell : ℝ)) Finset.univ
          (planeGen a.1 a.2)) x) (weighted_one β X η)
  simp_rw [hsingle] at hf
  exact hf.trans_eq (by ring)

end SigmaModel.MassTestScore
