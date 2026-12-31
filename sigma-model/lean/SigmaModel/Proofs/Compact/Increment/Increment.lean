module

public import SigmaModel.Statements.Compact.Changes
public import SigmaModel.Statements.Moves.Reflection
public import SigmaModel.Proofs.Compact.Increment.Geometry
public import SigmaModel.Proofs.Drift.FiniteSide.Scales

/-!
# CompactEnergyIncrement (P2:L1174–1181, L1186–1222)

Isolation by the signed reflected energy and its cubic and quartic bounds.
-/

public section

namespace SigmaModel

open Compact

namespace CompactIncrement

private theorem isolate_bound {a b x y H E : ℝ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hi : |b - a - (y - x)| ≤ E) :
    |y - x| ≤ 2 * H + E := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem changed_card {R : ℕ} (x : Site R R) {l : ℕ} (hl : 1 ≤ l) :
    ((ball x (3 * l)).card : ℝ) ≤ 49 * (l : ℝ) ^ 2 := by
  have h := ball_card_le_square x (3 * l)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h' : ((ball x (3 * l)).card : ℝ) ≤ (2 * (3 * (l : ℝ)) + 1) ^ 2 := by
    exact_mod_cast h
  calc
    _ ≤ _ := h'
    _ ≤ (7 * (l : ℝ)) ^ 2 := by gcongr; linarith
    _ = _ := by ring

private theorem exp_decay {a b : ℝ} (hab : a ≤ b) {l m : ℕ} (hlm : l ≤ m)
    (ha : 0 ≤ a) : Real.exp (-b * (m : ℝ)) ≤ Real.exp (-a * (l : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hm : (l : ℝ) ≤ m := by exact_mod_cast hlm
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hm),
    mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private theorem cube_le {m d : ℕ} (hm : m ≤ 16 * d) :
    (m : ℝ) ^ 3 ≤ 4096 * (d : ℝ) ^ 3 := by
  have h : (m : ℝ) ≤ 16 * (d : ℝ) := by exact_mod_cast hm
  calc
    (m : ℝ) ^ 3 ≤ (16 * (d : ℝ)) ^ 3 := by gcongr
    _ = _ := by ring

end CompactIncrement

open CompactIncrement in
theorem CompactEnergyIncrement.proof_of
    (agreement : CompactRemainderAgreement.Stmt)
    (isolate : CompactReflectedIsolate.Stmt)
    (magnitude : CompactReflectedMagnitude.Stmt)
    (quartic : CompactReflectedQuartic.Stmt) : CompactEnergyIncrement.Stmt := by
  intro n hn C c Cstar csp agr hC hc hCstar hcsp hagr
  obtain ⟨DF, ηF, τ₀, hDF, hηF, hτ₀, hτ₀1, hquartic⟩ :=
    quartic n hn C c Cstar csp hC hc hCstar hcsp
  obtain ⟨DA, ηA, hDA, hηA, hagreement⟩ :=
    agreement n hn C c Cstar csp agr hC hc hCstar hcsp hagr
  obtain ⟨DU, hDU, hmag⟩ := magnitude n hn C c hC hc
  obtain ⟨IU, hIU, hisoU⟩ := isolate n hn C agr hC hagr
  obtain ⟨IF, hIF, hisoF⟩ := isolate n hn DA ηA hDA hηA
  let η := min ηF (ηA / 2)
  refine ⟨8192 * DU + 8194 * DF + 49 * IU + 49 * IF, η, τ₀, by positivity,
    lt_min hηF (half_pos hηA), hτ₀, hτ₀1, ?_⟩
  intro M hM
  let T : ℝ := 49 * (2 / (ηA / 2) ^ 2)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨8192 * DF * M ^ 4 + (2 * DF + IF * T), by positivity, ?_⟩
  intro τ hτ hτle s₀ R hR U K hreg hhess hK hmatch l hl hside x q q' hq hq' heq
  have hR3 : 3 ≤ R := by omega
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀1
  have hchart (v : Config (Site R R) n) (hv : v ∈ chart (τ / 8)) : v ∈ chart τ :=
    fun e => (hv e).trans (by linarith)
  have hmatchF := hagreement R s₀ hR3 τ hτ hτ1 U K hreg hhess hK hmatch
  let d := l + s₀ + 1
  have hd : 1 ≤ d := by omega
  have hld : l ≤ d := by omega
  let A := ball x (3 * l)
  have hcard : (A.card : ℝ) ≤ 49 * (l : ℝ) ^ 2 := changed_card x (by omega)
  have hlocal (s : ℕ) (hs : 2 * s₀ + 4 ≤ s)
      (hside' : 100 * (2 * (3 * l + (s + 3))) ≤ R)
      (v : ℝ) (hv : 0 ≤ v)
      (hchord : ∀ e : Bond R, e.1 ∈ ball x (3 * l + (s + 3)) →
        e.tip ∈ ball x (3 * l + (s + 3)) → chord q e ≤ v ∧ chord q' e ≤ v) :
      |U q' - U q| ≤ 2 * DU * ((2 * (3 * l + (s + 3)) : ℕ) : ℝ) ^ 3 +
        IU * A.card * Real.exp (-agr * s) ∧
      |remainder K U q' - remainder K U q| ≤
        2 * DF * (((2 * (3 * l + (s + 3)) : ℕ) : ℝ) ^ 3 * v ^ 4 +
          Real.exp (-ηF * ((2 * (3 * l + (s + 3)) : ℕ) : ℝ))) +
        IF * A.card * Real.exp (-ηA * s) := by
    let r := 3 * l + (s + 3)
    let m := 2 * r
    let a := x - ((r : ZMod R), (r : ZMod R))
    have hm : 2 ≤ m := by omega
    have hcore : A ⊆ squareCore a m (s + 3) := by
      rw [show squareCore a m (s + 3) = A from centered_squareCore x (3 * l) (s + 3)]
    have hsq : square a (m + 1) = ball x r := rfl
    have hI := hisoU R m s s₀ hm hside' (by omega) τ hτ U hmatch
      a A q q' hcore (hchart _ hq) (hchart _ hq') heq 1 (by norm_num) le_rfl
    have hJ := hisoF R m s (2 * s₀ + 4) hm hside' hs τ hτ (remainder K U) hmatchF
      a A q q' hcore (hchart _ hq) (hchart _ hq') heq 1 (by norm_num) le_rfl
    have hU := (hmag R m hm hside' τ hτ hτ1 U hreg a q hq).1
    have hU' := (hmag R m hm hside' τ hτ hτ1 U hreg a q' hq').1
    have hF := hquartic R m hm hside' τ hτ hτle U K hreg hhess hK a q v hq hv
      (fun e he he' => (hchord e (hsq ▸ he) (hsq ▸ he')).1)
    have hF' := hquartic R m hm hside' τ hτ hτle U K hreg hhess hK a q' v hq' hv
      (fun e he he' => (hchord e (hsq ▸ he) (hsq ▸ he')).2)
    have hUinc := isolate_bound hU hU' hI
    have hFinc := isolate_bound hF hF' hJ
    exact ⟨by simpa only [mul_assoc] using hUinc, by simpa only [mul_assoc] using hFinc⟩
  constructor
  · have hm : 2 * (3 * l + (2 * d + 3)) ≤ 16 * d := by omega
    obtain ⟨hU, hF⟩ := hlocal (2 * d) (by omega) (by omega) 1 (by norm_num)
      (fun e _ _ => ⟨(hq e).le.trans (by linarith), (hq' e).le.trans (by linarith)⟩)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hld' : (l : ℝ) ≤ d := by exact_mod_cast hld
    have hcube := cube_le hm
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := by
      calc
        1 = (1 : ℝ) ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    have hcard' : (A.card : ℝ) ≤ 49 * (d : ℝ) ^ 3 := by
      refine hcard.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      calc
        (l : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
        _ = (d : ℝ) ^ 2 * 1 := by ring
        _ ≤ (d : ℝ) ^ 2 * (d : ℝ) := by gcongr
        _ = _ := by ring
    have htailU : Real.exp (-agr * (↑(2 * d : ℕ) : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity)
    have htailA : Real.exp (-ηA * (↑(2 * d : ℕ) : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity)
    have htailF : Real.exp (-ηF * (↑(2 * (3 * l + (2 * d + 3)) : ℕ) : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity)
    calc
      _ ≤ _ := add_le_add hU hF
      _ ≤ (2 * DU * (4096 * (d : ℝ) ^ 3) + IU * (49 * (d : ℝ) ^ 3) * 1) +
          (2 * DF * (4096 * (d : ℝ) ^ 3 * 1 ^ 4 + (d : ℝ) ^ 3) +
            IF * (49 * (d : ℝ) ^ 3) * 1) := by
        gcongr
        exact htailF.trans hd3
      _ = _ := by change _ = _ * (d : ℝ) ^ 3; ring
  · intro hl' u hu hchord
    have hm : 2 * (3 * l + (l + 3)) ≤ 16 * l := by omega
    have hml : l ≤ 2 * (3 * l + (l + 3)) := by omega
    have hr : 3 * l + (l + 3) ≤ 12 * l := by omega
    obtain ⟨_, hF⟩ := hlocal l hl' (by omega) (M * u) (by positivity)
      (fun e he he' => hchord e (ball_mono_radius x hr he) (ball_mono_radius x hr he'))
    have hcube := cube_le hm
    have hη : 0 ≤ η := (lt_min hηF (half_pos hηA)).le
    have htailF := exp_decay (min_le_left ηF (ηA / 2)) hml hη
    have htailA : (A.card : ℝ) * Real.exp (-ηA * (l : ℝ)) ≤
        T * Real.exp (-η * (l : ℝ)) := by
      calc
        _ ≤ (49 * (l : ℝ) ^ 2) * Real.exp (-ηA * (l : ℝ)) := by gcongr
        _ = 49 * ((l : ℝ) ^ 2 * Real.exp (-ηA * (l : ℝ))) := by ring
        _ ≤ T * Real.exp (-(ηA / 2) * (l : ℝ)) := by
          have h := DriftFiniteSide.absorb_side_power hηA (Nat.cast_nonneg l) 2
          have h' : (l : ℝ) ^ 2 * Real.exp (-ηA * (l : ℝ)) ≤
              (2 / (ηA / 2) ^ 2) * Real.exp (-(ηA / 2) * (l : ℝ)) := by
            simpa [Nat.factorial] using h
          dsimp [T]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h' (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (exp_decay (min_le_right ηF (ηA / 2)) (le_refl l) hη) hT.le
    calc
      _ ≤ _ := hF
      _ = 2 * DF * (((2 * (3 * l + (l + 3)) : ℕ) : ℝ) ^ 3 * (M * u) ^ 4 +
          Real.exp (-ηF * ((2 * (3 * l + (l + 3)) : ℕ) : ℝ))) +
          IF * ((A.card : ℝ) * Real.exp (-ηA * (l : ℝ))) := by ring
      _ ≤ 2 * DF * (4096 * (l : ℝ) ^ 3 * (M * u) ^ 4 +
          Real.exp (-η * (l : ℝ))) + IF * (T * Real.exp (-η * (l : ℝ))) := by gcongr
      _ ≤ _ := by
        have h₁ : 0 ≤ (l : ℝ) ^ 3 * u ^ 4 := by positivity
        have h₂ : 0 ≤ Real.exp (-η * (l : ℝ)) := by positivity
        have h₃ : 0 ≤ 8192 * DF * M ^ 4 := by positivity
        have h₄ : 0 ≤ 2 * DF + IF * T := by positivity
        nlinarith [mul_nonneg h₁ h₄, mul_nonneg h₂ h₃]

end SigmaModel
