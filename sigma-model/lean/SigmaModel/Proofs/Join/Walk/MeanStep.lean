module

public import SigmaModel.Proofs.Join.Walk.Energy
public import Mathlib.Tactic.Linarith

/-! # One-step averaged drift for B (P2:L4162–4171 replacement). -/

public section

namespace SigmaModel.JoinWalk

open Compact

noncomputable section

variable {p : ℕ}

/-- one move of the walk -/
@[expose] def move (hv : JoinVariation.Stmt) (c : Sph 3) (χ : Site p p → ℝ) (a : Fin 3) (τ : ℝ)
    (v : Config (Site p p) 3) : Config (Site p p) 3 :=
  fun x => ⟨joinCurve c (v x) a (χ x) τ, by
    simpa using ((hv c (v x) a).2.2.1 (χ x) τ).2⟩

theorem move_fix (hv : JoinVariation.Stmt) (c : Sph 3) (χ : Site p p → ℝ) (a : Fin 3) (τ : ℝ)
    (v : Config (Site p p) 3) {x : Site p p} (hx : χ x = 0) : move hv c χ a τ v x = v x := by
  apply Subtype.ext
  change joinCurve c (v x) a (χ x) τ = _
  rw [hx]; exact ((hv c (v x) a).2.2.2.2.1 0 τ).2

theorem move_zero (hv : JoinVariation.Stmt) (c : Sph 3) (χ : Site p p → ℝ) (a : Fin 3)
    (v : Config (Site p p) 3) : move hv c χ a 0 v = v := by
  funext x; apply Subtype.ext
  exact ((hv c (v x) a).2.2.2.1 (χ x)).2.1

/-- regularized potential -/
@[expose] def Θr (Q : Finset (Site p p)) (c : Sph 3) (q : Config (Site p p) 3) (lam I η : ℝ)
    (m : Site p p → ℝ) (v : Config (Site p p) 3) : ℝ :=
  lam * (energyOn 1 Q v - energyOn 1 Q q + I) +
    ∑ x ∈ Q, m x * Real.sqrt (joinDefect c (v x) + η)

/-- Readout of the normalized move in ambient coordinates. -/
theorem move_coe (hv : JoinVariation.Stmt) (c : Sph 3) (χ : Site p p → ℝ)
    (a : Fin 3) (τ : ℝ) (v : Config (Site p p) 3) (x : Site p p) :
    (move hv c χ a τ v x : Amb 3) = joinCurve c (v x) a (χ x) τ := rfl

theorem mean_step (hv : JoinVariation.Stmt) (hdv : JoinDefectVariation.Stmt)
    {C Cη η ε lam U M : ℝ} (hη : 0 < η) (hC : 0 < C) (hCη : 0 < Cη) (hlam : 0 < lam)
    (hU : 0 ≤ U) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ c w z : Sph 3, ∀ X Y : ℝ, X ∈ Set.Icc 0 1 → Y ∈ Set.Icc 0 1 →
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        let f := fun a τ => joinBond (joinCurve c w a X τ) (joinCurve c z a Y τ)
        |joinMean f ε - joinBond w z - ε ^ 2 / 6 * joinSecond f| ≤ C * ε ^ 3)
    (hD : ∀ c w : Sph 3, ∀ X ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        let f := fun a τ => Real.sqrt (joinDefect c (joinCurve c w a X τ) + η)
        |joinMean f ε - Real.sqrt (joinDefect c w + η) -
          ε ^ 2 / 6 * joinSecond f| ≤ Cη * ε ^ 3)
    (Q : Finset (Site p p)) (hM : (Q.card : ℝ) ≤ M) (c : Sph 3) (χ k m m' : Site p p → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (hk : ∀ x ∈ Q, 0 ≤ k x)
    (hm : ∀ x ∈ Q, 0 ≤ m' x ∧ m' x ≤ U)
    (hmm : ∀ x ∈ Q, |m x - m' x - ε ^ 2 / 6 * (lam * k x - χ x ^ 2 * m' x)| ≤ U * (ε ^ 2 / 6) ^ 2)
    (q v : Config (Site p p) 3) (I : ℝ)
    (hdrift : (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
            joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
              (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ))) ≤
            ∑ x ∈ Q, k x * Real.sqrt (joinDefect c (v x))) :
    (∑ a : Fin 3, (Θr Q c q lam I η m' (move hv c χ a ε v) +
      Θr Q c q lam I η m' (move hv c χ a (-ε) v))) / 6 ≤
      Θr Q c q lam I η m v + (4 * lam * M * C * ε ^ 3 + M * U * Cη * ε ^ 3 +
        M * (2 + η) * U * (ε ^ 2 / 6) ^ 2 + 2 * M * U * (ε ^ 2 / 6) * Real.sqrt η) := by
  have hεm : ε ∈ Set.Icc (0:ℝ) 1 := ⟨hε0.le, hε1⟩
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  set hh := ε ^ 2 / 6 with hhd
  have hh0 : 0 < hh := by positivity
  have hrη := Real.sqrt_nonneg η
  -- bond functions
  let F : Fin 2 → Site p p → Fin 3 → ℝ → ℝ := fun i x a τ =>
    joinBond (joinCurve c (v x) a (χ x) τ)
      (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ)
  let D : Site p p → Fin 3 → ℝ → ℝ := fun x a τ =>
    Real.sqrt (joinDefect c (joinCurve c (v x) a (χ x) τ) + η)
  have hEm : ∀ a τ, energyOn 1 Q (move hv c χ a τ v) =
      ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, F i x a τ := fun a τ => energy_eq _ _
  -- the mean of the potential
  have hmean : (∑ a : Fin 3, (Θr Q c q lam I η m' (move hv c χ a ε v) +
      Θr Q c q lam I η m' (move hv c χ a (-ε) v))) / 6 =
      lam * ((∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, joinMean (F i x) ε) - energyOn 1 Q q + I) +
        ∑ x ∈ Q, m' x * joinMean (D x) ε := by
    have e1 : ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, joinMean (F i x) ε =
        (∑ a : Fin 3, ((∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, F i x a ε) +
          ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, F i x a (-ε))) / 6 := by
      simp only [joinMean, ← Finset.sum_div, Fin.sum_univ_three, Fin.sum_univ_two,
        Finset.sum_add_distrib]
      ring
    have e2 : ∑ x ∈ Q, m' x * joinMean (D x) ε =
        (∑ a : Fin 3, ((∑ x ∈ Q, m' x * D x a ε) + ∑ x ∈ Q, m' x * D x a (-ε))) / 6 := by
      simp only [joinMean, Fin.sum_univ_three, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e3 : ∀ a τ, Θr Q c q lam I η m' (move hv c χ a τ v) =
        lam * ((∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, F i x a τ) - energyOn 1 Q q + I) +
          ∑ x ∈ Q, m' x * D x a τ := fun a τ => by rw [Θr, hEm]; rfl
    rw [e1, e2]
    simp only [e3, Fin.sum_univ_three]
    ring
  rw [hmean]
  -- energies
  have hE : ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, joinMean (F i x) ε ≤
      energyOn 1 Q v + hh * (∑ x ∈ Q, k x * Real.sqrt (joinDefect c (v x))) +
        4 * M * C * ε ^ 3 := by
    have h1 : ∀ i : Fin 2, ∑ x ∈ bondsMeeting Q i, joinMean (F i x) ε ≤
        ∑ x ∈ bondsMeeting Q i, joinBond (v x) (v (x + step p p i)) +
          hh * ∑ x ∈ bondsMeeting Q i, joinSecond (F i x) + 2 * M * (C * ε ^ 3) := by
      intro i
      have h2 : ∑ x ∈ bondsMeeting Q i, joinMean (F i x) ε ≤ ∑ x ∈ bondsMeeting Q i,
          (joinBond (v x) (v (x + step p p i)) + hh * joinSecond (F i x) + C * ε ^ 3) :=
        Finset.sum_le_sum fun x _ => by
          have := (abs_le.1 (hA c (v x) (v (x + step p p i)) (χ x) (χ (x + step p p i))
            (hχ _) (hχ _) ε hεm)).2
          change joinMean (F i x) ε - _ - hh * joinSecond (F i x) ≤ _ at this
          linarith
      refine h2.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      have : ((bondsMeeting Q i).card : ℝ) ≤ 2 * M := (mem_bM_card Q i).trans (by linarith)
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ C * ε ^ 3)
      linarith
    have h3 := mul_le_mul_of_nonneg_left hdrift hh0.le
    rw [energy_eq Q v]
    change hh * (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, joinSecond (F i x)) ≤ _ at h3
    rw [Fin.sum_univ_two] at h3 ⊢
    rw [Fin.sum_univ_two]
    linarith [h1 0, h1 1]
  -- defects
  have hS : ∑ x ∈ Q, m' x * joinMean (D x) ε +
      lam * hh * ∑ x ∈ Q, k x * Real.sqrt (joinDefect c (v x)) ≤
      ∑ x ∈ Q, m x * Real.sqrt (joinDefect c (v x) + η) +
        M * (U * Cη * ε ^ 3 + (2 + η) * U * hh ^ 2 + 2 * U * hh * Real.sqrt η) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hb : ∀ x ∈ Q, m' x * joinMean (D x) ε + lam * hh * (k x * Real.sqrt (joinDefect c (v x))) ≤
        m x * Real.sqrt (joinDefect c (v x) + η) +
          (U * Cη * ε ^ 3 + (2 + η) * U * hh ^ 2 + 2 * U * hh * Real.sqrt η) := by
      intro x hx
      obtain ⟨m0, mU⟩ := hm x hx
      have hσ := defect_bounds c (v x)
      set σ := joinDefect c (v x)
      set R := Real.sqrt (σ + η) with hR
      have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      have hR2 : R ≤ 2 + η := by
        rw [hR, Real.sqrt_le_left (by linarith)]; nlinarith
      have hσR : Real.sqrt σ ≤ R := Real.sqrt_le_sqrt (by linarith)
      have t1 := (abs_le.1 (hD c (v x) (χ x) (hχ x) ε hεm)).2
      change joinMean (D x) ε - R - hh * joinSecond (D x) ≤ _ at t1
      have t2 : joinSecond (D x) ≤ -χ x ^ 2 * R + 2 * χ x ^ 2 * Real.sqrt η :=
        (hdv c (v x) (χ x) (hχ x)).2.2.2.2 η hη
      have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [(hχ x).1, (hχ x).2]
      have t3 : joinMean (D x) ε ≤ R - hh * χ x ^ 2 * R + 2 * hh * Real.sqrt η + Cη * ε ^ 3 := by
        have a1 := mul_le_mul_of_nonneg_left t2 hh0.le
        have a2 : hh * (2 * χ x ^ 2 * Real.sqrt η) ≤ 2 * hh * Real.sqrt η := by
          have : χ x ^ 2 * (2 * hh * Real.sqrt η) ≤ 1 * (2 * hh * Real.sqrt η) :=
            mul_le_mul_of_nonneg_right hχ2 (by positivity)
          linarith
        linarith
      have t4 := mul_le_mul_of_nonneg_left t3 m0
      have t5 : m' x * (2 * hh * Real.sqrt η + Cη * ε ^ 3) ≤
          U * (2 * hh * Real.sqrt η + Cη * ε ^ 3) :=
        mul_le_mul_of_nonneg_right mU (by positivity)
      have t6 := (abs_le.1 (hmm x hx)).1
      have t7 := mul_le_mul_of_nonneg_right t6 hR0
      have t8 : U * hh ^ 2 * R ≤ U * hh ^ 2 * (2 + η) :=
        mul_le_mul_of_nonneg_left hR2 (by positivity)
      have t9 : lam * hh * (k x * Real.sqrt σ) ≤ lam * hh * (k x * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσR (hk x hx)) (by positivity)
      nlinarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have : (Q.card : ℝ) * (U * Cη * ε ^ 3 + (2 + η) * U * hh ^ 2 + 2 * U * hh * Real.sqrt η) ≤
      M * (U * Cη * ε ^ 3 + (2 + η) * U * hh ^ 2 + 2 * U * hh * Real.sqrt η) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    linarith
  have hE' := mul_le_mul_of_nonneg_left hE hlam.le
  rw [Θr]
  nlinarith

end

end SigmaModel.JoinWalk
