module

public import SigmaModel.Statements.Compact.Centres
import all SigmaModel.Proofs.Compact.MinimumMatch.Locality

/-!
# Locality of the regular minimum, without increment matching (P2:L1055–1074)

`CompactMinimumLocality.Stmt` asks for `Incoming.Valid`, which contains
`IncrementMatch … I.U I.U`. The comparison at one location does not use it, and a step of the
cluster hypotheses `ConditionalData.Input` does not have it. This is the same statement without
that hypothesis.

The proof is the body of `CompactMinimumLocality.proof` (`Compact/MinimumMatch/Locality.lean`
of this library). It uses the private lemma `locality_large_chart` of that file (`import all`).
-/

public section

namespace SigmaModel.DelMinimumPrediction

open Compact CompactMinimumComparison

theorem locality_of_regular (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (cstar Cstar csp : ℝ) (hcstar : 0 < cstar) (hCstar : 0 < Cstar) (hcsp : 0 < csp)
    (L : ℕ) (hL : 10 ≤ L) (C rate : ℝ) (hC : 0 < C) (hrate : 0 < rate) :
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g : Grid) (I : Incoming g n), g.Legal → g.L = L →
      IsRegularEnergy τ C rate I.U → IsScalarHessian I.U I.K →
      IsQuadratic cstar Cstar csp I.K → g.PredictionBound φ I.K cstar Cstar →
      g.CoordinateDomain (n := n) φ I.K τ →
    ∀ Sstar, g.MinimumFamily φ b τ I Sstar →
    ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ (x : g.X) (l : ℕ),
      D ≤ (l : ℝ) → (∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) →
      ‖(Sstar V x : Amb n) - (Sstar V' x : Amb n)‖ ≤ D * Real.exp (-η * l) := by
  obtain ⟨a, ε, G, τ₀, ha, hε, hG, hτ₀, hτ₀1, hsetup⟩ :=
    comparison_setup CompactCovariance.proof CompactMinimumForce.proof n hn φ hφ
      cstar Cstar csp C rate hcstar hCstar hcsp hC hrate L hL
  obtain ⟨P, hP, hpred⟩ := prediction_locality hcstar hCstar
  obtain ⟨B, hB, hmass⟩ := fine_exp_mass hε L
  let k := min (cstar / 8) (min (ε / 8) (rate / 4))
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkp : 2 * k ≤ cstar / 4 := by
    have h : k ≤ cstar / 8 := min_le_left _ _
    linarith
  have hkε : 2 * k ≤ ε / 4 := by
    have h : k ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hkr : k ≤ rate / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let H := 3 * P + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  let A := 3 * C * Real.exp rate + 4 + G
  let D₀ := (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * H
  let D := D₀ * Real.exp k
  have hD₀ : 0 < D₀ := by dsimp [D₀, H]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, k, τ₀, hD, hk, hτ₀, hτ₀1, ?_⟩
  intro τ hτ hτle b hb g I hg hLg hU hScalar hK hPred hdom Sstar hSstar V hV V' hV' x l hDl
    hagree
  have hfinal : D₀ * Real.exp (-k * l) ≤ D * Real.exp (-k * l) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact le_mul_of_one_le_right hD₀.le (Real.one_le_exp hk.le)
  refine le_trans ?_ hfinal
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀1
  have hb1 : 1 ≤ b := by
    have h := inv_anti₀ (sq_pos_of_pos hτ) (pow_le_one₀ hτ.le hτ1.le : τ ^ 2 ≤ 1)
    exact (by simpa using h : (1 : ℝ) ≤ (τ ^ 2)⁻¹).trans hb
  have hV8 : V ∈ chart (8 * τ) := fun e => (hV e).trans (by linarith)
  have hV8' : V' ∈ chart (8 * τ) := fun e => (hV' e).trans (by linarith)
  obtain ⟨T, hT, u, hu, he, hmin⟩ := hSstar V hV8
  obtain ⟨T', hT', u', hu', he', hmin'⟩ := hSstar V' hV8'
  have hc := hsetup τ hτ hτle b hb g I hg hLg hU hScalar hK hPred hdom V hV8 T hT
  have hc' := hsetup τ hτ hτle b hb g I hg hLg hU hScalar hK hPred hdom V' hV8' T' hT'
  have hu₀ := hc.interior u hu hmin
  have hu₀' := hc'.interior u' hu' hmin'
  have ht (y : g.X) (hy : 2 * siteDist (g.index x) (g.index y) ≤ l) :
      ‖(T y : Amb n) - T' y‖ ≤ 3 * P * Real.exp (-(cstar / 4) * l) := by
    rw [hT y, hT' y]
    exact (hat_sub_bound _ _ ((hdom V hV8).1 y) ((hdom V' hV8').1 y)).trans
      (by have h := hpred g φ I.K hPred V V' (g.index x) l hagree y hy
          nlinarith)
  let h := H * Real.exp (-k * l)
  have hh : 0 < h := by dsimp [h, H]; positivity
  have htp (y : g.X) (hy : 2 * siteDist (g.index x) (g.index y) ≤ l) :
      ‖(T y : Amb n) - T' y‖ ≤ h ^ 2 := by
    calc
      _ ≤ 3 * P * Real.exp (-(cstar / 4) * l) := ht y hy
      _ ≤ H ^ 2 * Real.exp (-2 * k * l) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        · dsimp [H]; nlinarith
        · have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith
      _ = _ := by dsimp only [h]; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; congr 1; ring_nf
  have htp' : ‖(T x : Amb n) - T' x‖ ≤ h := by
    calc
      _ ≤ 3 * P * Real.exp (-(cstar / 4) * l) := ht x (by simp [siteDist])
      _ ≤ _ := by
        dsimp only [h]
        apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        · dsimp [H]; linarith
        · have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith
  rw [he x, he' x]
  change ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x) (u' x)‖ ≤ _
  by_cases hlarge : 1024 * h ≤ τ
  · have h := locality_large_chart φ I hb1 hτ hτ1 hC.le ha hε hG hk hkε hkr hH hB
      hU hdom V V' hV8 hV8' T T' hT hT' u u' hu₀ hu₀' hmin hmin' hc hg x l
      hagree (hmass g hg hLg (g.index x)) htp hlarge
    refine h.trans ?_
    change (3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * (H * Real.exp (-k * l)) ≤ _
    change (3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * (H * Real.exp (-k * l)) ≤
      (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * H * Real.exp (-k * l)
    rw [mul_assoc (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
      (by positivity)
  · have hbound :
      ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T' x) (u' x)‖ ≤
        2 * ‖u x‖ + h + 2 * ‖u' x‖ := by
      calc
        _ ≤ ‖Bg.spinGraphChart (T x) (u x) - T x‖ +
            ‖(T x : Amb n) - T' x‖ + ‖(T' x : Amb n) - Bg.spinGraphChart (T' x) (u' x)‖ := by
          exact (norm_sub_le_norm_sub_add_norm_sub _ (T' x : Amb n) _).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (T x : Amb n) _) le_rfl)
        _ ≤ _ := add_le_add (add_le_add (graph_chord (T x) (u x) (by linarith [hu₀ x]))
            htp') (by rw [norm_sub_rev]; exact graph_chord (T' x) (u' x) (by linarith [hu₀' x]))
    refine hbound.trans (le_trans (show 2 * ‖u x‖ + h + 2 * ‖u' x‖ ≤ 5 * h by
      linarith [hu₀ x, hu₀' x, lt_of_not_ge hlarge]) ?_)
    change 5 * (H * Real.exp (-k * l)) ≤
      (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a) * H * Real.exp (-k * l)
    rw [mul_assoc (5 + 3 * Real.sqrt (B * (A ^ 2 + G ^ 2)) / a)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity)

end SigmaModel.DelMinimumPrediction
