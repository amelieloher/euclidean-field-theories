module

public import SigmaModel.Proofs.Compact.MinimumMatch.PredictionMatch
public import SigmaModel.Proofs.Compact.MinimumMatch.MatchedCopy
public import SigmaModel.Proofs.Compact.Force.Proof
public import SigmaModel.Statements.Compact.Centres

/-! CompactMinimumMatch, P2:L1055–1074. -/

public section

namespace SigmaModel

open Compact CompactMinimumComparison

/-- Uniform comparison of minimum spins on matched cut-grid patches. -/
theorem CompactMinimumMatch.proof : CompactMinimumMatch.Stmt := by
  intro n hn φ hφ cstar Cstar csp hcstar hCstar hcsp L hL C rate agr hC hrate hagr
  obtain ⟨a, ε, G, τs, ha, hε, hG, hτs, hτs1, hsetup⟩ :=
    comparison_setup CompactCovariance.proof CompactMinimumForce.proof n hn φ hφ cstar Cstar csp
      C rate hcstar hCstar hcsp hC hrate L hL
  obtain ⟨Dk, P, kp, τp, hDk, hP, hkp, hτp, hτp1, hpred⟩ :=
    prediction_match_setup n hn φ hφ cstar Cstar csp C rate agr
      hcstar hCstar hcsp hC hrate hagr L hL
  obtain ⟨B, hB, hmass⟩ := fine_exp_mass hε L
  let k := min (kp / 2) (min (ε / 16) (agr / 128))
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hk₁ : 2 * k ≤ kp := by
    have h : k ≤ kp / 2 := min_le_left _ _
    linarith
  have hk₂ : 2 * k ≤ ε / 8 := by
    have h : k ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hk₃ : 2 * k ≤ agr / 64 := by
    have h : k ≤ agr / 128 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let H := 3 * P + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  let D₀ := (5 + 3 * Real.sqrt (B * ((C + 4 + G) ^ 2 + G ^ 2)) / a) * H
  let D := max 1024 (max (64 * Dk) D₀)
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1024) (le_max_left _ _)
  let τ₀ := min τs τp
  have hτ₀ : 0 < τ₀ := lt_min hτs hτp
  have hτ₀1 : τ₀ < 1 := (min_le_left τs τp).trans_lt hτs1
  refine ⟨D, k, τ₀, hD, hk, hτ₀, hτ₀1, ?_⟩
  intro τ hτ hτle s₀ b hb g g' I I' hg hg' hLg hLg' hI hI' hdom hdom' sameGrid
    hsame hcross hinc Sstar Sstar' hSstar hSstar' V hV V' hV' x x' l hDl hsize m hm hsites hagree
  subst L
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀1
  have hb1 : 1 ≤ b := by
    have h := inv_anti₀ (sq_pos_of_pos hτ) (pow_le_one₀ hτ.le hτ1.le : τ ^ 2 ≤ 1)
    exact (by simpa using h : (1 : ℝ) ≤ (τ ^ 2)⁻¹).trans hb
  have hr := comparison_radii g.L l s₀ Dk τ D hL hDk.le (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hDl
  have hl : 1 ≤ l := by
    have he : D ≤ D * (1 + |Real.log τ|) :=
      le_mul_of_one_le_right hD.le (by linarith [abs_nonneg (Real.log τ)])
    have hs : 0 ≤ 100 * (s₀ : ℝ) / g.L := by positivity
    have hd : (1024 : ℝ) ≤ D := le_max_left _ _
    exact_mod_cast (show (1 : ℝ) ≤ l by linarith)
  let p : MatchedPatch g g' x x' l :=
    ⟨hg, hg', hLg'.symm, m, fun h => (hsame (hm.symm.trans h)).1,
      fun h => (hcross (hm.symm.trans h)).1, fun h => (hcross (hm.symm.trans h)).2,
      comparison_patch_size g hg l hl (hsize.trans (min_le_left _ _)), hsites⟩
  have hpinc : IncrementMatch p.m.sameGrid τ C agr s₀ I.U I'.U := by
    change IncrementMatch m.sameGrid τ C agr s₀ I.U I'.U
    rwa [hm]
  have hprofile (Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4))
      (hY : siteDist (g.index x) Y ≤ l) : V Y = V' (p.m.equiv Y) :=
    hagree Y (mem_ball_of_dist_le _ _ _ hY)
  have hVp : V ∈ chart (8 * τ) := fun e => (hV e).trans (by linarith)
  have hVp' : V' ∈ chart (8 * τ) := fun e => (hV' e).trans (by linarith)
  obtain ⟨T, hT, u, hu, he, hmin⟩ := hSstar V hVp
  obtain ⟨T', hT', u', hu', he', hmin'⟩ := hSstar' V' hVp'
  have hτs' : τ ≤ τs := hτle.trans (min_le_left _ _)
  have hτp' : τ ≤ τp := hτle.trans (min_le_right _ _)
  have hc := hsetup τ hτ hτs' b hb g I hg rfl hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
    hdom V hVp T hT
  have hc' := hsetup τ hτ hτs' b hb g' I' hg' hLg' hI'.1 hI'.2.1 hI'.2.2.1 hI'.2.2.2.1
    hdom' V' hVp' T' hT'
  have hu₀ := hc.interior u hu hmin
  have hu₀' := hc'.interior u' hu' hmin'
  have ht (y : g.X) (hy : siteDist (g.index x) (g.index y) ≤ l / 4) :
      ‖(T y : Amb n) - T' (p.map y)‖ ≤ 3 * P * Real.exp (-kp * l) := by
    rw [hT y, hT' (p.map y)]
    have h := hpred τ hτ hτp' s₀ g g' I I' rfl hI hI' x x' l p hr hpinc V V' hprofile y hy
    exact (hat_sub_bound _ _ ((hdom V hVp).1 y) ((hdom' V' hVp').1 (p.map y))).trans
      (by nlinarith)
  have ht₂ (y : g.X) (hy : siteDist (g.index x) (g.index y) ≤ l / 4) :
      ‖(T y : Amb n) - T' (p.map y)‖ ≤ (H * Real.exp (-k * l)) ^ 2 := by
    calc
      _ ≤ 3 * P * Real.exp (-kp * l) := ht y hy
      _ ≤ H ^ 2 * Real.exp (-2 * k * l) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        · dsimp [H]; nlinarith
        · nlinarith
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  have ht₁ : ‖(T x : Amb n) - T' x'‖ ≤ H * Real.exp (-k * l) := by
    have hh := ht x (by simp [siteDist])
    rw [p.map_centre] at hh
    refine hh.trans ?_
    apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    · dsimp [H]; linarith
    · nlinarith
  rw [he x, he' x']
  have hbound := matched_minimum_from_poles φ hφ I I' hb1 hτ hτ1 hC.le ha hε hG hH
    hk hk₂ hk₃ hagr hB hdom hdom' V V' hVp hVp' T T' hT hT' u u' hu₀ hu₀' hmin hmin'
    hc p hr hpinc hprofile (hmass g hg rfl (g.index x)) ht₂ ht₁
  refine hbound.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)

end SigmaModel
