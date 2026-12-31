module

public import SigmaModel.Proofs.Mob.ProjectionGram.DefectLaw
public import SigmaModel.Proofs.Mob.ProjectionGram.Recursion
public import SigmaModel.Proofs.Mob.ProjectionGram.ScaleBound

/-! Uniform path inputs from local moments and stiffness gaps, L5324–L5333. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.MobProjectionGramAux

noncomputable section

/-- Uniform scalar and geometric assumptions on a selected path. -/
structure PathScales (B : ℕ → ℝ) (J : ℕ) (γ c E U : ℝ) : Prop where
  gamma_pos : 0 < γ
  c_ge : 4*γ ≤ c
  E_ge : 1 ≤ E
  E_gap : 6*c ≤ E*γ
  U_ge : 4*γ ≤ U
  B_large : ∀ k ≤ J, 1 ≤ B k
  gap : ∀ i k, i ≤ k → k ≤ J →
    γ * ((k-i : ℕ) : ℝ) ≤ B i - B k ∧
      B i - B k ≤ 2*γ*((k-i : ℕ) : ℝ)
  eps_small : ∀ k ≤ J, 3*c*mobEpsilon (B k) ≤ 1/2
  log_small : ∀ k ≤ J, (1+Real.log (B k))^2/B k ≤ 4*mobEpsilon (B k)^2

theorem path_inputs {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p)
    (hStep : MobProjectionStep.Stmt) (γ c E U : ℝ)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L J : ℕ} [NeZero L] {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
      {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
      {q : ℝ≥0} (_hq : 1 ≤ q) (_hqbig : 3*(2*E*(4*p))+3 ≤ (q:ℝ))
      (_hqtwo : 2*(p:ℝ) ≤ q) {ρ : ℝ → ℝ},
      let X := rectChain t w
      let ν := X.locHistoryLaw (n := n) g b β J
      ∀ [IsProbabilityMeasure ν] (_HC : HistoryControls (n := n) (L := L) (t := t)
        (w := w) (g := g) (b := b) (B := B) (β := β) (J := J) (4*q) U),
      0 < L → g = (fun _ => ordinaryGrid φ L) → X.IsCompatible g J →
      PathScales B J γ c E U → 0 < β → IsMobMollifier ρ →
      (∀ k ≤ J, L^k ≤ t 0 ∧ L^k ≤ w 0) →
      (∀ l k, l ≤ k → k ≤ J → L^(k-l) ≤ t l ∧ L^(k-l) ≤ w l) →
      ∀ {Ag : ℕ → ℝ}, (∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) →
      PathBounds (L := L) (μ := torusLaw β (t 0) (w 0) n) ρ c B J p E C := by
  obtain ⟨D, hD, hbig⟩ := defect_law (r := 2*p) hn (by omega) hStep
  obtain ⟨D', hD', htwo⟩ := defect_law (r := 1) hn (by norm_num) hStep
  let C := defectConstant D U (2*p) + defectConstant D' U 1
  have hC : 0 ≤ C := add_nonneg (defectConstant_nonneg hD hU _) (defectConstant_nonneg hD' hU _)
  refine ⟨C, hC, ?_⟩
  intro L J _ t w _ _ φ g b B β q hq hqbig hqtwo ρ X ν _ HC hL hg hX hs hβ hρ hside
    hchild Ag hreg
  have hc : 0 ≤ c := by linarith [hs.gamma_pos, hs.c_ge]
  have hpos (k : ℕ) (hk : k ≤ J) : 0 < B k := by linarith [hs.B_large k hk]
  have hXprob := (LocHistoryMarginals.proof n hn g Ag b β J X hX hreg).2 (0 : Fin (J+1))
    |>.2.2.1
  change IsProbabilityMeasure ((rectChain t w).locMarginal (n := n) g b β 0) at hXprob
  rw [LocReflectionProof.rectangular_marginal_zero t w g b β (by omega : 0 < n)] at hXprob
  let := hXprob
  have hgap (k : ℕ) (hk : k ≤ J) (hk0 : k ≠ 0) :
      B k ≤ B (costNextLevel B k) ∧
      1 - B k / B (costNextLevel B k) ≤ 4*γ*mobEpsilon (B k) := by
    have h := hs.gap (costNextLevel B k) k (CostAngleSpeed.next_lt (B := B) hk0).le hk
    have hnon : 0 ≤ γ * ((k-costNextLevel B k : ℕ):ℝ) := by positivity [hs.gamma_pos]
    have hg0 : 0 ≤ B (costNextLevel B k) - B k := hnon.trans h.1
    exact ⟨by linarith, (ratio_bounds (hs.B_large k hk) hs.gamma_pos.le ⟨hg0, h.2⟩).2⟩
  have hm (k : ℕ) (a : Site (t 0) (w 0)) (Q : Config (Site (t 0) (w 0)) n) :
      ‖mobChildDirections (s := L^costNextLevel B k) (d := L^(k-costNextLevel B k))
        (mobCellSpins (s := L^k) a Q)‖ ≤ 1 := childDirections_norm_le _
  refine ⟨hρ, hp, by linarith [hs.E_ge], hC, hs.B_large, ?_, ?_, ?_, ?_⟩
  · intro k hk hk0 a Q
    exact scale_bound hρ hc (hpos k hk) (hgap k hk hk0).1 (hm k a Q) (hs.eps_small k hk)
  · intro k hk hk0 hl0 a Q
    have hl := (CostAngleSpeed.next_lt (B := B) hk0).le
    have hfull := full_step_lower (hpos k hk) hs.gamma_pos.le hl0 (hs.gap _ k hl hk).1
    exact full_scale_bound hρ hc (hpos k hk) (hgap k hk hk0).1 (hm k a Q)
      (hs.eps_small k hk) hfull hs.E_ge hs.E_gap
  · intro k hk hk0 a
    let l := costNextLevel B k
    let h := k-l
    have hl : l ≤ k := (CostAngleSpeed.next_lt hk0).le
    have he : l+h=k := Nat.add_sub_of_le hl
    have hαbig : 1 - 2*c*mobEpsilon (B k) ≤ B k / B l := by
      have hh := mul_le_mul_of_nonneg_right hs.c_ge (epsilon_pos (hpos k hk)).le
      have hh' := (hgap k hk hk0).2
      have hp := mul_nonneg hc (epsilon_pos (hpos k hk)).le
      nlinarith only [hh, hh', hp]
    have hα : 1/2 ≤ B k / B l := by
      have hh := hs.eps_small k hk
      have pp := mul_nonneg hc (epsilon_pos (hpos k hk)).le
      nlinarith only [hαbig, hh, pp]
    have hUα : 1-B k / B l ≤ U*mobEpsilon (B k) :=
      (hgap k hk hk0).2.trans (mul_le_mul_of_nonneg_right hs.U_ge (epsilon_pos (hpos k hk)).le)
    have hloc := hbig (L := L) (J := J) (l := l) (h := h) (t := t) (w := w)
      (g := g) (φ := φ) (b := b) (B := B) (β := β) hq HC hL (by simpa [he] using hk)
      hg hX (by rw [he]) hU (by simpa [he] using hs.B_large k hk)
      (by simpa [he] using (hgap k hk hk0).1) hβ (hchild l k hl hk).1
      (hchild l k hl hk).2 (by simpa [he] using (hside k hk).1)
      (by simpa [he] using (hside k hk).2) (by simpa [he] using depth_le (hs.B_large k hk))
      (by simpa [he] using hα) (by simpa [he] using hUα)
      (by simpa [he] using hs.log_small k hk) hc (by simpa [he] using hs.eps_small k hk)
      (by simpa [he] using hαbig) hρ hreg a
    rw [he] at hloc
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hqbig)).trans (hloc.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (defectConstant_nonneg hD' hU _))
          (Real.rpow_nonneg (hpos k hk).le _))))
  · intro k hk hk0 a
    let l := costNextLevel B k
    let h := k-l
    have hl : l ≤ k := (CostAngleSpeed.next_lt hk0).le
    have he : l+h=k := Nat.add_sub_of_le hl
    have hαbig : 1 - 2*c*mobEpsilon (B k) ≤ B k / B l := by
      have hh := mul_le_mul_of_nonneg_right hs.c_ge (epsilon_pos (hpos k hk)).le
      have hh' := (hgap k hk hk0).2
      have pp := mul_nonneg hc (epsilon_pos (hpos k hk)).le
      nlinarith only [hh, hh', pp]
    have hα : 1/2 ≤ B k / B l := by
      have hh := hs.eps_small k hk
      have pp := mul_nonneg hc (epsilon_pos (hpos k hk)).le
      nlinarith only [hαbig, hh, pp]
    have hUα : 1-B k / B l ≤ U*mobEpsilon (B k) :=
      (hgap k hk hk0).2.trans (mul_le_mul_of_nonneg_right hs.U_ge (epsilon_pos (hpos k hk)).le)
    have hloc := htwo (L := L) (J := J) (l := l) (h := h) (t := t) (w := w)
      (g := g) (φ := φ) (b := b) (B := B) (β := β) hq HC hL (by simpa [he] using hk)
      hg hX (by rw [he]) hU (by simpa [he] using hs.B_large k hk)
      (by simpa [he] using (hgap k hk hk0).1) hβ (hchild l k hl hk).1
      (hchild l k hl hk).2 (by simpa [he] using (hside k hk).1)
      (by simpa [he] using (hside k hk).2) (by simpa [he] using depth_le (hs.B_large k hk))
      (by simpa [he] using hα) (by simpa [he] using hUα)
      (by simpa [he] using hs.log_small k hk) hc (by simpa [he] using hs.eps_small k hk)
      (by simpa [he] using hαbig) hρ hreg a
    rw [he] at hloc
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hqtwo)).trans (hloc.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (defectConstant_nonneg hD hU _))
          (Real.rpow_nonneg (hpos k hk).le _))))

end

end SigmaModel.MobProjectionGramAux

