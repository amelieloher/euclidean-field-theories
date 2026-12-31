module

public import SigmaModel.Proofs.Mass.LocalDirection.Period
public import SigmaModel.Proofs.Mass.LocalDirection.Transfer
public import SigmaModel.Proofs.Mass.LocalDirection.Chord
public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! MassLocalDirection, L6243–L6269. The choice of smooth direction precedes
all moment orders, and the comparison period is chosen after the depth cutoff. -/

public section

namespace SigmaModel

open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator

namespace MassLocalDirection

private theorem smooth_threshold (c : ℝ) (hc : 0 < c) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ b ≥ B₀, 1 < b ∧ 3 * c * mobEpsilon b < 1 / 2 := by
  have he := (tendsto_rpow_neg_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).eventually_lt_const
    (show 0 < 1 / (6 * c) by positivity)
  obtain ⟨a, ha⟩ := eventually_atTop.1 he
  refine ⟨max 2 a, by linarith [le_max_left (2 : ℝ) a], fun b hb => ?_⟩
  have h := ha b ((le_max_right _ _).trans hb)
  have h' := (lt_div_iff₀ (show 0 < 6 * c by positivity)).mp h
  exact ⟨by linarith [le_max_left (2 : ℝ) a], by unfold mobEpsilon; nlinarith⟩

private theorem replace_strengths {n : ℕ} {φ : ℝ → ℝ} {K : StepRules}
    {s : StepScales n} {Ag : ℕ → ℝ} {F : FormClass}
    {cg cs Cst A : ℝ} {σ : ℕ → ℕ → ℝ} {β M : ℝ}
    {b B B' : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef}
    (hn : 3 ≤ n)
    (h : RegularSetup φ K s Ag F cg cs Cst A σ β M b B' Y κ C O ε)
    (hB : ∀ i ≤ s.N, IsRemaining n β ((s.L : ℝ) ^ i) (B i)) :
    RegularSetup φ K s Ag F cg cs Cst A σ β M b B Y κ C O ε := by
  refine { h with strength := ?_ }
  intro i hi
  have he := isRemaining_unique hn (hB i hi) (h.strength i hi).2.1
  rw [he]
  exact h.strength i hi

private theorem chord_from_close {n R ℓ : ℕ} [NeZero R] {β p b D M : ℝ}
    (hp : 2 ≤ p) (hb : 1 ≤ b) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (y : (MobOffset ℓ → Amb n) → Amb n)
    (hc : ∀ o : Site R R,
      eLpNorm (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (D / b))
    (o o' : Site R R) (k : ℕ)
    (hm : eLpNorm (fun q => meanDir q (square o ℓ) - meanDir q (square o' ℓ))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (M * Real.sqrt ((1 + (k : ℝ)) / b))) :
    eLpNorm (fun q => y (ambient (mobCellSpins o q)) - y (ambient (mobCellSpins o' q)))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal ((2 * D + M) * Real.sqrt ((1 + (k : ℝ)) / b)) := by
  let z := Real.sqrt ((1 + (k : ℝ)) / b)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hb' : 0 < b := by linarith
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  have h := chord_le (μ := torusLaw β R R n) hp'
    (fun q => y (ambient (mobCellSpins o q))) (fun q => y (ambient (mobCellSpins o' q)))
    (fun q => meanDir q (square o ℓ)) (fun q => meanDir q (square o' ℓ))
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (D / b) + ENNReal.ofReal (M * z) + ENNReal.ofReal (D / b) :=
      add_le_add (add_le_add (hc o) hm) (hc o')
    _ = ENNReal.ofReal (D / b + M * z + D / b) := by
      rw [← ENNReal.ofReal_add (div_nonneg hD hb'.le) (mul_nonneg hM hz),
        ← ENNReal.ofReal_add (by positivity) (div_nonneg hD hb'.le)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left (inv_le_chord_scale hb k) hD
      rw [mul_one_div] at h
      change D / b + M * z + D / b ≤ (2 * D + M) * z
      linarith

end MassLocalDirection

open MassLocalDirection

theorem MassLocalDirection.proof_of (hsetup : RegularSetupExists.Stmt)
    (hclose : MobDirectionCloseness.Stmt)
    (hgram : MobDirectionGram.Stmt) (hmean : MassLocalMeanChord.Stmt) :
    MassLocalDirection.Stmt := by
  intro n hn ρ hρ
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ := hsetup n hn φ hφ
  obtain ⟨Lc, hLc, close⟩ := hclose n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg, hLg, gram⟩ := hgram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, mean⟩ := hmean n hn
  refine ⟨max Ls (max Lc (max Lg Lm)), by omega, ?_⟩
  intro L _ hL hdy
  simp only [max_le_iff] at hL
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨K, A, σ, κ, C₀, O, ε, hA, hRules, P, hP, setup⟩ := setup L hL.1 hdy
  obtain ⟨D, _, setup⟩ := setup P le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D le_rfl
  obtain ⟨Hc, hHc, close⟩ := close L hL.2.1 hdy K A σ (by linarith) hRules
    κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hg, hHg, gram⟩ := gram L hL.2.2.1 hdy K A σ (by linarith) hRules
    κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm, hHm, mean⟩ := mean L hL.2.2.2 hdy
  refine ⟨max Hs (max Hc (max Hg Hm)), by linarith [le_max_left Hs (max Hc (max Hg Hm))], ?_⟩
  intro H hH
  simp only [max_le_iff] at hH
  have hH₂ : 2 ≤ H := hHs.trans hH.1
  obtain ⟨cc, hcc, close⟩ := close H hH.2.1
  obtain ⟨cg', hcg', gram⟩ := gram H hH.2.2.1
  let c := max cc cg'
  have hc : 0 < c := hcc.trans_le (le_max_left _ _)
  have close := close c (le_max_left _ _) ρ hρ
  have gram := gram c (le_max_right _ _) ρ hρ
  obtain ⟨Bs, hBs, smooth⟩ := smooth_threshold c hc
  refine ⟨c, hc, ?_⟩
  intro mStar hm a W ha hW
  have mean := mean H hH.2.2.2 mStar hm a W ha hW
  intro p hp
  have hp4 : 2 ≤ 4 * p := by linarith
  obtain ⟨Cc, Qc, hCc, hQc, close⟩ := close (4 * p) 1 hp4 zero_lt_one
  obtain ⟨Cg, Qg, hCg, hQg, gram⟩ := gram (4 * p) hp4
  obtain ⟨Cm, hCm, mean⟩ := mean p hp
  let Q := max Qc Qg
  have hQ : 0 < Q := hQc.trans_le (le_max_left _ _)
  obtain ⟨Bc, hBc, close⟩ := close Q (le_max_left _ _)
  obtain ⟨Bg, hBg, gram⟩ := gram Q (le_max_right _ _)
  obtain ⟨U, hU, compare⟩ := comparison hn hL₂ hdy hH₂ hm ha hW hQ hp
  let C := 1 + (2 * U * Cc + Cm) + U * ((n : ℝ) * (1 + Cg))
  have hU₀ : 0 ≤ U := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun h hh => ?_⟩
  obtain ⟨Bm, hBm, mean⟩ := mean h hh
  obtain ⟨Bp, hBp, compare⟩ := compare h hh
  refine ⟨max 1 (max Bs (max Bc (max Bg (max Bm Bp)))), le_max_left _ _, ?_⟩
  intro β B j R _ hgrid hB hR
  simp only [max_le_iff] at hB
  have hb : 0 < B j := by linarith [hB.1]
  have hβ : 0 < β := by linarith [hgrid.1]
  obtain ⟨b, B', Y, hset⟩ := setup H hH.1 β hgrid.1
  have hset := replace_strengths hn hset hgrid.2.2
  obtain ⟨T, hT, hwin, hℓR, transfer⟩ := compare β B j R hgrid hB.2.2.2.2.2 hR
  let ℓ := L ^ j
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hs (i : ℕ) (hi : i ≤ j) : 1 < B i ∧ 3 * c * mobEpsilon (B i) < 1 / 2 :=
    smooth _ (hB.2.1.trans (SpinPredictionBounds.remaining_anti hn hL₂
      (hgrid.2.2 i (hi.trans hgrid.2.1)) (hgrid.2.2 j hgrid.2.1) hi))
  obtain ⟨hy, hy'⟩ := MobDirectionSmooth.proof n L hL₂ ρ hρ c hc B j hs
  let y := mobDirection (n := n) (L := L) ρ c B j
  have hnorm (q : Config (MobOffset ℓ) n) : ‖y (ambient q)‖ ≤ 1 := (hy' q).1
  have hcloseT (o : Site T T) : eLpNorm
      (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
      (ENNReal.ofReal (4 * p)) (torusLaw β T T n) ≤ ENNReal.ofReal (Cc / B j) := by
    have he := close β b B Y hset j hB.2.2.1 T T hwin o
    simpa only [y, ℓ, Real.rpow_neg_one, div_eq_mul_inv] using he
  have hcloseR := transfer_closeness hℓR hwin.2.2.2.2.1 (div_nonneg hCc hb.le)
    hy.continuous transfer hcloseT
  have hcloseR' (o : Site R R) : eLpNorm
      (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (U * Cc / B j) := by
    simpa only [mul_div_assoc] using hcloseR o
  have hgramT (o : Site T T) :
      eLpNorm (fun q => jacobianSize y (mobCellSpins o q)) (ENNReal.ofReal (4 * p))
        (torusLaw β T T n) ≤ ENNReal.ofReal
        ((n : ℝ) * (1 + Cg) / (ℓ * Real.sqrt (B j / β))) := by
    have he := gram β b B Y hset j hB.2.2.2.1 T T hwin o
    have hε : mobEpsilon (B j) ≤ 1 := by
      unfold mobEpsilon
      exact Real.rpow_le_one_of_one_le_of_nonpos hB.1 (by norm_num)
    exact gram_moment hn hβ hb (by linarith) hCg hℓ hy o
      (he.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCg hε)))
  have hgramR := transfer (jacobianSize y) (continuous_jacobianSize hy).measurable
    ((n : ℝ) * (1 + Cg) / (ℓ * Real.sqrt (B j / β))) (by positivity) hgramT
  refine ⟨hy, fun g q => (hy' q).2 g, hnorm, fun o => ?_⟩
  have hprod : 0 ≤ U * Cc := by positivity
  have hprod' : 0 ≤ U * ((n : ℝ) * (1 + Cg)) := by positivity
  have hCcC : U * Cc ≤ C := by dsimp [C]; linarith only [hprod, hprod', hCm]
  have hCgC : U * ((n : ℝ) * (1 + Cg)) ≤ C := by dsimp [C]; linarith only [hprod, hCm]
  have hCmC : 2 * (U * Cc) + Cm ≤ C := by dsimp [C]; linarith only [hprod']
  refine ⟨(length_le hn hℓ hy.continuous hnorm o (hcloseR' o)).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCcC hb.le)), ?_, ?_⟩
  · change eLpNorm (fun q => jacobianSize y (mobCellSpins o q)) _ _ ≤ _
    exact (hgramR o).trans (ENNReal.ofReal_le_ofReal (by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hCgC (by positivity)))
  · intro k hk u v huv
    let o' := o + (((u * (ℓ : ℤ) : ℤ) : ZMod R), ((v * (ℓ : ℤ) : ℤ) : ZMod R))
    have hmean := mean β B j R hgrid hB.2.2.2.2.1 hR o k hk u v huv
    exact (chord_from_close hp hB.1 (mul_nonneg hU₀ hCc) hCm.le y
      hcloseR' o o' k hmean).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCmC (Real.sqrt_nonneg _)))

end SigmaModel
