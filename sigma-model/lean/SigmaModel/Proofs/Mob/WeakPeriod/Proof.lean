module

public import SigmaModel.Proofs.Mob.WeakPeriod.Setup
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Mob.Matrix.Proof
public import SigmaModel.Proofs.Cost.TraceLow.Scales

/-!
# MobCostWeakPeriod
The full weak-period conclusions of Theorem C, L396–L404 and L5382–L5406.
The hypotheses are the open regular setup, direction estimates and trace rate.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

open MobWeakPeriod

private theorem joinCellEstimates {n R s : ℕ} [NeZero R]
    {β B p C₁ C₂ C₃ C : ℝ} (hp : 2 ≤ p) (hB : 1 ≤ B)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) 
    (hC : C₁ + C₂ ≤ C) (hC' : C₃ ≤ C)
    (y : (MobOffset s → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y ∧
      ∀ q : Config (MobOffset s) n, ‖y (ambient q)‖ ≤ 1 ∧
        ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, y (ambient (rotConfig g q)) = g (y (ambient q)))
    (hclose : ∀ a : Site R R,
      eLpNorm (fun q => y (ambient (mobCellSpins a q)) - meanDir q (square a s))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C₁ * B ^ (-(1 : ℝ))))
    (hmean : ∀ a : Site R R, eLpNorm (fun q => meanDir q (square a s) - mobRightDir a s q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C₂ / Real.sqrt B))
    (hgram : ∀ a : Site R R,
      eLpNorm (fun q => mobGram (B / β) y (mobCellSpins a q) -
        mobProjection (mobRightDir a s q)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal (C₃ * mobEpsilon B)) :
    CellEstimates (R := R) β (B / β) p (C * mobEpsilon B) y := by
  have hBp : 0 < B := by linarith
  have hε : 0 ≤ mobEpsilon B := Real.rpow_nonneg hBp.le _
  refine ⟨hy.1, fun q => (hy.2 q).1, fun g q => (hy.2 q).2 g, ?_, ?_⟩
  · intro a
    have h := directionMoment (μ := torusLaw β R R n) (by linarith : 1 ≤ p)
      (mul_nonneg h₁ (Real.rpow_nonneg hBp.le _))
      (div_nonneg h₂ (Real.sqrt_nonneg B))
      (fun q => y (ambient (mobCellSpins a q))) (fun q => meanDir q (square a s))
      (mobRightDir a s) (hclose a) (hmean a)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hx := mul_le_mul_of_nonneg_left (inv_le_epsilon hB) h₁
    have hy := mul_le_mul_of_nonneg_left (invSqrt_le_epsilon hB) h₂
    have hz := mul_le_mul_of_nonneg_right hC hε
    rw [Real.rpow_neg_one, div_eq_mul_one_div]
    nlinarith only [hx, hy, hz]
  · intro a
    exact (hgram a).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC' hε))

/-- The weak-period conclusions, conditional on the currently open input statements. -/
theorem MobCostWeakPeriod.proof_of (setup : RegularSetupExists.Stmt)
    (trace : CostTraceRate.Stmt) (mean : MobMeanCloseness.Stmt)
    (close : MobDirectionCloseness.Stmt) (gram : MobDirectionGram.Stmt) :
    MobCostWeakPeriod.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨ρ, hρ⟩ := MobNormalizer.proof.1
  obtain ⟨CM, hCM, hmatrix⟩ := MobMatrix.proof n hn
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hcst, hLs, hs⟩ := setup n hn φ hφ
  obtain ⟨Lm, hLm, hm⟩ := mean n hn φ hφ Ag F cg cs Cst hcg hcs hcst
  obtain ⟨Lc, hLc, hc⟩ := close n hn φ hφ Ag F cg cs Cst hcg hcs hcst
  obtain ⟨Lg, hLg, hg⟩ := gram n hn φ hφ Ag F cg cs Cst hcg hcs hcst
  obtain ⟨Lt, hLt, ht⟩ := trace n hn
  refine ⟨Ls + Lm + Lc + Lg + Lt, fun L hL hdy => ?_⟩
  have hL2 : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨K, A, σ, κ, C₀, O, η, hA, hreg, P₀, hP₀, hs⟩ :=
    hs L (by omega) hdy
  obtain ⟨D₀, hD₀, hs⟩ := hs P₀ le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, hs⟩ := hs D₀ le_rfl
  obtain ⟨Hm, hHm, hm⟩ := hm L (by omega) hdy K A σ (by linarith) hreg
    κ C₀ O η P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Hc, hHc, hc⟩ := hc L (by omega) hdy K A σ (by linarith) hreg
    κ C₀ O η P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Hg, hHg, hg⟩ := hg L (by omega) hdy K A σ (by linarith) hreg
    κ C₀ O η P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Ht, hHt, ht⟩ := ht L (by omega) hdy
  refine ⟨Hs + Hm + Hc + Hg + Ht, fun H hH => ?_⟩
  have hH2 : 2 ≤ H := by linarith
  have hs := hs H (by linarith)
  have hm := hm H (by linarith)
  obtain ⟨cc, hcc, hc⟩ := hc H (by linarith)
  obtain ⟨cg', hcg', hg⟩ := hg H (by linarith)
  let c := cc + cg'
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hc := hc c (by dsimp [c]; linarith) ρ hρ
  have hg := hg c (by dsimp [c]; linarith) ρ hρ
  have ht := ht H (by linarith)
  obtain ⟨Bsmooth, hBsmooth, hSmooth⟩ := smoothThreshold c hcpos
  refine ⟨2, le_rfl, fun m hmstar p p₀ hp hp₀ => ?_⟩
  obtain ⟨Cc, Pc, hCc, hPc, hc⟩ := hc p 1 hp zero_lt_one
  obtain ⟨Cg, Pg, hCg, hPg, hg⟩ := hg p hp
  obtain ⟨Cm, Pm, hCm, hPm, hm⟩ := hm p hp
  let Pper := Pc + Pg + Pm
  have hPper : 0 < Pper := by dsimp [Pper]; linarith
  obtain ⟨Bc, hBc, hc⟩ := hc Pper (by dsimp [Pper]; linarith)
  obtain ⟨Bg, hBg, hg⟩ := hg Pper (by dsimp [Pper]; linarith)
  obtain ⟨Bm, hBm, hm⟩ := hm Pper (by dsimp [Pper]; linarith)
  obtain ⟨Ct, Bt, hCt, hBt, ht⟩ := ht p p₀ hp hp₀
  obtain ⟨Bmargin, hBmargin, hmargin⟩ :=
    LocFullPeriodMargin.proof n L hn hL2 H hH2 m (by omega) Pper hPper
  let C := Cc + Cg + Cm + Ct
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let Bmin := Bsmooth + Bc + Bg + Bm + Bt + Bmargin
  have hBmin : 1 ≤ Bmin := by dsimp [Bmin]; linarith
  let CF := CM * C + torusConstant n L C
  have hCF : 0 ≤ CF := add_nonneg (mul_nonneg hCM hC) (torusConstant_nonneg n L hC)
  refine ⟨CF, Bmin, hCF, hBmin, fun β hβ j hj B hB hlarge R _ hR => ?_⟩
  have hβpos : 0 < β := by linarith
  have hB1 : 1 ≤ B := hBmin.trans hlarge
  have hBpos : 0 < B := by linarith
  obtain ⟨b, Bseq, Y, hsetup⟩ := hs β hβ
  have hBseq : Bseq j = B := isRemaining_unique hn (hsetup.strength j hj).2.1 hB
  have hBclose : Bc ≤ Bseq j := by rw [hBseq]; dsimp [Bmin] at hlarge; linarith
  have hBgram : Bg ≤ Bseq j := by rw [hBseq]; dsimp [Bmin] at hlarge; linarith
  have hBmean : Bm ≤ Bseq j := by rw [hBseq]; dsimp [Bmin] at hlarge; linarith
  have hBt' : Bt ≤ B := by dsimp [Bmin] at hlarge; linarith
  have hBs' : Bsmooth ≤ B := by dsimp [Bmin] at hlarge; linarith
  have hBma' : Bmargin ≤ B := by dsimp [Bmin] at hlarge; linarith
  have hwin := weakWindow hmstar hj hR (hmargin β hβ j hj B hB hBma' R R hR hR)
  have hwin' : MobRectWindow L (gridTop n L H β) j R R (Bseq j) Pper := by
    rwa [hBseq]
  have hside := weakPeriodSides hmstar hj hR
  have hbs (k : ℕ) (hk : k ≤ j) : 1 < Bseq k ∧ 3 * c * mobEpsilon (Bseq k) < 1 / 2 := by
    have hmono := earlierRemaining hn hL2 hk (hsetup.strength k (hk.trans hj)).2.1 hB
    exact ⟨hBsmooth.trans_le (hBs'.trans hmono), hSmooth _ (hBs'.trans hmono)⟩
  let y := mobDirection (n := n) (L := L) ρ c Bseq j
  have hsmooth := MobDirectionSmooth.proof n L hL2 ρ hρ c hcpos Bseq j hbs
  have hc' := hc β b Bseq Y hsetup j hBclose R R hwin'
  have hm' := hm β b Bseq Y hsetup j hBmean R R hwin'
  have hg' := hg β b Bseq Y hsetup j hBgram R R hwin'
  have hy : CellEstimates (R := R) β (B / β) p (C * mobEpsilon B) y := by
    refine joinCellEstimates (C₃ := Cg) hp hB1 hCc hCm (by dsimp [C]; linarith)
      (by dsimp [C]; linarith) y hsmooth ?_ ?_ ?_
    · intro a
      simpa only [y, hBseq] using hc' a
    · intro a
      simpa only [hBseq] using (hm' a).2
    · intro a
      simpa only [y, hBseq] using hg' a
  have hε : 0 ≤ mobEpsilon B := Real.rpow_nonneg hBpos.le _
  have htrace (a : Site R R) : TraceBound (n := n) β B a (L ^ j)
      ((L : ℝ) ^ j * B ^ (-p₀)) p (C * mobEpsilon B) := by
    obtain ⟨G, hGm, hGn, hGa⟩ := ht β hβ j hj B hB hBt' R hR.1 hside.1 a
    refine ⟨G, hGm, hGn.trans (ENNReal.ofReal_le_ofReal ?_), hGa⟩
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε
  have hh : 0 < (L : ℝ) ^ j * B ^ (-p₀) := by positivity
  have hδ : 0 ≤ C * mobEpsilon B := mul_nonneg hC hε
  constructor
  · intro a
    have hb := hmatrix R L hR.1 j hside.2 ρ c β Bseq a
      ((L : ℝ) ^ j * B ^ (-p₀)) p (C * mobEpsilon B) hβpos
      (hBseq.symm ▸ hBpos) hh hp hδ
      ⟨hy.smooth, hy.equivariant, hy.direction a, by rw [hBseq]; exact hy.gram a⟩
      (by rw [hBseq]; exact traceEnvelope hn (pow_pos (NeZero.pos L) _) hβpos hh a (htrace a))
    obtain ⟨G, hGm, hGn, hGa⟩ := matrixBound hb
    rw [hBseq] at hGa
    refine ⟨G, hGm, hGn.trans (ENNReal.ofReal_le_ofReal ?_), hGa⟩
    have h := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (torusConstant_nonneg n L hC) : CM * C ≤ CF) hε
    simpa only [mul_assoc] using h
  · intro r hr hr'
    have h := torusBounds (L := L) hn (pow_pos (NeZero.pos L) j) hside.1
      hβpos hB1 (by simpa only [Nat.cast_pow] using hr)
      (by simpa only [Nat.cast_pow] using hr') hp hp₀ hC y hy
      (fun a => by simpa only [Nat.cast_pow] using htrace a)
    exact h.trans (by
      gcongr
      exact le_add_of_nonneg_left (mul_nonneg hCM hC))

end SigmaModel
