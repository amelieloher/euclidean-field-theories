module

public import SigmaModel.Proofs.Mob.DirectionGram.Projection
public import SigmaModel.Proofs.Mob.NormalizerDerivative.GramBlocks
public import SigmaModel.Proofs.Mob.ProjectionGram.Closed.MobProjectionGram
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness

/-! MobDirectionGram, p.mob.direction/ii, L5343–L5348.
The moment estimates for the selected projection products and the derivative telescope
are the inputs to the final block comparison. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

noncomputable section

private theorem MobDirectionGram.fixed {n t w L : ℕ} [NeZero t] [NeZero w] [NeZero L]
    (hn : 0 < n) (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (j : ℕ) (a : Site t w)
    (p Cg Cd Cm : ℝ) (hp : 2 ≤ p) (hg : 0 ≤ Cg) (hd : 0 ≤ Cd) (hm : 0 ≤ Cm)
    (hβ : 0 < β) (hB : 1 ≤ B j)
    (hP : (((Fintype.card (MobOffset (L ^ j)) : ℝ≥0∞)⁻¹ *
      ∑ x : MobOffset (L ^ j), (eLpNorm (fun q : Config (Site t w) n =>
        mobProjectionProduct (L := L) ρ c B j (mobCellSpins a q) x)
        (ENNReal.ofReal (2*p)) (torusLaw β t w n)) ^ (2*p)) ^ (2*p)⁻¹)
      ≤ ENNReal.ofReal Cg)
    (hG : eLpNorm (fun q : Config (Site t w) n =>
      (Fintype.card (MobOffset (L ^ j)) : ℝ)⁻¹ •
        (∑ x : MobOffset (L ^ j), (mobProjectionProduct (L := L) ρ c B j
          (mobCellSpins a q) x).transpose * mobProjectionProduct (L := L) ρ c B j
          (mobCellSpins a q) x) - mobProjection (meanDir q (square a (L ^ j))))
      (ENNReal.ofReal (2*p)) (torusLaw β t w n) ≤ ENNReal.ofReal (Cg * mobEpsilon (B j)))
    (hD : (((Fintype.card (MobOffset (L ^ j)) : ℝ≥0∞)⁻¹ *
      ∑ x : MobOffset (L ^ j), (eLpNorm (fun q : Config (Site t w) n =>
        mobJacobianBlock (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) x -
          mobProjectionProduct (L := L) ρ c B j (mobCellSpins a q) x)
        (ENNReal.ofReal (2*p)) (torusLaw β t w n)) ^ (2*p)) ^ (2*p)⁻¹)
      ≤ ENNReal.ofReal (Cd * (B j) ^ (-(1 : ℝ))))
    (hM : eLpNorm (fun q : Config (Site t w) n =>
      meanDir q (square a (L ^ j)) - mobRightDir a (L ^ j) q)
      (ENNReal.ofReal p) (torusLaw β t w n) ≤ ENNReal.ofReal (Cm / Real.sqrt (B j))) :
    eLpNorm (fun q : Config (Site t w) n =>
      mobGram (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) -
        mobProjection (mobRightDir a (L ^ j) q))
      (ENNReal.ofReal p) (torusLaw β t w n) ≤
      ENNReal.ofReal ((Cd*Cd + Cd*Cg + Cg*Cd + Cg + 2*Cm) * mobEpsilon (B j)) := by
  classical
  let I := MobOffset (L ^ j)
  let μ := torusLaw β t w n
  let A := fun (x : I) (q : Config (Site t w) n) =>
    mobJacobianBlock (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) x
  let P := fun (x : I) (q : Config (Site t w) n) =>
    mobProjectionProduct (L := L) ρ c B j (mobCellSpins a q) x
  let G := fun q => (Fintype.card I : ℝ)⁻¹ • ∑ x, (P x q).transpose * P x q
  let E := fun (q : Config (Site t w) n) => mobProjection (meanDir q (square a (L ^ j)))
  let E' := fun (q : Config (Site t w) n) => mobProjection (mobRightDir a (L ^ j) q)
  let D := fun q => (Fintype.card I : ℝ)⁻¹ •
    ∑ x, ((A x q).transpose * A x q - (P x q).transpose * P x q)
  have hp₁ : 1 ≤ p := by linarith
  have hI : Nonempty I := by
    dsimp [I, MobOffset]
    have : NeZero (L ^ j) := inferInstance
    infer_instance
  have hε₀ : 0 ≤ mobEpsilon (B j) := Real.rpow_nonneg (by linarith) _
  have hε₁ : mobEpsilon (B j) ≤ 1 := by
    unfold mobEpsilon
    exact Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num)
  have hsmall : (B j) ^ (-(1 : ℝ)) ≤ mobEpsilon (B j) := by
    unfold mobEpsilon
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  have hsmall' : (B j) ^ (-(1 : ℝ)) ≤ 1 := hsmall.trans hε₁
  have hnonneg : 0 ≤ (B j) ^ (-(1 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hD' := MobDirectionGram.averaged_gram_error (μ := μ) hp₁ A P (ENNReal.ofReal Cg)
    (ENNReal.ofReal (Cd * (B j) ^ (-(1 : ℝ)))) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    hP hD
  have hD'' : eLpNorm D (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((Cd*Cd + Cd*Cg + Cg*Cd) * mobEpsilon (B j)) := by
    refine hD'.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (B j) ^ (-(1 : ℝ)) * (B j) ^ (-(1 : ℝ)) ≤ mobEpsilon (B j) :=
      (mul_le_mul_of_nonneg_left hsmall' hnonneg).trans (by simpa using hsmall)
    calc
      _ = (Cd*Cd) * ((B j) ^ (-(1 : ℝ)) * (B j) ^ (-(1 : ℝ))) +
          (Cd*Cg) * (B j) ^ (-(1 : ℝ)) + (Cg*Cd) * (B j) ^ (-(1 : ℝ)) := by ring
      _ ≤ _ := by rw [add_mul, add_mul]; gcongr
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β t w
  have hG' : eLpNorm (G - E) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Cg * mobEpsilon (B j)) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hG
  have hsqrt : (Real.sqrt (B j))⁻¹ ≤ mobEpsilon (B j) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith : 0 ≤ B j)]
    unfold mobEpsilon
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  have hM' : eLpNorm (E - E') (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * Cm * mobEpsilon (B j)) := by
    refine (MobDirectionGram.adjacent_projection_moment a (L ^ j) μ
      (ENNReal.ofReal p)).trans ?_
    refine (mul_le_mul_of_nonneg_left hM bot_le).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, mul_assoc]
    gcongr
  have heq : (fun q : Config (Site t w) n =>
      mobGram (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) -
        mobProjection (mobRightDir a (L ^ j) q)) = D + (G - E) + (E - E') := by
    funext q
    have hb := MobGramBlocks.proof n I (B j / β) (by positivity)
      (mobDirection (L := L) ρ c B j) (mobCellSpins a q)
    rw [hb]
    change _ = D q + (G q - E q) + (E q - E' q)
    dsimp only [D, G, A, P, E, E']
    rw [Finset.sum_sub_distrib, smul_sub]
    abel
  rw [heq]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp₁)).trans ?_
  refine (add_le_add (eLpNorm_add_le (f := D) (g := G - E)
    (ENNReal.one_le_ofReal.mpr hp₁)) le_rfl).trans ?_
  refine (add_le_add (add_le_add hD'' hG') hM').trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem MobDirectionGram.assemble (hProjection : MobProjectionGram.Stmt)
    (hTelescope : MobDerivativeTelescope.Stmt) (hMean : MobMeanCloseness.Stmt) :
    MobDirectionGram.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg, hLg, hg⟩ := hProjection n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld, hLd, hd⟩ := hTelescope n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, hm⟩ := hMean n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Lg (max Ld Lm), hLg.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hg, hHg, hg⟩ := hg L ((le_max_left _ _).trans hL) hdy K A σ hA hRules
    κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hd, hHd, hd⟩ := hd L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
    hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm, hHm, hm⟩ := hm L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
    hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max Hg (max Hd Hm), hHg.trans (le_max_left _ _), ?_⟩
  intro H hH
  obtain ⟨cg₀, hcg₀, hg⟩ := hg H ((le_max_left _ _).trans hH)
  obtain ⟨cd₀, hcd₀, hd⟩ := hd H ((le_max_left _ _).trans ((le_max_right _ _).trans hH))
  specialize hm H ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  refine ⟨max cg₀ cd₀, hcg₀.trans_le (le_max_left _ _), ?_⟩
  intro c hc ρ hρ p hp
  obtain ⟨Cg, Pg, hCg, hPg, hg⟩ := hg c ((le_max_left _ _).trans hc) ρ hρ
    (2*p) 1 (by linarith) le_rfl
  obtain ⟨Cd, Pd, hCd, hPd, hd⟩ := hd c ((le_max_right _ _).trans hc) ρ hρ
    (2*p) 1 (by linarith) le_rfl
  obtain ⟨Cm, Pm, hCm, hPm, hm⟩ := hm p hp
  refine ⟨Cd*Cd + Cd*Cg + Cg*Cd + Cg + 2*Cm, max Pg (max Pd Pm),
    by positivity, hPg.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bg, hBg, hg⟩ := hg Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bd, hBd, hd⟩ := hd Pper ((le_max_left _ _).trans ((le_max_right _ _).trans hPper))
  obtain ⟨Bm, hBm, hm⟩ := hm Pper ((le_max_right _ _).trans ((le_max_right _ _).trans hPper))
  refine ⟨max Bg (max Bd Bm), hBg.trans_le (le_max_left _ _), ?_⟩
  intro β b B Y s hsetup j hB t w _ _ hwindow a
  have hβ : 0 < β := by linarith [hsetup.h_large, hsetup.beta_ge]
  have hB₁ : 1 ≤ B j := hBg.le.trans ((le_max_left _ _).trans hB)
  have hg' := hg β b B Y hsetup j ((le_max_left _ _).trans hB) t w hwindow a
  have hd' := hd β b B Y hsetup j
    ((le_max_left _ _).trans ((le_max_right _ _).trans hB)) t w hwindow a
  have hm' := hm β b B Y hsetup j
    ((le_max_right _ _).trans ((le_max_right _ _).trans hB)) t w hwindow a
  exact MobDirectionGram.fixed (L := L) (by omega) ρ c β B j a p Cg Cd Cm hp hCg hCd hCm
    hβ hB₁ hg'.1 hg'.2 hd' hm'.2

theorem MobDirectionGram.proof_of (hTelescope : MobDerivativeTelescope.Stmt) :
    MobDirectionGram.Stmt :=
  MobDirectionGram.assemble MobProjectionGram.proof hTelescope MobMeanCloseness.proof

end

end SigmaModel

