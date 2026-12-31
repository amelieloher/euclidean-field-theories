module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Proofs.SmallFine.Final
public import YMFlow.M1.Proofs.SmallFine.Grow
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc20

/-!
# Statement 6.8 (SmallFine): the bad event has probability at most `exp(-(log α)^{D+1})`

Proof of note:1507-1513. Step 1: with `x = log α`, `s = α^{-1/2}`, `θ = s x^{D+2}`, the event `𝒢`
(`|U_m(p)| ≤ θ` for the plaquettes of the cube `Ỹ`, `|ζ_e| ≤ θ` for the links of `Y`) has probability
at least `1 - exp(-x^{D+1})` by (e.tail) of Statement 5.4 and the noise bound of Statement 2.8
(`Final.prob_bound`, `Noise`, `Prob`). Steps 2 and 3: on `𝒰 ∩ 𝒢` the cube gauge of Statement 5.11
gives `|A_e| ≤ (log α)^{2D+7}` on `bY` (`Bad.bad_det`, `Det.det_bound`, `Step.bad_sub`), without the
gauge `h̄`, `k` of the note: `g'(U,V) = g(y) U[by,x]` is compared with `g̃` along the paths `π_x`.
The bad event is Borel by `Meas.measurableSet_bad`. "α large" is a list of asymptotic inequalities
in `x` (`Grow`).
-/

public section

namespace YMFlow.M1.SmallFine

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Joint.Stmt N ε K) →
    (_root_.YMFlow.Tail.Stmt N ε K) → (_root_.YMFlow.CubeGauge.Stmt N ε K) →
    (_root_.YMFlow.Data.Stmt N ε K) → _root_.YMFlow.SmallFine.Stmt N ε K := by
  intro N ε K hSU _ hT hCG hData c₁ hc₁ χ₀ D hD
  have hN := K.two_le_N
  obtain ⟨h1, h2, h3, h4, -, -, cH, hcH, -, hball⟩ := hSU hN
  obtain ⟨cT, CT, hcT, hTail⟩ := hT
  obtain ⟨CG, hCGpos, hCGb⟩ := hCG
  obtain ⟨-, cD, AD, hcD, hAD3, hAD⟩ := hData.1
  have hD0 : 0 ≤ D := by linarith
  have hCd : 0 < cdConst K.b K.R₀ := by
    unfold cdConst
    have : (0 : ℝ) ≤ K.b := Nat.cast_nonneg _
    positivity
  have hCGC : 0 < CG * cdConst K.b K.R₀ := mul_pos hCGpos hCd
  have e0 := Filter.eventually_ge_atTop (2 : ℝ)
  have eK := Filter.eventually_ge_atTop ((3 * (8 * (K.b : ℝ) + 1) + CG) * cdConst K.b K.R₀ + 2)
  have eS := Lib.Misc.ev_side (2 * cdConst K.b K.R₀) cD D hcD hD0
  have eC := Lib.Misc.ev_small (2 * D + 2) (CG * cdConst K.b K.R₀)⁻¹ (inv_pos.2 hCGC)
  have eU := Lib.Misc.ev_small (2 * D + 3) c₁ hc₁.1
  have eT := ev_tau K.c D K.c_pos hD0
  have eG := ev_grow (16 * cdConst K.b K.R₀ ^ 4 + 4 * (Real.exp (1 / 2) / cH))
    (max CT (((N ^ 2 - 1 : ℕ) : ℝ) / 2)) (min cT (1 / 2)) D (by positivity)
    (lt_min hcT (by norm_num)) hD0
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 (e0.and (eK.and (eS.and (eC.and (eU.and (eT.and eG))))))
  refine ⟨max (max 3 AD) (Real.exp X₀), (le_max_left _ _).trans' (le_max_left _ _), ?_⟩
  intro F m hm1 S
  refine ⟨Lib.Misc.measurableSet_bad hc₁ S, fun hA => ?_⟩
  have hα3 : 3 ≤ F.βs m := ((le_max_left 3 AD).trans (le_max_left _ _)).trans hA
  have hαAD : AD ≤ F.βs m := ((le_max_right 3 AD).trans (le_max_left _ _)).trans hA
  have hα0 : 0 < F.βs m := by linarith
  have hxX : X₀ ≤ Real.log (F.βs m) :=
    (Real.le_log_iff_exp_le hα0).2 ((le_max_right _ _).trans hA)
  obtain ⟨g0, gK, gS, gC, gU, gT, gG⟩ := hX₀ _ hxX
  have hx0 : 0 < Real.log (F.βs m) := by linarith
  have hαx : F.βs m = Real.exp (Real.log (F.βs m)) := (Real.exp_log hα0).symm
  have hsα : (F.βs m) ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2) * Real.log (F.βs m)) := by
    rw [Real.rpow_def_of_pos hα0]; congr 1; ring
  refine prob_bound ⟨h1, h2, h3⟩ (by omega) h4 hc₁ hD0 S CG hCGpos hCGb cT CT
    (fun p t ht => hTail F m hm1.prev p t ht) cH hcH hball hα3 g0 ?_ ?_ gK ?_ gT gG
  · have := (hAD F m hm1 hαAD).1
    refine lt_of_lt_of_le ?_ this
    have := gS
    rwa [← hαx] at this
  · have : CG * cdConst K.b K.R₀ * Real.log (F.βs m) ^ D *
        ((F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ (D + 2)) =
        (CG * cdConst K.b K.R₀) * (Real.log (F.βs m) ^ (2 * D + 2) *
          Real.exp (-(1 / 2) * Real.log (F.βs m))) := by
      rw [hsα, ← rpow_two_D _ _ hx0]; ring
    rw [this]
    have h5 : Real.log (F.βs m) ^ (2 * D + 2) * Real.exp (-(1 / 2) * Real.log (F.βs m)) <
        (CG * cdConst K.b K.R₀)⁻¹ := gC
    calc _ ≤ (CG * cdConst K.b K.R₀) * (CG * cdConst K.b K.R₀)⁻¹ :=
          mul_le_mul_of_nonneg_left h5.le hCGC.le
      _ = 1 := mul_inv_cancel₀ hCGC.ne'
  · rw [hsα, mul_comm]; exact gU

end YMFlow.M1.SmallFine
