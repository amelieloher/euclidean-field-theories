module

public import SigmaModel.Statements.Drift.FiniteParts2
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# l.drift.finite, L2204–2244 and L2472–2484

Assembly from the fixed-side expansion, scalar and nonconstant comparison, and
Gaussian stability.
-/

@[expose] public section

open Asymptotics
open scoped Matrix

namespace SigmaModel

private theorem driftFinite_sub_expansions (f g z : ℝ → ℝ)
    (d L s c a b c' a' b' cZ z₁ z₂ α ζ : ℝ)
    (hf : DriftExpansion (fun t => f t + s ^ 2 * z t)
      (d * ((L * s) ^ 2 + s ^ 2 - 1) / 2) c a b)
    (hg : DriftExpansion g (d * (s ^ 2 - 1) / 2) c' a' b')
    (hz : DriftExpansion z (d / 2) cZ z₁ z₂)
    (hSub : DriftExpansion.Stmt) :
    let l := d * (s ^ 2 - 1) / 2
    DriftExpansion (fun t => f t - g (t / driftCoupling α ζ t))
      (s ^ 2 * (d * (L ^ 2 - 1) / 2)) (c - s ^ 2 * cZ - c')
      (a - s ^ 2 * z₁ - (a' - l * α))
      (b - s ^ 2 * z₂ - (b' - a' * α - l * (ζ - α ^ 2 / 2))) := by
  intro l
  have hg' := hSub.2 _ _ _ _ _ α ζ hg
  refine ((IsBigO.sub (IsBigO.sub hf (IsBigO.const_mul_left hz (s ^ 2))) hg')).congr_left ?_
  intro t
  unfold l
  ring

private theorem driftFinite_weaken_exp {C c c' s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hc : c' ≤ c) : C * Real.exp (-c * s) ≤ C * Real.exp (-c' * s) :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hs)) hC

private theorem driftFinite_add_errors (a b x y u v : ℝ) :
    |a - x - u| + |b - y - v| ≤ (|a| + |b|) + (|x| + |y|) + (|u| + |v|) := by
  linarith [abs_sub (a - x) u, abs_sub (b - y) v, abs_sub a x, abs_sub b y]

/-- l.drift.finite, L2204–2244 and L2472–2484. Assemble the log-partition
comparison after joint integration. The rate is the minimum of the scalar,
determinant, and pinned stability rates. -/
theorem DriftFinite.of_parts
    (hFold : DriftMapFoldingJets.Stmt) (hSub : DriftExpansion.Stmt)
    (hJoint : DriftFiniteJointLaplace.Stmt) (hConditional : DriftFiniteConditional.Stmt)
    (hCoarse : DriftFiniteCoarseLaplace.Stmt) (hDeterminant : DriftFiniteDeterminant.Stmt)
    (hWick : DriftFiniteScalarWick.Stmt) (hDefects : DriftFiniteJetDefects.Stmt)
    (hBounds : DriftFinitePinnedBounds.Stmt) (hStability : DriftFiniteStability.Stmt) :
    DriftFinite.Stmt := by
  intro d hd φ hφ F
  obtain ⟨hJoin, hJoin₀, joint⟩ := hJoint d hd φ hφ F
  obtain ⟨hNormalizer, hDet⟩ := hDeterminant
  obtain ⟨cZ, z₁, z₂, hz⟩ := hNormalizer d hd
  obtain ⟨hD, hD₀, det⟩ := hDet d hd φ hφ F
  obtain ⟨hW, hW₀, wick⟩ := hWick d hd φ hφ F
  obtain ⟨hF, hF₀, _, fold⟩ := hFold d hd φ hφ F
  obtain ⟨hJ, hJ₀, defects⟩ := hDefects d hd φ hφ F
  refine ⟨min hJoin (min hD (min hW (min hF hJ))), by positivity, ?_⟩
  intro h hh hLe
  simp only [le_min_iff] at hLe
  obtain ⟨hJoin', hD', hW', hF', hJ'⟩ := hLe
  obtain ⟨LJ, hLJ₀, joint⟩ := joint h hh hJoin'
  obtain ⟨LD, _, det⟩ := det h hh hD'
  obtain ⟨LW, _, wick⟩ := wick h hh hW'
  obtain ⟨LF, _, fold⟩ := fold h hh hF'
  obtain ⟨LE, _, defects⟩ := defects h hh hJ'
  refine ⟨max LJ (max LD (max LW (max LF LE))), hLJ₀.trans (le_max_left _ _), ?_⟩
  intro L _ hL hDy σ C₀ A₀ hC₀ hA₀
  simp only [max_le_iff] at hL
  obtain ⟨hLJ, hLD, hLW, hLF, hLE⟩ := hL
  obtain ⟨Cdet, cdet, hCdet, hcdet, hdet⟩ := det L hLD hDy C₀ hC₀
  obtain ⟨Cwick, cwick, hCwick, hcwick, hwick⟩ := wick L hLW hDy C₀ hC₀
  obtain ⟨Ef, cf, hEf, hcf, hfold⟩ := fold L hLF hDy C₀ hC₀
  obtain ⟨E, cE, hE, hcE, hdef⟩ := defects L hLE hDy Ef cf hEf hcf
  obtain ⟨Cpin, K, hCpin, hK, q, hpin⟩ := hBounds d hd F σ C₀ A₀ h hC₀ hA₀ hh
  obtain ⟨Cstab, cstab, hCstab, hcstab, hstab⟩ :=
    hStability d q Cpin K A₀ E cE hCpin hK hA₀ hE hcE
  let c := min cstab (min cdet cwick)
  refine ⟨Cstab + Cdet + Cwick, c, by positivity, lt_min hcstab (lt_min hcdet hcwick), ?_⟩
  intro κ κ' a a' T T' M α ζ hκ hκ' hAxis hK₀ hSize ha ha' hα hT hT' he he' hM hMatch
  have hJets := hfold κ T M hκ hAxis hK₀ hT hSize hM
  obtain ⟨d₁, d₂, hdetS⟩ := hdet κ T hκ hK₀ hT hSize
  obtain ⟨w₁, w₂, hwickS⟩ := hwick κ T hκ hK₀ hT hSize
  refine ⟨(d : ℝ) * ((L : ℝ) ^ 2 - 1) / 2, -z₁ - d₁ - w₁, -z₂ - d₂ - w₂, ?_⟩
  intro s _ hs
  let P := Periods.square (L * s) (L * s)
  let P' := Periods.square s s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
  let V := fun t => (T.eval t).fold P
  let V' := fun t => (T'.eval t).fold P'
  let H := Matrix.of (V 0).K + Qᵀ * Q
  let S := 1 - Q * H⁻¹ * Qᵀ
  let μ := driftFinitePinnedGaussian d (Matrix.of (V' 0).K)
  let r := driftCoupling α ζ
  let v := driftFiniteUnpin (s := s) (d := d)
  let A := fun j z => driftFiniteCoeff j (fun t => driftFiniteOutputAction Q (V t) t (v z))
  let D := fun j z => driftFiniteCoeff j (fun t =>
    driftFiniteDilatedAction (V' (t / r t)) (r t) t (v z))
  let B := driftFiniteLogCoeffs μ (A 1) (A 2)
  let Ac := fun j z => driftFiniteCoeff j (fun t =>
    driftFiniteEnergyAction (V' t) t (v z) + driftFiniteAreaAction t (v z))
  let Bc := driftFiniteLogCoeffs μ (Ac 1) (Ac 2)
  let f := fun t => (d : ℝ) / 2 * Real.log (Matrix.of (V t).K + Qᵀ * Q).det
  let g := fun t => driftFiniteEffectiveAction Q (V t) t 0
  let l := (d : ℝ) * ((s : ℝ) ^ 2 - 1) / 2
  obtain ⟨hS, R, R', hR, hR', hRval, hRnorm⟩ :=
    hdef κ T T' M α ζ hκ hK₀ hT hT' hJets hMatch s hs
  change S = Matrix.of (V' 0).K at hS
  obtain ⟨hrows, hsym, hFlin, hGlin, hKs, hFs, hGs, hH, hSpos, _, _, _, hFine⟩ :=
    joint L hLJ hDy σ C₀ κ a hκ ha T hT he s hs
  obtain ⟨hK's, hF's, hG's, hF'lin, hG'lin, hCoarseExp⟩ :=
    hCoarse d hd F κ' a' σ C₀ hκ' ha' h hh T' hT' he' s hs
  obtain ⟨hpinPD, hpinDiag, Ap, hAdeg, hAnorm, hAeval⟩ :=
    hpin κ' a' T' α ζ hκ' ha' hT' he' hα s hs
  have hA1 : A 1 = fun z => D 1 z + R.eval z := funext fun z => (hRval z).1
  have hA2 : A 2 = fun z => D 2 z + R'.eval z := funext fun z => (hRval z).2
  have hstab' : |B.1 - (Bc.1 - l * α)| +
      |B.2 - (Bc.2 - Bc.1 * α - l * (ζ - α ^ 2 / 2))| ≤ Cstab * Real.exp (-cstab * s) := by
    dsimp only [B]
    rw [hA1, hA2]
    exact hstab s hs V' α ζ hα hK's hF's hG's hF'lin hG'lin
      hpinPD hpinDiag Ap R R' hAdeg hAnorm hAeval hR hR' hRnorm
  dsimp only
  intro χ χ' hχ hχ'
  obtain ⟨cf, hf⟩ := hFine χ hχ
  obtain ⟨cg, hg⟩ := hCoarseExp χ' hχ'
  let W := fun j (z : (DriftFinitePin s d → ℝ) × ((Site (L * s) (L * s) × Fin d) → ℝ)) =>
    let vz := v z.1
    let u := fun x => (∑ y, (H⁻¹ * Qᵀ) x y • vz y) + WithLp.toLp 2 (fun i => z.2 (x, i))
    driftFiniteCoeff j (fun t => driftFiniteJointAction Q (V t) t u vz)
  let Bj := driftFiniteLogCoeffs ((driftFinitePinnedGaussian d S).prod
    (driftFiniteGaussian d H⁻¹)) (W 1) (W 2)
  change DriftExpansion _ _ cf Bj.1 Bj.2 at hf
  change DriftExpansion _ _ cg Bc.1 Bc.2 at hg
  have hcond := hConditional d (0 : Site s s) Q V hrows hKs hFs hGs hsym
    hFlin hGlin hH hSpos
  change Bj.1 = (driftFiniteLogCoeffs (driftFinitePinnedGaussian d S) (A 1) (A 2)).1 -
      driftFiniteCoeff 1 f - driftFiniteCoeff 1 g ∧
    Bj.2 = (driftFiniteLogCoeffs (driftFinitePinnedGaussian d S) (A 1) (A 2)).2 -
      driftFiniteCoeff 2 f - driftFiniteCoeff 2 g at hcond
  rw [hS] at hcond
  obtain ⟨h₁, h₂⟩ := hcond
  rw [h₁, h₂] at hf
  have hf' := driftFinite_sub_expansions _ _ _ d L s cf _ _ cg _ _ cZ z₁ z₂ α ζ
    (by simpa only [Nat.cast_mul] using hf)
    hg hz hSub
  let e₁ := B.1 - (Bc.1 - l * α) -
    (driftFiniteCoeff 1 f - (s : ℝ) ^ 2 * d₁) -
    (driftFiniteCoeff 1 g - (s : ℝ) ^ 2 * w₁)
  let e₂ := B.2 - (Bc.2 - Bc.1 * α - l * (ζ - α ^ 2 / 2)) -
    (driftFiniteCoeff 2 f - (s : ℝ) ^ 2 * d₂) -
    (driftFiniteCoeff 2 g - (s : ℝ) ^ 2 * w₂)
  refine ⟨cf - (s : ℝ) ^ 2 * cZ - cg, e₁, e₂, ?_, ?_⟩
  · have hs₀ : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    have hbc : c ≤ cstab := min_le_left _ _
    have hdc : c ≤ cdet := (min_le_right _ _).trans (min_le_left _ _)
    have hwc : c ≤ cwick := (min_le_right _ _).trans (min_le_right _ _)
    have hbound := driftFinite_add_errors
      (B.1 - (Bc.1 - l * α)) (B.2 - (Bc.2 - Bc.1 * α - l * (ζ - α ^ 2 / 2)))
      (driftFiniteCoeff 1 f - (s : ℝ) ^ 2 * d₁) (driftFiniteCoeff 2 f - (s : ℝ) ^ 2 * d₂)
      (driftFiniteCoeff 1 g - (s : ℝ) ^ 2 * w₁) (driftFiniteCoeff 2 g - (s : ℝ) ^ 2 * w₂)
    refine hbound.trans ((add_le_add (add_le_add
      (hstab'.trans (driftFinite_weaken_exp hCstab.le hs₀ hbc))
      ((hdetS s hs).trans (driftFinite_weaken_exp hCdet.le hs₀ hdc)))
      ((hwickS s hs).trans (driftFinite_weaken_exp hCwick.le hs₀ hwc))).trans_eq ?_)
    ring
  · have hcoef₁ :
        (s : ℝ) ^ 2 * (-z₁ - d₁ - w₁) + e₁ =
          B.1 - driftFiniteCoeff 1 f - driftFiniteCoeff 1 g - (s : ℝ) ^ 2 * z₁ -
            (Bc.1 - l * α) := by unfold e₁; ring
    have hcoef₂ :
        (s : ℝ) ^ 2 * (-z₂ - d₂ - w₂) + e₂ =
          B.2 - driftFiniteCoeff 2 f - driftFiniteCoeff 2 g - (s : ℝ) ^ 2 * z₂ -
            (Bc.2 - Bc.1 * α - l * (ζ - α ^ 2 / 2)) := by unfold e₂; ring
    rw [hcoef₁, hcoef₂]
    exact hf'

end SigmaModel
