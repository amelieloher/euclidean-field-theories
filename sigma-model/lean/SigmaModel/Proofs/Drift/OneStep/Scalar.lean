module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Scalar part of `DriftMapOneStepBounds`

L2410. The input form class bounds the leading Hessian uniformly. The free recursion
and equality of affine coefficients give the consecutive-difference estimate.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

private theorem stripNorm_mono {κ : Lattice → ℝ} {h c : ℝ} (hhc : h ≤ c) :
    driftStripNorm κ h ≤ driftStripNorm κ c := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  exact le_iSup₂_of_le p (fun i => (hp i).trans_le hhc) le_rfl

private theorem formStripBound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {h : ℝ} (hh : h ≤ F.rate / 2) : driftStripNorm κ h ≤ ENNReal.ofReal F.upper := by
  obtain ⟨hSymbol, hSum, _⟩ := FreeStep.waveSymbol_of_sums F.rate_pos hκ.decay
  apply (stripNorm_mono hh).trans
  refine iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ?_
  have he := FreeStep.waveSymbol_eq_cos (FreeStep.even_of_turn hκ.turn) p (hSum p hp)
  rw [driftStripSymbol, ← he]
  exact hSymbol.2.2 p hp

private theorem scalarInput {d : ℕ} {F : FormClass} {h ε : ℝ} {κ : Lattice → ℝ}
    {T : DriftSeries d Lattice} (hκ : IsForm F κ) (hK : T.K 0 = convKer κ)
    (hT : IsDriftJetLocal h T) : IsDriftScalar F h ε κ := by
  obtain ⟨k, hk, hs, hz, hsym⟩ := hT.1 0
  have he : k = κ := by
    funext x
    simpa only [convKer, sub_zero] using congrFun (congrFun (hk.symm.trans hK) 0) x
  subst k
  exact ⟨hs, hz, hsym, κ, hκ, hs, by simp [driftStripNorm, driftStripSymbol]⟩

/-- The leading Hessian has a uniform bound and its consecutive differences contract. -/
theorem leading_hessian_bounds (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {d : ℕ} (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ → (∀ i, IsDriftJetLocal h (T i)) →
        ∀ i,
          driftJetPartDistance h (T (i + 1)) ⟨0, 0, 0⟩ 0 ≤ ENNReal.ofReal F.upper ∧
          driftJetPartDistance h (T (i + 2)) (T (i + 1)) 0 ≤
            ENNReal.ofReal (1 / 4) * driftJetPartDistance h (T (i + 1)) (T i) 0 := by
  obtain ⟨c, hS, hc, hhS, schur⟩ := hSchur φ hφ F
  refine ⟨min (F.rate / 2) (min c hS), lt_min (half_pos F.rate_pos) (lt_min hc hhS), ?_⟩
  intro h hh hh₀
  have hRate : h ≤ F.rate / 2 := hh₀.trans (min_le_left _ _)
  have hSc : h ≤ min c hS := hh₀.trans (min_le_right _ _)
  obtain ⟨ε, A, _, _, L₁, hest⟩ := schur h hh (hSc.trans (min_le_right _ _))
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (4 * A))
  refine ⟨max L₁ n, fun L _ hL d κ C₀ a T M α ζ hform htower ht hloc i => ?_⟩
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans hL
  have hnL : n ≤ L := (le_max_right _ _).trans hL
  have hR : max 1 (4 * A) ≤ (L : ℝ) := hn.trans (by exact_mod_cast hnL)
  have hOne : 1 ≤ (L : ℝ) := (le_max_left _ _).trans hR
  have hFour : 4 * A ≤ (L : ℝ) := (le_max_right _ _).trans hR
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hOne
  have hSq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hOne) hLpos.le]
  have hQuarter : A / (L : ℝ) ^ 2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (pow_pos hLpos 2)).2
    linarith
  have hrow (k : ℕ) : (T k).K 0 0 = κ k := by
    rw [(ht k).2.1]
    funext x
    simp [convKer]
  have haff (k : ℕ) : driftAffine (κ k) = 1 := by
    rw [← hrow k]
    exact (ht k).2.2.1
  have hIn (k : ℕ) : IsDriftScalar F h ε (κ k) :=
    scalarInput (hform k) (ht k).2.1 (hloc k)
  have hdiff := ((hest L hL₁).2 (κ (i + 1)) (κ i) (C₀ (i + 1)) (C₀ i)
    (hIn (i + 1)) (hIn i) (htower.cov (i + 1)) (htower.cov i)).2
      ((haff (i + 1)).trans (haff i).symm)
  rw [← htower.next (i + 1), ← htower.next i] at hdiff
  have hMono := stripNorm_mono (κ := κ (i + 2) - κ (i + 1))
    (hSc.trans (min_le_left _ _))
  constructor
  · simpa [driftJetPartDistance, Matrix.cons_val_zero, hrow] using
      formStripBound (hform (i + 1)) hRate
  · have hmul :
        ENNReal.ofReal (A / (L : ℝ) ^ 2) * driftStripNorm (κ (i + 1) - κ i) h ≤
          ENNReal.ofReal (1 / 4) * driftStripNorm (κ (i + 1) - κ i) h := by
      gcongr
    simpa [driftJetPartDistance, Matrix.cons_val_zero, hrow] using
      (hMono.trans hdiff).trans hmul

end SigmaModel.DriftMapOneStepBounds
