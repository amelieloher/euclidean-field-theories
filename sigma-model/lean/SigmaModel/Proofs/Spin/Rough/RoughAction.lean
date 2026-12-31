module

public import SigmaModel.Statements.Spin.Action
import SigmaModel.Proofs.Spin.Rough.Bare
import SigmaModel.Proofs.Spin.Rough.Moments
import SigmaModel.Proofs.Spin.Rough.Pointwise
import SigmaModel.Proofs.Spin.Rough.Scales
import SigmaModel.Proofs.Loc.ActionDerivative.Action
import SigmaModel.Proofs.Loc.Far.Scales
import SigmaModel.Proofs.Loc.History.Marginals
import SigmaModel.Proofs.Loc.Near.CutoffScales
import SigmaModel.Proofs.Loc.Near.Near
import SigmaModel.Proofs.Loc.Rough.Scales
import Mathlib.Tactic.Linarith

/-!
# `SpinRoughAction`

L3263–L3274. The Loc estimate at a singleton supplies the short bonds and the exceptional
probability. The restored and clipped actions are then compared at that site, and the same
strength threshold serves every finite moment.
-/

public section

namespace SigmaModel

open Filter MeasureTheory SpinRough
open scoped ENNReal NNReal

private theorem exp_compare {s t a c : ℝ} {k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (hc : 0 ≤ c) (ha : c ≤ a) (hk : 3 ≤ k) :
    Real.exp (-a * t ^ k) ≤ Real.exp (-c * s ^ 3) := by
  apply Real.exp_le_exp.mpr
  have ht : 1 ≤ t := hs.trans hst
  have hh : s ^ 3 ≤ t ^ k :=
    (pow_le_pow_left₀ (zero_le_one.trans hs) hst _).trans (pow_le_pow_right₀ ht hk)
  nlinarith only [mul_le_mul_of_nonneg_left hh (hc.trans ha),
    mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hs) 3)]

private theorem rough_action (hNear : LocDerivativeNear.Stmt) : SpinRoughAction.Stmt := by
  classical
  obtain ⟨DN, hDN, hNear⟩ := hNear
  have near := LocDerivativeNear.onChain hNear
  intro n hn φ _ Agrid F
  refine ⟨3, le_rfl, ?_⟩
  intro L _ hL hd K A rates hA hK P D H M₀ hP hH hM M _
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨hGrid, hg, hsym, hgeom, hc₀, hpoly⟩ := hK
  have hRates : ∀ p ∈ polyOrders, 0 < rates p.1 p.2 := fun p hp => (hpoly 0 p hp).1
  let Q := 4 + 2 * stiffGamma n L
  have hQ : 1 ≤ Q := by
    dsimp [Q, stiffGamma]
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hγ : 0 ≤ ((n : ℝ) - 2) * Real.log L / (2 * Real.pi) :=
      div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
    linarith
  obtain ⟨C₀, hC₀, act⟩ := LocActionDerivative.proof n hn Agrid Q hQ 1 (by decide)
  obtain ⟨cN, CN, hcN, hCN, near⟩ := near n L hn hL₂ K φ Agrid A rates
    ⟨hGrid, hg, hsym, hgeom, hc₀, hpoly⟩ P D hP
  obtain ⟨CS, bN, hCS, hbN, near⟩ := near 1 zero_lt_one
  obtain ⟨B, C, c, hB, hC, hc, point⟩ := score_pointwise n F rates hRates A C₀ hA hC₀
  let cG := min c cN
  have hcG : 0 < cG := lt_min hc hcN
  obtain ⟨Cp, hCp, moment⟩ := score_moment_bound M 5 (CN + C) B CS cG cN
    (add_pos hCN hC) hB hCS hcG hcN
  obtain ⟨bT, hbT, htrunc⟩ := truncation_scales
  obtain ⟨bR, hbR, hrough⟩ := LocRough.rough_scales P D (by linarith)
  obtain ⟨bS, hcut⟩ := eventually_atTop.mp
    (LocNear.near_cutoff_scales (ε := 1) zero_lt_one hP)
  let P₀ : ℝ := (2 * (DN + 2) : ℕ)
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  let bmin := max 4 (max bN (max bT (max bR bS)))
  have hbmin : 4 ≤ bmin := le_max_left _ _
  have hbNS : max bN (max bT (max bR bS)) ≤ bmin := le_max_right _ _
  have hbTS : max bT (max bR bS) ≤ bmin := (le_max_right _ _).trans hbNS
  have hbRS : max bR bS ≤ bmin := (le_max_right _ _).trans hbTS
  refine ⟨Cp, P₀, hCp, hP₀, ?_⟩
  intro Pper hPper
  let b₀ := max (bmin + M₀) (4 * stiffGamma n L + M₀)
  have hb₀ : 1 < b₀ := by
    have := le_max_left (bmin + M₀) (4 * stiffGamma n L + M₀)
    linarith
  refine ⟨b₀, hb₀, ?_⟩
  intro β N b B' Y κ s hin hsc i hi hBi σ hσl hσu t w _ _ X hadm hm U p hp
  have hpC := hCp p hp
  have hβ := hin.2.2.1
  obtain ⟨hform, hcoeff, hbr, hroot⟩ := hin.2.2.2.2.2 i hi
  have hs : LocScaleRange n L P D s i (b i) := ⟨rfl, rfl, rfl, hH, hi, hbr⟩
  obtain ⟨_, hrem, hdev⟩ := hsc.2.2.2 i hi
  have hleft := (abs_le.mp hdev).1
  have hright := (abs_le.mp hdev).2
  have hBbig : bmin + M₀ ≤ B' i := (le_max_left _ _).trans hBi
  have hb' : bmin ≤ b i := by linarith
  have hBB : 2 ≤ B' i := by linarith
  have hbB : b i ≤ 2 * B' i := by linarith
  have hβ₄ : 4 ≤ b i := hbmin.trans hb'
  have hb1 : 1 ≤ b i := by linarith
  have hBRange : s.InRange i (B' i) :=
    remaining_in_range hn hL₂ hH hi hsc ((le_max_right _ _).trans hBi)
  have hscales : ∀ j ≤ i, s.InRange j (b j) := fun j hj => (hsc.2.2.2 j (hj.trans hi)).1
  have hCompat : X.IsCompatible K.grid i := hadm.compatible
  have hSide : ∀ j < i, t j = L * t (j + 1) ∧ w j = L * w (j + 1) :=
    rectChain_sides φ L t w i (hg ▸ hCompat)
  have hSides := sides_of_margin hL hd hSide hBB (by linarith : 0 ≤ b i) hbB hPper hm
  obtain ⟨hQ₁, hratio⟩ := LocFar.strengthRatio hn hL₂ (s := s) rfl hH hi hscales
  have hstrength (j : ℕ) (hj : j ≤ i) : 1 ≤ b j := by
    have hγ : 0 ≤ stiffGamma n L := by
      unfold stiffGamma
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ L by omega)))) (by positivity)
    have hₕ : 2 ≤ s.h j := by
      change 2 ≤ H + stiffGamma n L * (N - j : ℕ)
      exact hH.trans (le_add_of_nonneg_right (by positivity))
    linarith [(hscales j hj).1, hₕ]
  have hsteps j (hj : j < i) : (K.grid j).IsRegular Agrid ∧ b j ≤ Q * b (j + 1) := by
    exact ⟨by rw [hg]; exact hGrid, hratio j hj⟩
  have hav := (hin.1 i hi).2 X hadm
  obtain ⟨hM₁, hMle, _, hu', hu, _, hshort⟩ :=
    hcut (b i) (((le_max_right _ _).trans hbRS).trans hb') s i rfl hbr
  have hbR' : bR ≤ b i := ((le_max_left _ _).trans hbRS).trans hb'
  obtain ⟨_, _, huLow, _, _, hδ, _⟩ := hrough (L := L) s i (b i) hs hbR'
  have huinv : (s.u i)⁻¹ ≤ 2 * b i := by
    apply (inv_le_iff_one_le_mul₀ hu).mpr
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < 2 * b i)).mp huLow
  let r := ⌈3 * (s.M i : ℝ) * σ ^ 3⌉₊
  have hbT' : bT ≤ b i := ((le_max_left _ _).trans hbTS).trans hb'
  obtain ⟨hσ, hpatch, hfit, hRad, hR, hload, hMb, hrb⟩ :=
    htrunc (b i) hbT' σ hσl hσu (s.M i) hMle
  have hload' : 3 * (s.M i : ℝ) * σ ^ 3 ≤ Real.log (b i) ^ 20 := by
    refine hload.trans (pow_le_pow_right₀ ?_ (by decide))
    have h : 1 ≤ Real.log (b i) := (hrough (L := L) s i (b i) hs hbR').1
    exact h
  have hloadr (P : Finset (X.Grp i)) (hP : ((X.per i).load (s.M i) P : ℝ) ≤ σ ^ 3) :
      3 * (s.M i * (X.per i).load (s.M i) P) ≤ r := by
    have h := (mul_le_mul_of_nonneg_left hP (show 0 ≤ 3 * (s.M i : ℝ) by positivity)).trans
      (Nat.le_ceil (3 * (s.M i : ℝ) * σ ^ 3))
    rw [mul_assoc] at h
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact h
  by_cases hiz : i = 0
  · subst i
    have hz := score_zero hn K X β b hβ hin.2.2.2.1 hσ p
    intro z hlen hzUnit
    have he : U = spinActionMain K 0 σ (b 0) laplaceForm := by simp [U, hin.2.1]
    rw [he]
    obtain ⟨hm, hn⟩ := hz z hlen hzUnit
    exact ⟨hm, hn.trans (ENNReal.ofReal_le_ofReal (by positivity))⟩
  let T := X.per i
  let μ := X.locMarginal (n := n) K.grid b β i
  let U₀ := X.locAction (n := n) K.grid b β i
  let τ := 1 + Real.log (B' i)
  let sig := min σ τ
  have hlog : Real.log (b i) / 2 ≤ τ := by
    have H := Real.log_le_log (by positivity : 0 < b i) hbB
    rw [Real.log_mul (by norm_num) (by linarith : B' i ≠ 0)] at H
    linarith [Real.log_nonneg (show 1 ≤ B' i by linarith),
      Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]
  have hτ : 1 ≤ τ := by dsimp [τ]; linarith [Real.log_nonneg (show 1 ≤ B' i by linarith)]
  have hs' : Real.log (b i) / 2 ≤ sig := le_min (by linarith) hlog
  have hs₁ : 1 ≤ sig := le_min hσ hτ
  have hbN' : bN ≤ b i := ((le_max_left _ _).trans hbNS).trans hb'
  have near := near s β b B' Y i t w hβ (fun j hj => hstrength j hj.le)
    hSide hs hscales hbN' hrem hBRange hSides (Or.inr hav)
  have hsideB : b i ≤ min (t i : ℝ) (w i : ℝ) := by
    have hpow : b i ≤ b i ^ (DN + 2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hb1 (show 1 ≤ DN + 2 by omega)
    exact le_min (hpow.trans hSides.2.2.1) (hpow.trans hSides.2.2.2)
  let side := min (t i : ℝ) (w i : ℝ)
  have hLong : T.Long side :=
    Periods.long_square (t i) (w i) side (min_le_left _ _) (min_le_right _ _)
  have hμ : IsProbabilityMeasure μ := ((LocHistoryMarginals.proof n hn K.grid Agrid b β i X
    hCompat (fun j hj => ⟨(hsteps j hj).1, zero_lt_one.trans_le (hstrength j hj.le)⟩)).2
      ⟨i, Nat.lt_succ_self _⟩).2.2.1
  let _ : IsProbabilityMeasure μ := hμ
  intro word hlen hword
  rcases word with _ | ⟨⟨x, O⟩, word⟩
  · simp at hlen
  have hwNil : word = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  subst word
  let S := ({x} : Finset (X.Grp i))
  obtain ⟨J, hJF, good, hgood, hpr, hpoint⟩ :=
    near S (by simpa [S] using hb1)
  obtain ⟨Vw, hJ, _, hagree, _⟩ := hJF (Nat.pos_of_ne_zero hiz)
  have hbreg := (hin.1 i hi).1 i le_rfl
  have hfold (q : Config (X.Grp i) n) : spinActionFold T U q =
      spinActionFold T (spinActionMain K i σ (b i) (κ i)) q +
        clippedSmooth T J (s.M i) (s.u i) (σ ^ 3) q := by
    simp only [U, hiz, ite_false, spinActionFold, Finset.sum_add_distrib]
    exact congrArg (_ + ·) (fold_rough T (Y i) J Vw hbreg hJ hagree hLong
      (hβ₄.trans hsideB) (hpatch.trans hsideB) hfit q)
  obtain ⟨hUm, hUd⟩ := act K.grid X b β i hCompat hβ hstrength hsteps i le_rfl
    [(x, O)] rfl hword
  have hgeom₀ : 0 ≤ K.geom.c₀ := by linarith [hgeom.pos.1, hgeom.pos.2.1]
  obtain ⟨hm, hbad, hgood'⟩ := point T K i (κ i) hform hcoeff hgeom₀ hroot J
    (s.M i) r (b i) (s.u i) (s.δ i) σ (Real.log (b i) ^ 14) (Real.log (b i) ^ 20)
    hJ hb1 hσ hu hu' huinv hδ hMb hrb hloadr hRad hR hload hload' U₀ x O hword hUm
    (fun q => (hUd q).1.of_le (by simp)) (fun q => by simpa using (hUd q).2)
  have hfold' : spinActionFold (X.per i) U = fun q =>
      spinActionFold T (spinActionMain K i σ (b i) (κ i)) q +
        clippedSmooth T J (s.M i) (s.u i) (σ ^ 3) q := funext hfold
  let w₁ : LocWord (X.Grp i) n := [(x, O)]
  change StronglyMeasurable (locWordDeriv w₁ (fun q => U₀ q - spinActionFold (X.per i) U q)) ∧
    eLpNorm (locWordDeriv w₁ (fun q => U₀ q - spinActionFold (X.per i) U q))
      (p : ℝ≥0∞) μ ≤ _
  rw [hfold']
  refine ⟨hm, ?_⟩
  refine moment p hp hm hgood hb1 hs₁ hτ hs' hlog ?_ ?_ hpr
  · intro q hq
    have hch e (he : (T.graphDist x e.1 : ℝ) ≤ Real.log (b i) ^ 20) :
        ‖T.diff q e‖ < s.u i :=
      ((hpoint q hq).1 e ⟨x, by simp [S], (min_le_left _ _).trans he⟩).trans_lt
        (by linarith)
    have hxS : ∀ a ∈ ([(x, O)] : LocWord (X.Grp i) n), a.1 ∈ S := by simp [S]
    have hNear := (hpoint q hq).2 [(x, O)] le_rfl
      (show (1 : ℕ) ≤ 7 by decide) hword hxS true
    simp only [hiz, ite_false] at hNear
    have he₉ := exp_compare hs₁ (min_le_right σ τ) hcG.le (min_le_right c cN)
      (k := 9) (by decide)
    have he₃ := exp_compare hs₁ (min_le_left σ τ) hcG.le (min_le_left c cN)
      (k := 3) (by decide)
    have hb₅ : 1 ≤ b i ^ 5 := one_le_pow₀ hb1
    have htail : C * (b i ^ 5 * Real.exp (-c * σ ^ 3)) ≤
        C * (b i ^ 5 * Real.exp (-cG * sig ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₃ (by positivity)) hC.le
    have hnear' : CN * Real.exp (-cN * τ ^ 9) ≤ CN * (b i ^ 5 * Real.exp (-cG * sig ^ 3)) := by
      refine mul_le_mul_of_nonneg_left (he₉.trans ?_) hCN.le
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hb₅ (Real.exp_pos (-cG * sig ^ 3)).le
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, add_mul]
    exact (hgood' q hch).trans ((add_le_add hNear htail).trans (add_le_add hnear' le_rfl))
  · intro q _
    simpa only [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] using hbad q

theorem SpinRoughAction.proof : SpinRoughAction.Stmt :=
  rough_action LocDerivativeNear.proof

end SigmaModel


