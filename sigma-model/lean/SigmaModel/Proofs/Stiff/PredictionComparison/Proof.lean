module

public import SigmaModel.Statements.Stiff.Grids
import SigmaModel.Proofs.Stiff.PredictionComparison.Equation
import SigmaModel.Proofs.Stiff.PredictionComparison.Estimate
import SigmaModel.Proofs.Pred.Supremum.Proof
import SigmaModel.Proofs.Pred.Forms.Proof
import SigmaModel.Proofs.Pred.Divergence.Proof
import SigmaModel.Proofs.Pred.Prediction.ColumnEquations
import SigmaModel.Proofs.Pred.Prediction.RowProduct
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # GridPredictionComparison, P2:L2897–2933
The difference of the column of `C₁` and the column of `Cbar` moved to the actual lower-left
corner of the block solves one equation with the precision of the cut partition and the
homogeneous reference kernel (`difference_solves`): the change of the interval lengths is a
site source (`source_bound`) and the change of the kernel is the divergence of an edge source
(`edge_source`). The pointwise estimate `CutSupremum` then gives the comparison. -/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.PredSup
open SigmaModel.GridPredictionComparison

/-- The column of the regular partition, translated to the corner of the block `Y`, decays in
block units from that corner. -/
private theorem GridPredictionComparison.moved_column {g gbar : Grid} (hbar : gbar.Legal)
    (hLe : gbar.L = g.L) (hrem : gbar.remainder = 0) (hL : 0 < g.L) {a B : ℝ} {Y : Lattice}
    {pb : Lattice → ℝ}
    (hpb : ∀ y, |pb y| ≤ B * Real.exp (-a * stepNorm (gbar.liftIndex y - Y))) (y : Lattice) :
    |pb (y - shiftOf g Y)| ≤ B * Real.exp (-a * stepNorm
      (fun j => (y j - blockStart g Y j) / (g.L : ℤ))) := by
  have e : gbar.liftIndex (y - shiftOf g Y) - Y =
      fun j => (y j - blockStart g Y j) / (g.L : ℤ) := by
    funext j
    have hL' : (g.L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
    change gbar.liftAxis ((y - shiftOf g Y) j) - Y j = _
    rw [liftAxis_regular gbar hbar hrem, hLe]
    have e' : (y - shiftOf g Y) j = (y j - blockStart g Y j) + g.L * Y j := by
      rw [shiftOf, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
    rw [e', Int.add_mul_ediv_left _ _ hL', add_sub_cancel_right]
  rw [← e]
  exact hpb _

/-- A matrix which decays in block units is absolutely bounded. -/
private theorem GridPredictionComparison.scaled_abs_bound {C : Lattice → Lattice → ℝ}
    {a B L : ℝ} (ha : 0 < a) (hB : 0 < B) (hL : 0 < L)
    (hC : ∀ p q, |C p q| ≤ B * L ^ 2 * Real.exp (-a * stepNorm (p - q) / L)) :
    ObsFold.AbsBound C := by
  refine SigmaModel.Pred.Prediction.abs_bound_exp (a := a / L) (B := B * L ^ 2)
    (by positivity) (by positivity) fun p q => ?_
  rw [show -(a / L) * stepNorm (p - q) = -a * stepNorm (p - q) / L by ring]
  exact hC p q

theorem GridPredictionComparison.proof : GridPredictionComparison.Stmt := by
  intro φ hφ c B a h hc hB ha hh
  obtain ⟨cf, Bf, hcf, hBf, hforms⟩ := CutForms.proof φ hφ c B h hc hB hh
  have hrf : 0 < min (h / 2) 1 := lt_min (by positivity) one_pos
  obtain ⟨as, Cs, has, hCs, hsup⟩ :=
    CutSupremum.proof φ hφ cf Bf (min (h / 2) 1) hcf hBf hrf
  obtain ⟨Ls, hLs, hsup⟩ := hsup 1 1 one_pos one_pos
  obtain ⟨rate, hrate⟩ : ∃ rate, rate = min as (min (a / 32) 1) := ⟨_, rfl⟩
  have hr0 : 0 < rate := hrate ▸ lt_min has (lt_min (by positivity) one_pos)
  have hr1 : rate ≤ as := hrate ▸ min_le_left _ _
  have hr2 : rate ≤ a / 32 := hrate ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : rate ≤ 1 := hrate ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rate, hr0, ?_⟩
  intro cK α A E hcK hcKh hα hαr hA hE
  have hαc : α < cK / 8 := hαr.trans_le (min_le_left _ _)
  have hαrate : α ≤ rate := (hαr.trans_le (min_le_right _ _)).le
  obtain ⟨Cd, hCd, hdiv⟩ := CutDivergence.proof cK hcK
  obtain ⟨F, hF, hsrc⟩ := source_bound hφ ha hB
  obtain ⟨L₁, hL₁, hforms⟩ := hforms cK (cK / 16) α A E 1 (by positivity) (by linarith)
    hcKh hα hαc hA hE.le one_pos
  obtain ⟨S, hS, hsum⟩ := lattice_sum (b := a / 32) (by positivity)
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (8 * a / cK)
  obtain ⟨V, hVdef⟩ : ∃ V, V = Cd * A * (1 + E) * B * Real.exp (2 * a) *
      (2 * ∑' x : Lattice, Real.exp (-(cK / 8) * stepNorm x)) * Real.exp 1 := ⟨_, rfl⟩
  have hV : 0 ≤ V := by
    have : 0 ≤ ∑' x : Lattice, Real.exp (-(cK / 8) * stepNorm x) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [hVdef]
    positivity
  refine ⟨Cs * ((F + V * Real.exp (4 + a)) * (Real.sqrt (2 * S) + 1)) * Real.exp 2,
    by positivity, max (max Ls L₁) (max 80 L₂), by omega, ?_⟩
  intro g gbar hg hbar hLe hrem hLg K κ hκ hK hKsum hstrip C₁ Cbar hC₁ hCbar hP₁ hPbar
    hbound x Y
  dsimp only
  have hL80 : 80 ≤ g.L := by omega
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  -- the matrices
  obtain ⟨Kbar, hKbar⟩ : ∃ Kbar, Kbar = planeFold g.fine (convKer κ) := ⟨_, rfl⟩
  obtain ⟨Kp, hKp⟩ : ∃ Kp, Kp = liftedK g.fine κ K := ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, hrefplane, _, _, _, _, _, hKrow, hbarsymm, hbarsum⟩ :=
    hforms g hg (by omega) κ K hκ hK hKsum hstrip
  rw [← hKp] at hKrow
  rw [← hKbar] at hbarsymm hbarsum hstrip
  have hzero : StripBound g.L α A E cK Kbar (planeFold g.fine (convKer κ)) := by
    intro p q
    rw [← hKbar, sub_self, abs_zero]
    have := SigmaModel.CutDiv.stripWeight_nonneg (L := g.L) (α := α) hE.le p
    positivity
  obtain ⟨_, _, _, _, hprec, _⟩ :=
    hforms g hg (by omega) κ Kbar hκ hbarsymm hbarsum hzero
  have hK0 : liftedK g.fine κ Kbar = convKer κ := by
    have h0 : shortestLift g.fine (Kbar - planeFold g.fine (convKer κ)) = 0 := by
      funext p q
      simp [shortestLift, hKbar]
    rw [liftedK, h0, add_zero]
  rw [hK0] at hprec
  -- the edge matrix
  have hsub : (K - Kbar).transpose = K - Kbar := by
    rw [Matrix.transpose_sub, hK, hbarsymm]
  have hsubsum : ∀ p, ∑ q, (K - Kbar) p q = 0 := by
    intro p
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hKsum, hbarsum, sub_self]
  have hsubstrip : StripBound g.L α A E cK (K - Kbar) 0 := by
    intro p q
    simpa only [Matrix.sub_apply, Matrix.zero_apply, sub_zero] using hstrip p q
  obtain ⟨J, hJ, hJb, _, _, hJs⟩ :=
    hdiv α A E hα hαc hA.le hE.le g hg (K - Kbar) hsub hsubsum hsubstrip
  have hDJ : DivergenceForm (Kp - convKer κ) J := by
    have e : Kp - convKer κ = shortestLift g.fine (K - Kbar) := by
      simp only [hKp, liftedK, hKbar, add_sub_cancel_left]
    rwa [e]
  have hJr := edge_row_exp (J := J) (a := cK / 4) (M := Cd * A * (1 + E) / g.L)
    (by positivity) (by positivity) fun e f => by
      refine (hJb e f).trans_eq ?_
      congr 2
      ring
  -- the two columns
  have hC₁a := GridPredictionComparison.scaled_abs_bound (C := C₁) ha hB hL0 fun p q =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound p q)
  have hCba := GridPredictionComparison.scaled_abs_bound (C := Cbar) ha hB hL0 fun p q =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound p q)
  obtain ⟨N, hN⟩ := row_exp (K := convKer κ) (a := h / 2) (by positivity) hκ.2.2.1
  obtain ⟨p₁, hp₁def⟩ : ∃ p : Lattice → ℝ, p = fun y => g.liftP φ C₁ y Y := ⟨_, rfl⟩
  obtain ⟨pb, hpbdef⟩ : ∃ p : Lattice → ℝ, p = fun y => gbar.liftP φ Cbar y Y := ⟨_, rfl⟩
  rw [← hKp] at hC₁
  have hsol₁ := SigmaModel.Pred.Prediction.column_solves g hφ Kp C₁ hC₁ hC₁a ⟨Bf, hKrow⟩ Y
  have hsolb := SigmaModel.Pred.Prediction.column_solves gbar hφ (convKer κ) Cbar hCbar hCba
    ⟨N, hN⟩ Y
  have hdecay (t : ℝ) (ht : 0 ≤ t) : B * Real.exp (-a * t) ≤ B := by
    refine mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.2 ?_)
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg ha.le ht)
  have hp₁B (y : Lattice) : |p₁ y| ≤ B := by
    rw [hp₁def]
    exact ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
      (hP₁ y Y 0)).trans (hdecay _ (Nat.cast_nonneg _))
  have hpbB (y : Lattice) : |pb y| ≤ B := by
    rw [hpbdef]
    exact ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
      (hPbar y Y 0)).trans (hdecay _ (Nat.cast_nonneg _))
  have hgrad (e : Edge) :
      |grad p₁ e| ≤ B / g.L * Real.exp (-a * stepNorm (g.liftIndex e.1 - Y)) := by
    have h := (le_add_of_nonneg_left (abs_nonneg _)).trans (hP₁ e.1 Y e.2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0, mul_comm, hp₁def]
    exact h
  have hsolve := difference_solves hφ hg hbar hL80 hLe κ Kp J p₁ pb Y (B := B)
    (fun y => (hKrow y).1) hN hDJ hJr (hp₁def ▸ hsol₁) (hpbdef ▸ hsolb) hp₁B hpbB
  -- the column of the regular partition seen from the corner of the block
  have hv := GridPredictionComparison.moved_column (g := g) (gbar := gbar) hbar hLe hrem
    (by omega) (a := a) (B := B) (Y := Y) (pb := pb) fun y => by
      rw [hpbdef]
      exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
        (hPbar y Y 0)
  -- the two sources and the estimate
  have hfb := hsrc g gbar hg hbar hLe hrem hL80 α hα.le (by linarith) (by linarith) Y _ hv
  have hrate8 : a / g.L ≤ cK / 8 := by
    have h1 : 8 * a / cK ≤ g.L := by
      refine hL₂.le.trans ?_
      exact_mod_cast (show L₂ ≤ g.L by omega)
    rw [div_le_iff₀ hcK] at h1
    rw [div_le_iff₀ hL0]
    linarith
  have hw (e : Edge) : |(-action J (grad p₁)) e| ≤ V / (g.L : ℝ) ^ 2 *
      Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) *
      Real.exp (-(a / 2) * stepNorm (g.liftIndex e.1 - Y)) := by
    rw [Pi.neg_apply, abs_neg, hVdef]
    exact edge_source hg ha hB.le hα.le (by linarith) (by linarith) hcK hCd.le hA.le hE.le
      hrate8 J hJs p₁ Y hgrad e
  have hzeroDiv : DivergenceForm (convKer κ - convKer κ) 0 := by
    intro f' h' _ _
    simp
  have hest := weighted_estimate hg ha hr0 hr2 hr1 hr3 hCs.le hS.le hF.le hV
    (Real.exp_pos _).le Y (hsum g.L (by omega)) _ _ _
    (fun z H a' f₂ fSup v₂ vSup hH ha' haa hf₂ hfS hv₂ hvS hfd hvd =>
      (hsup g hg (by omega) κ (convKer κ) 0 hrefplane hprec hzeroDiv
        (fun e f' => by
          rw [Pi.zero_apply, Pi.zero_apply, abs_zero]
          positivity)
        _ _ _ hsolve z H a' f₂ fSup v₂ vSup hH ha' haa hf₂ hfS hv₂ hvS hfd hvd).1)
    hfb hw x
  have hal : alignedPrediction g gbar φ Cbar x Y = pb (x - shiftOf g Y) := by
    have e : x - blockStart g Y + g.L • Y = x - shiftOf g Y := by
      rw [shiftOf]
      abel
    rw [alignedPrediction, e, hpbdef]
  have hp : g.liftP φ C₁ x Y = p₁ x := by rw [hp₁def]
  rw [hal, hp]
  refine hest.trans_eq ?_
  rw [Real.exp_sub, neg_mul rate, Real.exp_neg (rate * _)]
  ring

end SigmaModel
