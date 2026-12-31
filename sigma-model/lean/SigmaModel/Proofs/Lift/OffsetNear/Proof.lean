module

public import SigmaModel.Proofs.Lift.OffsetNear.Scales
public import SigmaModel.Proofs.Lift.OffsetNear.HistoryMoment
public import SigmaModel.Proofs.Lift.OffsetNear.Count

/-! LiftOffsetNear, e.lift.offset near part, L4096–L4104.
Recover the small moments by weighted integration by parts and count the near offsets. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

open Classical LiftOffsetNear

private theorem near_sum_power (b a : ℝ) (hb : 0 < b) (d h : ℕ) :
    4 * (5 : ℝ) ^ (2 * h) * (b ^ d) ^ (2 * h + 2) *
      b ^ (-(a + (↑(d * (2 * h + 2)) : ℝ))) =
        4 * (5 : ℝ) ^ (2 * h) * b ^ (-a) := by
  rw [mul_assoc (4 * (5 : ℝ) ^ (2 * h)), ← pow_mul,
    ← Real.rpow_natCast b (d * (2 * h + 2)), ← Real.rpow_add hb]
  congr 2
  ring

/-- Growth of the differentiated defects and smoothness of the lift suffice for the near sum. -/
theorem LiftOffsetNear.proof_of (hGrowth : LiftErrorGrowth.Stmt) (hSmooth : LiftOneSmooth.Stmt) :
    LiftOffsetNear.Stmt := by
  classical
  intro n hn φ A F L instL hL hdy K C_L σpoly d c C hRules hc hcC
    P Dlog H M₀ hP hH hM Dcut hcut hFar p a h hp ha hh
  let Q := 4 + 2 * stiffGamma n L
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [SpinPredictionBounds.gamma_pos hn hL]
  obtain ⟨CA, hCA, hAct⟩ := LocActionDerivative.proof n hn A Q hQ 1 (by norm_num)
  choose e he using hGrowth n hn L hL φ A F σpoly C_L d c C Q hc hcC hQ
  let N := 1 + ∑ r ∈ Finset.range (h + 2), e r
  let E : ℝ := (N + 2 : ℕ)
  let q := 2 * p
  let a' := a + (↑((Dcut + 3) * (2 * h + 2)) : ℝ)
  let T := q * a' + E * (q - 1)
  let M := lossExponent E T h + 1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have ha' : 0 < a' := by dsimp [a']; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨M, by dsimp [M]; linarith [lossExponent_nonneg hE hT h], ?_⟩
  intro Jorder Cjet Cerror hCerror
  choose Kr br hKr hbr hGrow using fun r => he r Jorder Cjet
  obtain ⟨KS, bS, hKS, hbS, hS⟩ :=
    hSmooth n hn L hL φ A F σpoly C_L d c C Q hc hcC hQ 0
      |>.choose_spec Jorder Cjet
  let W : ℝ := 4 * 5 ^ (2 * h)
  refine ⟨W, 2, by dsimp [W]; positivity, by norm_num, ?_⟩
  intro Pper hPper
  let u := 2 + Cerror + 4 * CA + bS + ∑ r ∈ Finset.range (h + 2), (Kr r + br r)
  have hbr' (r : ℕ) : 0 < br r := (Real.exp_pos 1).trans (hbr r)
  have hsum : 0 ≤ ∑ r ∈ Finset.range (h + 2), (Kr r + br r) :=
    Finset.sum_nonneg fun r _ => by linarith [hKr r, hbr' r]
  have hbs : 0 < bS := (Real.exp_pos 1).trans hbS
  have hu : 2 ≤ u := by dsimp [u]; linarith
  have huC : Cerror ≤ u := by dsimp [u]; linarith
  have huA : 4 * CA ≤ u := by dsimp [u]; linarith
  have huS : bS ≤ u := by dsimp [u]; linarith
  have hus (r : ℕ) (hr : r ≤ h + 1) : Kr r ≤ u ∧ br r ≤ u := by
    have hm := Finset.single_le_sum (f := fun r => Kr r + br r)
      (fun j _ => by linarith [hKr j, hbr' j]) (Finset.mem_range.mpr (by omega : r < h + 2))
    dsimp [u]
    constructor <;> linarith [hKr r, hbr' r]
  obtain ⟨B₀, hB₀, hTh⟩ := near_history_threshold hn hL hRules.2.1 hM hPper u
  refine ⟨B₀, hB₀, ?_⟩
  intro s β b B Y κ Cfree J m₀ t w instt instw hform hκ hfree hist hB
  let X := rectChain t w
  have hsc := hist.1
  have hcomp := hist.2.1.compatible
  obtain ⟨_, hstrength, hratio⟩ := LocFreeMoment.chordStrengthBounds hn hL hsc hH hist.2.1.le
  have hgrid (k : ℕ) : (K.grid k).IsRegular A := by rw [hRules.2.1]; exact hRules.1
  have hratio' (k : ℕ) (hk : k < J) :
      b k ≤ Q * b (k + 1) ∧ b (k + 1) ≤ Q * b k := by
    have h := hratio k hk
    refine ⟨h.1, h.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by linarith [hstrength k hk.le])
    dsimp [Q]
    linarith [SpinPredictionBounds.gamma_pos hn hL]
  have hr (k : ℕ) (hk : k < J) : (K.grid k).IsRegular A ∧ 0 < b k :=
    ⟨hgrid k, zero_lt_one.trans_le (hstrength k hk.le)⟩
  dsimp only
  intro i hi D hmatch hlocal horder hupper hspec hsmall
  obtain ⟨hbi, hlong⟩ := hTh hist hB i hi.le
  have hb : 2 ≤ b i := hu.trans hbi
  have hb₁ : 1 ≤ b i := by linarith
  have hb' : 0 < b i := by linarith
  have hperiod : LiftPatchPeriod D X i := by
    have hDgrid : D.grid = K.grid i := by rw [LiftStepData.grid, hmatch.1, hmatch.2.1]
    exact ⟨hDgrid.symm ▸ hcomp i i.isLt, by rw [hmatch.2.2.1]; exact hlong⟩
  have hU : LiftSmoothKernel (D.kernel X i) :=
    (hS D (by rw [hmatch.2.2.1]; exact huS.trans hbi) horder hlocal hupper hspec
      (by rw [hmatch.2.2.1, hmatch.2.2.2.1]; exact (hratio' i i.isLt).1)
      (by rw [hmatch.2.2.1, hmatch.2.2.2.1]; exact (hratio' i i.isLt).2) X i hperiod).1
  let _ : DecidableEq (X.Grp (i.val + 1)) := Classical.decEq _
  have hbound (α : LiftLabel (X.Grp (i.val + 1)) n)
      (l : List (LiftLabel (X.Grp (i.val + 1)) n)) (hl : l.length ≤ h + 1) (x V) :
      |liftAlongWord (D.kernel X i) l (X.liftError K.grid b β i (D.kernel X i)
        (Pi.single α 1)) x V| ≤ b i ^ (N + 1) := by
    have he' : e l.length ≤ N := by
      have h := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : l.length < h + 2))
      dsimp [N]
      omega
    have hgr := hGrow l.length K β b κ Cfree J X hRules.2.1 hcomp hsc.2.2.1
      hstrength hratio' i i.isLt D hmatch hlocal horder hupper hspec
      ((hus l.length hl).2.trans hbi) hperiod α l rfl x V
    calc
      _ ≤ Kr l.length * b i ^ e l.length := hgr
      _ ≤ b i * b i ^ N := mul_le_mul ((hus _ hl).1.trans hbi)
        (pow_le_pow_right₀ hb₁ he') (by positivity) hb'.le
      _ = b i ^ (N + 1) := (pow_succ' _ _).symm
  have hscore (α : LiftLabel (X.Grp (i.val + 1)) n) V :
      |liftBasisDeriv α (X.locAction K.grid b β (i.val + 1)) V| ≤ b i ^ (N + 1) := by
    have hs := (hAct K.grid X b β J hcomp hsc.2.2.1 hstrength
      (fun k hk => ⟨hgrid k, (hratio k hk).1⟩) (i.val + 1) (by omega)
      [(α.1, Bg.planeGenerator α.2)] rfl (plane_word_unit α)).2 V |>.2
    calc
      _ ≤ CA * b (i.val + 1) := by simpa [liftBasisDeriv] using hs
      _ ≤ CA * (4 * b i) := mul_le_mul_of_nonneg_left (hratio i i.isLt).2 hCA.le
      _ ≤ b i ^ 2 := by rw [pow_two, ← mul_assoc, mul_comm CA 4]; gcongr; exact huA.trans hbi
      _ ≤ _ := pow_le_pow_right₀ hb₁ (by dsimp [N]; omega)
  have hbound' (α : LiftLabel (X.Grp (i.val + 1)) n)
      (l : List (LiftLabel (X.Grp (i.val + 1)) n)) (hl : l.length ≤ h + 1) (x V) :
      |liftAlongWord (D.kernel X i) l (X.liftError K.grid b β i (D.kernel X i)
        (Pi.single α 1)) x V| ≤ b i ^ E := by
    rw [show E = ((N + 2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact (hbound α l hl x V).trans (pow_le_pow_right₀ hb₁ (by omega))
  have hdiv (α : LiftLabel (X.Grp (i.val + 1)) n) x V :
      |X.liftError K.grid b β i (D.kernel X i) (Pi.single α 1) x V| +
        |liftBasisDeriv α (X.locAction K.grid b β (i.val + 1)) V| ≤ b i ^ E := by
    have h₀ := hbound α [] (by simp) x V
    rw [liftAlongWord] at h₀
    rw [show E = ((N + 2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    calc
      _ ≤ 2 * b i ^ (N + 1) := by linarith [hscore α V]
      _ ≤ b i * b i ^ (N + 1) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := (pow_succ' _ _).symm
  have hsmall' (α : LiftLabel (X.Grp (i.val + 1)) n) :
      eLpNorm (fun z : X.LocHistory J n => X.liftError K.grid b β i (D.kernel X i)
        (Pi.single α 1) (z i.castSucc) (z i.succ))
        (ENNReal.ofReal q) (X.locHistoryLaw K.grid b β J) ≤
          ENNReal.ofReal ((b i) ^ (-lossExponent E T h)) := by
    have hs : eLpNorm (fun z : X.LocHistory J n => X.liftError K.grid b β i (D.kernel X i)
        (Pi.single α 1) (z i.castSucc) (z i.succ))
        (ENNReal.ofReal q) (X.locHistoryLaw K.grid b β J) ≤
          ENNReal.ofReal (Cerror * (b i) ^ (-M)) := by
      convert (hsmall α).2 using 2
      funext z
      congr 2
      exact Subsingleton.elim _ _
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ b i * (b i) ^ (-M) :=
        mul_le_mul_of_nonneg_right (huC.trans hbi) (by positivity)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one (b i)]
        rw [← Real.rpow_add hb']
        congr 1
        dsimp [M]
        ring
  intro τ
  refine (near_norm_bound X K.grid b β i (D.kernel X i) τ h q
    (b i ^ (Dcut + 3)) (b i ^ (-a')) (one_le_pow₀ hb₁) (by positivity) ?_).trans ?_
  · intro Y z _
    let l := (List.ofFn (fun j => (Y + z j, τ))).reverse
    have hl : l.length = h := by simp [l]
    exact history_word_moment hn X K.grid A b β i hcomp hr (D.kernel X i) hU
      h E q a' hb hE hq hbound' hdiv (Y, τ) (hsmall' (Y, τ)) l hl
  · apply ENNReal.ofReal_le_ofReal
    exact (near_sum_power (b i) a hb' (Dcut + 3) h).le

end SigmaModel
