module

public import SigmaModel.Proofs.Cost.TraceLow.Finish
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.Cost.TraceLow.HistorySetup
public import SigmaModel.Proofs.Cost.TraceLow.Translation
public import SigmaModel.Proofs.Cost.TraceGeometry.ScaleChoice
public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import Mathlib.Tactic.ClearExcept

/-!
# CostTraceLowMoment

The before-interpolation part of the trace theorem, L5107–L5134.
Choose the regular setup and the auxiliary history orders, select the cutoff
using L5109–L5113, and bound the strip and the interior by successive projections.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open CostTraceLow FormCalc

private theorem inv_scale {b : ℝ} (hb : 1 ≤ b) (p : ℝ) :
    b ^ (-(p + 1)) = b ^ (-p) * b⁻¹ := by
  rw [show -(p + 1) = -p + -1 by ring, Real.rpow_add (zero_lt_one.trans_le hb),
    Real.rpow_neg_one]

private theorem scale_ratio {b ℓ p : ℝ} (hb : 1 ≤ b) (hℓ : 0 < ℓ) :
    (ℓ * b ^ (-(p + 1))) / (ℓ * b ^ (-p)) = b⁻¹ := by
  rw [inv_scale hb, ← mul_assoc, mul_comm (ℓ * b ^ (-p)), mul_div_cancel_right₀ _ (by positivity)]

theorem CostTraceLowMoment.proof_of (hSetup : RegularSetupExists.Stmt)
    (hLength : CostPathLength.Stmt) (hLoss : CostPathLoss.Stmt) : CostTraceLowMoment.Stmt := by
  have hSub := CostSub.proof
  intro n hn
  obtain ⟨φ, hφ⟩ := exists_bump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ := hSetup n hn φ hφ
  obtain ⟨Ll, hLl, len⟩ := hLength n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lr, hLr, loss⟩ := hLoss n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Ls (max Ll Lr), by omega, ?_⟩
  intro L hL hdy
  have hL2 : 2 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  obtain ⟨K, A, σ, κ, Cfree, O, eps, hA, hRules, P, hP, setup⟩ :=
    setup L (by omega) hdy
  obtain ⟨D, _, setup⟩ := setup P le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D le_rfl
  obtain ⟨Hl, hHl, len⟩ := len L (by omega) hdy K A σ (by linarith) hRules
    κ Cfree O eps P D M₀ hP hM₀
  obtain ⟨Hr, hHr, loss⟩ := loss L (by omega) hdy K A σ (by linarith) hRules
    κ Cfree O eps P D M₀ hP hM₀
  refine ⟨max Hs (max Hl Hr), by linarith [le_max_left Hs (max Hl Hr)], ?_⟩
  intro H hH p p₀ m hp hp₀ hm hmp
  have hHsH : Hs ≤ H := (le_max_left _ _).trans hH
  have hHlH : Hl ≤ H := (le_max_left Hl Hr).trans ((le_max_right _ _).trans hH)
  have hHrH : Hr ≤ H := (le_max_right Hl Hr).trans ((le_max_right _ _).trans hH)
  have hH2 : 2 ≤ H := hHs.trans hHsH
  obtain ⟨Cl, Pl, hCl, hPl, len⟩ := len H hHlH m hm
  obtain ⟨Cr, Pr, hCr, hPr, loss⟩ := loss H hHrH p p₀ hp hp₀ m hm hmp
  let Pper := max 5 (max Pl Pr)
  have hPer : 0 < Pper := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨Bl, hBl, len⟩ := len Pper ((le_max_left Pl Pr).trans (le_max_right _ _))
  obtain ⟨D₀, Br, hD₀, hBr, loss⟩ :=
    loss Pper ((le_max_right Pl Pr).trans (le_max_right _ _))
  let D' := max D₀ 3
  let D₁ := p₀ + D' + 11
  obtain ⟨Cs, Bs, hCs, hBs, scales⟩ := CostTraceScaleChoice.proof n L hn hL2 hdy H p₀
    Pper D' D₁ hH2 hp₀ hPer (hD₀.trans (le_max_left _ _)) (by dsimp [D₁]; linarith)
  obtain ⟨Ba, hBa, history⟩ := history_from_margin hn hL2 φ A P D M₀ H Pper hA hM₀.le
    hH2 (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  obtain ⟨Bg, hBg, logs⟩ := log_ratio_eventually
  let C := max 24 (max Cs (max Cl Cr))
  let C' := C + (planes n).card * C ^ 2
  let Cf := C' + (1 + C') * (3 + 12 * C')
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hCC' : C ≤ C' := le_add_of_nonneg_right (by positivity)
  have hC' : 0 ≤ C' := hC.trans hCC'
  have hCf : C ≤ Cf := hCC'.trans (le_add_of_nonneg_right (by positivity))
  have hCsC : Cs ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hClC : Cl ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCrC : Cr ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Bmin := max Bs (max Bl (max Br (max Ba Bg)))
  refine ⟨Cf, Bmin, hC.trans hCf, hBs.le.trans (le_max_left _ _), ?_⟩
  intro β hβ j hj B hB hmin past R _ hR hd a
  have hβ0 : 0 < β := by linarith
  have hmins : Bs ≤ B j ∧ Bl ≤ B j ∧ Br ≤ B j ∧ Ba ≤ B j ∧ Bg ≤ B j := by
    simpa only [Bmin, max_le_iff] using hmin
  have hBj : 1 < B j := hBs.trans_le hmins.1
  let ℓ := L ^ j
  let h := (L : ℝ) ^ j * B j ^ (-p₀)
  let r := (L : ℝ) ^ j * B j ^ (-(p₀ + 1))
  let e := B j ^ (-(1 / 3 : ℝ))
  let k := ⌊Real.log ((L : ℝ) ^ j * B j ^ (-D₁)) / Real.log L⌋₊
  have hℓ : 0 < ℓ := pow_pos (by omega) _
  have hℓR : ℓ ≤ R := Nat.le_of_dvd (NeZero.pos R) hd
  have hh : 0 < h := by dsimp [h]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have he : 0 < e := Real.rpow_pos_of_pos (zero_lt_one.trans hBj) _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hBj.le (by norm_num)
  have hlog := logs (B j) hmins.2.2.2.2
  apply traceBound_translate hn β (B j) h m (Cf * e) a
  have hscale := scales β hβ j hj B hB hmins.1
  change (if k = 0 then β / B j ≤ 1 + Cs * Real.log (B j) / B j
      else k < j ∧ (j - k : ℕ) ≤ Cs * Real.log (B j) ∧
        B j ≤ B k ∧ B k - B j ≤ Cs * Real.log (B j) ∧
        B k ^ Pper ≤ (L : ℝ) ^ (j - k) ∧
        (L : ℝ) ^ k * B k ^ D' ≤ r ∧ r ≤ (L : ℝ) ^ j) at hscale
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at hscale
    apply small_scale TraceRatioBounds.proof hn hℓ hβ0 (zero_lt_one.trans hBj) hh
      (by linarith) (hC.trans hCf) _ 0
    rw [mul_div_assoc] at hscale
    exact hscale.trans (add_le_add le_rfl
      (mul_le_mul (hCsC.trans hCf) hlog
        (div_nonneg (Real.log_nonneg hBj.le) (zero_lt_one.trans hBj).le)
        (hC.trans hCf)))
  · rw [ite_eq_right hk] at hscale
    obtain ⟨hkj, _, hBk, hdiff, hmargin, hradius, hrℓ⟩ := hscale
    have hBk0 : 0 < B k := (zero_lt_one.trans hBj).trans_le hBk
    have hBk1 : 1 ≤ B k := hBj.le.trans hBk
    have hratio : B k / B j ≤ 1 + C * e := by
      have hd' : (B k - B j) / B j ≤ Cs * e := by
        refine (div_le_div_of_nonneg_right hdiff (zero_lt_one.trans hBj).le).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hlog hCs
      rw [sub_div, div_self (zero_lt_one.trans hBj).ne'] at hd'
      linarith [mul_le_mul_of_nonneg_right hCsC he.le]
    have he' : B k ^ (-(1 / 3 : ℝ)) ≤ e := Real.rpow_le_rpow_of_nonpos
      (zero_lt_one.trans hBj) hBk (by norm_num)
    have hv : 0 < L ^ k := pow_pos (by omega) _
    have hvℓ : L ^ k ∣ ℓ := pow_dvd_pow _ hkj.le
    have hvR : L ^ k ∣ R := hvℓ.trans hd
    have hv₃ : (L : ℝ) ^ k * B k ^ (3 : ℝ) ≤ r :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBk1
        (le_max_right D₀ 3)) (by positivity)).trans hradius
    have hv₃' : ((L ^ k : ℕ) : ℝ) * B k ^ 3 ≤ ℓ := by
      change ((L ^ k : ℕ) : ℝ) * B k ^ 3 ≤ ((L ^ j : ℕ) : ℝ)
      rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (B k) 3]
      simpa only [Nat.cast_ofNat] using hv₃.trans hrℓ
    obtain ⟨hSQ, hSat, hStripSat, hInside, hStrip⟩ :=
      strip_geometry hR hv hvℓ hd hBk1 hv₃'
    let S := square (((⌈2 * B k⌉₊ * L ^ k : ℕ) : ZMod R),
      ((⌈2 * B k⌉₊ * L ^ k : ℕ) : ZMod R)) (ℓ - 2 * (⌈2 * B k⌉₊ * L ^ k))
    let Q := square (0 : Site R R) ℓ
    let t := traceSides R L
    let hSides : ∀ i, NeZero (t i) := traceSides_neZero R L
    let N := gridTop n L H β
    let s : StepScales n := ⟨L, H, P, D, N⟩
    obtain ⟨b, B', Y, hs⟩ := setup H hHsH β hβ
    have hB' (i : ℕ) (hi : i ≤ j) : B' i = B i :=
      isRemaining_unique hn (hs.strength i (hi.trans hj)).2.1 (hB i hi)
    have hmargin' : LocMarginAt L N k j R R (B' k) Pper := by
      rw [hB' k hkj.le]
      exact ⟨hkj, hj, hd, hd, hmargin⟩
    have hBa' : Ba ≤ B' k := by rw [hB' k hkj.le]; exact hmins.2.2.2.1.trans hBk
    obtain ⟨J, hkJ, hJj, hadm⟩ := history β hβ B' b
      (fun i hi => ⟨(hs.strength i hi).2.1, (hs.strength i hi).2.2⟩) k j R hR hBa' hmargin'
    have hadm' : (rectChain t t).IsAdmitted K.grid s A J := by
      rw [hs.grid]
      exact hadm
    have hRegular := Tools.chainSetup hn hL2 (s := s) rfl hH2 hadm'.le
      (fun i hi => (hs.strength i (hi.trans hadm'.le)).1) hadm'.compatible
      (fun i _ => by rw [hs.grid]; exact hRules.1)
    have hBl' : Bl ≤ B' k := by rw [hB' k hkj.le]; exact hmins.2.1.trans hBk
    have hBr' : Br ≤ B' j := by rw [hB' j le_rfl]; exact hmins.2.2.1
    have hPast' : IsCostPast n L β p₀ p B' j := by
      intro i hi
      rw [hB' i hi.le]
      exact past i hi
    have hLen := len β b B' Y hs J t k hBl' hadm' hR hkJ
      ⟨j, hJj, hmargin'⟩ j 0 hkj.le hd S hSQ hSat
    have hRadius' : (L : ℝ) ^ k * B' k ^ D₀ ≤ r := by
      rw [hB' k hkj.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBk1
        (le_max_left _ _)) (by positivity)).trans hradius
    have hLoss' := loss β b B' Y hs J t k j hkj hBr' hadm' hR hkJ
      ⟨j, hJj, hmargin'⟩ hmargin' hPast' 0 r hRadius' hrℓ S
      (by
        change S ⊆ square ((0 : Site R R) +
          (((⌈(L : ℝ) ^ k * B' k⌉₊ : ℕ) : ZMod R),
            ((⌈(L : ℝ) ^ k * B' k⌉₊ : ℕ) : ZMod R)))
            (L ^ j - 2 * ⌈(L : ℝ) ^ k * B' k⌉₊)
        simpa only [hB' k hkj.le, Nat.cast_pow, zero_add, ℓ, S] using hInside) hSat
    clear * - hSub hLen hLoss' hSQ hSat hStripSat hStrip hBk0 hBk hBk1 hBj hB' hratio he'
      hC hClC hCrC hRegular hadm' hPast' hR hd hkj hβ0 hL2 hℓ hℓR hh hr he he1
      hm hmp hp₀ hv₃ hn Q S t hSides K b B' B ℓ k j L R β r h e C Cl Cr J m p p₀ Ag n
    have hPath : PathEstimates (n := n) (J := J) (ℓ := ℓ) (k := k) t K.grid b B'
        β r m Cl Cr S := by
      constructor
      · simpa only [ℓ, Nat.cast_pow] using hLen
      · intro q hq
        have hpq : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        unfold hatArray discarded
        simpa only [ℓ, Nat.cast_pow] using hLoss' q.1 q.2 hpq
    have hrh : r / h ≤ e := by
      rw [show r / h = (B j)⁻¹ from
        scale_ratio (b := B j) (ℓ := (L : ℝ) ^ j) (p := p₀) hBj.le (by positivity)]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hBj.le (by norm_num)
    have hrh' : r ≤ h := (div_le_one hh).mp (hrh.trans he1)
    have hchildRadius : (L : ℝ) ^ k * B' k ^ (-p₀) ≤ r := by
      rw [hB' k hkj.le]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hBk1 (by linarith)) (by positivity)).trans hv₃
    have hpow : (B k)⁻¹ ≤ e := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hBj) hBk
        (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hBj.le (by norm_num))
    have hStrip' : ((Q \ S).card : ℝ) ≤ 12 * (ℓ : ℝ) ^ 2 * e ^ 2 := by
      refine hStrip.trans ?_
      rw [div_eq_mul_inv, ← inv_pow]
      gcongr
    have hBpositive : 0 < B' k := by rwa [hB' k hkj.le]
    have hError : B' k ^ (-(1 / 3 : ℝ)) ≤ e := by rwa [hB' k hkj.le]
    have hRatio' : B' k / B j ≤ 1 + C * e := by rwa [hB' k hkj.le]
    obtain ⟨hInsideM, hStripM⟩ := subdivision_data (n := n) (R := R)
      hSub TraceRatioBounds.proof hn hL2 hR hkj hd
      hβ0 hrh' hm.le hmp.le (le_max_left 24 _) B'
      hBpositive hPast' hchildRadius S hSQ hSat hStripSat hStrip'
    have hData := data_of_path (n := n) (J := J) (ℓ := ℓ) (k := k) (t := t)
      hn K.grid b B' hβ0 hBpositive hC hClC hCrC hError S hSQ hPath hInsideM hStripM
    exact interior_bound (n := n) (J := J) (ℓ := ℓ) (t := t)
      BoxCost.proof K.grid b Ag hn hRegular.steps hadm'.compatible hβ0
      (zero_lt_one.trans hBj) hBpositive hh hr he he1 hC hm.le
      hrh hRatio' hℓ hℓR S hSQ _ _ hData

end SigmaModel
