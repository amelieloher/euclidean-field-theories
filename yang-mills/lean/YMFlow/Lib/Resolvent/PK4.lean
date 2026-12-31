module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Resolvent.PK3

/-!
# YMFlow.Lib.Resolvent.PK4

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compositions.Cut`
- `YMFlow.M3.Proofs.Compositions.Extend`
- `YMFlow.M3.Proofs.Compositions.Closure`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow

/-- **`χf` has the bounds `DBound`.** -/
theorem dbound_chi_mul {e C R : ℝ} {Cq : ℕ → ℝ} {f : (Dir → ℝ) → ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C)
    (hCq : ∀ q, 0 ≤ Cq q) (hf : ContDiff ℝ ∞ f) (hb : EBound e C R Cq f) {A : ℕ → ℝ} (hA0 : ∀ i, 0 ≤ A i)
    (hA : ∀ i v, ‖iteratedFDeriv ℝ i chi v‖ ≤ A i * YMFlow.Lib.Series.Wt v ^ ((0 : ℝ) - i)) :
    DBound e C R (chiK A Cq e C) (fun v => chi v * f v) := by
  refine ⟨contDiff_chi.mul hf, fun q v => ?_⟩
  have hK : 0 ≤ chiK A Cq e C q := Finset.sum_nonneg fun i _ => by
    have := hA0 i; have := hCq (q - i); positivity
  by_cases hv : ‖v‖ < 2
  · have h0 : (fun v => chi v * f v) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [chi_eventually_zero hv] with w hw
      rw [hw, zero_mul]
    rw [iteratedFDeriv_eventually_zero h0, norm_zero]
    exact mul_nonneg (mul_nonneg hK (YMFlow.Lib.Series.Wt_rpow_pos _ _).le) (Real.rpow_pos_of_pos (YMFlow.Lib.Series.LRw_pos hR v) C).le
  replace hv := not_lt.mp hv
  have hE : 1 ≤ enorm4 v := by linarith [YMFlow.Lib.Poly.norm_le_enorm4 v]
  have hL : (Real.log R + Real.log (2 + enorm4 v)) ^ C ≤ 2 ^ C * YMFlow.Lib.Series.LRw R v ^ C := by
    rw [← Real.mul_rpow (by norm_num) (YMFlow.Lib.Series.LRw_pos hR v).le]
    exact Real.rpow_le_rpow (by linarith [one_le_logw hR v]) (logw_le_LRw hR v) hC
  have := YMFlow.Lib.Taylor.leibniz_weight (m := 0) (e := e) (L := YMFlow.Lib.Series.LRw R v ^ C) contDiff_chi hf v (fun i => hA i v)
    (B := fun p => Cq p * 2 ^ |e - p| * 2 ^ C) (fun p => by
      refine (hb p v hE).trans ?_
      have h1 := enorm4_rpow_le (by linarith : 1 ≤ ‖v‖) (e - p)
      calc Cq p * enorm4 v ^ (e - p) * (Real.log R + Real.log (2 + enorm4 v)) ^ C
          ≤ Cq p * (2 ^ |e - p| * YMFlow.Lib.Series.Wt v ^ (e - p)) * (2 ^ C * YMFlow.Lib.Series.LRw R v ^ C) := by
            have := hCq p
            have := Real.rpow_pos_of_pos (YMFlow.Lib.Series.LRw_pos hR v) C
            have := YMFlow.Lib.Series.Wt_rpow_pos (e - p) v
            have := Real.rpow_nonneg (by linarith [one_le_logw hR v] :
              0 ≤ Real.log R + Real.log (2 + enorm4 v)) C
            gcongr
        _ = Cq p * 2 ^ |e - p| * 2 ^ C * YMFlow.Lib.Series.Wt v ^ (e - p) * YMFlow.Lib.Series.LRw R v ^ C := by ring) q
  simpa only [zero_add, chiK] using this

/-- **The sum of bumps is smooth, with the bounds `DBound`.** -/
theorem dsum_dbound {R C M0 : ℝ} (e : ℝ) (hR : 2 ≤ R) (hC : 0 ≤ C) (hM0 : 0 ≤ M0) (c₀ : Dir → ℝ)
    (E : Pt ℤ → ℝ) (hE0 : ∀ k, 3 ≤ ‖c₀ - ptR k‖ → E k = 0)
    (hEb : ∀ k, |E k| ≤ M0 * (1 + Real.log R) ^ C) :
    DBound e C R (fun q => M0 * 2 ^ C * phiK q * 6 ^ |e - q|) (dsum c₀ E) := by
  set M := M0 * (1 + Real.log R) ^ C
  have hlR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hM : 0 ≤ M := mul_nonneg hM0 (Real.rpow_nonneg (by linarith) C)
  have hEb' : ∀ k, |E k| ≤ M * Real.exp 3 * Real.exp (-(1 * ‖c₀ - (1 : ℝ) • ptR k‖)) := by
    intro k
    rw [one_smul, one_mul, mul_assoc, ← Real.exp_add]
    by_cases hk : 3 ≤ ‖c₀ - ptR k‖
    · rw [hE0 k hk, abs_zero]
      exact mul_nonneg hM (Real.exp_nonneg _)
    · refine (hEb k).trans (le_mul_of_one_le_right hM ?_)
      exact Real.one_le_exp (by linarith)
  obtain ⟨K4, hK4⟩ := YMFlow.Lib.Graphs.count4 (c := 1) (r := 1) one_pos one_pos
  have hf : ∀ k, ContDiff ℝ ∞ (fun v => E k * phiB (v - (c₀ - ptR k))) := fun k =>
    contDiff_const.mul (contDiff_phi.comp (contDiff_id.sub contDiff_const))
  have hT := YMFlow.Lib.Taylor.tsum_contDiff hf fun q _ => ⟨fun k => (M * Real.exp 3 * Real.exp (-(1 * ‖c₀ - (1 : ℝ) • ptR k‖)))
    * phiK q, ((hK4 c₀).1.mul_left _).mul_right _, fun k w _ => by
      rw [iteratedFDeriv_phi_term, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hEb' k) (phiK_spec q _) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hM (Real.exp_nonneg _)) (Real.exp_nonneg _))⟩
  refine ⟨hT.1, fun q v => ?_⟩
  have hL : M ≤ M0 * 2 ^ C * YMFlow.Lib.Series.LRw R v ^ C := by
    have := one_add_log_le_LRw hR v
    calc M = M0 * (1 + Real.log R) ^ C := rfl
      _ ≤ M0 * (2 * YMFlow.Lib.Series.LRw R v) ^ C := by gcongr
      _ = M0 * 2 ^ C * YMFlow.Lib.Series.LRw R v ^ C := by rw [Real.mul_rpow (by norm_num) (YMFlow.Lib.Series.LRw_pos hR v).le]; ring
  have hRHS : 0 ≤ M0 * 2 ^ C * phiK q * 6 ^ |e - q| * YMFlow.Lib.Series.Wt v ^ (e - q) * YMFlow.Lib.Series.LRw R v ^ C := by
    have := phiK_nonneg q
    have := YMFlow.Lib.Series.Wt_rpow_pos (e - q) v
    have := Real.rpow_pos_of_pos (YMFlow.Lib.Series.LRw_pos hR v) C
    positivity
  have hdef : iteratedFDeriv ℝ q (dsum c₀ E) v =
      ∑' k, E k • iteratedFDeriv ℝ q (fun v => phiB v) (v - (c₀ - ptR k)) := by
    rw [show dsum c₀ E = fun v => ∑' k, E k * phiB (v - (c₀ - ptR k)) from rfl, hT.2 q v]
    exact tsum_congr fun k => iteratedFDeriv_phi_term _ _ q v
  rw [hdef]
  by_cases h : ∃ k₀, ‖v - (c₀ - ptR k₀)‖ ≤ 1 / 3
  · obtain ⟨k₀, hk₀⟩ := h
    rw [tsum_eq_single k₀ fun k hk => by
      rw [iteratedFDeriv_phi_zero, smul_zero]
      have h1 := one_le_norm_ptR_sub hk
      have h2 := norm_sub_le (v - (c₀ - ptR k)) (v - (c₀ - ptR k₀))
      rw [show v - (c₀ - ptR k) - (v - (c₀ - ptR k₀)) = ptR k - ptR k₀ by abel] at h2
      linarith]
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hE : E k₀ = 0
    · rw [hE, abs_zero, zero_mul]; exact hRHS
    have h3 : ‖c₀ - ptR k₀‖ < 3 := by by_contra h3; exact hE (hE0 k₀ (not_lt.mp h3))
    have hv : ‖v‖ ≤ 10 / 3 := by
      have := norm_le_insert' v (c₀ - ptR k₀)
      linarith
    have h6 := one_le_six_mul_rpow (YMFlow.Lib.Series.one_le_Wt v) (by simp only [YMFlow.Lib.Series.Wt]; linarith) (e - q)
    calc |E k₀| * ‖iteratedFDeriv ℝ q (fun v => phiB v) (v - (c₀ - ptR k₀))‖ ≤ M * phiK q :=
          mul_le_mul ((hEb k₀)) (phiK_spec q _) (norm_nonneg _) hM
      _ ≤ (M0 * 2 ^ C * YMFlow.Lib.Series.LRw R v ^ C) * phiK q * (6 ^ |e - q| * YMFlow.Lib.Series.Wt v ^ (e - q)) := by
          rw [← mul_one (M * phiK q)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hL (phiK_nonneg q)) h6 zero_le_one
            (mul_nonneg (by have := Real.rpow_pos_of_pos (YMFlow.Lib.Series.LRw_pos hR v) C; positivity) (phiK_nonneg q))
      _ = _ := by ring
  · push Not at h
    rw [tsum_congr (g := fun _ => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin q => Dir → ℝ) ℝ)) fun k => by
      rw [iteratedFDeriv_phi_zero (by linarith [h k]), smul_zero], tsum_zero, norm_zero]
    exact hRHS

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

/-- **The extension has the bounds `DBound`.** -/
theorem ext_dbound (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ₀ κ' : JSpace) (F : TKer N κ₀.Ty κ'.Ty) (j : ℕ)
    {e C C0 R : ℝ} {Cq : ℕ → ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hCq : ∀ q, 0 ≤ Cq q)
    {fn : (Dir → ℝ) → ℝ} (hfn : ContDiff ℝ ∞ fn) (hfb : EBound e C R Cq fn) (s' : κ₀.Ty) (r : κ'.Ty)
    (γ β : LieIdx N)
    (hnear : ∀ s'' : κ'.Ty, enorm4 ((κ₀.sites b).pos s' - (κ'.sites b).pos s'') ≤ 1 →
      |YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F j s' s'' γ β| ≤ C0 * (1 + Real.log R) ^ C)
    (hfar : ∀ s'' : κ'.Ty, κ'.typ b s'' = κ'.typ b r →
      1 ≤ enorm4 ((κ₀.sites b).pos s' - (κ'.sites b).pos s'') →
      YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F j s' s'' γ β = fn ((κ₀.sites b).pos s' - (κ'.sites b).pos s''))
    {A : ℕ → ℝ} (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i v, ‖iteratedFDeriv ℝ i chi v‖ ≤ A i * YMFlow.Lib.Series.Wt v ^ ((0 : ℝ) - i)) :
    DBound e C R (extK A Cq e C C0) (ext X b κ₀ κ' F j fn s' r γ β) := by
  set c₀ := (κ₀.sites b).pos s' - (κ'.sites b).pos r
  set E : Pt ℤ → ℝ := fun k => YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F j s' ((κ'.sites b).shift k r) γ β -
      chi (c₀ - ptR k) * fn (c₀ - ptR k)
  have hpos : ∀ k, (κ₀.sites b).pos s' - (κ'.sites b).pos ((κ'.sites b).shift k r) = c₀ - ptR k :=
    pos_sub_shift κ₀ κ' hb s' r
  have htyp : ∀ k, κ'.typ b ((κ'.sites b).shift k r) = κ'.typ b r := fun k => typ_shift κ' k r
  have hlR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hP : 1 ≤ (1 + Real.log R) ^ C := Real.one_le_rpow (by linarith) hC
  have hE0 : ∀ k, 3 ≤ ‖c₀ - ptR k‖ → E k = 0 := by
    intro k hk
    have h1 : 1 ≤ enorm4 (c₀ - ptR k) := by linarith [YMFlow.Lib.Poly.norm_le_enorm4 (c₀ - ptR k)]
    simp only [E]
    rw [hfar _ (htyp k) (by rw [hpos]; exact h1), hpos, chi, psi_eq_zero hk]
    ring
  have hEb : ∀ k, |E k| ≤ (C0 + Cq 0 * 6 ^ |e| * 7 ^ C) * (1 + Real.log R) ^ C := by
    intro k
    have hK0 : 0 ≤ Cq 0 * 6 ^ |e| * 7 ^ C * (1 + Real.log R) ^ C := by have := hCq 0; positivity
    by_cases h1 : enorm4 (c₀ - ptR k) ≤ 1
    · have h2 : ‖c₀ - ptR k‖ ≤ 2 := by linarith [YMFlow.Lib.Poly.norm_le_enorm4 (c₀ - ptR k)]
      have hc : chi (c₀ - ptR k) = 0 := by
        simp only [chi]
        rw [psiB.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h2)]; ring
      simp only [E]
      rw [hc, zero_mul, sub_zero]
      have := hnear _ (by rw [hpos]; exact h1)
      nlinarith
    · replace h1 := (not_le.mp h1).le
      by_cases h3 : 3 ≤ ‖c₀ - ptR k‖
      · rw [hE0 k h3, abs_zero]
        exact mul_nonneg (by have := hCq 0; positivity) (zero_le_one.trans hP)
      replace h3 := (not_le.mp h3).le
      have h6 : enorm4 (c₀ - ptR k) ≤ 6 := by linarith [YMFlow.Lib.Poly.enorm4_le (c₀ - ptR k)]
      have hEq : E k = psiB (c₀ - ptR k) * fn (c₀ - ptR k) := by
        simp only [E, chi]
        rw [hfar _ (htyp k) (by rw [hpos]; exact h1), hpos]
        ring
      have hfv := hfb 0 (c₀ - ptR k) h1
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, CharP.cast_eq_zero, sub_zero] at hfv
      have hL := log_two_add_enorm4_le h6 R hR
      have hL' : (Real.log R + Real.log (2 + enorm4 (c₀ - ptR k))) ^ C ≤ 7 ^ C * (1 + Real.log R) ^ C := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith [one_le_logw hR (c₀ - ptR k)]) hL hC
      have he := rpow_six_le h1 h6 e
      rw [hEq, abs_mul]
      calc |psiB (c₀ - ptR k)| * |fn (c₀ - ptR k)| ≤ 1 * (Cq 0 * 6 ^ |e| * (7 ^ C * (1 + Real.log R) ^ C)) := by
            refine mul_le_mul (abs_psi_le _) (hfv.trans ?_) (abs_nonneg _) zero_le_one
            exact mul_le_mul (mul_le_mul_of_nonneg_left he (hCq 0)) hL'
              (Real.rpow_nonneg (by linarith [one_le_logw hR (c₀ - ptR k)]) C) (by have := hCq 0; positivity)
        _ ≤ _ := by nlinarith
  have h1 := dbound_chi_mul hR hC hCq hfn hfb hA0 hA
  have h2 := dsum_dbound e hR hC (by have := hCq 0; positivity) c₀ E hE0 hEb
  refine ⟨h1.1.add h2.1, fun q v => ?_⟩
  have e1 : ext X b κ₀ κ' F j fn s' r γ β = (fun v => chi v * fn v) + dsum c₀ E := rfl
  rw [e1, iteratedFDeriv_add_apply (h1.1.contDiffAt.of_le (by exact_mod_cast le_top))
    (h2.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add (h1.2 q v) (h2.2 q v)
  simp only [extK]
  linarith

/-- **The extensions of a family of the class.** -/
theorem extG_spec (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ₀ κ' : JSpace) (a : ℤ) (F : ℝ → TKer N κ₀.Ty κ'.Ty)
    {C : ℝ} {Cq : ℕ → ℝ} {Fn : ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → (Bool × Pt ℤ × Option Dir) →
      LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hC : 1 ≤ C) (hCq : ∀ q, 0 ≤ Cq q)
    (hd : CData X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) a F C Cq Fn)
    {A : ℕ → ℝ} (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i v, ‖iteratedFDeriv ℝ i chi v‖ ≤ A i * YMFlow.Lib.Series.Wt v ^ ((0 : ℝ) - i))
    {R : ℝ} (hR : 2 ≤ R) :
    (∀ (k : Fin 3) s' r γ β, DBound ((a : ℝ) - 4 + 2 * (k : ℕ)) C R
      (extK A Cq ((a : ℝ) - 4 + 2 * (k : ℕ)) C C) (extG X b κ₀ κ' F Fn R k s' r γ β)) ∧
    ∀ (k : Fin 3) s' s'' r, κ'.typ b s'' = κ'.typ b r → ∀ γ β,
      YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) (F R) k s' s'' γ β =
        extG X b κ₀ κ' F Fn R k s' r γ β ((κ₀.sites b).pos s' - (κ'.sites b).pos s'') := by
  refine ⟨fun k s' r γ β => ?_, fun k s' s'' r h γ β => (ext_lattice X hb κ₀ κ' (F R) k _ s' h γ β).symm⟩
  obtain ⟨h1, h2, h3⟩ := hd R hR k
  refine ext_dbound X hb κ₀ κ' (F R) k hR (by linarith) (by linarith) hCq (h3 _ _ γ β).1
    (fun q v hv => (h3 _ _ γ β).2 q v hv) s' r γ β (fun s'' hs => h1 s' s'' γ β hs) (fun s'' hs hv => ?_)
    hA0 hA
  have := h2 s' s'' γ β hv
  simp only [YMFlow.Lib.Taylor.fc, YMFlow.Lib.Taylor.tcM_Scaling]
  rw [this, hs]

end YMFlow.Lib.Resolvent
