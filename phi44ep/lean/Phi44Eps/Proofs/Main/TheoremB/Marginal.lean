module

public import Phi44Eps.Proofs.S8.BlockSpin.Rates
public import Phi44Eps.Proofs.S8.Profile.Weights
public import Phi44Eps.Defs.S7.WeakRegion
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Length.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Profile.Moments
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S8.Profile.Kernel

/-! The two-point marginal of the fourth cumulant (paper, lines 2648–2653). -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.TheoremB

open Present BlockSpin Comparison

variable {ε : ℝ} {g : ℝ≥0∞} {lam r : ℝ}

/-- Indicator of the difference of the two specified sites. -/
@[expose] noncomputable def test (x : Site) (z : Fin 4 → Site) : ℝ≥0∞ :=
  if z 1 - z 0 = x then 1 else 0

private theorem shift_test (x : Site) : Shift (test x) := by
  intro z a
  simp [test, add_sub_add_right_eq_sub]

/-- Sum over the configurations of four sites with the first two sites fixed. -/
@[expose] noncomputable def marginal (w : (Fin 4 → Site) → ℝ) (x : Site) : ℝ≥0∞ :=
  ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1) * test x z.1

private theorem marginal_move {w : (Fin 4 → Site) → ℝ} (hw : Shift w) (x : Site) (i : Fin 4) :
    ∑' z : Pin i, ENNReal.ofReal (w z.1) * test x z.1 = marginal w x := by
  exact tsum_pinMove (F := fun z => ENNReal.ofReal (w z) * test x z) (fun z c => by dsimp only; rw [hw, shift_test]) i 0

/-- The two unfixed points of the marginal are summed out. -/
private def marginalEquiv (x : Site) : Site × Site ≃ {z : Pin (0 : Fin 4) // z.1 1 - z.1 0 = x} where
  toFun p := ⟨⟨![0, x, p.1, p.2], rfl⟩, by simp⟩
  invFun z := (z.1.1 2, z.1.1 3)
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact z.1.2.symm
    · have h := z.2
      rw [z.1.2, sub_zero] at h
      exact h.symm
    · rfl
    · rfl

theorem marginal_eq (w : (Fin 4 → Site) → ℝ) (x : Site) :
    marginal w x = ∑' p : Site × Site, ENNReal.ofReal (w ![0, x, p.1, p.2]) := by
  calc
    marginal w x = ∑' z : {z : Pin (0 : Fin 4) // z.1 1 - z.1 0 = x}, ENNReal.ofReal (w z.1.1) := by
      let S : Set (Pin (0 : Fin 4)) := {z | z.1 1 - z.1 0 = x}
      have he := _root_.tsum_subtype S (fun z => ENNReal.ofReal (w z.1))
      refine (tsum_congr ?_).trans he.symm
      intro z
      by_cases h : z.1 1 - z.1 0 = x <;> simp [test, h, S]
    _ = _ := (marginalEquiv x).tsum_eq _ |>.symm

/-- The fourth cumulant marginal in real units. -/
@[expose] noncomputable def psi (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (x : Site) (r : ℝ) : ℝ :=
  (marginal (quartic ε g lam r) x).toReal

private theorem psi_eq_pinned (hp : IsFlowParam ε g lam) (hr : 0 < r) (x : Site) :
    psi ε g lam x r = ∑' z : PinnedFamily Site 4, quartic ε g lam r z.1 * (test x z.1).toReal := by
  have he := tsum_pinned (m := 4) (by norm_num) (fun z => ENNReal.ofReal (quartic ε g lam r z) * test x z)
  change _ = marginal (quartic ε g lam r) x at he
  rw [psi, ← he, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun z => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (quartic_nonneg hp hr _)]
  · intro z
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    by_cases h : z.1 1 - z.1 0 = x <;> simp [test, h]

theorem psi_nonneg (x : Site) : 0 ≤ psi ε g lam x r := ENNReal.toReal_nonneg

private theorem weighted_test_jump {q : Site → ℝ} {D : ℝ} (hr : 0 < r)
    (hq : ∀ v, 0 ≤ q v) (hdec : ∀ v, q v * wt r 4 v ≤ D)
    (x : Site) (z : Fin 4 → Site) (l : Fin 4) (hl : l = 0 ∨ l = 1) :
    ∑' v : Site, ENNReal.ofReal (q v) * test x (Function.update z l (z l + v)) ≤
      ENNReal.ofReal (D / wt r 4 x * wt r 4 (z 1 - z 0)) := by
  have hbound (v : Site) (hv : x = (z 1 - z 0) + v ∨ x = (z 1 - z 0) + -v) :
      q v ≤ D / wt r 4 x * wt r 4 (z 1 - z 0) := by
    have h := wt_add hr 4 (z 1 - z 0) v
    have h' := wt_add hr 4 (z 1 - z 0) (-v)
    rw [wt_neg] at h'
    have hx : wt r 4 x ≤ wt r 4 (z 1 - z 0) * wt r 4 v := by
      rcases hv with hv | hv
      · rwa [hv]
      · rwa [hv]
    rw [div_mul_eq_mul_div, le_div_iff₀ (wt_pos hr 4 x)]
    calc q v * wt r 4 x ≤ q v * (wt r 4 (z 1 - z 0) * wt r 4 v) := mul_le_mul_of_nonneg_left hx (hq v)
      _ = q v * wt r 4 v * wt r 4 (z 1 - z 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdec v) (wt_pos hr 4 _).le
  rcases hl with rfl | rfl
  · have he (v : Site) : test x (Function.update z 0 (z 0 + v)) = if v = z 1 - z 0 - x then 1 else 0 := by
      simp only [test, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide), Function.update_self]
      congr 1
      apply propext
      constructor
      · intro h
        rw [← h]
        abel
      · intro h
        rw [h]
        abel
    simp only [he]
    rw [tsum_eq_single (z 1 - z 0 - x) (fun b hb => by simp [hb]), ite_eq_left rfl, mul_one]
    exact ENNReal.ofReal_le_ofReal (hbound _ (Or.inr (by abel)))
  · have he (v : Site) : test x (Function.update z 1 (z 1 + v)) = if v = x - (z 1 - z 0) then 1 else 0 := by
      simp only [test, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide), Function.update_self]
      congr 1
      apply propext
      constructor
      · intro h
        rw [← h]
        abel
      · intro h
        rw [h]
        abel
    simp only [he]
    rw [tsum_eq_single (x - (z 1 - z 0)) (fun b hb => by simp [hb]), ite_eq_left rfl, mul_one]
    exact ENNReal.ofReal_le_ofReal (hbound _ (Or.inl (by abel)))

private theorem marginal_jump_fixed {q : Site → ℝ} {w : (Fin 4 → Site) → ℝ}
    (hq : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hw : ∀ z, 0 ≤ w z)
    (l : Fin 4) (hl₀ : l ≠ 0) (hl₁ : l ≠ 1) (x : Site) :
    marginal (jumpShape q l w) x ≤ marginal w x := by
  have h1 : ∑' v, ENNReal.ofReal (q v) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hq hq1.summable, hq1.tsum_eq, ENNReal.ofReal_one]
  refine (tsum_jump_le hq hw (test x) (Ne.symm hl₀)).trans ?_
  refine ENNReal.tsum_le_tsum fun z => ?_
  have he (v : Site) : test x (Function.update z.1 l (z.1 l + v)) = test x z.1 := by
    simp only [test, Function.update_of_ne (Ne.symm hl₀), Function.update_of_ne (Ne.symm hl₁)]
  simp only [he, mul_right_comm _ _ (test x z.1), ENNReal.tsum_mul_left, h1, mul_one, le_refl]

private theorem marginal_jump_moving {q : Site → ℝ} {w : (Fin 4 → Site) → ℝ} {D M : ℝ}
    (hr : 0 < r) (hq : ∀ v, 0 ≤ q v) (hD : 0 ≤ D) (hdec : ∀ v, q v * wt r 4 v ≤ D)
    (hw : ∀ z, 0 ≤ w z) (hs : Shift w)
    (hmass : ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0)) ≤ ENNReal.ofReal M)
    (l : Fin 4) (hl : l = 0 ∨ l = 1) (x : Site) :
    marginal (jumpShape q l w) x ≤ ENNReal.ofReal (D / wt r 4 x * M) := by
  obtain ⟨i, hi⟩ := exists_ne l
  rw [← marginal_move (shift_jumpShape hs l) x i]
  refine (tsum_jump_le hq hw (test x) hi).trans ?_
  have h1 : 0 ≤ D / wt r 4 x := div_nonneg hD (wt_pos hr 4 x).le
  have hshift : Shift (fun z : Fin 4 → Site => ENNReal.ofReal (w z) * ENNReal.ofReal (wt r 4 (z 1 - z 0))) := by
    intro z c
    dsimp only
    rw [hs, add_sub_add_right_eq_sub]
  calc
    _ ≤ ∑' z : Pin i, ENNReal.ofReal (w z.1) * ENNReal.ofReal (D / wt r 4 x * wt r 4 (z.1 1 - z.1 0)) := by
      refine ENNReal.tsum_le_tsum fun z => ?_
      simp only [mul_assoc, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (weighted_test_jump hr hq hdec x z.1 l hl)
    _ = ENNReal.ofReal (D / wt r 4 x) * ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0)) := by
      rw [← tsum_pinMove hshift i 0, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [ENNReal.ofReal_mul h1]
      ring
    _ ≤ ENNReal.ofReal (D / wt r 4 x * M) := by
      rw [ENNReal.ofReal_mul h1]
      exact mul_le_mul' le_rfl hmass

private theorem tsum_marginal (w : (Fin 4 → Site) → ℝ) (hw : ∀ z, 0 ≤ w z) (x : Site) :
    ∑' z : PinnedFamily Site 4, ENNReal.ofReal (w z.1 * (test x z.1).toReal) = marginal w x := by
  have h (z : Fin 4 → Site) : test x z ≠ ⊤ := by
    by_cases h : z 1 - z 0 = x <;> simp [test, h]
  simp only [ENNReal.ofReal_mul (hw _), ENNReal.ofReal_toReal (h _)]
  exact tsum_pinned (by norm_num) fun z => ENNReal.ofReal (w z) * test x z

/-- The right hand side of the flow equation for the marginal, bounding the
jumps of the two fixed labels by the weighted mass of the full cumulant. -/
theorem psi_deriv (hp : IsFlowParam ε g lam) (hr : 0 < r) (hχ : cutSusceptibility ε g lam r < ⊤)
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hdec : ∀ v, jumpWeight ε g lam r v * wt r 4 v ≤ D)
    (hmass : ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (quartic ε g lam r z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0)) ≤ ENNReal.ofReal M)
    (x : Site) : ∃ d, HasDerivAt (psi ε g lam x) (r⁻¹ * d) r ∧
      d ≤ alphaExp ε * runningMass ε g lam r * (2 * psi ε g lam x r + 2 * (D / wt r 4 x * M)) := by
  obtain ⟨c, hc, hl⟩ := NormFlow.cumulant_lipFamily hp hr hχ (n := 2) (by norm_num)
  have hF (z : PinnedFamily Site 4) : |(test x z.1).toReal| ≤ 1 * NormFlow.expSize c z := by
    have h1 : 1 ≤ NormFlow.expSize c z := Real.one_le_exp (mul_nonneg hc.le (NormFlow.familyNorm_nonneg _))
    rw [abs_of_nonneg ENNReal.toReal_nonneg, one_mul]
    refine le_trans ?_ h1
    by_cases h : z.1 1 - z.1 0 = x <;> simp [test, h]
  have hd (z : PinnedFamily Site 4) : HasDerivAt (fun t => quartic ε g lam t z.1)
      (r⁻¹ * insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) z.1) r :=
    flowEquationLength ε g lam r hp hr hχ 2 (by norm_num) z.1
  obtain ⟨hf, hs, hd⟩ := hasDerivAt_pairing (F := fun z : PinnedFamily Site 4 => (test x z.1).toReal) hl hd hF zero_le_one
  have hf' : marginal (quartic ε g lam r) x ≠ ⊤ := by
    rw [← tsum_marginal _ (quartic_nonneg hp hr)]
    exact hf.tsum_ofReal_ne_top
  have hrun := runningEquations ε g lam r hp hr hχ
  have hy : 0 ≤ alphaExp ε * runningMass ε g lam r := hrun.2.1.trans hrun.2.2.1
  have hj0 := Present.siteConv_nonneg hrun.1.profile.1 (FlowRunning.smoothingKernel_nonneg r)
  have hj1 : HasSum (jumpWeight ε g lam r) 1 :=
    Present.hasSum_siteConv hrun.1.profile.1 (FlowRunning.smoothingKernel_nonneg r) hrun.1.profile.2 (Kernels.hasSum_heatKernel (sq_nonneg r))
  have hJ0 (l : Fin 4) (z : Fin 4 → Site) : 0 ≤ jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) z :=
    tsum_nonneg fun b => mul_nonneg (hj0 _) (quartic_nonneg hp hr _)
  have hJ (l : Fin 4) : (Summable fun z : PinnedFamily Site 4 => jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) z.1 * (test x z.1).toReal) ∧
      ∑' z : PinnedFamily Site 4, jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r) z.1 * (test x z.1).toReal ≤
        if l = 0 ∨ l = 1 then D / wt r 4 x * M else psi ε g lam x r := by
    have hb : marginal (jumpShape (jumpWeight ε g lam r) l (quartic ε g lam r)) x ≤
        if l = 0 ∨ l = 1 then ENNReal.ofReal (D / wt r 4 x * M) else marginal (quartic ε g lam r) x := by
      split_ifs with h
      · exact marginal_jump_moving hr hj0 hD hdec (quartic_nonneg hp hr) (quartic_shift hp hr) hmass l h x
      · exact marginal_jump_fixed hj0 hj1 (quartic_nonneg hp hr) l (fun e => h (Or.inl e)) (fun e => h (Or.inr e)) x
    rw [← tsum_marginal _ (hJ0 l)] at hb
    have htop : (if l = 0 ∨ l = 1 then ENNReal.ofReal (D / wt r 4 x * M) else marginal (quartic ε g lam r) x) ≠ ⊤ := by
      split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact hf'
    obtain ⟨ha, hb⟩ := summable_of_ofReal (fun z : PinnedFamily Site 4 => mul_nonneg (hJ0 l z.1) ENNReal.toReal_nonneg) htop hb
    refine ⟨ha, hb.trans_eq ?_⟩
    split_ifs
    · rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hD (wt_pos hr 4 x).le) hM)]
    · rfl
  have hs' : Summable fun z : PinnedFamily Site 4 => insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) z.1 * (test x z.1).toReal := by
    refine (hs.mul_left r).congr fun z => ?_
    rw [mul_assoc, mul_inv_cancel_left₀ hr.ne']
  refine ⟨∑' z : PinnedFamily Site 4, insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) z.1 * (test x z.1).toReal,
    (hd.congr_of_eventuallyEq ((lt_mem_nhds hr).mono fun t ht => psi_eq_pinned hp ht x)).congr_deriv ?_, ?_⟩
  · rw [← tsum_mul_left]
    exact tsum_congr fun z => mul_assoc _ _ _
  · have h5 := (summable_sum fun l (_ : l ∈ (univ : Finset (Fin 4))) => (hJ l).1).mul_left (alphaExp ε * runningMass ε g lam r)
    refine (hs'.tsum_le_tsum (fun z => ?_) h5).trans ?_
    · refine (mul_le_mul_of_nonneg_right (insertionDeriv_le hp hr hχ z.1) ENNReal.toReal_nonneg).trans_eq ?_
      rw [mul_assoc, sum_mul]
    · rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ => (hJ l).1]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ => (hJ l).2).trans_eq ?_) hy
      simp only [Fin.sum_univ_four]
      norm_num
      ring

/-- The weighted mass controls the marginal at one difference. -/
theorem psi_le_weighted (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (quartic ε g lam r z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0)) ≤ ENNReal.ofReal M)
    (x : Site) : psi ε g lam x r ≤ M / wt r 4 x := by
  have h1 : marginal (quartic ε g lam r) x * ENNReal.ofReal (wt r 4 x) ≤ ENNReal.ofReal M := by
    rw [marginal, ← ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum fun z => ?_).trans hmass
    by_cases h : z.1 1 - z.1 0 = x
    · simp [test, h]
    · simp [test, h]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wt_pos hr 4 x).le, ENNReal.toReal_ofReal hM] at h2
  exact (le_div_iff₀ (wt_pos hr 4 x)).2 h2

/-- The negative contact term in the two-point equation is bounded by the marginal. -/
theorem contact_le (hp : IsFlowParam ε g lam) (hr : 0 < r) (hχ : cutSusceptibility ε g lam r < ⊤)
    {D : ℝ} (hker : ∀ v, smoothingKernel r v ≤ D) (x : Site) :
    ∑' p : Site × Site, smoothingKernel r (p.1 - p.2) * quartic ε g lam r ![0, x, p.1, p.2] ≤ D * psi ε g lam x r := by
  obtain ⟨c, hc, hl⟩ := NormFlow.cumulant_lipFamily hp hr hχ (n := 2) (by norm_num)
  have hF (z : PinnedFamily Site 4) : |(test x z.1).toReal| ≤ 1 * NormFlow.expSize c z := by
    have h1 : 1 ≤ NormFlow.expSize c z := Real.one_le_exp (mul_nonneg hc.le (NormFlow.familyNorm_nonneg _))
    rw [abs_of_nonneg ENNReal.toReal_nonneg, one_mul]
    refine le_trans ?_ h1
    by_cases h : z.1 1 - z.1 0 = x <;> simp [test, h]
  have hd (z : PinnedFamily Site 4) : HasDerivAt (fun t => quartic ε g lam t z.1)
      (r⁻¹ * insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) z.1) r :=
    flowEquationLength ε g lam r hp hr hχ 2 (by norm_num) z.1
  have hf := (hasDerivAt_pairing (F := fun z : PinnedFamily Site 4 => (test x z.1).toReal) hl hd hF zero_le_one).1
  have htop : marginal (quartic ε g lam r) x ≠ ⊤ := by
    rw [← tsum_marginal _ (quartic_nonneg hp hr)]
    exact hf.tsum_ofReal_ne_top
  rw [marginal_eq] at htop
  rw [psi, marginal_eq]
  have hnon (p : Site × Site) : 0 ≤ quartic ε g lam r ![0, x, p.1, p.2] := quartic_nonneg hp hr _
  obtain ⟨hs, -⟩ := summable_of_ofReal hnon htop le_rfl
  rw [← ENNReal.ofReal_tsum_of_nonneg hnon hs, ENNReal.toReal_ofReal (tsum_nonneg hnon)]
  rw [← tsum_mul_left]
  have ht := ((twoPointFlow ε g lam r hp hr hχ).2 x).1
  exact ht.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_right (hker _) (hnon p)) (hs.mul_left D)

/-- The factor relating the physical fourth cumulant to the scaled measure. -/
theorem weighted_mass (hp : IsFlowParam ε g lam) (hr : 0 < r) (hχ : cutSusceptibility ε g lam r < ⊤)
    {M X : ℝ} (hX : scaledChi ε g lam r ≤ X)
    (hm : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 4 z) ∂runningShape ε g lam r 2 ≤ ENNReal.ofReal (M * runningCoupling ε g lam r)) :
    ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (quartic ε g lam r z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0)) ≤
      ENNReal.ofReal (16 * M * X ^ 4 * runningCoupling ε g lam r * r ^ (6 + ε)) := by
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hχ0 := hs.chi_pos
  have hX0 : 0 ≤ scaledChi ε g lam r := mul_nonneg (Real.rpow_nonneg hr.le _) hχ0.le
  have hscale : cutChi ε g lam r = scaledChi ε g lam r * r ^ alphaExp ε := by
    rw [scaledChi, mul_right_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  let A := cutChi ε g lam r ^ 4 / r ^ ε
  have hA : 0 < A := div_pos (pow_pos hχ0 _) (Real.rpow_pos_of_pos hr _)
  have he (z : Fin 4 → Site) : quartic ε g lam r z = A * shapeWeight ε g lam r z := by
    rw [shapeWeight_fin 2]
    have he : (2 : ℝ) * alphaExp ε - 3 * (2 - 1) = ε := by unfold alphaExp; ring
    change quartic ε g lam r z = A * (r ^ ((2 : ℝ) * alphaExp ε - 3 * (2 - 1)) / cutChi ε g lam r ^ 4 * quartic ε g lam r z)
    rw [he]
    dsimp [A]
    field_simp [hχ0.ne', (Real.rpow_pos_of_pos hr ε).ne']
  have hA' : A ≤ X ^ 4 * r ^ (6 + ε) := by
    dsimp only [A]
    rw [hscale, mul_pow, ← Real.rpow_natCast (r ^ alphaExp ε), ← Real.rpow_mul hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le, mul_assoc, ← Real.rpow_add hr]
    have h : alphaExp ε * (4 : ℝ) + -ε = 6 + ε := by unfold alphaExp; ring
    norm_num only [Nat.cast_ofNat]
    rw [h]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX0 hX _) (Real.rpow_nonneg hr.le _)
  have hw (z : PinnedFamily Site 4) : wt r 4 (z.1 1 - z.1 0) ≤ 16 * (1 + pairDistSum 4 fun i => scaledSite r (z.1 i)) := by
    rw [wt_eq hr]
    have h : scaledSite r (z.1 1 - z.1 0) = scaledSite r (z.1 1) - scaledSite r (z.1 0) := by
      rw [eq_sub_iff_add_eq, ← scaled_add, sub_add_cancel]
    rw [h, norm_sub_rev]
    refine (one_add_pow_le_two 4 (norm_nonneg _)).trans ?_
    norm_num only [show (2 : ℝ) ^ 4 = 16 by norm_num]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
    refine le_trans ?_ (single_le_sum (f := fun i : Fin 4 => ∑ j ∈ Ioi i, ‖scaledSite r (z.1 i) - scaledSite r (z.1 j)‖ ^ 4) (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ 0))
    exact single_le_sum (f := fun j : Fin 4 => ‖scaledSite r (z.1 0) - scaledSite r (z.1 j)‖ ^ 4) (fun _ _ => by positivity) (mem_Ioi.2 (by decide))
  have hm' : ∑' z : PinnedFamily Site 4, ENNReal.ofReal (shapeWeight ε g lam r z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0)) ≤ ENNReal.ofReal (16 * (M * runningCoupling ε g lam r)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    refine le_trans ?_ (mul_le_mul' le_rfl hm)
    rw [lintegral_runningShape, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hw z))
  have he' := tsum_pinned (m := 4) (by norm_num) (fun z => ENNReal.ofReal (quartic ε g lam r z) * ENNReal.ofReal (wt r 4 (z 1 - z 0)))
  change _ = (∑' z : Pin (0 : Fin 4), ENNReal.ofReal (quartic ε g lam r z.1) * ENNReal.ofReal (wt r 4 (z.1 1 - z.1 0))) at he'
  rw [← he']
  simp only [he, ENNReal.ofReal_mul hA.le, mul_assoc, ENNReal.tsum_mul_left]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hA') hm').trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The normalized jump kernel decays at order four. -/
theorem jump_decay (hp : IsFlowParam ε g lam) (hr : 0 < r) (hχ : cutSusceptibility ε g lam r < ⊤)
    {P D : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hm : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂runningProfile ε g lam r ≤ ENNReal.ofReal P)
    (hk : ∀ x, r ^ 3 * |smoothingKernel r x| * wt r 4 x ≤ D) (x : Site) :
    jumpWeight ε g lam r x * wt r 4 x ≤ D * (16 * (1 + P)) / r ^ 3 := by
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hn := profile_norm hr hs hP hm
  have h := hn.abs_tsum_le (ψ := fun w => r ^ 3 * wt r 4 x * smoothingKernel r (x - w)) hD fun w => by
    rw [abs_mul, abs_of_pos (mul_pos (pow_pos hr _) (wt_pos hr 4 x))]
    have hwt : wt r 4 x ≤ wt r 4 (x - w) * wt r 4 w := by simpa using wt_add hr 4 (x - w) w
    calc _ ≤ r ^ 3 * (wt r 4 (x - w) * wt r 4 w) * |smoothingKernel r (x - w)| := by gcongr
      _ = r ^ 3 * |smoothingKernel r (x - w)| * wt r 4 (x - w) * wt r 4 w := by ring
      _ ≤ D * wt r 4 w := mul_le_mul_of_nonneg_right (hk _) (wt_pos hr 4 w).le
  have he : ∑' w, r ^ 3 * wt r 4 x * smoothingKernel r (x - w) * profileWeight ε g lam r w = r ^ 3 * wt r 4 x * jumpWeight ε g lam r x := by
    rw [jumpWeight, siteConv, ← tsum_mul_left]
    exact tsum_congr fun w => by ring
  have hj : 0 ≤ jumpWeight ε g lam r x := Present.siteConv_nonneg hs.profile.1 (FlowRunning.smoothingKernel_nonneg r) x
  rw [he, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr.le _) (wt_pos hr 4 x).le) hj)] at h
  rw [le_div_iff₀ (by positivity : 0 < r ^ 3)]
  calc _ = r ^ 3 * wt r 4 x * jumpWeight ε g lam r x := by ring
    _ ≤ _ := by norm_num at h ⊢; exact h

end Phi44Eps.Proofs.TheoremB
