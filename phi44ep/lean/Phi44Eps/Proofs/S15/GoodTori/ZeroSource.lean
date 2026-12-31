module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S15.CriticalLimit
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S15.GoodTori.Limits
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Lebowitz.Moments
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S9.ZeroSource.Limit

/-!
# Good tori at zero source: part (i) of Definition 15.2

Paper `paper/phi44eps.tex`, lines 5551–5563 (Step 3 of the proof of Theorem 15.3).

* `exists_weighted`: convergence in `ℓ¹` and a uniform bound with the weight `e^{cs}` give convergence with the weight `e^{cs/2}`.
* `cumulant_le`: `V₂(0,x₂,x₃,x₄) ≤ 2K² e^{-t|x_i|}` for every `i`, if `G(x) ≤ K e^{-t|x|}`. This replaces the shortest tree of the paper: the pairing that contains `{0,x_i}` has total length at least `|x_i|`, the two other
  pairings have together at least `2|x_i|`, and `V₂` is at most the sum of any two pairings.
* `exists_covariance`, `exists_fourthCumulant`: (e.vol.zero) and (e.vol.zero4).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GoodTori

variable {ε : ℝ} {g : ℝ≥0∞}

/-! ### Convergence with a weight -/

private theorem exp_half_le (c s T : ℝ) (hc : 0 ≤ c) : Real.exp (c / 2 * s) ≤ Real.exp (c / 2 * T) + Real.exp (-(c / 2 * T)) * Real.exp (c * s) := by
  rcases le_total s T with h | h
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (half_pos_nonneg hc))).trans (le_add_of_nonneg_right (by positivity))
  · rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
    have := mul_le_mul_of_nonneg_left h hc
    linarith
where half_pos_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ c / 2 := by linarith

private theorem tsum_weight_le {X : Type*} {u v s : X → ℝ} {c T : ℝ} (hc : 0 ≤ c) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    ∑' x, ENNReal.ofReal (Real.exp (c / 2 * s x) * |u x - v x|) ≤ ENNReal.ofReal (Real.exp (c / 2 * T)) * ∑' x, ENNReal.ofReal |u x - v x| +
      ENNReal.ofReal (Real.exp (-(c / 2 * T))) * (∑' x, ENNReal.ofReal (Real.exp (c * s x) * u x) + ∑' x, ENNReal.ofReal (Real.exp (c * s x) * v x)) := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have h1 := hu x
  have h2 := hv x
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : |u x - v x| ≤ u x + v x := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc Real.exp (c / 2 * s x) * |u x - v x| ≤ (Real.exp (c / 2 * T) + Real.exp (-(c / 2 * T)) * Real.exp (c * s x)) * |u x - v x| :=
        mul_le_mul_of_nonneg_right (exp_half_le c _ T hc) (abs_nonneg _)
    _ = Real.exp (c / 2 * T) * |u x - v x| + Real.exp (-(c / 2 * T)) * Real.exp (c * s x) * |u x - v x| := add_mul _ _ _
    _ ≤ Real.exp (c / 2 * T) * |u x - v x| + Real.exp (-(c / 2 * T)) * Real.exp (c * s x) * (u x + v x) := by gcongr
    _ = _ := by ring

/-- Convergence in `ℓ¹` and bounds with the weight `e^{cs}` give convergence with the weight `e^{cs/2}`, uniformly in a parameter `r`. -/
theorem exists_weighted {ι X : Type*} {l : Filter ι} {I : Set ℝ} {u : ι → ℝ → X → ℝ} {v : ℝ → X → ℝ} {s : ℝ → X → ℝ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h1 : ∀ η > (0 : ℝ), ∀ᶠ i in l, ∀ r ∈ I, ∑' x, ENNReal.ofReal |u i r x - v r x| ≤ ENNReal.ofReal η)
    (hu : ∀ᶠ i in l, ∀ r ∈ I, (∀ x, 0 ≤ u i r x) ∧ ∑' x, ENNReal.ofReal (Real.exp (c * s r x) * u i r x) ≤ ENNReal.ofReal M)
    (hv : ∀ r ∈ I, (∀ x, 0 ≤ v r x) ∧ ∑' x, ENNReal.ofReal (Real.exp (c * s r x) * v r x) ≤ ENNReal.ofReal M) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in l, ∀ r ∈ I, (Summable fun x => Real.exp (c / 2 * s r x) * |u i r x - v r x|) ∧ ∑' x, Real.exp (c / 2 * s r x) * |u i r x - v r x| ≤ κ := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Real.exp (-(c / 2 * T)) * (2 * M) ≤ κ / 2 := by
    have h : Tendsto (fun T : ℝ => Real.exp (-(c / 2 * T)) * (2 * M)) atTop (𝓝 (0 * (2 * M))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hc))).mul_const _
    rw [zero_mul] at h
    exact (h.eventually_le_const (half_pos hκ)).exists
  filter_upwards [h1 (Real.exp (-(c / 2 * T)) * (κ / 2)) (by positivity), hu] with i e1 e2 r hr
  obtain ⟨u0, u1⟩ := e2 r hr
  obtain ⟨v0, v1⟩ := hv r hr
  have h0 (x : X) : 0 ≤ Real.exp (c / 2 * s r x) * |u i r x - v r x| := by positivity
  have key : ∑' x, ENNReal.ofReal (Real.exp (c / 2 * s r x) * |u i r x - v r x|) ≤ ENNReal.ofReal κ := by
    refine (tsum_weight_le (T := T) hc.le u0 v0).trans ((add_le_add (mul_le_mul_right (e1 r hr) _) (mul_le_mul_right (add_le_add u1 v1) _)).trans ?_)
    rw [← ENNReal.ofReal_add hM hM, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hs : Summable fun x => Real.exp (c / 2 * s r x) * |u i r x - v r x| := by
    have h := ENNReal.summable_toReal (key.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (h0 _)] using h
  refine ⟨hs, ?_⟩
  rwa [← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.ofReal_le_ofReal_iff hκ.le] at key

/-! ### The fourth cumulant decays with the two-point function -/

private theorem pair_mul_le {p q K t s s' M : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) (ht : 0 ≤ t) (h1 : p ≤ K * Real.exp (-(t * s))) (h2 : q ≤ K * Real.exp (-(t * s')))
    (hM : M ≤ s + s') : p * q ≤ K ^ 2 * Real.exp (-(t * M)) := by
  calc p * q ≤ K * Real.exp (-(t * s)) * (K * Real.exp (-(t * s'))) := mul_le_mul h1 h2 hq (by positivity)
    _ = K ^ 2 * Real.exp (-(t * (s + s'))) := by rw [mul_mul_mul_comm, ← Real.exp_add, sq]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hM ht))) (sq_nonneg K)

private theorem perm_lebowitz {X : Type} {μ : Measure (X → ℝ)} (hL : LebowitzInequality μ) (x : Fin 4 → X) :
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 2) * pairMoment μ (x 1) (x 3) + pairMoment μ (x 0) (x 3) * pairMoment μ (x 1) (x 2) ∧
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 1) * pairMoment μ (x 2) (x 3) + pairMoment μ (x 0) (x 3) * pairMoment μ (x 1) (x 2) ∧
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 1) * pairMoment μ (x 2) (x 3) + pairMoment μ (x 0) (x 2) * pairMoment μ (x 1) (x 3) := by
  refine ⟨(hL x).2, ?_, ?_⟩
  · have h := (hL (x ∘ Equiv.swap 1 2)).2
    rw [FlowEquations.signedCumulant_comp_equiv] at h
    have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have e3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0, e3] at h
    rwa [pairMoment_comm μ (x 2) (x 1)] at h
  · have h := (hL (x ∘ Equiv.swap 1 3)).2
    rw [FlowEquations.signedCumulant_comp_equiv] at h
    have e0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
    have e2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0, e2] at h
    rw [pairMoment_comm μ (x 3) (x 1), pairMoment_comm μ (x 3) (x 2)] at h
    linarith

/-- `V₂(0,x₂,x₃,x₄) ≤ 2K² e^{-t|x_i|}` for every `i`. -/
theorem cumulant_le {X : Type} [AddCommGroup X] {n : X → ℝ} (hn0 : n 0 = 0) (hn : ∀ x, 0 ≤ n x) (hneg : ∀ x, n (-x) = n x) (hadd : ∀ x y, n (x + y) ≤ n x + n y)
    {μ : Measure (X → ℝ)} (hL : LebowitzInequality μ) (hinv : ∀ x y, pairMoment μ x y = twoPoint μ (y - x)) (h0 : ∀ z, 0 ≤ twoPoint μ z) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hdec : ∀ z, twoPoint μ z ≤ K * Real.exp (-(t * n z))) (x : Fin 4 → X) (hx : x 0 = 0) (i : Fin 4) : signedCumulant μ x ≤ 2 * K ^ 2 * Real.exp (-(t * n (x i))) := by
  obtain ⟨L1, L2, L3⟩ := perm_lebowitz hL x
  have hp (i j : Fin 4) : 0 ≤ pairMoment μ (x i) (x j) := by rw [hinv]; exact h0 _
  have hd (i j : Fin 4) : pairMoment μ (x i) (x j) ≤ K * Real.exp (-(t * n (x j - x i))) := by rw [hinv]; exact hdec _
  have tri (i j k : Fin 4) : n (x k - x i) ≤ n (x j - x i) + n (x k - x j) := by
    have h := hadd (x j - x i) (x k - x j)
    rwa [sub_add_sub_cancel'] at h
  have sym (i j : Fin 4) : n (x i - x j) = n (x j - x i) := by rw [← hneg, neg_sub]
  have a1 {M : ℝ} := pair_mul_le (M := M) (hp 2 3) hK ht (hd 0 1) (hd 2 3)
  have a2 {M : ℝ} := pair_mul_le (M := M) (hp 1 3) hK ht (hd 0 2) (hd 1 3)
  have a3 {M : ℝ} := pair_mul_le (M := M) (hp 1 2) hK ht (hd 0 3) (hd 1 2)
  have hxi : n (x i) = n (x i - x 0) := by rw [hx, sub_zero]
  rw [hxi]
  have nn (i j : Fin 4) : 0 ≤ n (x i - x j) := hn _
  have t012 := tri 0 2 1
  have t013 := tri 0 3 1
  have t021 := tri 0 1 2
  have t023 := tri 0 3 2
  have t031 := tri 0 1 3
  have t032 := tri 0 2 3
  rw [sym 1 2] at t012
  rw [sym 1 3] at t013
  rw [sym 2 3] at t023
  fin_cases i
  · have h00 : n (x 0 - x 0) = 0 := by rw [sub_self, hn0]
    have b1 := a2 (M := n (x 0 - x 0)) (by rw [h00]; exact add_nonneg (nn _ _) (nn _ _))
    have b2 := a3 (M := n (x 0 - x 0)) (by rw [h00]; exact add_nonneg (nn _ _) (nn _ _))
    simp only [Fin.zero_eta]
    linarith
  · have b1 := a1 (M := n (x 1 - x 0)) (le_add_of_nonneg_right (nn _ _))
    simp only [Fin.mk_one]
    rcases le_total (n (x 1 - x 0)) (n (x 2 - x 0) + n (x 3 - x 1)) with h | h
    · linarith [a2 h]
    · linarith [a3 (M := n (x 1 - x 0)) (by linarith)]
  · have b1 := a2 (M := n (x 2 - x 0)) (le_add_of_nonneg_right (nn _ _))
    simp only [Fin.reduceFinMk]
    rcases le_total (n (x 2 - x 0)) (n (x 1 - x 0) + n (x 3 - x 2)) with h | h
    · linarith [a1 h]
    · linarith [a3 (M := n (x 2 - x 0)) (by linarith)]
  · have b1 := a3 (M := n (x 3 - x 0)) (le_add_of_nonneg_right (nn _ _))
    simp only [Fin.reduceFinMk]
    rcases le_total (n (x 3 - x 0)) (n (x 1 - x 0) + n (x 3 - x 2)) with h | h
    · linarith [a1 h]
    · linarith [a2 (M := n (x 3 - x 0)) (by linarith)]

/-! ### Laws on a torus -/

section Torus

variable {N : ℕ} [NeZero N] {lam r : ℝ}

theorem torusTop_eq (hr : 0 < r) (h : TorusField N) : torusCutLawTop N ε g lam (ENNReal.ofReal r) h = torusCutLaw N ε g lam r h := by
  simp [torusCutLawTop, torusCutKernelTop, ENNReal.toReal_ofReal hr.le]

theorem torus_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (x : TorusSite N) : 0 ≤ twoPoint (torusCutLaw N ε g lam r 0) x := by
  rw [← torusTop_eq hr]
  exact FiniteSet.torus_pairMoment_nonneg hε hgb (ENNReal.ofReal_pos.2 hr) 0 x

theorem torus_lebowitz (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) : LebowitzInequality (torusCutLaw N ε g lam r 0) := by
  rw [← torusTop_eq hr]
  exact (correlationInequalitiesMoments (TorusSite N) g (-lam) _ hgb (((interactionIncreases ε hε lam).2.2 N).1 _ (ENNReal.ofReal_pos.2 hr))).2.2.2

private theorem field_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (x : Site) :
    0 ≤ twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x := by
  by_cases hx : x ∈ Set.range (torusRep : TorusSite N → Site)
  · obtain ⟨v, rfl⟩ := hx
    rw [GoodBounds.twoPoint_rep, torusTop_eq hr]
    exact torus_nonneg hε hgb hr v
  · exact (GoodBounds.twoPoint_notMem hx).ge

/-- A weighted sum of the two-point function of the torus over the cube. -/
private theorem tsum_field (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (c : ℝ) :
    ∑' x : Site, ENNReal.ofReal (Real.exp (c * (siteNorm x / r)) * twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x) =
      ENNReal.ofReal (∑ v : TorusSite N, Real.exp (c * torusNorm v / r) * twoPoint (torusCutLaw N ε g lam r 0) v) := by
  rw [← (FiniteSet.torusRep_injective (N := N)).tsum_eq, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (torus_nonneg hε hgb hr v)]
  · refine sum_congr rfl fun v _ => ?_
    rw [GoodBounds.twoPoint_rep, torusTop_eq hr, torusNorm, mul_div_assoc]
  · intro x hx
    by_contra h
    exact hx (by simp only [GoodBounds.twoPoint_notMem h, mul_zero, ENNReal.ofReal_zero])

/-- The weighted sum of the fourth cumulants of the torus over the cube is bounded by a number that depends on the bound `M` for the two-point function, on `c` and on the largest length `b`. -/
private theorem tsum_cumulant_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hr : 0 < r) {b c M : ℝ} (hrb : r ≤ b) (hc : 0 < c) (hM : 0 ≤ M)
    (hT : ∑ v : TorusSite N, Real.exp (c * torusNorm v / r) * twoPoint (torusCutLaw N ε g lam r 0) v ≤ M) :
    (∀ x : PinnedFamily Site 4, 0 ≤ signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1) ∧
    ∑' x : PinnedFamily Site 4, ENNReal.ofReal (Real.exp (c / 4 * (siteDiam x.1 / r)) * signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1) ≤
      ENNReal.ofReal (2 * M ^ 2) * (∑' y : Site, ENNReal.ofReal (Real.exp (-(c / (2 * b) / (4 : ℕ) * siteNorm y)))) ^ 4 := by
  have hb : 0 < b := hr.trans_le hrb
  have hL := torus_lebowitz (N := N) hε hgb hr
  have hdec (z : TorusSite N) : twoPoint (torusCutLaw N ε g lam r 0) z ≤ M * Real.exp (-(c / r * torusNorm z)) := by
    have h := (single_le_sum (f := fun v : TorusSite N => Real.exp (c * torusNorm v / r) * twoPoint (torusCutLaw N ε g lam r 0) v)
      (fun v _ => mul_nonneg (Real.exp_nonneg _) (torus_nonneg hε hgb hr v)) (mem_univ z)).trans hT
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    rwa [mul_div_right_comm] at h
  have hinv (x y : TorusSite N) : pairMoment (torusCutLaw N ε g lam r 0) x y = twoPoint (torusCutLaw N ε g lam r 0) (y - x) := by
    rw [← torusTop_eq hr]
    exact FiniteSet.torus_pairMoment_eq x y
  have key (x : PinnedFamily Site 4) : 0 ≤ signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 ∧
      ∀ i, signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 ≤ 2 * M ^ 2 * Real.exp (-(c / r * siteNorm (x.1 i))) := by
    by_cases hx : ∀ j, InTorusCube N (x.1 j)
    · rw [Limits.signedCumulant_torusFieldLaw hx, torusTop_eq hr]
      refine ⟨(hL _).1, fun i => ?_⟩
      rw [← FiniteSet.torusNorm_of_cube (hx i)]
      exact cumulant_le FiniteSet.torusNorm_zero FiniteSet.torusNorm_nonneg ObsSize.torusNorm_neg FiniteSet.torusNorm_add_le hL hinv (torus_nonneg hε hgb hr) hM (by positivity) hdec
        (fun j => torusProj N (x.1 j)) (by rw [x.2 0 rfl, FiniteSet.torusProj_zero]) i
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      rw [Limits.signedCumulant_torusFieldLaw_of_notMem hj]
      exact ⟨le_rfl, fun i => by positivity⟩
  refine ⟨fun x => (key x).1, le_trans ?_ (mul_le_mul_right (FiniteSet.tsum_pinned_exp_le siteNorm four_pos (by positivity : 0 ≤ c / (2 * b))) _)⟩
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => siteNorm (x.1 i))
  rw [← hi, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((key x).2 i) (Real.exp_nonneg _)).trans ?_)
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hmax (j : Fin 4) : siteNorm (x.1 j) ≤ siteNorm (x.1 i) := by
    rw [hi]
    exact le_ciSup (Set.finite_range fun i => siteNorm (x.1 i)).bddAbove j
  have hd : siteDiam x.1 ≤ 2 * siteNorm (x.1 i) := by
    obtain ⟨j, k, hjk⟩ := ZeroSource.exists_siteDiam_le x.1
    refine hjk.trans ?_
    rw [siteNorm_sub]
    have := norm_sub_le (siteToSpace (x.1 j)) (siteToSpace (x.1 k))
    have h1 := hmax j
    have h2 := hmax k
    simp only [siteNorm] at h1 h2 ⊢
    linarith
  have hn := FiniteSet.siteNorm_nonneg (x.1 i)
  have h1 : c / 4 * (siteDiam x.1 / r) ≤ c / 4 * (2 * siteNorm (x.1 i) / r) := by gcongr
  have h2 : c / (2 * b) * siteNorm (x.1 i) ≤ c / (2 * r) * siteNorm (x.1 i) := by gcongr
  have h3 : c / 4 * (2 * siteNorm (x.1 i) / r) - c / r * siteNorm (x.1 i) = -(c / (2 * r) * siteNorm (x.1 i)) := by
    field_simp
    ring
  linarith

end Torus

/-! ### Part (i) -/

private theorem ofReal_tsum_le {X : Type*} {f : X → ℝ} {M : ℝ} (h0 : ∀ x, 0 ≤ f x) (hs : Summable f) (h : ∑' x, f x ≤ M) : ∑' x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal M := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
  exact ENNReal.ofReal_le_ofReal h

/-- **(e.vol.zero)** with an arbitrary accuracy `κ`: the weight `e^{c|x|/(2r)}`, for a bound with the weight `e^{c|x|/r}`. -/
theorem exists_covariance (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {a b : ℝ} (ha : 0 < a) {c M κ : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hT : CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b, ∑ x : TorusSite n, Real.exp (c * torusNorm x / r) * twoPoint (torusCutLaw n ε g lam r 0) x ≤ M)
    (h0 : ∀ r ∈ Set.Icc a b, ∀ x, 0 ≤ twoPoint (criticalCutLaw ε g r 0) x)
    (hC : ∀ r ∈ Set.Icc a b, (Summable fun x : Site => Real.exp (c * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x) ∧
      ∑' x : Site, Real.exp (c * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x ≤ M) :
    CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b,
      (Summable fun x : Site => Real.exp (c / 2 * siteNorm x / r) * |twoPoint (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) x - twoPoint (criticalCutLaw ε g r 0) x|) ∧
      ∑' x : Site, Real.exp (c / 2 * siteNorm x / r) * |twoPoint (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) x - twoPoint (criticalCutLaw ε g r 0) x| ≤ κ := by
  have e2 := ((LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).mono_right nhdsWithin_le_nhds).eventually
    (Threshold.eventually_isFerroParam (Threshold.isFerroParam_criticalMass hε hg))
  have key := exists_weighted (l := criticalLimit ε g) (I := Set.Icc a b) (u := fun q r x => twoPoint (torusFieldLaw q.2 ε g q.1 (ENNReal.ofReal r) 0) x)
    (v := fun r x => twoPoint (criticalCutLaw ε g r 0) x) (s := fun r x => siteNorm x / r) hc hM
    (fun η hη => Eventually.mono (exists_limits hε hg ha hη) fun q hq r hr => (hq r hr).1)
    (by
      filter_upwards [hT, e2] with q h1 h2 r hr
      have hr0 := ha.trans_le hr.1
      refine ⟨field_nonneg hε h2 hr0, ?_⟩
      rw [tsum_field hε h2 hr0]
      exact ENNReal.ofReal_le_ofReal (h1 r hr))
    (fun r hr => ⟨h0 r hr, by
      obtain ⟨s1, s2⟩ := hC r hr
      simp only [mul_div_assoc] at s1 s2
      exact ofReal_tsum_le (fun x => mul_nonneg (Real.exp_nonneg _) (h0 r hr x)) s1 s2⟩) hκ
  refine key.mono fun q hq r hr => ?_
  simpa only [mul_div_assoc] using hq r hr

/-- **(e.vol.zero4)** with an arbitrary accuracy `κ`: the weight `e^{c diam/(8r)}`, for a bound of the two-point function with the weight `e^{c|x|/r}`. -/
theorem exists_fourthCumulant (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {a b : ℝ} (ha : 0 < a) {c M M' κ : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hT : CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b, ∑ x : TorusSite n, Real.exp (c * torusNorm x / r) * twoPoint (torusCutLaw n ε g lam r 0) x ≤ M)
    (h0 : ∀ r ∈ Set.Icc a b, ∀ x : Fin 4 → Site, 0 ≤ signedCumulant (criticalCutLaw ε g r 0) x)
    (hC : ∀ r ∈ Set.Icc a b, (Summable fun x : PinnedFamily Site 4 => Real.exp (c / 4 * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1) ∧
      ∑' x : PinnedFamily Site 4, Real.exp (c / 4 * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1 ≤ M') :
    CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b,
      (Summable fun x : PinnedFamily Site 4 => Real.exp (c / 8 * siteDiam x.1 / r) *
        |signedCumulant (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1|) ∧
      ∑' x : PinnedFamily Site 4, Real.exp (c / 8 * siteDiam x.1 / r) *
        |signedCumulant (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1| ≤ κ := by
  rcases lt_or_ge b a with hab | hab
  · exact Eventually.of_forall fun q r hr => absurd (hr.1.trans hr.2) (not_le.2 hab)
  have hb : 0 < b := ha.trans_le hab
  have e2 := ((LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).mono_right nhdsWithin_le_nhds).eventually
    (Threshold.eventually_isFerroParam (Threshold.isFerroParam_criticalMass hε hg))
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * M ^ 2) * (∑' y : Site, ENNReal.ofReal (Real.exp (-(c / (2 * b) / (4 : ℕ) * siteNorm y)))) ^ 4 with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top (FiniteSet.tsum_exp_siteNorm_lt_top (by positivity))).ne
  have key := exists_weighted (l := criticalLimit ε g) (I := Set.Icc a b) (M := max A.toReal M')
    (u := fun q r (x : PinnedFamily Site 4) => signedCumulant (torusFieldLaw q.2 ε g q.1 (ENNReal.ofReal r) 0) x.1)
    (v := fun r x => signedCumulant (criticalCutLaw ε g r 0) x.1) (s := fun r x => siteDiam x.1 / r) (by positivity : 0 < c / 4) (le_max_of_le_left ENNReal.toReal_nonneg)
    (fun η hη => Eventually.mono (exists_limits hε hg ha hη) fun q hq r hr => (hq r hr).2)
    (by
      filter_upwards [hT, e2] with q h1 h2 r hr
      obtain ⟨i1, i2⟩ := tsum_cumulant_le hε h2 (ha.trans_le hr.1) hr.2 hc hM (h1 r hr)
      exact ⟨i1, i2.trans ((ENNReal.ofReal_toReal hAt).ge.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))⟩)
    (fun r hr => ⟨fun x => h0 r hr x.1, by
      obtain ⟨s1, s2⟩ := hC r hr
      simp only [mul_div_assoc] at s1 s2
      exact ofReal_tsum_le (fun x => mul_nonneg (Real.exp_nonneg _) (h0 r hr x.1)) s1 (s2.trans (le_max_right _ _))⟩) hκ
  refine key.mono fun q hq r hr => ?_
  have e : c / 4 / 2 = c / 8 := by ring
  simpa only [mul_div_assoc, e] using hq r hr

end Phi44Eps.Proofs.GoodTori
