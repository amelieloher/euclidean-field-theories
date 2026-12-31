module

public import Phi44Eps.Proofs.S7.Start.Volume
public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S7.Series.Trees
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weighted sums over the configurations modulo translations

Paper `paper/phi44eps.tex`, lines 1911–1917 and 1991–1995. `SumBound c F C` says that `∑_{x₂,…,x_m} |F(0,x₂,…,x_m)| e^{c max_i |x_i|} ≤ C`. Such a bound controls the norm `‖·‖_BL`, and the norm `‖·‖_Lip` if the total mass is zero.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

variable {m : ℕ} {F F' : (Fin m → Site) → ℝ} {c C D : ℝ}

/-- `∑_{x₂,…,x_m} |F(0,x₂,…,x_m)| e^{c max_i |x_i|} ≤ C`. -/
def SumBound (c : ℝ) (F : (Fin m → Site) → ℝ) (C : ℝ) : Prop :=
  ∑' x : PinnedFamily Site m, ENNReal.ofReal (|F x.1| * Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal C

theorem familyNorm_nonneg (x : Fin m → Site) : 0 ≤ familyNorm x := Real.iSup_nonneg fun _ => FiniteSet.siteNorm_nonneg _

theorem SumBound.mono (h : SumBound c F C) {c' : ℝ} (hc : c' ≤ c) (hC : C ≤ D) : SumBound c' F D :=
  (ENNReal.tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (familyNorm_nonneg _)))
    (abs_nonneg _))).trans (h.trans (ENNReal.ofReal_le_ofReal hC))

theorem SumBound.congr (h : SumBound c F C) (e : ∀ x : PinnedFamily Site m, F' x.1 = F x.1) : SumBound c F' C := by
  simpa only [SumBound, e] using h

theorem SumBound.add (h : SumBound c F C) (h' : SumBound c F' D) (hC : 0 ≤ C) (hD : 0 ≤ D) : SumBound c (fun x => F x + F' x) (C + D) := by
  rw [SumBound, ENNReal.ofReal_add hC hD]
  refine le_trans ?_ (add_le_add h h')
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le)

theorem SumBound.const_mul (h : SumBound c F C) (a : ℝ) : SumBound c (fun x => a * F x) (|a| * C) := by
  rw [SumBound, ENNReal.ofReal_mul (abs_nonneg a)]
  simp only [abs_mul, mul_assoc, ENNReal.ofReal_mul (abs_nonneg a), ENNReal.tsum_mul_left]
  exact mul_le_mul_right h _

theorem sumBound_zero (c : ℝ) : SumBound c (fun _ : Fin m → Site => 0) 0 := by simp [SumBound]

theorem SumBound.sum {κ : Type*} (s : Finset κ) {F : κ → (Fin m → Site) → ℝ} {C : κ → ℝ} (h : ∀ k ∈ s, SumBound c (F k) (C k)) (hC : ∀ k ∈ s, 0 ≤ C k) :
    SumBound c (fun x => ∑ k ∈ s, F k x) (∑ k ∈ s, C k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumBound_zero c
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih (fun j hj => h j (mem_insert_of_mem hj)) fun j hj => hC j (mem_insert_of_mem hj)) (hC k (mem_insert_self k s))
      (sum_nonneg fun j hj => hC j (mem_insert_of_mem hj))

/-! ### Integrals -/

/-- A series against a function with a bound by the weight converges, and has the corresponding bound. -/
theorem SumBound.integral (h : SumBound c F C) (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M) {u : PinnedFamily Site m → ℝ}
    (hu : ∀ x, |u x| ≤ M * Real.exp (c * familyNorm x.1)) : Summable (fun x => F x.1 * u x) ∧ |∑' x, F x.1 * u x| ≤ M * C := by
  have h0 (x : PinnedFamily Site m) : 0 ≤ |F x.1| * Real.exp (c * familyNorm x.1) := by positivity
  have hs : Summable fun x : PinnedFamily Site m => |F x.1| * Real.exp (c * familyNorm x.1) :=
    (ENNReal.summable_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne).congr fun x => ENNReal.toReal_ofReal (h0 x)
  have hle : ∑' x : PinnedFamily Site m, |F x.1| * Real.exp (c * familyNorm x.1) ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_tsum_of_nonneg h0 hs]
    exact h
  have hb (x : PinnedFamily Site m) : ‖F x.1 * u x‖ ≤ M * (|F x.1| * Real.exp (c * familyNorm x.1)) := by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |F x.1| * (M * Real.exp (c * familyNorm x.1)) := mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨Summable.of_norm_bounded (hs.mul_left M) hb, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hs.mul_left M).hasSum hb).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle hM

theorem SumBound.mass (h : SumBound c F C) (hc : 0 ≤ c) (hC : 0 ≤ C) : Summable (fun x : PinnedFamily Site m => F x.1) ∧ |shapeMass F| ≤ C := by
  have h1 := h.integral hC zero_le_one (u := fun _ => 1) fun x => by
    rw [abs_one, one_mul]
    exact Real.one_le_exp (mul_nonneg hc (familyNorm_nonneg _))
  simpa only [mul_one, one_mul, shapeMass] using h1

/-- `‖F‖_BL ≤ C`. -/
theorem SumBound.blNorm_le (h : SumBound c F C) (hc : 0 ≤ c) (hC : 0 ≤ C) (R : ℝ) : blNorm R F ≤ ENNReal.ofReal C := by
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  have h1 := h.integral hC zero_le_one (u := fun x => f fun i => scaledSite R (x.1 i)) fun x => by
    rw [one_mul]
    exact (hf.2 _).trans (Real.one_le_exp (mul_nonneg hc (familyNorm_nonneg _)))
  rw [one_mul] at h1
  exact (le_abs_self _).trans h1.2

private theorem norm_scaledSite (R : ℝ) (x : Site) : ‖scaledSite R x‖ = |R|⁻¹ * siteNorm x := by
  rw [scaledSite, norm_smul, Real.norm_eq_abs, abs_inv, siteNorm]

/-- `‖F‖_Lip ≤ (m/(Rc)) C` if the total mass is zero. -/
theorem SumBound.lipNorm_le (h : SumBound c F C) (hc : 0 < c) (hC : 0 ≤ C) {R : ℝ} (hR : 0 < R) (h0 : shapeMass F = 0) :
    lipNorm R F ≤ ENNReal.ofReal (m / (R * c) * C) := by
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  let z (x : PinnedFamily Site m) : Fin m → Space := fun i => scaledSite R (x.1 i)
  have hu (x : PinnedFamily Site m) : |f (z x) - f 0| ≤ m / (R * c) * Real.exp (c * familyNorm x.1) := by
    refine (hf.2 (z x) 0).trans ?_
    calc ∑ i, ‖z x i - (0 : Fin m → Space) i‖ ≤ ∑ _i : Fin m, R⁻¹ * familyNorm x.1 := by
          refine sum_le_sum fun i _ => ?_
          simp only [Pi.zero_apply, sub_zero, z]
          rw [norm_scaledSite, abs_of_pos hR]
          exact mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range fun i => siteNorm (x.1 i)) i) (inv_nonneg.2 hR.le)
      _ = m / (R * c) * (c * familyNorm x.1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)
  obtain ⟨h1, h2⟩ := h.integral hC (by positivity) hu
  have h3 := (h.mass hc.le hC).1.mul_right (f 0)
  have e : shapeIntegral R F f = ∑' x : PinnedFamily Site m, F x.1 * (f (z x) - f 0) := by
    calc shapeIntegral R F f = ∑' x : PinnedFamily Site m, (F x.1 * (f (z x) - f 0) + F x.1 * f 0) := tsum_congr fun x => by simp only [z]; ring
      _ = _ := by
        rw [h1.tsum_add h3, tsum_mul_right, show ∑' x : PinnedFamily Site m, F x.1 = 0 from h0, zero_mul, add_zero]
  rw [e]
  exact (le_abs_self _).trans h2

/-! ### The total mass of the tree with one vertex -/

private theorem tsum_prod_fin {X : Type*} {m : ℕ} (f : X → ℝ≥0∞) : ∑' x : Fin m → X, ∏ i, f (x i) = (∑' y, f y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => X).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

/-- A configuration modulo translations and a point `w` are a configuration. -/
private def pinEquiv (m : ℕ) : PinnedFamily Site (m + 1) × Site ≃ (Fin (m + 1) → Site) where
  toFun p i := p.1.1 i - p.2
  invFun u := (⟨fun i => u i - u 0, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact sub_self _⟩, -u 0)
  left_inv p := by
    have h0 : p.1.1 0 = 0 := p.1.2 0 rfl
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · simp [h0]
    · simp [h0]
  right_inv u := by
    funext i
    simp

/-- `∑_{x₂,…,x_m} ∑_w ∏_i G(x_i - w) = (∑ G)^m`. -/
theorem shapeMass_starInf {G : Site → ℝ} (hG : ∀ z, 0 ≤ G z) (hs : Summable G) (hm : 1 ≤ m) : shapeMass (starInf G : (Fin m → Site) → ℝ) = (∑' z, G z) ^ m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : Summable fun p : PinnedFamily Site (m + 1) × Site => ∏ i, G (p.1.1 i - p.2) := by
    have h := FlowSeries.summable_star hm le_rfl (f := fun _ => G) fun _ => by simpa using hs
    simpa using h
  have h2 : shapeMass (starInf G : (Fin (m + 1) → Site) → ℝ) = ∑' p : PinnedFamily Site (m + 1) × Site, ∏ i, G (p.1.1 i - p.2) := by
    rw [h1.tsum_prod]
    rfl
  have h3 : ∑' p : PinnedFamily Site (m + 1) × Site, ∏ i, G (p.1.1 i - p.2) = ∑' u : Fin (m + 1) → Site, ∏ i, G (u i) :=
    (pinEquiv m).tsum_eq fun u : Fin (m + 1) → Site => ∏ i, G (u i)
  have h4 : Summable fun u : Fin (m + 1) → Site => ∏ i, G (u i) := (pinEquiv m).summable_iff.1 h1
  have h5 (u : Fin (m + 1) → Site) : 0 ≤ ∏ i, G (u i) := prod_nonneg fun i _ => hG _
  rw [h2, h3, ← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h5) (pow_nonneg (tsum_nonneg hG) _), ENNReal.ofReal_tsum_of_nonneg h5 h4,
    ENNReal.ofReal_pow (tsum_nonneg hG), ENNReal.ofReal_tsum_of_nonneg hG hs, ← tsum_prod_fin]
  exact tsum_congr fun u => ENNReal.ofReal_prod_of_nonneg fun i _ => hG _

end Phi44Eps.Proofs.FixedLength
