module

public import SigmaModel.Proofs.Mass.Cylinder.Spectral
public import SigmaModel.Statements.Mass.Cylinder
public import SigmaModel.Statements.Screen.Decay
public import SigmaModel.Statements.Stable.Comparison
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Cylinder polynomial moments, L6572–L6576. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel

namespace MassCylinderProof

theorem continuous_massRowPolynomial {n w : ℕ}
    (P : MvPolynomial (Fin w × Fin n) ℝ) :
    Continuous (massRowPolynomial P) := by
  apply (MvPolynomial.continuous_eval P).comp
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i.2).comp
    (continuous_subtype_val.comp (continuous_apply i.1))

private theorem row_injective {s w : ℕ} [NeZero w] (k : ℕ) :
    Function.Injective (fun i : Fin w => ((k : ZMod s), (i.val : ZMod w))) := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun z : ZMod s × ZMod w => z.2.val) h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he

private theorem row_separated {s w t : ℕ} [NeZero s] (ht : 1 ≤ t) (hs : 2*t ≤ s)
    (i j : Fin w) : ((0 : ZMod s), (i.val : ZMod w)) ≠
      ((t : ZMod s), (j.val : ZMod w)) := by
  intro h
  have he := congrArg (fun z : ZMod s × ZMod w => z.1.val) h
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (show t < s by omega)] at he
  omega

private theorem row_dist {s w t : ℕ} [NeZero s] (hs : 2*t ≤ s) (i j : Fin w) :
    t ≤ siteDist ((0 : ZMod s), (i.val : ZMod w))
      ((t : ZMod s), (j.val : ZMod w)) := by
  have hspos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hval : (t : ZMod s).valMinAbs = (t : ℤ) := by
    rw [ZMod.valMinAbs_spec]
    constructor
    · simp
    · constructor <;> omega
  unfold siteDist
  simp only [zero_sub, ZMod.natAbs_valMinAbs_neg, hval, Int.natAbs_natCast]
  omega

private theorem row_covariance_bound (hcomp : TorusPolynomialComparison.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ : 0 ≤ β) {s w t : ℕ} [NeZero s] [NeZero w]
    (hs : 3 ≤ s) (hw : 3 ≤ w) (ht : 1 ≤ t) (hst : 2*t ≤ s)
    (P : MvPolynomial (Fin w × Fin n) ℝ) {K : ℝ}
    (hG : ∀ x y : Site s w, t ≤ siteDist x y →
      (∫ q, ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ ∂torusLaw β s w n) ≤ K) :
    covariance (fun q => massRowPolynomial P (massCylinderRow 0 q))
      (fun q => massRowPolynomial P (massCylinderRow t q)) (torusLaw β s w n)
      ≤ (Classical.choose (hcomp P.totalDegree) / (n : ℝ) *
        rotorCoeffNorm P * rotorCoeffNorm P) * (w : ℝ) ^ 2 * K := by
  let C := Classical.choose (hcomp P.totalDegree)
  obtain ⟨hC, hc⟩ := Classical.choose_spec (hcomp P.totalDegree)
  let B := C / (n : ℝ) * rotorCoeffNorm P * rotorCoeffNorm P
  have hB : 0 ≤ B := by unfold B rotorCoeffNorm C; positivity
  change _ ≤ B * (w : ℝ) ^ 2 * K
  let a (i : Fin w) : Site s w := (((0 : ℕ) : ZMod s), (i.val : ZMod w))
  let b (i : Fin w) : Site s w := ((t : ZMod s), (i.val : ZMod w))
  have h := hc n hn s w hs hw β hβ (Fin w) (Fin w) a b
    (row_injective 0)
    (row_injective t) (by simpa [a, b] using (row_separated (w := w) ht hst)) ℝ P P le_rfl le_rfl
  dsimp only at h
  simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial] at h
  change ‖(∫ q, massRowPolynomial P (massCylinderRow 0 q) *
    massRowPolynomial P (massCylinderRow t q) ∂torusLaw β s w n) -
    (∫ q, massRowPolynomial P (massCylinderRow 0 q) ∂torusLaw β s w n) *
    (∫ q, massRowPolynomial P (massCylinderRow t q) ∂torusLaw β s w n)‖ ≤
      B * ∑ i, ∑ j, ∫ q, ⟪(q (a i) : Amb n), (q (b j) : Amb n)⟫_ℝ
        ∂torusLaw β s w n at h
  let := isProbabilityMeasure_torusLaw (by omega : 0 < n) β s w
  have hm (k : ℕ) : MemLp (fun q => massRowPolynomial P (massCylinderRow k q))
      2 (torusLaw β s w n) := by
    have hcont : Continuous (fun q : Config (Site s w) n =>
        massRowPolynomial P (massCylinderRow k q)) :=
      (continuous_massRowPolynomial P).comp (continuous_pi fun _ => continuous_apply _)
    exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [covariance_eq_sub (hm 0) (hm t)]
  apply (le_abs_self _).trans (h.trans ?_)
  change B * _ ≤ B * (w : ℝ) ^ 2 * K
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  calc
    _ ≤ ∑ _i : Fin w, ∑ _j : Fin w, K := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hG _ _ (by simpa [a, b] using row_dist hst i j)
    _ = (w : ℝ) ^ 2 * K := by simp [pow_two, mul_assoc]

private theorem tendsto_cylinder_lengths (a r : ℕ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => 2 ^ (a + k) * r - 3) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (m + 3)] with k hk
  have he : k ≤ 2 ^ (a + k) :=
    (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul : 2 ^ (a + k) ≤ 2 ^ (a + k) * r := Nat.le_mul_of_pos_right _ hr
  omega

end MassCylinderProof

open MassCylinderProof in
theorem MassCylinderMoments.proof_of (hdecay : ScreenDecay.Stmt)
    (hcomp : TorusPolynomialComparison.Stmt)
    (hlim : MassCylinderCovarianceLimit.Stmt) : MassCylinderMoments.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, h⟩ := hdecay n hn
  refine ⟨L₀, hL₀, fun L hL hdy => ?_⟩
  obtain ⟨H₀, hH₀, h⟩ := h L hL hdy
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨j₀, A₀, C, c, β₀, hA, hC, hc, hHβ, _, h⟩ := h H hH
  refine ⟨j₀, A₀, c, β₀, hA, hc, hHβ, fun β hβ => ?_⟩
  obtain ⟨hj, hd⟩ := h β hβ
  refine ⟨hj, fun a w ha hw hw₃ D ψ hψ P f hf => ?_⟩
  have hβpos : 0 < β := by linarith
  have : NeZero w := ⟨by omega⟩
  let r := screenBase n L j₀ H β
  have hr : 0 < r := by
    unfold r screenBase
    exact pow_pos (by omega) _
  let B := Classical.choose (hcomp P.totalDegree) / (n : ℝ) *
    rotorCoeffNorm P * rotorCoeffNorm P * (w : ℝ) ^ 2
  have hB : 0 ≤ B := by
    have := (Classical.choose_spec (hcomp P.totalDegree)).1
    unfold B rotorCoeffNorm
    positivity
  refine ⟨B * C, by positivity, fun t ht => ⟨moment_nonneg D t f, ?_⟩⟩
  let F : C(Config (Fin w) n, ℝ) := ⟨_, continuous_massRowPolynomial P⟩
  have hconv := hlim n hn β hβpos w hw₃ D ψ hψ F t ht f hf
  have hseq := tendsto_cylinder_lengths a r hr
  have hl := hconv.comp hseq
  apply le_of_tendsto hl
  have hev := hseq.eventually (eventually_ge_atTop (2*t))
  filter_upwards [hev] with k hk
  let s := 2 ^ (a + k) * r
  have hs : 3 ≤ s := by change 2*t ≤ s - 3 at hk; omega
  have hst : 2*t ≤ s := by change 2*t ≤ s - 3 at hk; omega
  have hlen : s - 3 + 3 = s := by omega
  change covariance (fun q => F (massCylinderRow 0 q))
    (fun q => F (massCylinderRow t q)) (torusLaw β (s - 3 + 3) w n) ≤ _
  suffices hb : ∀ (u : ℕ) [NeZero u], u = s →
      covariance (fun q => F (massCylinderRow 0 q))
        (fun q => F (massCylinderRow t q)) (torusLaw β u w n) ≤
        B * C * Real.exp (-(c * t / rBeta n β)) from hb _ hlen
  intro u _ hu
  subst u
  have hae : A₀ ≤ 2 ^ (a + k) :=
    ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hG (x y : Site s w) (hxy : t ≤ siteDist x y) :
      (∫ q, ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ ∂torusLaw β s w n) ≤
        C * Real.exp (-(c * t / rBeta n β)) := by
    have hb := (hd (a+k) a s w hae ha rfl hw x y).2
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have ht' : (t : ℝ) ≤ siteDist x y := by exact_mod_cast hxy
    have hpos : 0 < rBeta n β := Real.exp_pos _
    rw [← neg_div]
    apply (div_le_div_iff_of_pos_right hpos).2
    linarith [mul_le_mul_of_nonneg_left ht' hc.le]
  have hb := row_covariance_bound hcomp hn hβpos.le hs hw₃ ht hst P hG
  change _ ≤ B * (C * Real.exp (-(c * t / rBeta n β))) at hb
  rw [← mul_assoc] at hb
  exact hb

end SigmaModel
