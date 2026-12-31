module

public import SigmaModel.Proofs.Count.IntrinsicSmooth.Translation
public import SigmaModel.Proofs.Count.IntrinsicSmooth.Reading
public import SigmaModel.Proofs.Count.IntrinsicPolynomial.Reading
public import SigmaModel.Proofs.Drift.FiniteSide.SmoothResponse
public import SigmaModel.Proofs.Drift.FiniteSide.ResponseAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# CountIntrinsicSmooth (L6913–L6919, L6944)

The short lifted terms inherit translation invariance from the bulk. Their
weighted Hessian pairs vanish by the affine tests. At fixed scales the remaining
origin-row moment is bounded by a polynomial times an exponential load tail.
-/

public section

namespace SigmaModel.CountIntrinsicSmooth

open Classical Filter DriftFiniteSide
open scoped Topology

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

private theorem small_term_smooth {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u δ w : ℝ} (hu : 0 < u) (hF : F.IsRegular T 8 M u 64 δ)
    (o : G) (p : Finset G × Finset (EdgeOf G)) {e v : Amb n} (h : IsFrame e v) :
    ContDiffAt ℝ 2 (fun θ =>
      if HasSmallLift T w p.1 then termAngles (F o p.1 p.2) h θ else 0) 0 := by
  by_cases hp : HasSmallLift T w p.1
  · have hs : ContDiffAt ℝ 2 (termAngles (F o p.1 p.2) h) 0 :=
      (termAngles_smooth hF hu o p.1 p.2 h).of_le (by norm_num)
    simpa only [hp, ite_true] using hs
  · simp only [hp, ite_false]
    exact contDiffAt_const

theorem smallAnglesSum_smooth {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u δ w : ℝ} (hu : 0 < u) (hF : F.IsRegular T 8 M u 64 δ)
    {e v : Amb n} (h : IsFrame e v) :
    ContDiffAt ℝ 2 (smallAnglesSum T w F h) 0 :=
  ContDiffAt.sum fun o _ => ContDiffAt.sum fun p _ => small_term_smooth hu hF o p h

theorem smallAnglesSum_hessian {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u δ w : ℝ} (hu : 0 < u) (hF : F.IsRegular T 8 M u 64 δ)
    {e v : Amb n} (h : IsFrame e v) (x y : G → ℝ) :
    angleHessian (smallAnglesSum T w F h) x y =
      ∑ o, ∑ p : Finset G × Finset (EdgeOf G),
        if HasSmallLift T w p.1 then angleHessian (termAngles (F o p.1 p.2) h) x y else 0 := by
  unfold smallAnglesSum
  rw [angleHessian_sum Finset.univ (fun o _ =>
    ContDiffAt.sum fun p _ => small_term_smooth hu hF o p h)]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [angleHessian_sum Finset.univ (fun p _ => small_term_smooth hu hF o p h)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : HasSmallLift T w p.1
  · simp only [hp, ite_true]
  · simp only [hp, ite_false, angleHessian_constant]

theorem small_response_zero (hPair : CountSmallTermPair.Stmt)
    {T : Periods G} {M : ℕ} {w u δ ω : ℝ} (hw : 4 ≤ w) (hT : T.Long w)
    (hu : 0 < u) {D : BulkPart ℝ n} {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    {sym : Finset (Bool × Bool × Bool)} (hsym : turnCodes ⊆ sym)
    (hD : D.IsRegular sym 8 M u 64 δ ω)
    (hF : F.IsRegular T 8 M u 64 δ) (hA : D.Agrees T w F K)
    (d2 : G → ℝ)
    (hd : ∀ Q : Finset Lattice, IsSmallSet w Q →
      ∀ x ∈ Q, ∀ y ∈ Q, d2 (T.proj y - T.proj x) = euclNorm (y - x) ^ 2)
    {e v : Amb n} (h : IsFrame e v) :
    angleResponse d2 (smallAnglesSum T w F h) = 0 := by
  unfold smallAnglesSum
  rw [angleResponse_sum d2 Finset.univ (fun o _ =>
    ContDiffAt.sum fun p _ => small_term_smooth hu hF o p h)]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [angleResponse_sum d2 Finset.univ (fun p _ => small_term_smooth hu hF o p h)]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : HasSmallLift T w p.1
  · obtain ⟨Q, hQ, hQP⟩ := hp
    have hs : ContDiffAt ℝ 2 (termAngles (F o p.1 p.2) h) 0 :=
      (termAngles_smooth hF hu o p.1 p.2 h).of_le (by norm_num)
    have hpairs := hPair T M w u δ ω hw hT hF.scale_pos hu D F K sym
      hsym hD hF hA p.1 Q hQ hQP o p.2 d2 (hd Q hQ) e v h
    have he (x y : G) :
        angleHessian (termAngles (F o p.1 p.2) h) (Pi.single x 1) (Pi.single y 1) =
          deriv (fun t : ℝ => deriv (fun r : ℝ =>
            F o p.1 p.2 (fun z => tilt h
              (t * (Pi.single x 1 : G → ℝ) z + r * (Pi.single y 1 : G → ℝ) z))) 0) 0 := by
      rw [← mixed_deriv_eq_angleHessian hs]
      rfl
    have hp' : HasSmallLift T w p.1 := ⟨Q, hQ, hQP⟩
    simp only [hp', ite_true, angleResponse_eq_average, averageResponse, he, hpairs, mul_zero]
  · simp only [hp, ite_false, angleResponse_const]

theorem small_row_zero (hPair : CountSmallTermPair.Stmt)
    {T : Periods G} {M : ℕ} {w u δ ω : ℝ} (hw : 4 ≤ w) (hT : T.Long w)
    (hu : 0 < u) {D : BulkPart ℝ n} {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    {sym : Finset (Bool × Bool × Bool)} (hsym : turnCodes ⊆ sym)
    (hD : D.IsRegular sym 8 M u 64 δ ω)
    (hF : F.IsRegular T 8 M u 64 δ) (hA : D.Agrees T w F K)
    (d2 : G → ℝ)
    (hd : ∀ Q : Finset Lattice, IsSmallSet w Q →
      ∀ x ∈ Q, ∀ y ∈ Q, d2 (T.proj y - T.proj x) = euclNorm (y - x) ^ 2)
    {e v : Amb n} (h : IsFrame e v) :
    -(1 / 4) * ∑ y : G, d2 y *
      angleHessian (smallAnglesSum T w F h) (Pi.single 0 1) (Pi.single y 1) = 0 := by
  have hc := small_response_zero hPair hw hT hu hsym hD hF hA d2 hd h
  rw [angleResponse_eq_average, averageResponse_eq_row _ _
    (CountIntrinsicPolynomial.angleHessian_translate (smallAnglesSum_smooth hu hF h)
      (smallAnglesSum_translate hD hF hA hw hT h))] at hc
  exact hc


private theorem full_hessian {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u δ : ℝ} (hu : 0 < u) (hF : F.IsRegular T 8 M u 64 δ)
    {e v : Amb n} (h : IsFrame e v) (x y : G → ℝ) :
    angleHessian (smoothAnglesSum F h) x y = ∑ o, ∑ p : Finset G × Finset (EdgeOf G),
      angleHessian (termAngles (F o p.1 p.2) h) x y := by
  have hs (o : G) (p : Finset G × Finset (EdgeOf G)) :
      ContDiffAt ℝ 2 (termAngles (F o p.1 p.2) h) 0 :=
    (termAngles_smooth hF hu o p.1 p.2 h).of_le (by norm_num)
  unfold smoothAnglesSum
  rw [angleHessian_sum Finset.univ (fun o _ => ContDiffAt.sum fun p _ => hs o p)]
  exact Finset.sum_congr rfl fun o _ => angleHessian_sum Finset.univ (fun p _ => hs o p) _ _

private theorem hessian_large_bound {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u δ w : ℝ} (hw : 4 ≤ w) (hT : T.Long w) (hu : 0 < u)
    (hF : F.IsRegular T 8 M u 64 δ) {e v : Amb n} (h : IsFrame e v) (x y : G) :
    |angleHessian (smoothAnglesSum F h) (Pi.single x 1) (Pi.single y 1) -
      angleHessian (smallAnglesSum T w F h) (Pi.single x 1) (Pi.single y 1)| ≤
      (Fintype.card G : ℝ) * (δ / u ^ 2 * Real.exp (-(4 * w / M))) := by
  rw [full_hessian hu hF h, smallAnglesSum_hessian hu hF h, ← Finset.sum_sub_distrib]
  let J (o : G) (p : Finset G × Finset (EdgeOf G)) :=
    angleHessian (termAngles (F o p.1 p.2) h) (Pi.single x 1) (Pi.single y 1)
  let B := δ / u ^ 2 * Real.exp (-(4 * w / M))
  have hs (o : G) :
      |(∑ p, J o p) - ∑ p, if HasSmallLift T w p.1 then J o p else 0| ≤ B := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he (p : Finset G × Finset (EdgeOf G)) :
        |J o p - (if HasSmallLift T w p.1 then J o p else 0)| =
          if HasSmallLift T w p.1 then 0 else |J o p| := by
      by_cases hp : HasSmallLift T w p.1 <;> simp [hp]
    simp only [he]
    exact smooth_large_jet_sum hT hw hF.scale_pos hu hF o x y h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun o _ => hs o).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B])

open Classical in
theorem smooth_countMoment_bound (hPair : CountSmallTermPair.Stmt)
    {w M n : ℕ} [NeZero w] {u δ ω : ℝ} (hw : 4 ≤ (w : ℝ))
    (hu : 0 < u) {D : BulkPart ℝ n}
    {F : TermFamily ℝ n (Site w w)} {K : WeightFamily ℝ n (Site w w)}
    (hD : D.IsRegular turnCodes 8 M u 64 δ ω)
    (hF : F.IsRegular (Periods.square w w) 8 M u 64 δ)
    (hA : D.Agrees (Periods.square w w) w F K)
    {e v : Amb n} (h : IsFrame e v) :
    |countMoment h (fun q => ∑ o, ∑ P, ∑ E,
      if (Periods.square w w).Short u E q then F o P E q else 0)| ≤
      (δ / u ^ 2 / 4) * ((w : ℝ) ^ 6 * Real.exp (-(4 * (w : ℝ) / M))) := by
  let T := Periods.square w w
  have hT : T.Long w := Periods.long_square w w w le_rfl le_rfl
  have hd (Q : Finset Lattice) (hQ : IsSmallSet (w : ℝ) Q)
      (x : Lattice) (hx : x ∈ Q) (y : Lattice) (hy : y ∈ Q) :
      sqNorm (T.proj y - T.proj x) = euclNorm (y - x) ^ 2 := by
    rw [← map_sub]
    exact sqNorm_proj_eq_of_near _ (smallSupport_diameter hQ hx hy)
  have hzero := small_row_zero hPair hw hT hu (show turnCodes ⊆ turnCodes from fun _ hx => hx)
    hD hF hA sqNorm hd h
  let U := smoothAnglesSum F h
  let V := smallAnglesSum T w F h
  let C (x : Site w w) : Site w w → ℝ :=
    letI : DecidableEq (Site w w) := Classical.decEq _
    Pi.single x 1
  have hC (x : Site w w) : C x = Pi.single x 1 := by
    funext z
    by_cases hz : z = x <;> simp [C, hz]
  change -(1 / 4) * ∑ y : Site w w, sqNorm y * angleHessian V (C 0) (C y) = 0 at hzero
  simp only [hC] at hzero
  have he : (fun θ : Site w w → ℝ =>
      ∑ o, ∑ P, ∑ E, if T.Short u E (fun x => tilt h (θ x))
        then F o P E (fun x => tilt h (θ x)) else 0) =ᶠ[𝓝 0] U := by
    filter_upwards [chords_eventually_short T hu h] with θ hθ
    have ht (E : Finset (EdgeOf (Site w w))) :
        T.Short u E (fun x => tilt h (θ x)) := fun x _ => (hθ x).le
    simp only [ht, ite_true, U, smoothAnglesSum, termAngles, Fintype.sum_prod_type]
  rw [countMoment_eq_row_of_eventuallyEq h _ (smoothAnglesSum_smooth hu hF h) he]
  let J (y : Site w w) :=
    angleHessian U (Pi.single 0 1) (Pi.single y 1) -
      angleHessian V (Pi.single 0 1) (Pi.single y 1)
  have hr : -(1 / 4) * ∑ y : Site w w, sqNorm y *
      angleHessian U (Pi.single 0 1) (Pi.single y 1) =
      -(1 / 4) * ∑ y : Site w w, sqNorm y * J y := by
    simp only [J, mul_sub, Finset.sum_sub_distrib]
    rw [hzero, sub_zero]
  rw [hr, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  let B := δ / u ^ 2 * Real.exp (-(4 * (w : ℝ) / M))
  have hc : (Fintype.card (Site w w) : ℝ) = (w : ℝ) ^ 2 := by
    simp [Site, pow_two]
  have hJ (y : Site w w) : |J y| ≤ (Fintype.card (Site w w) : ℝ) * B := by
    have hz := hessian_large_bound hw hT hu hF h 0 y
    change |angleHessian U (C 0) (C y) - angleHessian V (C 0) (C y)| ≤
      (Fintype.card (Site w w) : ℝ) * B at hz
    simpa only [hC, J] using hz
  have ht : |∑ y : Site w w, sqNorm y * J y| ≤
      (Fintype.card (Site w w) : ℝ) * ((w : ℝ) ^ 2 *
        ((Fintype.card (Site w w) : ℝ) * B)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Site w w, (w : ℝ) ^ 2 * ((Fintype.card (Site w w) : ℝ) * B) :=
        Finset.sum_le_sum fun y _ => by
          rw [abs_mul]
          exact mul_le_mul (sqNorm_abs_le_side_sq y) (hJ y) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left ht (by norm_num)).trans_eq ?_
  rw [hc]
  dsimp [B]
  ring


end SigmaModel.CountIntrinsicSmooth

namespace SigmaModel

open CountIntrinsicSmooth Filter
open scoped Topology

theorem CountIntrinsicSmooth.proof : CountIntrinsicSmooth.Stmt := by
  intro hPair n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h r hr
  have hcast : Tendsto (fun w : ℕ => ((w + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have he (x : ℝ) : x ^ (6 : ℝ) * Real.exp (-(4 / (M : ℝ)) * x) =
      x ^ (6 : ℕ) * Real.exp (-(4 * x / (M : ℝ))) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 2
    ring
  have hdecay : Tendsto (fun x : ℝ => x ^ 6 * Real.exp (-(4 * x / (M : ℝ)))) atTop (𝓝 0) := by
    simpa only [he] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) (4 / (M : ℝ)) (by positivity)
  have hlim : Tendsto (fun w : ℕ => (δ / u ^ 2 / 4) *
      (((w + 3 : ℕ) : ℝ) ^ 6 * Real.exp (-(4 * ((w + 3 : ℕ) : ℝ) / M))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hdecay.comp hcast).const_mul (δ / u ^ 2 / 4)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun w => abs_nonneg _) ?_ hlim
  filter_upwards [hr, eventually_ge_atTop (1 : ℕ)] with w hw hw'
  obtain ⟨F, K, hF, hK, hA, hd, hrw⟩ := hw
  rw [hrw]
  have hA' : Y.Agrees (Periods.square (w + 3) (w + 3)) ((w + 3 : ℕ) : ℝ) F K := by
    simpa using hA
  exact smooth_countMoment_bound hPair (by exact_mod_cast (show 4 ≤ w + 3 by omega))
    hu hY hF hA' h

end SigmaModel
