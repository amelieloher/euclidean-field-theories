module

public import Phi44Eps.Statements.S9.Amplitude
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Localised test functions (paper, Lemma 10.6, lines 3585–3612)

Bounds for the derivatives of order at most two at a point (`HasJet`), a smooth profile `ψ` of integral one (`IsLocProfile`), and the property `IsLoc ψ w q`: near each centre `b` the
function `q ψ(· - b)` is `w b` times a unit test at `b`. Unit tests, products of translated unit tests and constants have it.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Topology

namespace Phi44Eps.Proofs.KernelNorm

/-- The derivatives of order at most two of `f` at `z` have norm at most `A`. -/
@[expose] public def HasJet (A : ℝ) (f : Space → ℝ) (z : Space) : Prop := ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f z‖ ≤ A

public theorem HasJet.nonneg {A : ℝ} {f : Space → ℝ} {z : Space} (h : HasJet A f z) : 0 ≤ A := (norm_nonneg _).trans (h 0 (by decide))

public theorem HasJet.mono {A B : ℝ} {f : Space → ℝ} {z : Space} (h : HasJet A f z) (hAB : A ≤ B) : HasJet B f z := fun k hk => (h k hk).trans hAB

public theorem HasJet.abs_le {A : ℝ} {f : Space → ℝ} {z : Space} (h : HasJet A f z) : |f z| ≤ A := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h 0 (by decide)

public theorem HasJet.mul {A B : ℝ} {f g : Space → ℝ} {z : Space} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (h : HasJet A f z) (h' : HasJet B g z) :
    HasJet (4 * A * B) (fun y => f y * g y) z := by
  intro k hk
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast hk)).trans ?_
  have hA := h.nonneg
  have hB := h'.nonneg
  calc
    _ ≤ ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      rw [mul_assoc]
      gcongr
      · exact h m (by omega)
      · exact h' (k - m) (by omega)
    _ = (2 : ℝ) ^ k * (A * B) := by
      rw [← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
    _ ≤ 4 * (A * B) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
    _ = 4 * A * B := by ring

public theorem HasJet.of_eventually_zero {f : Space → ℝ} {z : Space} (h : f =ᶠ[𝓝 z] fun _ => 0) : HasJet 0 f z := by
  intro k _
  have := (h.iteratedFDeriv ℝ k).self_of_nhds
  rw [this]
  simp

public theorem HasJet.comp_sub {A : ℝ} {f : Space → ℝ} {z v : Space} (h : HasJet A f (z - v)) : HasJet A (fun y => f (y - v)) z := by
  intro k hk
  rw [iteratedFDeriv_comp_sub]
  exact h k hk

public theorem HasJet.comp_add {A : ℝ} {f : Space → ℝ} {z v : Space} (h : HasJet A f (z + v)) : HasJet A (fun y => f (y + v)) z := by
  intro k hk
  rw [iteratedFDeriv_comp_add_right]
  exact h k hk

public theorem hasJet_one (z : Space) : HasJet 1 (fun _ => 1) z := by
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']
    simp

/-- The coordinate bounds of a unit test give operator norms. (From `Phi44Eps/Proofs/S9/Amplitude/Forms.lean`.) -/
public theorem hasJet_unitTest {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) (z : Space) : HasJet 9 q z := by
  intro k hk
  let L := iteratedFDeriv ℝ k q z
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change ‖L‖ ≤ 9
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v => ?_
  have hrepr (i : Fin k) : (∑ j, ((v i) j) • e j) = v i := by
    simpa only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using
      e.sum_repr (v i)
  have heval (j : Fin k → Fin 3) : ‖L (fun i => e (j i))‖ ≤ 1 := by
    simpa only [L, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Real.norm_eq_abs, coordDeriv] using hq.bound k hk j z
  have hv : L v = ∑ j : Fin k → Fin 3, (∏ i, (v i) (j i)) * L (fun i => e (j i)) := by
    calc
      L v = L.toMultilinearMap (fun i => ∑ j, (v i) j • e j) := by simp only [hrepr]; rfl
      _ = _ := by
        rw [L.toMultilinearMap.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  calc
    ‖L v‖ ≤ ∑ j : Fin k → Fin 3, ‖(∏ i, (v i) (j i)) * L (fun i => e (j i))‖ := by
      rw [hv]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin k → Fin 3, ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (by positivity) (heval j) |>.trans
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (j i))
    _ = (3 : ℝ) ^ k * ∏ i, ‖v i‖ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 9 * ∏ i, ‖v i‖ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)) (by positivity)

public theorem unitTest_abs_le {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) (z : Space) : |q z| ≤ 1 := by
  simpa only [coordDeriv, iteratedFDeriv_zero_apply] using hq.bound 0 (by decide) Fin.elim0 z

public theorem unitTest_compact {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) : HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 1) fun z hz => by
    by_contra h
    exact hz (hq.eq_zero z (lt_of_not_ge (fun hle => h (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hle))))

public theorem unitTest_zero (a : Space) : IsUnitTest a fun _ => 0 where
  contDiff := contDiff_const
  eq_zero _ _ := rfl
  bound k _ i z := by simp [coordDeriv]

/-- A function near `b` with the bound `A > 0` for its derivatives is `A` times a unit test. -/
public theorem unitTest_of_hasJet {A : ℝ} (hA : 0 < A) {b : Space} {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (h0 : ∀ z, 1 < ‖z - b‖ → f z = 0) (hj : ∀ z, HasJet A f z) :
    IsUnitTest b fun z => A⁻¹ * f z where
  contDiff := contDiff_const.mul hf
  eq_zero z hz := by rw [h0 z hz, mul_zero]
  bound k hk i z := by
    have h1 : |coordDeriv i f z| ≤ A := (hj z k hk).trans' (by
      simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one,
        Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ k f z).le_opNorm (fun t => EuclideanSpace.single (i t) 1))
    have h2 : coordDeriv i (fun z => A⁻¹ * f z) z = A⁻¹ * coordDeriv i f z := by
      change iteratedFDeriv ℝ k (A⁻¹ • f) z (fun t => EuclideanSpace.single (i t) 1) = _
      rw [iteratedFDeriv_const_smul_apply (hf |>.of_le (by exact_mod_cast hk) |>.contDiffAt)]
      rfl
    rw [h2, abs_mul, abs_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul]
    exact (div_le_one hA).2 h1

/-! ### The profile -/

/-- A nonnegative `C²` function of integral one that vanishes outside the unit ball, with a bound `P` for its derivatives (line 3589). -/
public structure IsLocProfile (ψ : Space → ℝ) (P : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  nonneg : ∀ z, 0 ≤ ψ z
  integral : ∫ z, ψ z = 1
  eq_zero : ∀ z, 1 < ‖z‖ → ψ z = 0
  pos : 0 < P
  jet : ∀ z, HasJet P ψ z

public theorem exists_locProfile : ∃ (ψ : Space → ℝ) (P : ℝ), IsLocProfile ψ P := by
  let f : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ 2 (f.normed volume) := f.contDiff_normed (n := 2)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (f.normed volume) x‖ ≤ B := by
    have h (k : ℕ) (hk : k ≤ 2) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (f.normed volume) x‖ ≤ B :=
      ((f.hasCompactSupport_normed (μ := volume)).iteratedFDeriv k).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (by exact_mod_cast hk))
    obtain ⟨B0, h0⟩ := h 0 (by decide)
    obtain ⟨B1, h1⟩ := h 1 (by decide)
    obtain ⟨B2, h2⟩ := h 2 (by decide)
    have p0 := (norm_nonneg _).trans (h0 0)
    have p1 := (norm_nonneg _).trans (h1 0)
    have p2 := (norm_nonneg _).trans (h2 0)
    refine ⟨B0 + B1 + B2, by positivity, fun k hk x => ?_⟩
    interval_cases k
    · linarith only [h0 x, p1, p2]
    · linarith only [h1 x, p0, p2]
    · linarith only [h2 x, p0, p1]
  refine ⟨f.normed volume, B + 1, hs, fun z => f.nonneg_normed z, f.integral_normed, fun z hz => ?_, by linarith only [hB.1], fun z k hk => ?_⟩
  · have : z ∉ Function.support (f.normed volume) := by
      rw [f.support_normed_eq]
      simpa [f] using hz.le
    simpa using this
  · linarith only [hB.2 k hk z]

public theorem IsLocProfile.hasCompactSupport {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) : HasCompactSupport ψ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz => by
    by_contra h
    exact hz (hψ.eq_zero z (lt_of_not_ge (fun hle => h (by simpa using hle))))

public theorem IsLocProfile.integrable {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) : Integrable ψ :=
  hψ.contDiff.continuous.integrable_of_hasCompactSupport hψ.hasCompactSupport

public theorem IsLocProfile.unitTest {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) : IsUnitTest 0 fun z => P⁻¹ * ψ z :=
  unitTest_of_hasJet hψ.pos hψ.contDiff (fun z hz => hψ.eq_zero z (by simpa using hz)) hψ.jet

/-! ### Localisation of a test function -/

/-- Near each centre `b` the function `q ψ(· - b)` is `w b` times a unit test at `b`. -/
@[expose] public def IsLoc (ψ : Space → ℝ) (w : Space → ℝ) (q : Space → ℝ) : Prop :=
  ∀ b, 0 ≤ w b ∧ ∃ u, IsUnitTest b u ∧ ∀ z, q z * ψ (z - b) = w b * u z

public theorem isLoc_of_hasJet {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) {w q : Space → ℝ} (hq : ContDiff ℝ 2 q)
    (h : ∀ b z, ‖z - b‖ ≤ 1 → HasJet (w b) q z) : IsLoc ψ (fun b => 4 * w b * P) q := by
  intro b
  have hw : 0 ≤ w b := (h b b (by simp)).nonneg
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) hw) hψ.pos.le, ?_⟩
  have hψb : ContDiff ℝ 2 fun z => ψ (z - b) := hψ.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0 (z : Space) (hz : 1 < ‖z - b‖) : q z * ψ (z - b) = 0 := by rw [hψ.eq_zero _ hz, mul_zero]
  rcases hw.eq_or_lt with hw0 | hw0
  · refine ⟨fun _ => 0, unitTest_zero b, fun z => ?_⟩
    rw [mul_zero]
    by_cases hz : ‖z - b‖ ≤ 1
    · have := (h b z hz).abs_le
      rw [← hw0] at this
      rw [abs_nonpos_iff.1 this, zero_mul]
    · exact h0 z (lt_of_not_ge hz)
  · have hA : 0 < 4 * w b * P := mul_pos (mul_pos (by norm_num) hw0) hψ.pos
    refine ⟨_, unitTest_of_hasJet hA (hq.mul hψb) h0 fun z => ?_, fun z => (mul_inv_cancel_left₀ hA.ne' _).symm⟩
    by_cases hz : ‖z - b‖ ≤ 1
    · exact (h b z hz).mul hq hψb (hψ.jet (z - b)).comp_sub
    · refine (HasJet.of_eventually_zero ?_).mono hA.le
      have : ∀ᶠ y in 𝓝 z, 1 < ‖y - b‖ :=
        (show Continuous fun y : Space => ‖y - b‖ by fun_prop).continuousAt.eventually (eventually_gt_nhds (lt_of_not_ge hz))
      filter_upwards [this] with y hy using h0 y hy

/-- The indicator of the ball of radius two around `a`. -/
@[expose] public def nearOne (a b : Space) : ℝ := open Classical in if ‖b - a‖ ≤ 2 then 1 else 0

public theorem hasJet_unitTest_near {a b z : Space} {q : Space → ℝ} (hq : IsUnitTest a q) (hz : ‖z - b‖ ≤ 1) : HasJet (9 * nearOne a b) q z := by
  unfold nearOne
  split_ifs with h
  · simpa using hasJet_unitTest hq z
  · rw [mul_zero]
    refine HasJet.of_eventually_zero ?_
    have h1 : 1 < ‖z - a‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub b z a
      rw [norm_sub_rev b z] at this
      linarith only [this, hz, lt_of_not_ge h]
    have : ∀ᶠ y in 𝓝 z, 1 < ‖y - a‖ :=
      (show Continuous fun y : Space => ‖y - a‖ by fun_prop).continuousAt.eventually (eventually_gt_nhds h1)
    filter_upwards [this] with y hy using hq.eq_zero y hy

/-- Unit tests are localised near their centres. -/
public theorem isLoc_unitTest {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) {a : Space} {q : Space → ℝ} (hq : IsUnitTest a q) :
    IsLoc ψ (fun b => 4 * (9 * nearOne a b) * P) q :=
  isLoc_of_hasJet hψ hq.contDiff fun _ _ hz => hasJet_unitTest_near hq hz

public theorem isLoc_one {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) : IsLoc ψ (fun _ => 4 * 1 * P) fun _ => 1 :=
  isLoc_of_hasJet hψ contDiff_const fun _ z _ => hasJet_one z

/-- Products of translated unit tests (line 3608). -/
public theorem isLoc_prod {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) {ι : Type*} (s : Finset ι) {a y : ι → Space} {q : ι → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) : IsLoc ψ (fun b => 4 * (∏ i ∈ s, 36 * nearOne (a i) (b + y i)) * P) fun z => ∏ i ∈ s, q i (z + y i) := by
  classical
  have hc (i : ι) : ContDiff ℝ 2 fun z => q i (z + y i) := (hq i).contDiff.comp (contDiff_id.add contDiff_const)
  refine isLoc_of_hasJet hψ (contDiff_prod fun i _ => hc i) fun b z hz => ?_
  induction s using Finset.induction_on with
  | empty => simpa using hasJet_one z
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have h1 : HasJet (9 * nearOne (a i) (b + y i)) (fun z => q i (z + y i)) z :=
      (hasJet_unitTest_near (hq i) (by rwa [add_sub_add_right_eq_sub])).comp_add
    have := h1.mul (hc i) (contDiff_prod fun i _ => hc i) ih
    exact this.mono (le_of_eq (by ring))

end Phi44Eps.Proofs.KernelNorm
