module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.Independence.Integration
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc03

/-!
# YMFlow.Lib.Misc.Misc04

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Legendre.Box`
- `YMFlow.M1.Proofs.Legendre.Transverse`
- `YMFlow.M1.Proofs.LinkRP.Geom`
- `YMFlow.M1.Proofs.Marginal.Cond`
- `YMFlow.M1.Proofs.Marginal.Geom`
- `YMFlow.M1.Proofs.Mean.Jensen`
- `YMFlow.M1.Proofs.Mixed.Calc`
- `YMFlow.M1.Proofs.PolyZero.Norm`
- `YMFlow.M1.Proofs.Realise.Local`
- `YMFlow.M1.Proofs.Rows.Real`
- `YMFlow.M1.Proofs.Scaling.Numeric`
- `YMFlow.M1.Proofs.SmallFine.Grow`
- `YMFlow.M1.Proofs.SmallFine.Meas`
- `YMFlow.M1.Proofs.SmallFine.Noise`
- `YMFlow.M1.Proofs.Symbols.Change`
- `YMFlow.M1.Proofs.Tail.Hol`
- `YMFlow.M1.Proofs.Tail.Indep`
- `YMFlow.M1.Proofs.Taylor.Act2`
- `YMFlow.M1.Proofs.Taylor.Quad`
- `YMFlow.M1.Proofs.Taylor.Schur`
- `YMFlow.M1.Proofs.Taylor.TbarFacts`
- `YMFlow.M1.Proofs.TreePoly.Norm`
- `YMFlow.M1.Proofs.Witness.PiMap`
- `YMFlow.M2.Proofs.Covariant.Shift`
- `YMFlow.M2.Proofs.LaplaceRadius.Pos`
- `YMFlow.M2.Proofs.TaylorRules.Slice`
- `YMFlow.M1.Proofs.Byparts.Meas`
- `YMFlow.M1.Proofs.Chessboard.Axis`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open Filter Topology
open YMFlow

theorem overlapN_le (n : ℕ) (z : Pt ℤ) : overlapN n z ≤ n ^ 4 :=
  (Finset.card_filter_le _ _).trans (YMFlow.Lib.Graphs.card_boxN n).le

theorem overlapN_ge (n M : ℕ) (z : Pt ℤ) (hz : ∀ a, (z a).natAbs ≤ M) :
    (n - 2 * M) ^ 4 ≤ overlapN n z := by
  have hsub : (Fintype.piFinset fun _ : Dir => Finset.Ico (M : ℤ) ((n : ℤ) - M)) ⊆
      (boxN n).filter fun x => x + z ∈ boxN n := by
    intro x hx
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
    simp only [Finset.mem_filter, mem_boxN, Pi.add_apply]
    refine ⟨fun a => ⟨by linarith [(hx a).1, (Nat.cast_nonneg M : (0 : ℤ) ≤ M)], by
      linarith [(hx a).2, (Nat.cast_nonneg M : (0 : ℤ) ≤ M)]⟩, fun a => ?_⟩
    have h1 := hz a
    have h2 : -(M : ℤ) ≤ z a ∧ z a ≤ M := by omega
    constructor <;> linarith [(hx a).1, (hx a).2, h2.1, h2.2]
  refine le_trans ?_ (Finset.card_le_card hsub)
  simp [Fintype.card_piFinset]
  rw [Nat.sub_sub, ← two_mul]

theorem tendsto_overlap (z : Pt ℤ) :
    Tendsto (fun n : ℕ => (overlapN n z : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 1) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a, (z a).natAbs ≤ M :=
    ⟨∑ a, (z a).natAbs, fun a => Finset.single_le_sum (f := fun a => (z a).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have hlow : Tendsto (fun n : ℕ => (1 - 2 * (M : ℝ) / n) ^ 4) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) - 2 * (M : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * (M : ℝ)) |>.const_sub 1
    simpa [div_eq_mul_inv] using this.pow 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * M), eventually_gt_atTop 0] with n hn hpos
    have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
    have h1 := overlapN_ge n M z hM
    have h2 : ((n - 2 * M : ℕ) : ℝ) = n - 2 * M := by
      rw [Nat.cast_sub hn]; push_cast; ring
    have h3 : ((n - 2 * M : ℕ) : ℝ) ^ 4 ≤ overlapN n z := by exact_mod_cast h1
    rw [h2] at h3
    rw [le_div_iff₀ (by positivity)]
    have : (1 - 2 * (M : ℝ) / n) ^ 4 * (n : ℝ) ^ 4 = ((n : ℝ) - 2 * M) ^ 4 := by
      rw [← mul_pow]; congr 1; field_simp
    rw [this]
    exact h3
  · filter_upwards [eventually_gt_atTop 0] with n hpos
    have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_le_one (by positivity)]
    exact_mod_cast overlapN_le n z

/-- `n⁻⁴ ∑_{x,x'∈[0,n)⁴} F(x'-x) → ∑_z F(z)` for a summable `F`. -/
theorem tendsto_box_sum (F : Pt ℤ → ℂ) (hF : Summable fun z => ‖F z‖) :
    Tendsto (fun n : ℕ => ((n : ℂ) ^ 4)⁻¹ * ∑ x ∈ boxN n, ∑ x' ∈ boxN n, F (x' - x)) atTop
      (𝓝 (∑' z, F z)) := by
  have hinner : ∀ (n : ℕ) (x : Pt ℤ), ∑ x' ∈ boxN n, F (x' - x) =
      ∑' z, if x + z ∈ boxN n then F z else 0 := by
    intro n x
    have h1 := (Equiv.addLeft x).tsum_eq (fun y => if y ∈ boxN n then F (y - x) else 0)
    simp only [Equiv.coe_addLeft, add_sub_cancel_left] at h1
    rw [h1, tsum_eq_sum (s := boxN n) (fun y hy => by simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have hsumm : ∀ (n : ℕ) (x : Pt ℤ), Summable fun z => if x + z ∈ boxN n then F z else 0 := by
    intro n x
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hF)
    split_ifs <;> simp
  have hswap : ∀ n : ℕ, ∑ x ∈ boxN n, ∑ x' ∈ boxN n, F (x' - x) =
      ∑' z, (overlapN n z : ℂ) * F z := by
    intro n
    simp_rw [hinner]
    rw [← Summable.tsum_finsetSum (fun x _ => hsumm n x)]
    refine tsum_congr fun z => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [hswap, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (bound := fun z => ‖F z‖) hF (fun z => ?_) ?_
  · have h1 := ((Complex.continuous_ofReal.tendsto 1).comp (tendsto_overlap z)).mul_const (F z)
    simp only [Function.comp_apply, Complex.ofReal_one, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    rw [div_eq_inv_mul, mul_assoc]
  · filter_upwards [eventually_gt_atTop 0] with n hn k
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have : (overlapN n k : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast overlapN_le n k
    calc ((n : ℝ) ^ 4)⁻¹ * ((overlapN n k : ℝ) * ‖F k‖) = ((overlapN n k : ℝ) / (n : ℝ) ^ 4) * ‖F k‖ := by
          ring
      _ ≤ 1 * ‖F k‖ := by
          gcongr
          rw [div_le_one (by positivity)]
          exact this
      _ = ‖F k‖ := one_mul _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
open YMFlow

theorem dot_self_real (w : Dir → ℂ) : star w ⬝ᵥ w = (((star w ⬝ᵥ w).re : ℝ) : ℂ) := by
  have := (Matrix.isHermitian_one (n := Dir) (α := ℂ)).im_star_dotProduct_mulVec_self w
  simp only [one_mulVec] at this
  exact Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact this)

theorem vecMul_star_herm {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) (v : Dir → ℂ) :
    star v ᵥ* M = star (M *ᵥ v) := by
  rw [star_mulVec, hM.eq]

theorem projOf_mulVec (h x : Dir → ℂ) :
    projOf h *ᵥ x = ((star h ⬝ᵥ h)⁻¹ * (star h ⬝ᵥ x)) • h := by
  unfold projOf
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

theorem proj_mul_proj {h : Dir → ℂ} (hh : h ≠ 0) : projOf h * projOf h = projOf h := by
  rw [mul_projOf, projOf_mulVec_self hh]
  rfl

theorem vecMul_star_zero {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hH : Y.IsHermitian)
    (hY : Y *ᵥ h = 0) : star h ᵥ* Y = 0 := by
  rw [vecMul_star_herm hH, hY]
  simp

theorem pi_mul_Y {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0) :
    piOf h * Y = Y := by
  rw [piOf, Matrix.sub_mul, projOf_mul_eq_zero (vecMul_star_zero hH hY), sub_zero, Matrix.one_mul]

theorem Y_mul_pi {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hY : Y *ᵥ h = 0) :
    Y * piOf h = Y := by
  rw [piOf, Matrix.mul_sub, mul_projOf, hY, Matrix.mul_one]
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

theorem unit_apply_LinkRP (i k : Dir) : (YMFlow.unit i : Pt (Torus L)) k = if k = i then 1 else 0 := by
  simp [YMFlow.unit, Pi.single_apply]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Filter Topology
open YMFlow YMFlow.Marginal YMFlow.InfVol
variable {N : ℕ}

theorem rho_mem_Icc' (V : SU N) : 0 ≤ rho V ∧ rho V ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp [rho]
  · have hU := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
    have hdiag : ∀ i, ‖(V : Matrix (Fin N) (Fin N) ℂ) i i‖ ≤ 1 :=
      fun i => entry_norm_bound_of_unitary hU i i
    have hre : |((V : Matrix (Fin N) (Fin N) ℂ).trace).re| ≤ N := by
      calc |((V : Matrix (Fin N) (Fin N) ℂ).trace).re|
          ≤ ‖(V : Matrix (Fin N) (Fin N) ℂ).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i, ‖(V : Matrix (Fin N) (Fin N) ℂ) i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
        _ = N := by simp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h
    have h1 : ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N ≤ 1 := by
      rw [div_le_one hNpos]; exact (le_abs_self _).trans hre
    have h2 : -1 ≤ ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N := by
      rw [le_div_iff₀ hNpos]; linarith [neg_abs_le ((V : Matrix (Fin N) (Fin N) ℂ).trace).re]
    unfold rho
    constructor <;> linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.Marginal YMFlow.InfVol

theorem mem_plaqAround {Y : Finset (Link ℤ)} {p : Plaq ℤ} :
    p ∈ plaqAround Y ↔ ∃ k, p.links k ∈ Y := by
  constructor
  · intro h
    exact (Finset.mem_filter.1 h).2
  · rintro ⟨k, hk⟩
    refine Finset.mem_filter.2 ⟨?_, ⟨k, hk⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨p.links k, hk, ?_⟩
    rw [Finset.mem_image]
    obtain ⟨x, ⟨i, j⟩, hij⟩ := p
    fin_cases k
    · exact ⟨(0, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩
    · exact ⟨(1, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩
    · exact ⟨(2, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩
    · exact ⟨(0, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp [Plaq.links]⟩

theorem plaqPoints_finite (Y : Finset (Link ℤ)) : (plaqPoints Y).Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (plaqAround Y)) fun p _ =>
    Set.finite_iUnion fun k : Fin 4 => (Set.toFinite {(p.links k).1, (p.links k).tgt})) ?_
  rintro x ⟨p, hp, k, hk⟩
  simp only [Set.mem_iUnion]
  exact ⟨p, hp, k, by rcases hk with h | h <;> simp [h]⟩

/-- Reduction modulo `L` is injective on the vertices around `Y` for every large `L`. -/
theorem exists_bound (Y : Finset (Link ℤ)) :
    ∃ B : ℕ, ∀ L : ℕ+, B < (L : ℕ) → Set.InjOn (YMFlow.proj L) (plaqPoints Y) := by
  obtain ⟨B, hB⟩ := ((plaqPoints_finite Y).image fun x : Pt ℤ => Finset.univ.sup fun i => (x i).natAbs).bddAbove
  refine ⟨2 * B, fun L hL x hx y hy hxy => ?_⟩
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = (y i : ℤ) := congrFun hxy i
  have h2 : ((L : ℕ) : ℤ) ∣ x i - y i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  have hx' : (x i).natAbs ≤ B := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
    (hB ⟨x, hx, rfl⟩)
  have hy' : (y i).natAbs ≤ B := (Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)).trans
    (hB ⟨y, hy, rfl⟩)
  have : x i - y i = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
    rw [Int.abs_eq_natAbs]; omega)
  omega

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory

theorem integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hB x)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A multilinear form which is bounded by `M` on the unit ball has norm at most `M`. -/
theorem norm_multilinear_le_of_unit {i : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ m : Fin i → E, (∀ l, ‖m l‖ ≤ 1) → |f m| ≤ M) : ‖f‖ ≤ M := by
  refine f.opNorm_le_bound hM fun m => ?_
  by_cases hz : ∃ l, m l = 0
  · obtain ⟨l, hl⟩ := hz
    have : f m = 0 := f.map_coord_zero l hl
    rw [this, norm_zero]
    exact mul_nonneg hM (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · push Not at hz
    have hc : ∀ l, ‖m l‖ ≠ 0 := fun l => norm_ne_zero_iff.mpr (hz l)
    set m' : Fin i → E := fun l => (‖m l‖)⁻¹ • m l with hm'
    have hn : ∀ l, ‖m' l‖ ≤ 1 := fun l => by
      simp [hm', norm_smul, inv_mul_cancel₀ (hc l)]
    have hmm : m = fun l => ‖m l‖ • m' l := by
      funext l; simp [hm', smul_smul, mul_inv_cancel₀ (hc l)]
    have e : f m = (∏ l, ‖m l‖) • f m' := by
      conv_lhs => rw [hmm]
      exact f.map_smul_univ _ _
    rw [e, norm_smul, norm_prod, mul_comm, Real.norm_eq_abs]
    · simp only [norm_norm]
      exact mul_le_mul_of_nonneg_right (h m' hn) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem law_ne_zero : F.law (m + 1) hm1 S.𝒰 ≠ 0 := by
  intro h
  have := S.prob
  rw [h] at this
  simp at this
  exact absurd this (not_le.2 (Real.exp_pos _))

theorem law_ne_top : F.law (m + 1) hm1 S.𝒰 ≠ ⊤ := by
  intro h
  have := S.prob
  rw [h] at this
  simp at this
  exact absurd this (not_le.2 (Real.exp_pos _))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

theorem cabs_le_natAbs (z : Torus L) (k : ℤ) (h : (k : Torus L) = z) :
    CoordAbs.cabs z ≤ k.natAbs := by
  show (ZMod.valMinAbs z).natAbs ≤ k.natAbs
  refine ZMod.natAbs_min_of_le_div_two (L : ℕ) (ZMod.valMinAbs z) k ?_
    (ZMod.natAbs_valMinAbs_le z)
  rw [ZMod.coe_valMinAbs, h]

theorem cabs_zero : CoordAbs.cabs (0 : Torus L) = 0 := by
  show (ZMod.valMinAbs (0 : Torus L)).natAbs = 0
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- The radius `(R₀+2)(ℓ_1+⋯+ℓ_j)`. -/
def rad (K : Construction N ε) (j : ℕ) : ℕ := (K.R₀ + 2) * ∑ i ∈ Finset.Icc 1 j, K.b ^ i

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_three

/-- The interpolation exponent: `θ ≤ 1/4` and `θ L ≤ λ/4`. -/
theorem exists_theta {lam L : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ θ * L ≤ lam / 4 := by
  refine ⟨lam / (4 * (lam + L)), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

theorem numeric_bound {l : ℕ} (hl : 1 ≤ l) {a lam L θ : ℝ} (hlam : 0 < lam) (hθ0 : 0 < θ)
    (hθ : θ ≤ 1 / 4) (hθL : θ * L ≤ lam / 4) (j : ℕ) :
    ((Real.exp a * (Real.exp lam)⁻¹ ^ j) ^ l) ^ (1 - θ) * ((Real.exp L) ^ (j * l)) ^ θ ≤
      Real.exp (l * max 0 a) * Real.exp (-(lam / 2 * j)) := by
  have e1 : (Real.exp a * (Real.exp lam)⁻¹ ^ j) ^ l = Real.exp (l * (a - lam * j)) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; ring
  have e2 : (Real.exp L) ^ (j * l) = Real.exp ((j * l : ℕ) * L) := by
    rw [← Real.exp_nat_mul]
  rw [e1, e2, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  push_cast
  have h1 : a ≤ max 0 a := le_max_right _ _
  have h2 : 0 ≤ max 0 a := le_max_left _ _
  have h3 : lam / 2 ≤ lam * (1 - θ) - θ * L := by nlinarith
  have h4 : (l : ℝ) * (a - lam * j) * (1 - θ) + (j * l) * L * θ =
      l * a * (1 - θ) - j * l * (lam * (1 - θ) - θ * L) := by ring
  have h5 : (l : ℝ) * a * (1 - θ) ≤ l * max 0 a := by
    have : a * (1 - θ) ≤ max 0 a := by nlinarith
    nlinarith
  have h6 : lam / 2 * j ≤ j * l * (lam * (1 - θ) - θ * L) := by
    have : 0 ≤ lam * (1 - θ) - θ * L := by nlinarith
    nlinarith [mul_nonneg hj this, mul_nonneg hj (sub_nonneg.2 hl')]
  rw [h4]
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Filter Topology

/-- `A x^D < exp(c e^x)` for large `x` (the sides of the tori are at least `exp(cα)`). -/
theorem ev_side (A c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop, A * x ^ D < Real.exp (c * Real.exp x) := by
  set A' : ℝ := max A 1 with hA'
  have hA1 : 1 ≤ A' := le_max_right _ _
  refine Filter.eventually_atTop.2 ⟨max 1 (2 * (A' + D + 1) / c), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 * (A' + D + 1) / c ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have h1 : x ^ D ≤ Real.exp (D * x) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_self hx0.le) hD)
  have h2 : A ≤ Real.exp A' := by
    have := Real.add_one_le_exp A'
    have := le_max_left A 1
    linarith
  have h3 : A * x ^ D ≤ Real.exp (A' + D * x) := by
    rw [Real.exp_add]
    by_cases hA0 : A ≤ 0
    · have : A * x ^ D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA0 (by positivity)
      exact this.trans (by positivity)
    · exact mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
  refine h3.trans_lt (Real.exp_lt_exp.2 ?_)
  have h4 : x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
    nlinarith
  have h5 : (A' + D + 1) * x ≤ c * (x ^ 2 / 2) := by
    have : 2 * (A' + D + 1) ≤ c * x := by
      have := (div_le_iff₀ hc).1 hx2
      linarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]

/-- `x^p e^{-x/2} < ε` for large `x`. -/
theorem ev_small (p ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ p * Real.exp (-(1 / 2) * x) < ε :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num)).eventually
    (gt_mem_nhds hε)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_gaugeLink (S : EventSetting F m hm1 c₁ χ₀ D) (e : Link (Torus (F.side m))) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      gaugeAct (S.gPrime p.1 p.2) p.1 e) := by
  have h1 := YMFlow.Lib.Graphs.measurable_gPrime S e.1
  have h2 := YMFlow.Lib.Graphs.measurable_gPrime S e.tgt
  have h3 : Measurable (fun p : Field (Torus (F.side m)) (SU N) ×
      Field (Torus (F.side (m + 1))) (SU N) => p.1 e) := (measurable_pi_apply e).comp measurable_fst
  exact (h1.mul h3).mul h2.inv

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem rho_eq_absSU_sq (V : SU N) : rho V = absSU V ^ 2 / 2 := by
  unfold absSU
  rw [Real.sq_sqrt (by linarith [(rho_mem_Icc V).1])]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow MeasureTheory

/-- The half open box `(-π,π]⁴`. -/
def box0 : Set (Dir → ℝ) := Set.pi Set.univ fun _ => Set.Ioc (-Real.pi) Real.pi

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {R : Type} [CommRing R]

/-- The plaquette whose holonomy is conjugate to that of `U^Θ` around `p`. -/
def qPlaq (Θ : Sym R) (p : Plaq R) : Plaq R :=
  (Θ.apply p.1 - (if Θ.flip p.2.1.1 then YMFlow.unit p.2.1.1 else 0) -
    (if Θ.flip p.2.1.2 then YMFlow.unit p.2.1.2 else 0), p.2)

theorem pull_val {G : Type} [Group G] {Θ : Sym R} (hΘ : Θ.perm = 1) (U : Link R → G) (z : Pt R)
    (k : Dir) : Θ.pull U (z, k) = if Θ.flip k then (U (Θ.apply z - YMFlow.unit k, k))⁻¹ else U (Θ.apply z, k) := by
  by_cases h : Θ.flip k <;> simp [Sym.pull, Sym.applyLink, hΘ, h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem lintegral_prod_iSup {Ω ι α : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ι → MeasurableSpace Ω} (h_le : ∀ i, m i ≤ mΩ)
    (hind : iIndep m μ) (T : α → Set ι) (f : α → Ω → ℝ≥0∞)
    (hf : ∀ a, Measurable[⨆ i ∈ T a, m i] (f a)) :
    ∀ (s : Finset α), (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (T a) (T b)) →
      ∫⁻ ω, ∏ a ∈ s, f a ω ∂μ = ∏ a ∈ s, ∫⁻ ω, f a ω ∂μ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hT
    have hT' : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (T b) (T c) := fun b hb c hc =>
      hT b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    simp only [Finset.prod_insert ha]
    rw [← ih hT']
    set Tb : Set ι := ⋃ b ∈ s, T b with hTb
    have hdis : Disjoint (T a) Tb := by
      rw [hTb, Set.disjoint_iUnion_right]
      intro b
      rw [Set.disjoint_iUnion_right]
      intro hb
      exact hT a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    have hle1 : (⨆ i ∈ T a, m i) ≤ mΩ := iSup₂_le fun i _ => h_le i
    have hle2 : (⨆ i ∈ Tb, m i) ≤ mΩ := iSup₂_le fun i _ => h_le i
    have hmeas : Measurable[⨆ i ∈ Tb, m i] fun ω => ∏ b ∈ s, f b ω := by
      refine Finset.measurable_prod (m := ⨆ i ∈ Tb, m i) s fun b hb => ?_
      refine (hf b).mono ?_ le_rfl
      refine iSup₂_le fun i hi => ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ Tb) => m i) i (Set.mem_biUnion hb hi)
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hle1 hle2
      (indep_iSup_of_disjoint h_le hind hdis) (hf a) hmeas

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The third derivative is symmetric in its last two arguments. -/
theorem iter3_swap23 {g : E → ℝ} (hg : ContDiff ℝ 3 g) (x a b c : E) :
    iteratedFDeriv ℝ 3 g x ![a, b, c] = iteratedFDeriv ℝ 3 g x ![a, c, b] := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 g) := hg.differentiable_iteratedFDeriv (by norm_num)
  have hsym : ∀ y, iteratedFDeriv ℝ 2 g y ![b, c] = iteratedFDeriv ℝ 2 g y ![c, b] := by
    intro y
    have := (hg.contDiffAt (x := y)).isSymmSndFDerivAt (by simp; norm_num)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact this _ _
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![b, c]).hasFDerivAt.comp x
    (hd x).hasFDerivAt
  have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![c, b]).hasFDerivAt.comp x
    (hd x).hasFDerivAt
  have h3 : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![b, c]) ∘ iteratedFDeriv ℝ 2 g) =
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![c, b]) ∘ iteratedFDeriv ℝ 2 g) := by
    funext y; exact hsym y
  rw [h3] at h1
  have h4 := h1.unique h2
  have h5 := congrArg (fun L => L a) h4
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply] at h5
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
  exact h5

/-- The third derivative is symmetric in its first two arguments. -/
theorem iter3_swap12 {g : E → ℝ} (hg : ContDiff ℝ 3 g) (x a b c : E) :
    iteratedFDeriv ℝ 3 g x ![a, b, c] = iteratedFDeriv ℝ 3 g x ![b, a, c] := by
  have hF : ContDiff ℝ 2 (fun y => fderiv ℝ g y) := hg.fderiv_right (by norm_num)
  have hsym := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [iteratedFDeriv_succ_apply_right (n := 2) ![a, b, c], iteratedFDeriv_succ_apply_right (n := 2) ![b, a, c]]
  have e1 : (Fin.init (![a, b, c] : Fin 3 → E)) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have e2 : (Fin.init (![b, a, c] : Fin 3 → E)) = ![b, a] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have := hsym a b
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [this]
  rfl

theorem iter3_rot {g : E → ℝ} (hg : ContDiff ℝ 3 g) (x a b c : E) :
    iteratedFDeriv ℝ 3 g x ![a, b, c] = iteratedFDeriv ℝ 3 g x ![c, a, b] := by
  rw [iter3_swap23 hg, iter3_swap12 hg]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem sq_grad {f : W → ℝ} {x : W} (hf : DifferentiableAt ℝ f x) (u : W) :
    fderiv ℝ (fun y => f y ^ 2) x u = 2 * f x * fderiv ℝ f x u := by
  have := (hf.hasFDerivAt.mul hf.hasFDerivAt)
  have h2 : (fun y => f y ^ 2) = f * f := by
    funext y; simp [sq]
  rw [h2, this.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem sq_hess {f : W → ℝ} {v : W} (hf : ContDiffAt ℝ 2 f v) (u u' : W) :
    fderiv ℝ (fderiv ℝ (fun y => f y ^ 2)) v u' u =
      2 * (fderiv ℝ f v u' * fderiv ℝ f v u + f v * fderiv ℝ (fderiv ℝ f) v u' u) := by
  have hev : ∀ᶠ x in nhds v, ContDiffAt ℝ 2 f x := hf.eventually (by simp)
  have hE : ∀ᶠ x in nhds v, fderiv ℝ (fun y => f y ^ 2) x = (2 * f x) • fderiv ℝ f x := by
    filter_upwards [hev] with x hx
    ext w
    rw [sq_grad (hx.differentiableAt (by norm_num))]
    simp
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) v :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h0 : HasFDerivAt (fun x => (2 * f x) • fderiv ℝ f x)
      ((2 * f v) • fderiv ℝ (fderiv ℝ f) v + ((2 : ℝ) • fderiv ℝ f v).smulRight (fderiv ℝ f v)) v := by
    have hc : HasFDerivAt (fun x => 2 * f x) ((2 : ℝ) • fderiv ℝ f v) v := by
      have := (hf.differentiableAt (by norm_num)).hasFDerivAt.const_mul 2
      convert this using 1
    exact hc.smul h1.hasFDerivAt
  rw [Filter.EventuallyEq.fderiv_eq hE, h0.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem skew (X : Lie N) : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1

theorem traceless (X : Lie N) : X.mat.trace = 0 := (X : ↥(lieSub N)).2.2

theorem mat_injective : Function.Injective (Lie.mat (N := N)) :=
  Subtype.val_injective

def represent (f : Lie N →ₗ[ℝ] ℝ) : Lie N :=
  (InnerProductSpace.toDual ℝ (Lie N)).symm f.toContinuousLinearMap

theorem represent_spec (f : Lie N →ₗ[ℝ] ℝ) (X : Lie N) :
    inner ℝ (represent f) X = f X :=
  InnerProductSpace.toDual_symm_apply

def representB (B : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ) : Lie N →ₗ[ℝ] Lie N where
  toFun X := represent (B X)
  map_add' X Y := by
    apply ext_inner_right ℝ
    intro Z
    rw [represent_spec, inner_add_left, represent_spec, represent_spec, map_add]
    rfl
  map_smul' c X := by
    apply ext_inner_right ℝ
    intro Z
    rw [represent_spec, real_inner_smul_left, represent_spec, map_smul]
    rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ} {ε : ℝ}

theorem TbarM_add {M : Type} [AddCommGroup M] [Module ℝ M] (b r R₀ : ℕ) (ψ : Link ℤ → ℝ)
    (A B : Field ℤ M) (e : Link ℤ) :
    TbarM b r R₀ ψ (A + B) e = TbarM b r R₀ ψ A e + TbarM b r R₀ ψ B e := by
  unfold TbarM
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  abel

theorem TbarM_zero {M : Type} [AddCommGroup M] [Module ℝ M] (b r R₀ : ℕ) (ψ : Link ℤ → ℝ)
    (e : Link ℤ) : TbarM b r R₀ ψ (0 : Field ℤ M) e = 0 := by
  simp [TbarM]

theorem TbarM_sum {M : Type} [AddCommGroup M] [Module ℝ M] (b r R₀ : ℕ) (ψ : Link ℤ → ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → Field ℤ M) (e : Link ℤ) :
    TbarM b r R₀ ψ (fun g => ∑ k ∈ s, F k g) e = ∑ k ∈ s, TbarM b r R₀ ψ (F k) e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact TbarM_zero b r R₀ ψ e
  | insert k s hk ih =>
    have h1 : (fun g => ∑ k' ∈ insert k s, F k' g) = F k + fun g => ∑ k' ∈ s, F k' g := by
      funext g; simp [Finset.sum_insert hk]
    rw [h1, TbarM_add, ih, Finset.sum_insert hk]

theorem TbarM_translate {M : Type} [AddCommGroup M] [Module ℝ M] (b r R₀ : ℕ) (ψ : Link ℤ → ℝ)
    (A : Field ℤ M) (z : Pt ℤ) (i : Dir) :
    TbarM b r R₀ ψ (translate (coarseZ b z) A) ((0 : Pt ℤ), i) = TbarM b r R₀ ψ A (z, i) := by
  unfold TbarM
  simp only [translate, Link.tgt, coarseZ_add, YMFlow.Lib.LatticeSym.pdist_coarse_zero, zero_add]
  congr 2
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2; abel_nf
  · refine Finset.sum_congr rfl fun f _ => ?_
    congr 2; abel_nf
  · refine Finset.sum_congr rfl fun f _ => ?_
    congr 2; abel_nf

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius

theorem coe_list_prod (l : List (SU N)) :
    (((l.prod : SU N)).1 : Matrix (Fin N) (Fin N) ℂ) = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow

/-- Restriction of a product probability measure along an injective map of the index sets. -/
theorem pi_map_comp_injective {I J G : Type} [Fintype I] [Fintype J] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (ι : J → I) (hι : Function.Injective ι) :
    (Measure.pi fun _ : I => μ).map (fun u : I → G => u ∘ ι) = Measure.pi fun _ : J => μ := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun u : I → G => u ∘ ι := measurable_pi_lambda _ fun j => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s' : I → Set G := fun i => if h : ∃ j, ι j = i then s h.choose else Set.univ
  have hs' : ∀ j, s' (ι j) = s j := fun j => by
    have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
    simp only [s', dif_pos h]
    rw [hι h.choose_spec]
  have hpre : (fun u : I → G => u ∘ ι) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp]
    constructor
    · intro h i
      by_cases hi : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hs']; exact h j
      · simp only [s', dif_neg hi, Set.mem_univ]
    · intro h j
      have := h (ι j)
      rwa [hs'] at this
  rw [hpre, Measure.pi_pi]
  have h1 : ∏ i : I, μ (s' i) = ∏ i ∈ Finset.univ.image ι, μ (s' i) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    have : ¬ ∃ j, ι j = i := fun ⟨j, hj⟩ => hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp [s', dif_neg this]
  rw [h1, Finset.prod_image (fun a _ b _ h => hι h)]
  exact Finset.prod_congr rfl fun j _ => by rw [hs']

/-- A coordinatewise measure-preserving map preserves the product measure. -/
theorem pi_map_coord {J G : Type} [Fintype J] [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] {f : J → G → G} (hf : ∀ j, Measurable (f j))
    (h : ∀ j, μ.map (f j) = μ) :
    (Measure.pi fun _ : J => μ).map (fun u j => f j (u j)) = Measure.pi fun _ : J => μ := by
  haveI : ∀ j, SigmaFinite (μ.map (f j)) := fun j => by rw [h j]; infer_instance
  rw [Measure.pi_map_pi (fun j => (hf j).aemeasurable)]
  exact congrArg Measure.pi (funext h)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Set Function Complex YMFlow

def cvec (k b : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (k i : ℂ) + (b i : ℂ) * I

theorem continuous_cvec (b : Fin 4 → ℝ) : Continuous fun k => cvec k b := by
  unfold cvec; fun_prop

theorem cvec_mem {c : ℝ} {b : Fin 4 → ℝ} (hb : ∀ i, |b i| < c) (k : Fin 4 → ℝ) :
    cvec k b ∈ {z : Fin 4 → ℂ | ∀ i, |(z i).im| < c} := by
  intro i
  simpa [cvec] using hb i

theorem integrableOn_cvec {c : ℝ} {f : (Fin 4 → ℂ) → ℂ}
    (hf : YMFlow.Facts.IsSepHolo f {k | ∀ i, |(k i).im| < c}) {b : Fin 4 → ℝ} (hb : ∀ i, |b i| < c) :
    IntegrableOn (fun k => f (cvec k b)) kbox := by
  have hcpt : IsCompact kbox := by unfold kbox; exact isCompact_Icc
  exact ContinuousOn.integrableOn_compact hcpt
    ((hf.1.comp (continuous_cvec b).continuousOn (fun k _ => cvec_mem hb k)))

theorem slice_eq (j : Fin 4) (b : Fin 4 → ℝ) (k' : Fin 3 → ℝ) (x t : ℝ) :
    cvec (Fin.insertNth (α := fun _ => ℝ) j x k') (update b j t) =
      update (cvec (Fin.insertNth (α := fun _ => ℝ) j 0 k') b) j ((x : ℂ) + (t : ℂ) * I) := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · simp [cvec]
  · simp [cvec, Fin.insertNth_apply_succAbove]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem symm_dot {M : Matrix ι ι ℝ} (hS : Mᵀ = M) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]

theorem posDef_lower {M : Matrix ι ι ℝ} (hM : M.PosDef) {C : ℝ} (hC : 0 < C)
    (hinv : ∀ x : ι → ℝ, x ⬝ᵥ (M⁻¹ *ᵥ x) ≤ C * (x ⬝ᵥ x)) (y : ι → ℝ) :
    C⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) := by
  have hS : Mᵀ = M := by
    have h := hM.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hpos : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := fun x => by
    have := (posSemidef_iff_dotProduct_mulVec.mp hM.posSemidef).2 x
    simpa using this
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  set w := M⁻¹ *ᵥ y
  have hMw : M *ᵥ w = y := by
    simp only [w, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  set a := y ⬝ᵥ (M⁻¹ *ᵥ y)
  set b := y ⬝ᵥ y
  set c' := y ⬝ᵥ (M *ᵥ y)
  have hq : ∀ s : ℝ, 0 ≤ a * (s * s) + (2 * b) * s + c' := by
    intro s
    have h := hpos (s • w + y)
    have e1 : w ⬝ᵥ (M *ᵥ w) = a := by rw [hMw, dotProduct_comm]
    have e2 : w ⬝ᵥ (M *ᵥ y) = b := by rw [symm_dot hS, hMw]
    have e3 : y ⬝ᵥ (M *ᵥ w) = b := by rw [hMw]
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, e1, e2, e3] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  have ha : a ≤ C * b := hinv y
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have hc : 0 ≤ c' := hpos y
  rcases hb.eq_or_lt with hb0 | hb0
  · rw [← hb0]; simp [hc]
  · rw [inv_mul_le_iff₀ hC]
    have h1 : b * b ≤ a * c' := by nlinarith
    have h2 : a * c' ≤ C * b * c' := mul_le_mul_of_nonneg_right ha hc
    nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The bound componentwise: `Σ M(e,e') ⟨D_e, D_e'⟩ ≥ C⁻¹ Σ |D_e|²`. -/
theorem posDef_lower_inner {M : Matrix ι ι ℝ} (hM : M.PosDef) {C : ℝ} (hC : 0 < C)
    (hinv : ∀ x : ι → ℝ, x ⬝ᵥ (M⁻¹ *ᵥ x) ≤ C * (x ⬝ᵥ x)) (D : ι → V) :
    C⁻¹ * ∑ e, ‖D e‖ ^ 2 ≤ ∑ e, ∑ e', M e e' * inner ℝ (D e) (D e') := by
  set b := stdOrthonormalBasis ℝ V
  let y : Fin (Module.finrank ℝ V) → ι → ℝ := fun k e => inner ℝ (b k) (D e)
  have hi : ∀ e e', inner ℝ (D e) (D e') = ∑ k, y k e * y k e' := by
    intro e e'
    rw [← b.sum_inner_mul_inner (D e) (D e')]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [y, real_inner_comm (D e) (b k)]
  have h1 : ∑ e, ‖D e‖ ^ 2 = ∑ k, y k ⬝ᵥ y k := by
    simp only [← real_inner_self_eq_norm_sq, hi, dotProduct]
    exact Finset.sum_comm
  have h2 : ∑ e, ∑ e', M e e' * inner ℝ (D e) (D e') = ∑ k, y k ⬝ᵥ (M *ᵥ y k) := by
    simp only [hi, dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun e' _ => by ring
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => posDef_lower hM hC hinv (y k)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- The unit vectors. -/
abbrev ev (k : ℕ) : Fin k → Fin k → ℝ := fun i => Pi.single i 1

/-- The linear map `u ↦ Σ_l u_l e_{ι l}`. -/
def embL {m K : ℕ} (ι : Fin m → Fin K) : (Fin m → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ∑ l : Fin m, (ContinuousLinearMap.proj l).smulRight (Pi.single (ι l) (1 : ℝ))

theorem embL_apply {m K : ℕ} (ι : Fin m → Fin K) (u : Fin m → ℝ) :
    embL ι u = ∑ l, u l • (Pi.single (ι l) (1 : ℝ) : Fin K → ℝ) := by
  simp [embL]

theorem embL_single {m K : ℕ} (ι : Fin m → Fin K) (l : Fin m) :
    embL ι (Pi.single l 1) = Pi.single (ι l) 1 := by
  rw [embL_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `U' = g'(U,V)U`. -/
def Uprime (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (U : Field (Torus (F.side m)) (SU N)) : Field (Torus (F.side m)) (SU N) :=
  gaugeAct (S.gPrime U V) U

theorem measurable_Uprime (S : EventSetting F m hm1 c₁ χ₀ D)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : Measurable (Uprime S V) := by
  unfold Uprime
  refine measurable_pi_lambda _ fun e => ?_
  exact (measurable_gaugeLink S e).comp (f := fun U => (U, V)) (measurable_id.prodMk measurable_const)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

/-- The flip of the block `y`: odd blocks are reflected (note:1115). -/
def cflip (y : ℤ) : Bool := decide (y % 2 = 1)

/-- The shift of the block `y` (note:1115). -/
def cshift (L : ℕ+) (ℓ : ℕ) (y : ℤ) : Torus L :=
  if y % 2 = 1 then (((y + 1) * ℓ : ℤ) : Torus L) else ((y * ℓ : ℤ) : Torus L)

/-- The symmetry `Θ^i_y` which changes only the coordinate `i` (note:1115). -/
def axisSym (L : ℕ+) (ℓ : ℕ) (i : Dir) (y : ℤ) : Sym (Torus L) :=
  ⟨1, fun α => if α = i then cflip y else false, fun α => if α = i then cshift L ℓ y else 0⟩

/-- The identity symmetry. -/
def idSym (L : ℕ+) : Sym (Torus L) := ⟨1, fun _ => false, fun _ => 0⟩

theorem sym_ext {R : Type} [CommRing R] {Θ Φ : Sym R} (h1 : Θ.perm = Φ.perm)
    (h2 : Θ.flip = Φ.flip) (h3 : Θ.shift = Φ.shift) : Θ = Φ := by
  cases Θ; cases Φ; simp_all

theorem chessSym_perm {ℓ M : ℕ} (x : Dir → Fin M) : (chessSym (L := L) ℓ x).perm = 1 := rfl

theorem axisSym_perm (ℓ : ℕ) (i : Dir) (y : ℤ) : (axisSym L ℓ i y).perm = 1 := rfl

end YMFlow.Lib.Misc
