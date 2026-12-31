module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.Independence.Integration
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus01

/-!
# YMFlow.Lib.Resolvent.Resolvent06

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritCoeff.Ker.Res`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Obs`
- `YMFlow.M1.Proofs.Byparts.Ident`
- `YMFlow.M1.Proofs.Cubes.Indep`
- `YMFlow.M1.Proofs.Cubes.GlueB`
- `YMFlow.M1.Proofs.Normal.WKernel`
- `YMFlow.M2.Proofs.LaplaceRadius.ClassNorm`
- `YMFlow.M1.Proofs.SU.Norm`
- `YMFlow.M2.Proofs.PertConv.Kern`
- `YMFlow.M1.Proofs.Taylor.Hess`
- `YMFlow.M2.Proofs.CritCoeff.Calc.BD`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Log`
- `YMFlow.M1.Proofs.DerivNorm.Row`
- `YMFlow.M1.Proofs.Cubes.Coord`
- `YMFlow.M1.Proofs.Cubes.Links`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent.HData

open scoped ENNReal Topology
open Filter
variable {ι : Type}
variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ} {H : ι → ι → ℝ} {M ν cH c₁ : ℝ}

/-- The inverses on the finite sets, extended by zero. -/
theorem fin_ext (h : HData d Sd H M ν cH c₁) {z : ℂ} (hz : c₁ - cH / 2 ≤ ‖z - c₁‖) (s : Finset ι) :
    ∃ R : ι → ι → ℂ, KDec d R (4 / cH) (rrate Sd M ν cH) ∧ ∀ p ∈ s, ∀ q ∈ s,
      (∑' a, zH H z p a * R a q = open Classical in if p = q then 1 else 0) ∧
      ∑' a, R p a * zH H z a q = open Classical in if p = q then 1 else 0 := by
  classical
  have hc := h.hc
  have key := fin_inv (α := s) (H := fun p q => H p q) (d := fun p q => d p q) (l := rrate Sd M ν cH) (cH := cH)
    (c₁ := c₁) (z := z) ⟨fun _ _ => h.hd.nonneg _ _, fun _ => h.hd.self _, fun _ _ => h.hd.symm _ _,
      fun _ _ _ => h.hd.tri _ _ _⟩ (fun p q => h.symm p q) hc h.rrate_pos.le (fun x => ?_) (fun p => ?_)
      (fun p => ?_) hz
  · obtain ⟨R, h1, h2, h3⟩ := key
    have hzs : ∀ p q : s, zH (fun p q : s => H p q) z p q = zH H z p q := fun p q => by
      unfold zH
      by_cases hpq : p = q
      · simp [hpq]
      · rw [if_neg hpq, if_neg fun h => hpq (Subtype.ext h)]
    refine ⟨fun p q => if hp : p ∈ s then if hq : q ∈ s then R ⟨p, hp⟩ ⟨q, hq⟩ else 0 else 0, fun p q => ?_,
      fun p hp q hq => ⟨?_, ?_⟩⟩
    · beta_reduce
      by_cases hp : p ∈ s
      · by_cases hq : q ∈ s
        · rw [dif_pos hp, dif_pos hq]; exact h3 ⟨p, hp⟩ ⟨q, hq⟩
        · rw [dif_pos hp, dif_neg hq, norm_zero]; positivity
      · rw [dif_neg hp, norm_zero]; positivity
    · rw [tsum_eq_sum (s := s) fun a ha => by beta_reduce; rw [dif_neg ha, mul_zero], ← Finset.sum_coe_sort]
      have e := h1 ⟨p, hp⟩ ⟨q, hq⟩
      simp only [Subtype.mk.injEq] at e
      rw [← e]
      refine Finset.sum_congr rfl fun a _ => ?_
      beta_reduce
      rw [dif_pos a.2, dif_pos hq, hzs ⟨p, hp⟩ a]
    · rw [tsum_eq_sum (s := s) fun a ha => by beta_reduce; rw [dif_pos hp, dif_neg ha, zero_mul], ← Finset.sum_coe_sort]
      have e := h2 ⟨p, hp⟩ ⟨q, hq⟩
      simp only [Subtype.mk.injEq] at e
      rw [← e]
      refine Finset.sum_congr rfl fun a _ => ?_
      beta_reduce
      rw [dif_pos hp, dif_pos a.2, hzs a ⟨q, hq⟩]
  · set y : ι → ℝ := fun p => if hp : p ∈ s then x ⟨p, hp⟩ else 0
    have hy : ∀ p : s, x p = y p := fun p => by simp only [y]; rw [dif_pos p.2]
    have e := h.low s y
    have e1 : ∑ p : s, x p ^ 2 = ∑ p ∈ s, y p ^ 2 := by
      rw [← Finset.sum_coe_sort s fun p => y p ^ 2]
      exact Finset.sum_congr rfl fun p _ => by rw [hy]
    have e2 : ∑ p : s, ∑ q : s, x p * H p q * x q = ∑ p ∈ s, ∑ q ∈ s, y p * H p q * y q := by
      rw [← Finset.sum_coe_sort s fun p => ∑ q ∈ s, y p * H p q * y q]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_coe_sort s fun q => y p * H p q * y q]
      exact Finset.sum_congr rfl fun q _ => by rw [hy, hy]
    rw [e1, e2]; exact e
  · rw [Finset.sum_coe_sort s fun q => |H p q|]; exact h.sum_le s p
  · rw [Finset.sum_coe_sort s fun q => |H p q| * (Real.exp (rrate Sd M ν cH * d p q) - 1)]; exact h.pert_le s p

/-- **The resolvent kernels**, with one bound for `|z - c₁| ≥ c₁ - cH/2`. -/
theorem res_exists (h : HData d Sd H M ν cH c₁) {z : ℂ} (hz : c₁ - cH / 2 ≤ ‖z - c₁‖) :
    ∃ R : ι → ι → ℂ, KDec d R (4 / cH) (rrate Sd M ν cH) ∧
      (∀ p q, ∑' a, zH H z p a * R a q = open Classical in if p = q then 1 else 0) ∧
      ∀ p q, ∑' a, R p a * zH H z a q = open Classical in if p = q then 1 else 0 := by
  classical
  have hc := h.hc
  choose r h1 h2 using fun s => h.fin_ext hz s
  let 𝒰 : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  have hU : (𝒰 : Filter (Finset ι)) ≤ atTop := Ultrafilter.of_le _
  have hb : ∀ s p q, ‖r s p q‖ ≤ 4 / cH := fun s p q => (h1 s p q).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg h.rrate_pos.le (h.hd.nonneg _ _)))))
  have hlim : ∀ p q, ∃ x, Tendsto (fun s => r s p q) 𝒰 (𝓝 x) := fun p q => by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (4 / cH)).ultrafilter_le_nhds (𝒰.map fun s => r s p q)
      (by
        rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        exact Filter.univ_mem' fun s => mem_closedBall_zero_iff.2 (hb s p q))
    exact ⟨x, hx⟩
  choose R hR using hlim
  have hz1 := rs_zH h.rs z
  have hzs : ∀ p q, zH H z p q = zH H z q p := fun p q => by
    unfold zH
    by_cases hpq : p = q
    · rw [hpq]
    · rw [if_neg hpq, if_neg (Ne.symm hpq), h.symm]
  have hev : ∀ p q, ∀ᶠ s in (𝒰 : Filter (Finset ι)), p ∈ s ∧ q ∈ s := fun p q =>
    hU (by filter_upwards [eventually_ge_atTop {p, q}] with s hs
           exact ⟨hs (by simp), hs (by simp)⟩)
  refine ⟨R, fun p q => ?_, fun p q => ?_, fun p q => ?_⟩
  · exact le_of_tendsto (hR p q).norm (Eventually.of_forall fun s => h1 s p q)
  · have t1 : Tendsto (fun s => ∑' a, zH H z p a * r s a q) 𝒰 (𝓝 (∑' a, zH H z p a * R a q)) :=
      tendsto_tsum_of_dominated_convergence (bound := fun a => ‖zH H z p a‖ * (4 / cH)) ((hz1.summ p).mul_right _)
        (fun a => (hR a q).const_mul _) (Eventually.of_forall fun s a => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _ a q) (norm_nonneg _))
    refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev p q] with s hs using (h2 s p hs.1 q hs.2).1.symm
  · have t1 : Tendsto (fun s => ∑' a, r s p a * zH H z a q) 𝒰 (𝓝 (∑' a, R p a * zH H z a q)) :=
      tendsto_tsum_of_dominated_convergence (bound := fun a => 4 / cH * ‖zH H z q a‖) ((hz1.summ q).mul_left _)
        (fun a => (hR p a).mul_const _) (Eventually.of_forall fun s a => by
          rw [norm_mul, hzs a q]; exact mul_le_mul_of_nonneg_right (hb s p a) (norm_nonneg _))
    refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev p q] with s hs using (h2 s p hs.1 q hs.2).2.symm

end YMFlow.Lib.Resolvent.HData

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {ι : Type}

/-- The operator of a real kernel. -/
def opR (H : ι → ι → ℝ) : AK ι := opK fun p q => (H p q : ℂ)

/-- `R` is the inverse kernel of `z - H`. -/
structure IsRes (H : ι → ι → ℝ) (z : ℂ) (R : ι → ι → ℂ) : Prop where
  rs : ∃ S, RS R S
  right : ∀ p q, ∑' a, zH H z p a * R a q = open Classical in if p = q then 1 else 0
  left : ∀ p q, ∑' a, R p a * zH H z a q = open Classical in if p = q then 1 else 0

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.IsRes

open scoped ENNReal Topology
open Filter
variable {ι : Type}

theorem eq {H : ι → ι → ℝ} {S : ℝ} (hH : RS (fun p q => (H p q : ℂ)) S) {z : ℂ} {R : ι → ι → ℂ}
    (h : IsRes H z R) : z ∈ resolventSet ℂ (opR H) ∧ resolvent (opR H) z = opK R := by
  classical
  obtain ⟨S', hR⟩ := h.rs
  have h1 : (algebraMap ℂ (AK ι) z - opR H) * opK R = 1 := by
    rw [opR, ← opK_zH hH z]; exact opK_mul_eq_one (rs_zH hH z) hR fun p q => by rw [h.right]
  have h2 : opK R * (algebraMap ℂ (AK ι) z - opR H) = 1 := by
    rw [opR, ← opK_zH hH z]; exact opK_mul_eq_one hR (rs_zH hH z) fun p q => by rw [h.left]
  exact ⟨⟨⟨_, _, h1, h2⟩, rfl⟩, Ring.inverse_unit (⟨_, _, h1, h2⟩ : (AK ι)ˣ)⟩

theorem entC_eq {H : ι → ι → ℝ} {S : ℝ} (hH : RS (fun p q => (H p q : ℂ)) S) {z : ℂ} {R : ι → ι → ℂ}
    (h : IsRes H z R) (p q : ι) : entC (resolvent (opR H) z) p q = R p q := by
  rw [(h.eq hH).2]; obtain ⟨S', hR⟩ := h.rs; exact entC_opK hR p q

end YMFlow.Lib.Resolvent.IsRes

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {ι : Type}

theorem entC_opK_mul {k : ι → ι → ℂ} {S : ℝ} (h : RS k S) (B : AK ι) (p q : ι) :
    entC (opK k * B) p q = ∑' a, k p a * entC B a q := opK_apply h _ p

instance nontrivial_CE [Nonempty ι] : Nontrivial (CE ι) := by
  obtain ⟨p⟩ := ‹Nonempty ι›
  refine ⟨⟨unitV p, 0, fun h => ?_⟩⟩
  have : unitV p p = 0 := by rw [h]; rfl
  classical
  rw [unitV_apply, if_pos rfl] at this
  exact one_ne_zero this

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.HData

open scoped ENNReal Topology
open Filter
variable {ι : Type}
variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ} {H H' : ι → ι → ℝ} {M ν cH c₁ : ℝ}

/-- The bound of the resolvent operators. -/
theorem res (h : HData d Sd H M ν cH c₁) {z : ℂ} (hz : c₁ - cH / 2 ≤ ‖z - c₁‖) :
    z ∈ resolventSet ℂ (opR H) ∧ KDec d (entC (resolvent (opR H) z)) (4 / cH) (rrate Sd M ν cH) ∧
      ‖resolvent (opR H) z‖ ≤ 4 / cH * Sd (rrate Sd M ν cH) ∧
      resolvent (opR H) z = opK (entC (resolvent (opR H) z)) ∧
      RS (entC (resolvent (opR H) z)) (4 / cH * Sd (rrate Sd M ν cH)) ∧ IsRes H z (entC (resolvent (opR H) z)) := by
  have hc := h.hc
  obtain ⟨R, h1, h2, h3⟩ := h.res_exists hz
  have hR := h1.rs h.hS (by positivity) h.rrate_pos
  have hI : IsRes H z R := ⟨⟨_, hR⟩, h2, h3⟩
  have e : entC (resolvent (opR H) z) = R := funext fun p => funext fun q => hI.entC_eq h.rs p q
  rw [e, (hI.eq h.rs).2]
  exact ⟨(hI.eq h.rs).1, h1, norm_opK_le hR, rfl, hR, hI⟩

/-- **Locality of the resolvents**: a small change of `H` away from `p₀` changes the row `p₀` little. -/
theorem res_sub_le (h : HData d Sd H M ν cH c₁) (h' : HData d Sd H' M ν cH c₁) {z : ℂ}
    (hz : c₁ - cH / 2 ≤ ‖z - c₁‖) {m μ : ℝ} (hm : 0 ≤ m) (hμ : 0 < μ) (hμl : μ < rrate Sd M ν cH) {p₀ : ι}
    (hd : ∀ p q, |H p q - H' p q| ≤ m * Real.exp (μ * d p₀ p) * Real.exp (-(μ * d p q))) (q : ι) :
    ‖entC (resolvent (opR H) z) p₀ q - entC (resolvent (opR H') z) p₀ q‖ ≤
      4 / cH * (m * Sd μ * (4 / cH)) * Sd (rrate Sd M ν cH - μ) := by
  set l := rrate Sd M ν cH
  set κ := 4 / cH
  have hκ : 0 < κ := div_pos (by norm_num) h.hc
  obtain ⟨u1, k1, -, e1, r1, -⟩ := h.res hz
  obtain ⟨u2, k2, -, e2, r2, -⟩ := h'.res hz
  set R := resolvent (opR H) z
  set R' := resolvent (opR H') z
  have hD : RS (fun p q => ((H p q - H' p q : ℝ) : ℂ)) (2 * (M * Sd (2 * ν))) := by
    have a1 := h.rs
    have a2 := h'.rs
    have hb : ∀ p q, ‖((H p q - H' p q : ℝ) : ℂ)‖ ≤ ‖(H p q : ℂ)‖ + ‖(H' p q : ℂ)‖ := fun p q => by
      push_cast; exact norm_sub_le _ _
    have hs : ∀ p, Summable fun q => ‖((H p q - H' p q : ℝ) : ℂ)‖ := fun p =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb p) ((a1.summ p).add (a2.summ p))
    refine ⟨mul_nonneg zero_le_two a1.nonneg, hs, fun p => ?_⟩
    refine ((hs p).tsum_le_tsum (hb p) ((a1.summ p).add (a2.summ p))).trans ?_
    rw [(a1.summ p).tsum_add (a2.summ p)]
    linarith [a1.rows p, a2.rows p]
  have hDop : opK (fun p q => ((H p q - H' p q : ℝ) : ℂ)) = opR H - opR H' := by
    refine ContinuousLinearMap.ext fun y => lp.ext (funext fun p => ?_)
    rw [opK_apply hD]
    change _ = opR H y p - opR H' y p
    rw [opR, opR, opK_apply h.rs, opK_apply h'.rs, ← (h.rs.summable_apply y p).of_norm.tsum_sub
      (h'.rs.summable_apply y p).of_norm]
    exact tsum_congr fun q => by push_cast; ring
  have key : R - R' = R * ((opR H - opR H') * R') := by
    have a1 : R * (algebraMap ℂ (AK ι) z - opR H) = 1 := Ring.inverse_mul_cancel _ u1
    have a2 : (algebraMap ℂ (AK ι) z - opR H') * R' = 1 := Ring.mul_inverse_cancel _ u2
    calc R - R' = R * ((algebraMap ℂ (AK ι) z - opR H') * R') - (R * (algebraMap ℂ (AK ι) z - opR H)) * R' := by
          rw [a1, a2, mul_one, one_mul]
      _ = _ := by
          rw [mul_assoc R, ← mul_sub, ← sub_mul]
          congr 2; abel
  have hz' : ∀ a, 0 ≤ d p₀ a := fun a => h.hd.nonneg _ _
  rw [← entC_sub, key, e1, entC_opK_mul r1, ← hDop]
  have hin : ∀ a, ‖entC (opK (fun p q => ((H p q - H' p q : ℝ) : ℂ)) * R') a q‖ ≤
      m * Sd μ * κ * Real.exp (μ * d p₀ a) := fun a => by
    rw [entC_opK_mul hD]
    obtain ⟨s0, s1⟩ := h.hS μ hμ
    refine (tsum_of_norm_bounded (((s1 a).1.mul_left (m * Real.exp (μ * d p₀ a))).mul_right κ).hasSum fun b => ?_).trans ?_
    · rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hd a b) ((k2 b q).trans (mul_le_of_le_one_right hκ.le (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg h.rrate_pos.le (h.hd.nonneg _ _)))))) (norm_nonneg _) (by positivity)
    · rw [tsum_mul_right, tsum_mul_left]
      calc (m * Real.exp (μ * d p₀ a) * ∑' b, Real.exp (-(μ * d a b))) * κ
          ≤ (m * Real.exp (μ * d p₀ a) * Sd μ) * κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s1 a).2 (by positivity)) hκ.le
        _ = _ := by ring
  obtain ⟨s0, s1⟩ := h.hS (l - μ) (by linarith)
  have hB : 0 ≤ κ * (m * Sd μ * κ) := mul_nonneg hκ.le (mul_nonneg (mul_nonneg hm (h.hS μ hμ).1) hκ.le)
  refine (tsum_of_norm_bounded ((s1 p₀).1.mul_left (κ * (m * Sd μ * κ))).hasSum fun a => ?_).trans ?_
  · rw [norm_mul]
    calc ‖entC R p₀ a‖ * ‖entC (opK (fun p q => ((H p q - H' p q : ℝ) : ℂ)) * R') a q‖
        ≤ (κ * Real.exp (-(l * d p₀ a))) * (m * Sd μ * κ * Real.exp (μ * d p₀ a)) :=
          mul_le_mul (k1 p₀ a) (hin a) (norm_nonneg _) (by positivity)
      _ = κ * (m * Sd μ * κ) * (Real.exp (-(l * d p₀ a)) * Real.exp (μ * d p₀ a)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (s1 p₀).2 hB

theorem radius (h : HData d Sd H M ν cH c₁) : 0 < c₁ - cH / 2 ∧ c₁ - cH / 2 < c₁ := by
  constructor <;> linarith [h.hc, h.hcc]

theorem sphere_res (h : HData d Sd H M ν cH c₁) : ∀ z ∈ Metric.sphere (c₁ : ℂ) (c₁ - cH / 2), z ∈ resolventSet ℂ (opR H) :=
  fun z hz => (h.res (by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hz).ge)).1

end YMFlow.Lib.Resolvent.HData

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {ι : Type}

/-- The logarithm over the circle `C(c₁, c₁ - cH/2)`. -/
def logE (H : ι → ι → ℝ) (cH c₁ : ℝ) (p q : ι) : ℂ := logI (entL p q) (opR H) c₁ (c₁ - cH / 2)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.HData

open scoped ENNReal Topology
open Filter
variable {ι : Type}
variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ} {H H' : ι → ι → ℝ} {M ν cH c₁ : ℝ}

theorem logE_le (h : HData d Sd H M ν cH c₁) {Cl : ℝ}
    (hCl : ∀ z ∈ Metric.sphere (c₁ : ℂ) (c₁ - cH / 2), ‖Complex.log z‖ ≤ Cl) (p q : ι) :
    ‖logE H cH c₁ p q‖ ≤ (c₁ - cH / 2) * (Cl * (4 / cH * Real.exp (-(rrate Sd M ν cH * d p q)))) :=
  norm_logI_le _ h.radius.1 hCl fun z hz =>
    (h.res (by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hz).ge)).2.1 p q

theorem logE_sub_le (h : HData d Sd H M ν cH c₁) (h' : HData d Sd H' M ν cH c₁) {Cl : ℝ}
    (hCl : ∀ z ∈ Metric.sphere (c₁ : ℂ) (c₁ - cH / 2), ‖Complex.log z‖ ≤ Cl) {m μ : ℝ} (hm : 0 ≤ m) (hμ : 0 < μ)
    (hμl : μ < rrate Sd M ν cH) {p₀ : ι}
    (hd : ∀ p q, |H p q - H' p q| ≤ m * Real.exp (μ * d p₀ p) * Real.exp (-(μ * d p q))) (q : ι) :
    ‖logE H cH c₁ p₀ q - logE H' cH c₁ p₀ q‖ ≤
      (c₁ - cH / 2) * (Cl * (4 / cH * (m * Sd μ * (4 / cH)) * Sd (rrate Sd M ν cH - μ))) :=
  norm_logI_sub_le _ h.radius.1 h.radius.2 h.sphere_res h'.sphere_res hCl fun z hz =>
    h.res_sub_le h' (by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hz).ge) hm hμ hμl hd q

theorem circle_int (h : HData d Sd H M ν cH c₁) (p q : ι) :
    CircleIntegrable (fun z => Complex.log z * entC (resolvent (opR H) z) p q) (c₁ : ℂ) (c₁ - cH / 2) :=
  (cont_integrand (entL p q) h.radius.2 h.sphere_res).circleIntegrable h.radius.1.le

end YMFlow.Lib.Resolvent.HData

namespace YMFlow.Lib.Resolvent

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- Almost surely, `U'` is one on the tree. -/
theorem ae_treeOne (hD : CondLaw.PartD N ε K) (V : F.Coarse m) :
    ∀ᵐ p ∂(F.condLaw m hm1 V), ∀ e, inTreeT K.b e → YMFlow.Lib.Misc.Uprime S V p.1 e = 1 := by
  have hset : MeasurableSet {U : F.Fine m | ∀ e, inTreeT K.b e → U e = 1} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : inTreeT K.b e
    · simp only [he, true_imp_iff]
      exact measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    · simp [he]
  have h1 : ∀ᵐ U ∂(treeHaar (N := N) K.b (F.side m)), U ∈ {U : F.Fine m | ∀ e, inTreeT K.b e →
      U e = 1} := by
    rw [treeHaar_eq]
    exact (ae_map_iff measurable_treeExt.aemeasurable hset).2
      (Filter.Eventually.of_forall fun x => treeExt_one x)
  have h2 : ∀ᵐ U ∂((F.condLaw m hm1 V).map fun p => YMFlow.Lib.Misc.Uprime S V p.1),
      U ∈ {U : F.Fine m | ∀ e, inTreeT K.b e → U e = 1} := by
    rw [YMFlow.Lib.Graphs.condLaw_map S hD V]
    exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le h1) _
  exact ae_of_ae_map (YMFlow.Lib.Graphs.measurable_Uprime_fst S V).aemeasurable h2

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}

theorem measurable_inv_SU : Measurable fun v : SU N => v⁻¹ := continuous_inv.measurable

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem restrictY0_idem {L : ℕ+} (R : ℕ) (V : Field (Torus L) (SU N)) :
    restrictY0 R (restrictY0 R V) = restrictY0 R V := by
  funext e
  unfold restrictY0
  split_ifs <;> rfl

theorem restrictY0_of {L : ℕ+} {R : ℕ} (V : Field (Torus L) (SU N)) {e : Link (Torus L)}
    (he : InternalY0 R e) : restrictY0 R V e = V e := by
  unfold restrictY0
  rw [if_pos he]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- A nonzero element of the Lie algebra for `N ≥ 2`. -/
def diagI (hN : 2 ≤ N) : Lie N :=
  ⟨Matrix.diagonal fun k : Fin N => if k = ⟨0, by omega⟩ then Complex.I
      else if k = ⟨1, by omega⟩ then -Complex.I else 0, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i = ⟨0, by omega⟩
        · simp [h0]
        · by_cases h1 : i = ⟨1, by omega⟩
          · simp [h1]
          · simp [h0, h1]
      · simp [Matrix.diagonal_apply_ne _ hij]
    · rw [Matrix.trace_diagonal]
      have h01 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
      · simp [h01]
      · intro k _ hk
        simp [hk.1, hk.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem diagI_ne (hN : 2 ≤ N) : diagI hN ≠ 0 := by
  intro h
  have := congrArg (fun X : Lie N => X.mat ⟨0, by omega⟩ ⟨0, by omega⟩) h
  simp [diagI, Lie.mat] at this
  exact Complex.I_ne_zero this

theorem finrank_Lie_ne_zero (hN : 2 ≤ N) : (Module.finrank ℝ (Lie N) : ℝ) ≠ 0 := by
  have : 0 < Module.finrank ℝ (Lie N) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨diagI hN, diagI_ne hN⟩
  exact_mod_cast this.ne'

theorem scalarPart_inner (hN : 2 ≤ N) (K : Kern) :
    scalarPart (fun (e e' : Link ℤ) (X Y : Lie N) => K e e' * inner ℝ X Y) = K := by
  funext e e'
  unfold scalarPart
  have h1 : ∀ a, inner ℝ (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a) = (1 : ℝ) :=
    fun a => by simp
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm _ (K e e'), inv_mul_cancel₀ (finrank_Lie_ne_zero hN), mul_one]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem ldist_le_dOrigin {e e' : Link ℤ} (t : LocalTerms.HessIdx e e') :
    ldist e e' ≤ dOrigin t.1.2 := by
  have h1 : ldist e e' = ldist ((e.1 - t.1.1, e.2) : Link ℤ) (e'.1 - t.1.1, e'.2) := by
    unfold ldist pdist
    congr 1
    funext i
    simp [sub_sub_sub_cancel_right]
  rw [h1]
  refine le_trans ?_ (le_max_left _ _)
  have hmem : (((e.1 - t.1.1, e.2), (e'.1 - t.1.1, e'.2)) : Link ℤ × Link ℤ) ∈
      t.1.2 ×ˢ t.1.2 := Finset.mem_product.2 ⟨t.2.1, t.2.2⟩
  exact Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) hmem

theorem ldist_comm' (e e' : Link ℤ) : ldist e' e = ldist e e' := by
  unfold ldist pdist
  congr 1
  funext i
  show (e'.1 i - e.1 i).natAbs = (e.1 i - e'.1 i).natAbs
  rw [← Int.natAbs_neg, neg_sub]

theorem tsum_ite_mem (X : Finset (Link ℤ)) (a : ℝ≥0∞) :
    ∑' f : Link ℤ, (if f ∈ X then a else 0) = X.card * a := by
  rw [tsum_eq_sum (s := X) (fun f hf => if_neg hf)]
  rw [Finset.sum_congr rfl fun f hf => if_pos hf, Finset.sum_const, nsmul_eq_mul]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem mat_mul (V W : SU N) : YMFlow.Lib.SUChart.mat (V * W) = YMFlow.Lib.SUChart.mat V * YMFlow.Lib.SUChart.mat W := rfl

theorem mat_inv (V : SU N) : YMFlow.Lib.SUChart.mat V⁻¹ = star (YMFlow.Lib.SUChart.mat V) := rfl

/-- The third inequality. -/
theorem absSU_inv (V : SU N) : absSU V⁻¹ = absSU V := by
  have : (YMFlow.Lib.SUChart.mat V⁻¹).trace.re = (YMFlow.Lib.SUChart.mat V).trace.re := by
    rw [mat_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    simp
  simp only [absSU, rho, this]

/-- The second inequality: conjugation invariance. -/
theorem absSU_conj (V g : SU N) : absSU (g * V * g⁻¹) = absSU V := by
  have : (YMFlow.Lib.SUChart.mat (g * V * g⁻¹)).trace = (YMFlow.Lib.SUChart.mat V).trace := by
    rw [mat_mul, mat_mul, mat_inv, Matrix.trace_mul_cycle, YMFlow.Lib.SUChart.star_mul_self g, Matrix.one_mul]
  simp only [absSU, rho, this]

/-- The first inequality of `|·|`. -/
theorem absSU_mul (hN : 0 < N) (V W : SU N) : absSU (V * W) ≤ absSU V + absSU W := by
  rw [YMFlow.Lib.SUChart.absSU_eq hN, YMFlow.Lib.SUChart.absSU_eq hN, YMFlow.Lib.SUChart.absSU_eq hN, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have : YMFlow.Lib.SUChart.mat (V * W) - 1 = (YMFlow.Lib.SUChart.mat V - 1) * YMFlow.Lib.SUChart.mat W + (YMFlow.Lib.SUChart.mat W - 1) := by
    rw [mat_mul]; noncomm_ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [YMFlow.Lib.SUChart.norm_mul_unitary _ _ (YMFlow.Lib.SUChart.mem_unitary W)]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
open YMFlow

theorem four_T_ne_top {c : ℝ} (hc : 0 < c) :
    4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(c * (pdist x 0 : ℝ)))) ≠ ⊤ :=
  ENNReal.mul_ne_top (by norm_num) (YMFlow.Lib.Series.tsum_pt_exp_ne_top hc)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

variable {N : ℕ}

/-- The cover form of degree two of a family with absolutely convergent forms is `K ⟨·,·⟩` with `K` the
scalar part. -/
theorem coverForm_scalar {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hhess : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y)
    (hsum : ∀ es, CoverFormSummable W.a 2 es) (e e' : Link ℤ) (X Y : Lie N) :
    coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.kernel e e' * inner ℝ X Y := by
  have hKd : W.kernel = YMFlow.Lib.Resolvent.diagK_KForm (coverForm W.a 2 one_le_two) :=
    diagK_eq_scalarPart _ W.hessian fun e e' X Y => (hhess e e' X Y).symm
  rw [hKd]
  refine form_eq_diagK (YMFlow.Lib.Misc.commutant N) _ e e' (fun V X Y => ?_) X Y
  have h := YMFlow.Lib.OneStep.coverForm_adSU (a := W.a) W.gauge one_le_two (hsum ![e, e']) V ![X, Y]
  have e1 : (fun i => adSU V ((![X, Y] : Fin 2 → Lie N) i)) = ![adSU V X, adSU V Y] := by
    funext i; fin_cases i <;> rfl
  rw [e1] at h
  exact h

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter

theorem bd_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {M M' : ℕ → ℝ} {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) (hg : BD M g t) (hf : BD M' f s) (hst : ∀ x ∈ s, f x ∈ t) :
    BD (cC M M') (fun x => g (f x)) s := by
  refine ⟨hg.smooth.comp hf.smooth hst, fun k x hx => ?_⟩
  refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed (hg.contDiffAt ht (hst x hx) k) (hf.contDiffAt hs hx k)
    (fun i hi => (hg.bound i _ (hst x hx)).trans (le_mS M hi)) fun i h1 hi => ?_
  have h2 : 1 ≤ 1 + mS M' k := by linarith [mS_nonneg M' k]
  exact ((hf.bound i x hx).trans ((le_mS M' hi).trans (by linarith))).trans (le_self_pow₀ h2 (by omega))

theorem bd_ode {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {MΦ : ℕ → ℝ} {R M0 : ℝ} {f : P → E} {Φ : E × P → P →L[ℝ] E} {s : Set P} {t : Set (E × P)} (hs : IsOpen s)
    (ht : IsOpen t) (hΦ : BD MΦ Φ t) (hR : ∀ x ∈ s, ‖x‖ ≤ R) (hst : ∀ x ∈ s, (f x, x) ∈ t)
    (h0 : ∀ x ∈ s, ‖f x‖ ≤ M0) (hd : ∀ x ∈ s, HasFDerivAt f (Φ (f x, x)) x) : BD (cO MΦ R M0) f s := by
  have heq : ∀ x ∈ s, fderiv ℝ f x = Φ (f x, x) := fun x hx => (hd x hx).fderiv
  have hsm : ∀ n : ℕ, ContDiffOn ℝ n f s := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = ((n : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
      exact ((hΦ.smooth.of_le (by exact_mod_cast le_top)).comp (ih.prodMk contDiffOn_id) hst).congr heq
  have hc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s := contDiffOn_infty.2 hsm
  have hid : BD (fun _ => max |R| 1) (fun x : P => x) s :=
    bd_clm (ContinuousLinearMap.id ℝ P) ContinuousLinearMap.norm_id_le fun x hx => (hR x hx).trans (le_abs_self R)
  have key : ∀ n : ℕ, ∀ k ≤ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ k f x‖ ≤ cO MΦ R M0 n := by
    intro n
    induction n with
    | zero =>
      intro k hk x hx
      obtain rfl : k = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact (h0 x hx).trans (le_abs_self _)
    | succ n ih =>
      intro k hk x hx
      have e1 := cO_nonneg MΦ R M0 n
      have e2 := mS_nonneg MΦ n
      have e3 : 0 ≤ max |R| 1 := (abs_nonneg R).trans (le_max_left _ _)
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · refine (ih k (by omega) x hx).trans ?_
        rw [cO]
        exact le_add_of_nonneg_right (by positivity)
      · obtain rfl : k = n + 1 := by omega
        rw [← norm_iteratedFDeriv_fderiv]
        have hev : fderiv ℝ f =ᶠ[𝓝 x] (Φ ∘ fun y => (f y, y)) := by
          filter_upwards [hs.mem_nhds hx] with y hy using heq y hy
        rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, cO]
        have hfx : ∀ i : ℕ, ContDiffAt ℝ i f x := fun i =>
          (hc.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast le_top)
        refine (YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed (f := fun y => (f y, y)) (C := mS MΦ n) (D := 1 + cO MΦ R M0 n + max |R| 1)
          (hΦ.contDiffAt ht (hst x hx) n) ((hfx n).prodMk contDiffAt_id)
          (fun i hi => (hΦ.bound i _ (hst x hx)).trans (le_mS MΦ hi)) fun i h1 hi => ?_).trans
          (le_add_of_nonneg_left e1)
        rw [iteratedFDeriv_prodMk (g := fun y : P => y) (hfx i) contDiffAt_id le_rfl]
        have h3 : max ‖iteratedFDeriv ℝ i f x‖ ‖iteratedFDeriv ℝ i (fun x : P => x) x‖ ≤
            1 + cO MΦ R M0 n + max |R| 1 :=
          max_le ((ih i hi x hx).trans (by linarith)) ((hid.bound i x hx).trans (by linarith))
        exact ((ContinuousMultilinearMap.opNorm_prod _ _).trans_le h3).trans
          (le_self_pow₀ (by linarith) (by omega))
  exact ⟨hc, fun k x hx => key k k le_rfl x hx⟩

theorem bd_inv {𝔄 P : Type} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {κ R : ℝ} {M : ℕ → ℝ} {A u : P → 𝔄} {s : Set P} (hs : IsOpen s) (hR : ∀ x ∈ s, ‖x‖ ≤ R)
    (hA : BD M A s) (h1 : ∀ x ∈ s, u x * A x = 1) (h2 : ∀ x ∈ s, A x * u x = 1) (hu : ∀ x ∈ s, ‖u x‖ ≤ κ) :
    BD (cI κ R M) u s := by
  set t : Set (𝔄 × P) := Metric.ball 0 (κ + 1) ×ˢ s
  have ht : IsOpen t := Metric.isOpen_ball.prod hs
  have b1 : BD (fun _ => max (κ + 1) 1) (fun q : 𝔄 × P => q.1) t :=
    bd_clm (ContinuousLinearMap.fst ℝ 𝔄 P) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      rw [one_mul]; exact norm_fst_le q) fun q hq =>
      (mem_ball_zero_iff.1 hq.1).le
  have b2 : BD (fun _ => max R 1) (fun q : 𝔄 × P => q.2) t :=
    bd_clm (ContinuousLinearMap.snd ℝ 𝔄 P) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      rw [one_mul]; exact norm_snd_le q) fun q hq => hR _ hq.2
  have b3 := bd_bilin (ContinuousLinearMap.mulLeftRight ℝ 𝔄) (ContinuousLinearMap.opNorm_mulLeftRight_le ℝ 𝔄) ht b1 b1
  have b4 := bd_comp ht hs (hA.fderiv hs) b2 fun q hq => hq.2
  have b5 := bd_bilin (ContinuousLinearMap.compL ℝ P 𝔄 𝔄) (ContinuousLinearMap.norm_compL_le ℝ P 𝔄 𝔄) ht b3 b4
  have b6 := b5.clm_comp ht (-ContinuousLinearMap.id ℝ (P →L[ℝ] 𝔄)) (c := 1)
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  refine bd_ode hs ht b6 hR (fun x hx => ⟨?_, hx⟩) hu fun x hx => ?_
  · exact mem_ball_zero_iff.2 ((hu x hx).trans_lt (by linarith))
  · have hAx : HasFDerivAt A (fderiv ℝ A x) x := ((hA.contDiffAt hs hx 1).differentiableAt (by norm_num)).hasFDerivAt
    let U : 𝔄ˣ := ⟨A x, u x, h2 x hx, h1 x hx⟩
    have h3 : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ 𝔄 (u x) (u x)) (A x) :=
      hasFDerivAt_ringInverse (𝕜 := ℝ) U
    have h4 := h3.comp x hAx
    have h5 : u =ᶠ[𝓝 x] Ring.inverse ∘ A := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact (Ring.inverse_unit (⟨A y, u y, h2 y hy, h1 y hy⟩ : 𝔄ˣ)).symm
    refine (h4.congr_of_eventuallyEq h5).congr_fderiv ?_
    ext v
    simp

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter
variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]

/-- **The logarithm has bounded derivatives.** -/
theorem bd_logI {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (e : 𝔄 →L[ℂ] ℂ) (he : ‖e‖ ≤ 1) {c r Cl κ R : ℝ}
    (hr : 0 ≤ r) (hrc : r < c) (hCl0 : 0 ≤ Cl) (hCl : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl)
    {M : ℕ → ℝ} {A : P → 𝔄} {s : Set P} (hs : IsOpen s) (hR : ∀ x ∈ s, ‖x‖ ≤ R) (hA : BD M A s) (hκ : 0 ≤ κ)
    (h : ∀ x ∈ s, ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ (A x) ∧ ‖resolvent (A x) z‖ ≤ κ) :
    BD (cLog c r Cl κ R M) (fun x => logI e (A x) c r) s := by
  have h1 : BD (fun k => (|c| + |r|) + 1 * M k) (fun x => resS c r (A x)) s :=
    ((bd_const (idS 𝔄 c r) s).weaken fun _ => norm_idS_le).add (hA.clm_comp hs (-cstL c r) (c := 1)
      (by rw [norm_neg]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _)) hs
  have hr' := fun x (hx : x ∈ s) => inverse_resS (c := c) (r := r) fun z hz => (h x hx z hz).1
  have h2 : BD (cI κ R fun k => (|c| + |r|) + 1 * M k) (fun x => Ring.inverse (resS c r (A x))) s := by
    refine bd_inv hs hR h1 (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · rw [hr' x hx]; exact (resF_mul _).1
    · rw [hr' x hx]; exact (resF_mul _).2
    · rw [hr' x hx]; exact (ContinuousMap.norm_le _ hκ).2 fun z => (h x hx z z.2).2
  refine (h2.clm_comp hs (logL e hr hrc hCl) (norm_logL_le e he hr hrc hCl0 hCl)).congr hs fun x hx => ?_
  rw [hr' x hx, logL_resF]

/-- The inverse has bounded derivatives. -/
theorem bd_res {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {κ R : ℝ} {z : ℂ} {M : ℕ → ℝ} {A : P → 𝔄} {s : Set P}
    (hs : IsOpen s) (hR : ∀ x ∈ s, ‖x‖ ≤ R) (hA : BD M A s)
    (h : ∀ x ∈ s, z ∈ resolventSet ℂ (A x) ∧ ‖resolvent (A x) z‖ ≤ κ) :
    BD (cI κ R fun k => ‖z‖ + 1 * M k) (fun x => resolvent (A x) z) s := by
  have h1 : BD (fun k => ‖z‖ + 1 * M k) (fun x => algebraMap ℂ 𝔄 z + (-ContinuousLinearMap.id ℝ 𝔄) (A x)) s :=
    ((bd_const (algebraMap ℂ 𝔄 z) s).weaken fun _ => (norm_algebraMap' 𝔄 z).le).add
      (hA.clm_comp hs (-ContinuousLinearMap.id ℝ 𝔄) (c := 1)
      (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)) hs
  have e : ∀ x, algebraMap ℂ 𝔄 z + (-ContinuousLinearMap.id ℝ 𝔄) (A x) = algebraMap ℂ 𝔄 z - A x := fun x =>
    (sub_eq_add_neg _ _).symm
  refine bd_inv hs hR h1 (fun x hx => ?_) (fun x hx => ?_) fun x hx => (h x hx).2
  · rw [e]; exact Ring.inverse_mul_cancel _ (h x hx).1
  · rw [e]; exact Ring.mul_inverse_cancel _ (h x hx).1

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.BD

open scoped Topology
open Filter
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem comp_clm {M : ℕ → ℝ} {g : F → G} {t : Set F} (h : BD M g t) (ht : IsOpen t) (L : E →L[ℝ] F)
    (hL : ‖L‖ ≤ 1) {s : Set E} (hst : ∀ x ∈ s, L x ∈ t) : BD M (fun x => g (L x)) s := by
  refine ⟨h.smooth.comp L.contDiff.contDiffOn hst, fun k x hx => ?_⟩
  have e := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at L (h.contDiffAt ht (hst x hx) k) le_rfl
  change ‖iteratedFDeriv ℝ k (g ∘ L) x‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => ?_) fun _ _ => hL)).trans
    (h.bound k _ (hst x hx))
  exact norm_nonneg _

end YMFlow.Lib.Resolvent.BD

namespace YMFlow.Lib.Resolvent

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem enorm_hessTerm_le (W : LocalTerms N c Cj) (e e' : Link ℤ) {Y : Lie N} (hY : ‖Y‖ = 1)
    (t : LocalTerms.HessIdx e e') :
    ‖W.hessTerm e e' Y Y t‖ₑ ≤ cNorm (W.a t.1.2) t.1.2 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal (YMFlow.Lib.OneStep.cNorm_ne_top W t.1.2 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold LocalTerms.hessTerm
  refine ((derivX (W.a t.1.2) t.1.2 1 2).le_opNorm _).trans ?_
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.norm_single, hY, mul_one]
  exact YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.OneStep.cNorm_ne_top W _ 2) 1 le_rfl

theorem enorm_hessian_le (W : LocalTerms N c Cj) (e e' : Link ℤ) {Y : Lie N} (hY : ‖Y‖ = 1) :
    ‖W.hessian e e' Y Y‖ₑ ≤ ∑' t : LocalTerms.HessIdx e e', cNorm (W.a t.1.2) t.1.2 2 :=
  enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun t => enorm_hessTerm_le W e e' hY t)

theorem enorm_kernel_le (W : LocalTerms N c Cj) (e e' : Link ℤ) :
    ‖W.kernel e e'‖ₑ ≤ ∑' t : LocalTerms.HessIdx e e', cNorm (W.a t.1.2) t.1.2 2 := by
  set S := ∑' t : LocalTerms.HessIdx e e', cNorm (W.a t.1.2) t.1.2 2
  have hb : ∀ a, ‖stdOrthonormalBasis ℝ (Lie N) a‖ = 1 := fun a =>
    (stdOrthonormalBasis ℝ (Lie N)).orthonormal.1 a
  unfold LocalTerms.kernel scalarPart
  rw [enorm_mul]
  have h1 : ‖∑ a, W.hessian e e' (stdOrthonormalBasis ℝ (Lie N) a)
      (stdOrthonormalBasis ℝ (Lie N) a)‖ₑ ≤ (Module.finrank ℝ (Lie N) : ℝ≥0∞) * S := by
    refine (enorm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => enorm_hessian_le W e e' (hb a)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hd : Module.finrank ℝ (Lie N) = 0
  · simp [hd]
  · have h2 : ‖((Module.finrank ℝ (Lie N) : ℝ))⁻¹‖ₑ * (Module.finrank ℝ (Lie N) : ℝ≥0∞) = 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hd) (ENNReal.natCast_ne_top _)
    calc _ ≤ ‖((Module.finrank ℝ (Lie N) : ℝ))⁻¹‖ₑ * ((Module.finrank ℝ (Lie N) : ℝ≥0∞) * S) :=
          mul_le_mul_right h1 _
      _ = S := by rw [← mul_assoc, h2, one_mul]

/-- The weighted row sums of the kernel. -/
theorem row_le (W : LocalTerms N c Cj) (e : Link ℤ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤
      ∑' X : Finset (Link ℤ), (X.card : ℝ≥0∞) * X.card *
        (ENNReal.ofReal (Real.exp (ν * dOrigin X)) * cNorm (W.a X) X 2) := by
  set F : Finset (Link ℤ) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (Real.exp (ν * dOrigin X)) * cNorm (W.a X) X 2
  let P : Link ℤ → Set (Pt ℤ × Finset (Link ℤ)) := fun e' =>
    {t | (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2}
  have step1 : ∀ e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖W.kernel e e'‖₊ : ℝ≥0∞) ≤
      ∑' t : Pt ℤ × Finset (Link ℤ), (P e').indicator (fun t => F t.2) t := by
    intro e'
    rw [← tsum_subtype (P e') (fun t => F t.2)]
    refine (mul_le_mul_right (enorm_kernel_le W e e') _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun t => mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν))
    exact_mod_cast ldist_le_dOrigin (e := e) (e' := e') t
  refine (ENNReal.tsum_le_tsum step1).trans ?_
  rw [← ENNReal.tsum_prod (f := fun e' t => (P e').indicator (fun t => F t.2) t)]
  let G : Finset (Link ℤ) × Link ℤ × Link ℤ → ℝ≥0∞ := fun q =>
    if q.2.1 ∈ q.1 then (if q.2.2 ∈ q.1 then F q.1 else 0) else 0
  let φ : Link ℤ × (Pt ℤ × Finset (Link ℤ)) → Finset (Link ℤ) × Link ℤ × Link ℤ := fun p =>
    (p.2.2, (e.1 - p.2.1, e.2), (p.1.1 - p.2.1, p.1.2))
  have hφ : Function.Injective φ := by
    rintro ⟨⟨e1, i1⟩, x1, X1⟩ ⟨⟨e2, i2⟩, x2, X2⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hX, ⟨hx, -⟩, he, hi⟩ := h
    have hx' : x1 = x2 := by
      have := congrArg (fun y => e.1 - y) hx
      simpa using this
    subst hx' hX hi
    have : e1 = e2 := by simpa using he
    subst this
    rfl
  have hG : ∀ p, (P p.1).indicator (fun t => F t.2) p.2 = G (φ p) := by
    rintro ⟨e', x, X⟩
    simp only [Set.indicator_apply, P, Set.mem_setOf_eq, G, φ]
    by_cases h1 : (e.1 - x, e.2) ∈ X <;> by_cases h2 : (e'.1 - x, e'.2) ∈ X <;> simp [h1, h2]
  simp only [hG]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hφ G).trans (le_of_eq ?_)
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun X => ?_
  rw [ENNReal.tsum_prod']
  simp only [G]
  have h1 : ∀ f : Link ℤ, ∑' f' : Link ℤ, (if f ∈ X then (if f' ∈ X then F X else 0) else 0) =
      if f ∈ X then X.card * F X else 0 := by
    intro f
    by_cases hf : f ∈ X
    · simp only [hf, if_true]; exact tsum_ite_mem X _
    · simp [hf]
  simp only [h1]
  rw [tsum_ite_mem, mul_assoc]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
variable {N : ℕ}

theorem tupleDiam_le {l : ℕ} (x : Pt ℤ) (X : Finset (Link ℤ)) (es : Fin l → Link ℤ)
    (h : ∀ i, es i ∈ shiftLinks x X) : tupleDiam es ≤ dOrigin X := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 (h st.1)
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 (h st.2)
  rw [← hy', ← hz']
  have h1 : ldist ((y.1 + x, y.2) : Link ℤ) ((z.1 + x, z.2) : Link ℤ) = ldist y z := by
    simp only [ldist]
    exact YMFlow.Lib.Taylor.pdist_add_right _ _ _
  rw [h1]
  have h2 : ldist y z ≤ sdiam X :=
    Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) (s := X ×ˢ X) (b := (y, z))
      (Finset.mem_product.2 ⟨hy, hz⟩)
  exact le_trans h2 (le_max_left _ _)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {L : ℕ+}

/-- The coordinate `γ` of `Θ_k y`. -/
theorem cubeSym_apply (R : ℕ) (k : CubeIdx (L : ℕ) R) (y : Pt (Torus L)) (γ : Dir) :
    (cubeSym R k).apply y γ = if (k γ : ℕ) % 2 = 1 then
      ((((k γ : ℕ) + 1) * R - 1 : ℕ) : Torus L) - y γ else y γ + (((k γ : ℕ) * R : ℕ) : Torus L) := by
  simp only [Sym.apply, cubeSym, Sym.sgn, YMFlow.Lib.Torus.perm_one_symm]
  by_cases h : (k γ : ℕ) % 2 = 1
  · simp only [h, decide_true, if_true]; ring
  · simp only [h, decide_false, if_false, Bool.false_eq_true]; ring

/-- The value of the coordinate `γ` of `Θ_k y`, for every `y`. -/
theorem val_cubeSym (R : ℕ) (hR : 0 < R) (k : CubeIdx (L : ℕ) R) (y : Pt (Torus L)) (γ : Dir) :
    ((cubeSym R k).apply y γ).val = if (k γ : ℕ) % 2 = 1 then
      (if (y γ).val ≤ (k γ : ℕ) * R + R - 1 then (k γ : ℕ) * R + R - 1 - (y γ).val
        else (k γ : ℕ) * R + R - 1 + (L : ℕ) - (y γ).val)
      else (if (y γ).val + (k γ : ℕ) * R < (L : ℕ) then (y γ).val + (k γ : ℕ) * R
        else (y γ).val + (k γ : ℕ) * R - (L : ℕ)) := by
  have hk := succ_mul_le (k γ)
  have e : ((k γ : ℕ) + 1) * R = (k γ : ℕ) * R + R := by ring
  rw [cubeSym_apply]
  by_cases h1 : (k γ : ℕ) % 2 = 1
  · simp only [h1, if_true]
    rw [val_cast_sub _ _ (by omega), e]
  · simp only [h1, if_false]
    rw [val_add_cast _ _ (by omega)]

/-- `y ∈ Y₀` iff `Θ_k y` lies in the cube `k`. -/
theorem inY0_iff (R : ℕ) (hR : 0 < R) (k : CubeIdx (L : ℕ) R) (y : Pt (Torus L)) :
    InY0 R y ↔ InCubeK R k ((cubeSym R k).apply y) := by
  unfold InY0 InCubeK
  refine forall_congr' fun γ => ?_
  have hk := succ_mul_le (k γ)
  have e : ((k γ : ℕ) + 1) * R = (k γ : ℕ) * R + R := by ring
  have hy := ZMod.val_lt (y γ)
  rw [val_cubeSym R hR]
  generalize (k γ : ℕ) * R = a at *
  split_ifs <;> omega

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {N : ℕ} {L : ℕ+}

theorem apply_injective {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) : Function.Injective Θ.apply := by
  intro x y h
  funext γ
  have h1 := congrFun h γ
  simp only [Sym.apply, hΘ, YMFlow.Lib.Torus.perm_one_symm, add_left_inj] at h1
  have hs : Θ.sgn γ * Θ.sgn γ = 1 := by unfold Sym.sgn; split_ifs <;> ring
  calc x γ = Θ.sgn γ * (Θ.sgn γ * x γ) := by rw [← mul_assoc, hs, one_mul]
    _ = Θ.sgn γ * (Θ.sgn γ * y γ) := by rw [h1]
    _ = y γ := by rw [← mul_assoc, hs, one_mul]

theorem symLink_injective {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) : Function.Injective (symLink Θ) := by
  intro f f' h
  obtain ⟨x, α⟩ := f
  obtain ⟨x', α'⟩ := f'
  have hα : α = α' := by
    have := congrArg Prod.snd h
    rwa [symLink_snd hΘ, symLink_snd hΘ] at this
  subst hα
  have hb := congrArg Prod.fst h
  cases hf : Θ.flip α
  · simp only [symLink, Sym.applyLink, hΘ, Equiv.Perm.one_apply, hf, Bool.false_eq_true,
      if_false] at hb
    rw [apply_injective hΘ hb]
  · simp only [symLink, Sym.applyLink, hΘ, Equiv.Perm.one_apply, hf, if_true, sub_left_inj] at hb
    rw [apply_injective hΘ hb]

theorem symLink_bijective {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) : Function.Bijective (symLink Θ) :=
  (symLink_injective hΘ).bijective_of_finite

end YMFlow.Lib.Resolvent
