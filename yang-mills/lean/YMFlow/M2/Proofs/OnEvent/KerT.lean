module

public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Torus.Torus15
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.XU1

/-!
# OnEvent: the kernels `Γ`, `J` of the step on the torus and on `ℤ⁴` (09:322-334; s:fluctuation(i), (vi))

Both decay exponentially, and the kernels of the torus are the period sums of those of `ℤ⁴`. The sums of `J` against
fields of the torus are the sums over `ℤ⁴` against the periodic fields.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2

/-- A family with exponential decay in the distance of distinct links from a point `x`, zero below the distance `ρ`. -/
theorem decay_tsum {κ : Type*} {a C ρ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (x : Pt ℤ) {y : κ → Link ℤ}
    (hy : Function.Injective y) {g : κ → ℝ} (hg : ∀ k, |g k| ≤ C * Real.exp (-(2 * a * (pdist x (y k).1 : ℝ))))
    (hz : ∀ k, g k ≠ 0 → ρ ≤ (pdist x (y k).1 : ℝ)) :
    (Summable fun k => |g k|) ∧ ∑' k, |g k| ≤ C * Real.exp (-(a * ρ)) * Lib.Misc.S a := by
  have hs := YMFlow.Lib.Critical.summable_exp_link ha x
  have hs' : Summable fun k => C * Real.exp (-(a * ρ)) * Real.exp (-(a * (pdist (y k).1 x : ℝ))) :=
    (hs.comp_injective hy).mul_left _
  have hle : ∀ k, |g k| ≤ C * Real.exp (-(a * ρ)) * Real.exp (-(a * (pdist (y k).1 x : ℝ))) := fun k => by
    by_cases h : g k = 0
    · rw [h, abs_zero]; positivity
    · refine (hg k).trans ?_
      rw [mul_assoc C, ← Real.exp_add, YMFlow.Lib.LatticeSym.pdist_comm' (y k).1 x]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      nlinarith [hz k h]
  have h1 := Summable.of_nonneg_of_le (fun k => abs_nonneg (g k)) hle hs'
  refine ⟨h1, (h1.tsum_le_tsum hle hs').trans ?_⟩
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Lib.Misc.S, ← YMFlow.Lib.Critical.tsum_exp_link_shift x]
  exact tsum_comp_le_tsum_of_inj hs (fun _ => (Real.exp_pos _).le) hy

/-- The kernels of the step on `ℤ⁴` and on the torus. -/
structure KerDec (b : ℕ) (Lc Lf : ℕ+) (G J : Kern) (GT : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (JT : Link (Torus Lf) → Link (Torus Lc) → ℝ) (a C : ℝ) : Prop where
  a_pos : 0 < a
  C_nonneg : 0 ≤ C
  b_pos : 0 < b
  side : (Lf : ℕ) = b * Lc
  gz : ∀ e e', |G e e'| ≤ C * Real.exp (-(2 * a * (ldist e e' : ℝ)))
  jz : ∀ e f, |J e f| ≤ C * Real.exp (-(2 * a * (pdist e.1 (coarseZ b f.1) : ℝ)))
  gT : ∀ e e' : Link ℤ, GT (projLink Lf e) (projLink Lf e') = ∑' v : Pt ℤ, G e (e'.1 + (Lf : ℤ) • v, e'.2)
  jT : ∀ e f : Link ℤ, JT (projLink Lf e) (projLink Lc f) = ∑' v : Pt ℤ, J e (f.1 + (Lc : ℤ) • v, f.2)
  shift : ∀ (v : Pt ℤ) (e f : Link ℤ), J (e.1 + coarseZ b v, e.2) (f.1 + v, f.2) = J e f

/-- The kernels of a step with a kernel of the class. -/
theorem kerDec_of_body {p : BlockParams} {η ν c C : ℝ} {K : Kern} (hc : 0 < c) (hK : K.TransInv)
    (h : Fluctuation.Body p η ν c C K) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = p.b * Lc) :
    KerDec p.b Lc Lf (K.gamma p) (K.jmap p) (gammaT p Lc Lf K) (jmapT p Lc Lf K) (c / 2) C := by
  obtain ⟨⟨-, -, -, h1, h2, -⟩, -, -, -, -, h6⟩ := h
  obtain ⟨-, -, -, -, h3, h4, -⟩ := h6 Lc Lf hL
  have e2 : ∀ t : ℝ, -(2 * (c / 2) * t) = -(c * t) := fun t => by ring
  refine ⟨by linarith, ?_, ?_, hL, fun e e' => ?_, fun e f => ?_, h3, h4, YMFlow.Lib.Torus.jmap_shift hK p⟩
  · have := (abs_nonneg _).trans (h1 0 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  · have := Lf.pos
    rw [hL] at this
    exact Nat.pos_of_mul_pos_right this
  · rw [e2]; exact h1 e e'
  · rw [e2]; exact h2 e f

section

variable {b : ℕ} {Lc Lf : ℕ+} {G J : Kern} {GT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ} {a C : ℝ}

/-- A period sum without its central term. -/
theorem period_sub {g : Pt ℤ → ℝ} (hs : Summable fun v => |g v|) {B : ℝ}
    (h : ∑' v, |if v = 0 then 0 else g v| ≤ B) : |∑' v, g v - g 0| ≤ B := by
  classical
  have hs1 : Summable g := hs.of_abs
  rw [hs1.tsum_eq_add_tsum_ite 0, add_sub_cancel_left]
  refine le_trans ?_ h
  have h2 : Summable fun v => |if v = 0 then 0 else g v| := Summable.of_nonneg_of_le (fun v => abs_nonneg _)
    (fun v => by split_ifs <;> simp) hs
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun v => if v = 0 then 0 else g v) h2

namespace KerDec

variable (H : KerDec b Lc Lf G J GT JT a C)

include H

theorem jz' (e f : Link ℤ) (v : Pt ℤ) : |J e (f.1 + (Lc : ℤ) • v, f.2)| ≤
    C * Real.exp (-(2 * a * (pdist e.1 (coarseZ b f.1 + (Lf : ℤ) • v) : ℝ))) := by
  have := H.jz e (f.1 + (Lc : ℤ) • v, f.2)
  rwa [Lib.Misc.coarseZ_add, Lib.Misc.coarseZ_smul _ H.side] at this

theorem jT_sub (e f : Link ℤ) {ρ : ℝ} (h : ρ + (pdist e.1 (coarseZ b f.1) : ℝ) ≤ ((Lf : ℕ) : ℝ)) :
    |JT (projLink Lf e) (projLink Lc f) - J e f| ≤ C * Real.exp (-(a * ρ)) * Lib.Misc.S a := by
  have hi := (Prod.mk_left_injective f.2).comp (YMFlow.Lib.Torus.smul_add_injective (coarseZ b f.1) Lf)
  have e0 : J e f = J e (f.1 + (Lc : ℤ) • (0 : Pt ℤ), f.2) := by rw [smul_zero, add_zero]
  rw [H.jT, e0]
  refine period_sub (g := fun v => J e (f.1 + (Lc : ℤ) • v, f.2)) (decay_tsum (ρ := 0) H.a_pos H.C_nonneg e.1 hi
    (fun v => H.jz' e f v) fun v _ => Nat.cast_nonneg _).1 (decay_tsum H.a_pos H.C_nonneg e.1 hi (fun v => ?_)
    fun v hv => ?_).2
  · split_ifs
    · rw [abs_zero]; exact mul_nonneg H.C_nonneg (Real.exp_pos _).le
    · exact H.jz' e f v
  · have hv0 : v ≠ 0 := fun h0 => hv (if_pos h0)
    have h1 : ((Lf : ℕ) : ℝ) ≤ (pdist e.1 (coarseZ b f.1 + (Lf : ℤ) • v) : ℝ) + pdist e.1 (coarseZ b f.1) := by
      exact_mod_cast YMFlow.Lib.Resolvent.pdist_translate_ge Lf e.1 (coarseZ b f.1) v hv0
    show ρ ≤ (pdist e.1 (coarseZ b f.1 + (Lf : ℤ) • v) : ℝ)
    linarith

theorem gT_sub (e f : Link ℤ) {ρ : ℝ} (h : ρ + (ldist e f : ℝ) ≤ ((Lf : ℕ) : ℝ)) :
    |GT (projLink Lf e) (projLink Lf f) - G e f| ≤ C * Real.exp (-(a * ρ)) * Lib.Misc.S a := by
  have hi := (Prod.mk_left_injective f.2).comp (YMFlow.Lib.Torus.smul_add_injective f.1 Lf)
  have e0 : G e f = G e (f.1 + (Lf : ℤ) • (0 : Pt ℤ), f.2) := by rw [smul_zero, add_zero]
  rw [H.gT, e0]
  refine period_sub (g := fun v => G e (f.1 + (Lf : ℤ) • v, f.2)) (decay_tsum (ρ := 0) H.a_pos H.C_nonneg e.1 hi
    (fun v => H.gz e _) fun v _ => Nat.cast_nonneg _).1 (decay_tsum H.a_pos H.C_nonneg e.1 hi (fun v => ?_)
    fun v hv => ?_).2
  · split_ifs
    · rw [abs_zero]; exact mul_nonneg H.C_nonneg (Real.exp_pos _).le
    · exact H.gz e _
  · have hv0 : v ≠ 0 := fun h0 => hv (if_pos h0)
    have h1 : ((Lf : ℕ) : ℝ) ≤ (pdist e.1 (f.1 + (Lf : ℤ) • v) : ℝ) + pdist e.1 f.1 := by
      exact_mod_cast YMFlow.Lib.Resolvent.pdist_translate_ge Lf e.1 f.1 v hv0
    show ρ ≤ (pdist e.1 (f.1 + (Lf : ℤ) • v) : ℝ)
    have h2 : (ldist e f : ℝ) = pdist e.1 f.1 := rfl
    linarith

/-- The sum of a column of `J` over the fine links. -/
theorem col (f : Link ℤ) {g : Link ℤ → ℝ} (hg : ∀ e, |g e| ≤ |J e f|) {ρ : ℝ}
    (hz : ∀ e, g e ≠ 0 → ρ ≤ (pdist e.1 (coarseZ b f.1) : ℝ)) :
    (Summable fun e => |g e|) ∧ ∑' e, |g e| ≤ C * Real.exp (-(a * ρ)) * Lib.Misc.S a :=
  decay_tsum H.a_pos H.C_nonneg (coarseZ b f.1) Function.injective_id
    (fun e => (hg e).trans (by rw [YMFlow.Lib.LatticeSym.pdist_comm']; exact H.jz e f))
    fun e he => by rw [YMFlow.Lib.LatticeSym.pdist_comm']; exact hz e he

/-- The sum of a row of `J` over the coarse links. -/
theorem row (e : Link ℤ) {g : Link ℤ → ℝ} (hg : ∀ f, |g f| ≤ |J e f|) {ρ : ℝ}
    (hz : ∀ f, g f ≠ 0 → ρ ≤ (pdist e.1 (coarseZ b f.1) : ℝ)) :
    (Summable fun f => |g f|) ∧ ∑' f, |g f| ≤ C * Real.exp (-(a * ρ)) * Lib.Misc.S a :=
  decay_tsum H.a_pos H.C_nonneg e.1 (y := fun f : Link ℤ => (coarseZ b f.1, f.2))
    (fun _ _ h => Prod.ext (YMFlow.Lib.Misc.coarseZ_injective H.b_pos.ne' (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun f => (hg f).trans (H.jz e f)) hz

theorem jT_col (e0 : Link (Torus Lf)) (f : Link ℤ) :
    JT e0 (projLink Lc f) = ∑' e : (projLink Lf ⁻¹' {e0}), J e f := by
  have h1 := H.jT (liftLink e0) f
  rw [projLink_liftLink] at h1
  rw [h1, ← (fibreEquiv Lf e0).tsum_eq, ← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun v => ?_
  show _ = J (liftPt e0.1 + (Lf : ℤ) • v, e0.2) f
  rw [← H.shift ((Lc : ℤ) • v) (liftLink e0) (f.1 + (Lc : ℤ) • (Equiv.neg (Pt ℤ)) v, f.2), Lib.Misc.coarseZ_smul _ H.side]
  congr 1
  refine Prod.ext ?_ rfl
  simp

theorem jT_row (e : Link ℤ) (g : Link (Torus Lc)) :
    JT (projLink Lf e) g = ∑' f : (projLink Lc ⁻¹' {g}), J e f := by
  have h1 := H.jT e (liftLink g)
  rw [projLink_liftLink] at h1
  rw [h1, ← (fibreEquiv Lc g).tsum_eq]
  rfl

/-- A sum of a column over the torus. -/
theorem sum_col (f : Link ℤ) (X : Link (Torus Lf) → ℝ) :
    ∑ e0, JT e0 (projLink Lc f) * X e0 = ∑' e, J e f * X (projLink Lf e) := by
  have hs : Summable fun e => J e f * X (projLink Lf e) := by
    have h1 := (H.col f (g := fun e => J e f) (fun _ => le_rfl) (ρ := 0) fun _ _ => Nat.cast_nonneg _).1
    refine Summable.of_norm_bounded (g := fun e => |J e f| * ∑ e0, |X e0|) (h1.mul_right _) fun e => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun e0 => |X e0|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)) (abs_nonneg _)
  have h2 := hs.hasSum.tsum_fiberwise (projLink Lf)
  rw [← h2.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun e0 _ => ?_
  rw [H.jT_col, ← tsum_mul_right]
  refine tsum_congr fun e => ?_
  rw [show projLink Lf e.1 = e0 from e.2]

variable {N : ℕ}

theorem act_summable (e : Link ℤ) {B : Field ℤ (Lie N)} {P : ℝ} (hB : ∀ f, ‖B f‖ ≤ P) :
    Summable fun f => J e f • B f := by
  have h1 := (H.row e (g := J e) (fun _ => le_rfl) (ρ := 0) fun _ _ => Nat.cast_nonneg _).1
  refine Summable.of_norm_bounded (g := fun f => |J e f| * P) (h1.mul_right _) fun f => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)

/-- `J^Λ B` is `J` applied to the periodic field. -/
theorem applyJT_eq (B : Field (Torus Lc) (Lie N)) (e : Link ℤ) :
    applyJT JT B (projLink Lf e) = J.act (periodic Lc B) e := by
  have hs := H.act_summable e (B := periodic Lc B) (P := ∑ g, ‖B g‖) fun f =>
    Finset.single_le_sum (f := fun g => ‖B g‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have h2 := hs.hasSum.tsum_fiberwise (projLink Lc)
  rw [Kern.act, ← h2.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [H.jT_row]
  have h1 := (H.row e (g := J e) (fun _ => le_rfl) (ρ := 0) fun _ _ => Nat.cast_nonneg _).1.of_abs
  rw [← Summable.tsum_smul_const (f := fun f : (projLink Lc ⁻¹' {g}) => J e f) (h1.subtype _)]
  refine tsum_congr fun f => ?_
  rw [show periodic Lc B f.1 = B g from congrArg B f.2]

/-- Two fields which agree near `e`. -/
theorem act_sub (e : Link ℤ) {B B' : Field ℤ (Lie N)} {P ρ : ℝ} (hP : 0 ≤ P) (hB : ∀ f, ‖B f‖ ≤ P)
    (hB' : ∀ f, ‖B' f‖ ≤ P) (hag : ∀ f, (pdist e.1 (coarseZ b f.1) : ℝ) < ρ → B f = B' f) :
    ‖J.act B e - J.act B' e‖ ≤ C * Real.exp (-(a * ρ)) * Lib.Misc.S a * (2 * P) := by
  classical
  rw [Kern.act, Kern.act, ← (H.act_summable e hB).tsum_sub (H.act_summable e hB')]
  obtain ⟨h1, h2⟩ := H.row e (g := fun f => if (pdist e.1 (coarseZ b f.1) : ℝ) < ρ then 0 else J e f)
    (fun f => by split_ifs <;> simp) (ρ := ρ) fun f hf => by
      by_contra h
      exact hf (if_pos (not_le.1 h))
  have h3 : ∀ f, ‖J e f • B f - J e f • B' f‖ ≤
      |if (pdist e.1 (coarseZ b f.1) : ℝ) < ρ then 0 else J e f| * (2 * P) := fun f => by
    split_ifs with h
    · rw [hag f h, sub_self]; simp
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      linarith [hB f, hB' f]
  refine (tsum_of_norm_bounded (h1.mul_right _).hasSum h3).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end KerDec

end

end YMFlow.M2.Proofs.OnEvent
