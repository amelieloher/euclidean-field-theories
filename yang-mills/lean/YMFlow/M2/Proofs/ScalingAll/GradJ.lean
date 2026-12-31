module

public import YMFlow.M2.Proofs.ScalingAll.Jfour
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Torus.Torus01

/-!
# `J_{m,j}` maps gradients to gradients

For `φ` vanishing outside a ball, `J_{m,j}∇φ = ∇φ̄` with `φ̄(x) = φ(⌊x/b^j⌋)` (Fluctuation (iv) for the
single steps, and the composition).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- `φ` vanishes outside a ball. -/
@[expose] def BddSupp (φ : Pt ℤ → ℝ) : Prop := ∃ R : ℕ, ∀ x, R < pdist x 0 → φ x = 0

theorem bddSupp_growsPoly {φ : Pt ℤ → ℝ} (hφ : BddSupp φ) : GrowsPolyPt φ := by
  obtain ⟨R, hR⟩ := hφ
  refine ⟨∑ y ∈ Lib.Torus.cubeN R, |φ y|, 0, fun x => ?_⟩
  simp only [pow_zero, mul_one, Real.norm_eq_abs]
  by_cases hx : x ∈ Lib.Torus.cubeN R
  · exact Finset.single_le_sum (f := fun y => |φ y|) (fun _ _ => abs_nonneg _) hx
  · rw [Lib.Taylor.mem_Bset, not_le] at hx
    rw [hR x hx, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem pdist_le_div (L : ℕ) (hL : 1 ≤ L) (x : Pt ℤ) :
    pdist x 0 ≤ L * pdist (fun α => x α / (L : ℤ)) 0 + L := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  have h := Finset.le_sup (f := fun i => CoordAbs.cabs ((fun α => x α / (L : ℤ)) i - (0 : Pt ℤ) i))
    (Finset.mem_univ i)
  simp only [CoordAbs.cabs, Pi.zero_apply, sub_zero] at h ⊢
  have h1 := Int.mul_ediv_add_emod (x i) L
  have h2 : 0 ≤ x i % (L : ℤ) := Int.emod_nonneg _ (by omega)
  have h3 : x i % (L : ℤ) < L := Int.emod_lt_of_pos _ (by omega)
  have h4 : (x i).natAbs ≤ ((L : ℤ) * (x i / (L : ℤ))).natAbs + L := by
    generalize (L : ℤ) * (x i / (L : ℤ)) = u at h1
    omega
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h4
  exact h4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L h) L)

theorem bddSupp_coarseExt {L : ℕ} (hL : 1 ≤ L) {φ : Pt ℤ → ℝ} (hφ : BddSupp φ) :
    BddSupp (Lib.Misc.bar L φ) := by
  obtain ⟨R, hR⟩ := hφ
  refine ⟨L * (R + 1), fun x hx => hR _ ?_⟩
  have h := pdist_le_div L hL x
  have : L * R < L * pdist (fun α => x α / (L : ℤ)) 0 := by nlinarith
  exact lt_of_mul_lt_mul_left this (Nat.zero_le _)

theorem grad_eq_zero {φ : Pt ℤ → ℝ} {R : ℕ} (hR : ∀ x, R < pdist x 0 → φ x = 0) (f : Link ℤ)
    (hf : f ∉ (Lib.Torus.cubeN (R + 1)) ×ˢ (Finset.univ : Finset Dir)) : grad φ f = 0 := by
  have h1 : R + 1 < pdist f.1 0 := by
    by_contra h
    exact hf (Finset.mem_product.2 ⟨Lib.Taylor.mem_Bset.2 (not_lt.1 h), Finset.mem_univ _⟩)
  unfold grad
  rw [hR f.1 (by omega), hR f.tgt (by have := Lib.Taylor.pdist_src_le f; omega), sub_zero]

/-- `(JJ')B = J(J'B)` for `B` supported in a finite set. -/
theorem act_comp {J J' : Kern} {B : Field ℤ ℝ} (S : Finset (Link ℤ)) (hB : ∀ f ∉ S, B f = 0)
    (hJ : ∀ e, Summable fun g => |J e g|) {M : ℝ} (hJ' : ∀ g f, |J' g f| ≤ M) :
    (J.comp J').act B = J.act (J'.act B) := by
  funext e
  unfold Kern.act Kern.comp
  simp only [smul_eq_mul]
  have h1 : ∀ g, ∑' f, J' g f * B f = ∑ f ∈ S, J' g f * B f := fun g =>
    tsum_eq_sum (fun f hf => by rw [hB f hf, mul_zero])
  rw [tsum_eq_sum (s := S) (fun f hf => by rw [hB f hf, mul_zero])]
  simp_rw [h1]
  have hs : ∀ f, Summable fun g => J e g * J' g f := fun f =>
    Summable.of_norm_bounded ((hJ e).mul_right M) fun g => by
      clear h1
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hJ' g f) (abs_nonneg _)
  simp_rw [Finset.mul_sum, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun f _ => (hs f).mul_right _)]
  exact tsum_congr fun g => Finset.sum_congr rfl fun f _ => by ring

theorem summable_exp_rho_row (L : ℕ) (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) (e : Link ℤ) :
    Summable fun f : Link ℤ => Real.exp (-(a * rho L e f)) := by
  refine summable_of_tsum_ofReal_ne_top _ (fun f => (Real.exp_pos _).le) ?_
  refine ne_top_of_le_ne_top ?_ (row_sum_le L hL ha.le e)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) (Texp_ne_top ha))

theorem summable_row {p : BlockParams} (hb : 1 ≤ p.b) {c C : ℝ} (hc : 0 < c) {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (e : Link ℤ) : Summable fun f => |J e f| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun f => jm_decay hB e f)
    ((summable_exp_rho_row (p.b ^ j) (Nat.one_le_pow _ _ hb) hc e).mul_left _)

theorem coarseExt_one (φ : Pt ℤ → ℝ) : Lib.Misc.bar 1 φ = φ := by
  funext x; simp [Lib.Misc.bar]

theorem coarseExt_comp (L L' : ℕ) (φ : Pt ℤ → ℝ) :
    Lib.Misc.bar L (Lib.Misc.bar L' φ) = Lib.Misc.bar (L * L') φ := by
  funext x
  simp only [Lib.Misc.bar]
  congr 1
  funext α
  push_cast
  exact Int.ediv_ediv_of_nonneg (by positivity)

theorem grad_supp {φ : Pt ℤ → ℝ} (hφ : BddSupp φ) :
    ∃ S : Finset (Link ℤ), ∀ f ∉ S, grad φ f = 0 := by
  obtain ⟨R, hR⟩ := hφ
  exact ⟨_, grad_eq_zero hR⟩

/-- The single steps map gradients to gradients (Fluctuation (iv)). -/
theorem single_grad {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (i : Idx K.params) (n : ℕ) {φ : Pt ℤ → ℝ} (hφ : BddSupp φ) :
    (Js K.params i n).act (grad φ) = grad (Lib.Misc.bar K.params.b φ) := by
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := class_all hKm
  obtain ⟨c, C, -, hB⟩ := hFl η ν hη hη1 hν
  exact (hB _ (hcl i n)).2.2.2.1 φ (bddSupp_growsPoly hφ)

/-- **`J_{m,j}∇φ = ∇φ̄`**, `φ̄(x) = φ(⌊x/b^j⌋)`, for `φ` vanishing outside a ball. -/
theorem jm_grad {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params) :
    ∀ (j : ℕ) {φ : Pt ℤ → ℝ}, BddSupp φ →
      (jm K.params i j).act (grad φ) = grad (Lib.Misc.bar (K.params.b ^ j) φ) := by
  have hb : 1 ≤ K.params.b := by have := K.three_le_b; exact le_trans (by norm_num) this
  obtain ⟨cL, CL, hcL, -, hbody⟩ := lift_body hL
  obtain ⟨c0, C0, hc0, hC0, hdec⟩ := single_decay hKm hFl
  intro j
  induction j with
  | zero =>
    intro φ _
    rw [jm_zero, pow_zero, coarseExt_one, Lib.Misc.idK_act]
  | succ j ih =>
    intro φ hφ
    obtain ⟨S, hS⟩ := grad_supp hφ
    rw [jm_succ, act_comp S hS (summable_row hb hcL (hbody i j)) (M := C0) (fun g f =>
      (hdec i j g f).trans (mul_le_of_le_one_right hC0.le (Real.exp_le_one_iff.2
        (by have := (pdist g.1 (coarseZ K.params.b f.1)).cast_nonneg (α := ℝ); nlinarith))))]
    rw [single_grad hKm hFl i j hφ, ih (bddSupp_coarseExt hb hφ), coarseExt_comp, pow_succ]

end YMFlow.M2.Proofs.ScalingAll
