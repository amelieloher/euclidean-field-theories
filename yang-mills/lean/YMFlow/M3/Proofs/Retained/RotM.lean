module

public import YMFlow.M3.Proofs.Retained.RotP
public import YMFlow.M3.Proofs.Retained.Cls3
public import YMFlow.Lib.Ward.RAA1

/-!
# x.retained, stage L4: rotated matrices

`rk` is the rotation of the labels as a local kernel, orthogonal (`rk_rkt`, `rkt_rk`), and `rm A = rkᵀ A rk`. Contractions of rotated matrices are
rotated contractions (`mv_rm`, `rm_mm`, `tr_rm`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.Lib.Ward VX
open scoped Classical

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem wt_jl : IsWt (wS (N := N) (jointLinkSites K.b)) := isWt_joint (Lib.Misc.K_b_pos K)

/-- A sum which is carried by one site. -/
theorem sum_fib {f : JLab N → T3} (s : JLink) (h : ∀ b, b.1 ≠ s → f b = 0) : ∑' b, f b = ∑ β, f (s, β) := by
  have hi : Function.Injective fun β : LieIdx N => ((s, β) : JLab N) := fun β β' e => (Prod.mk.inj e).2
  rw [← tsum_fintype (L := .unconditional _), hi.tsum_eq (f := f)]
  intro b hb
  by_contra hn
  exact hb (h b fun e => hn ⟨b.2, Prod.ext e.symm rfl⟩)

/-- The rotation as a kernel. -/
def rk (a b : JLab N) : T3 := if a.1 = b.1 then rT K X a.1 a.2 b.2 else 0

theorem rk_at (s : JLink) (α β : LieIdx N) : rk K X (s, α) (s, β) = rT K X s α β := if_pos rfl

theorem rk_off {a b : JLab N} (h : a.1 ≠ b.1) : rk K X a b = 0 := if_neg h

theorem mv_rk (x : JLab N → T3) : mv (rk K X) x = rv (rT K X) x := by
  funext ⟨s, α⟩
  refine (sum_fib s fun b hb => ?_).trans (Finset.sum_congr rfl fun β _ => congrArg (· * x (s, β)) (rk_at K X s α β))
  rw [rk_off K X (a := (s, α)) fun e => hb e.symm, zero_mul]

theorem mv_rkt (x : JLab N → T3) : mv (tp (rk K X)) x = rv (rI K X) x := by
  funext ⟨s, α⟩
  refine (sum_fib s fun b hb => ?_).trans (Finset.sum_congr rfl fun β _ => congrArg (· * x (s, β)) (rk_at K X s β α))
  show rk K X b (s, α) * _ = 0
  rw [rk_off K X (b := (s, α)) hb, zero_mul]

theorem rk_ll : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) (rk K X) := by
  obtain ⟨C, hC, h⟩ := rT_le K X
  have hw := wt_jl K (N := N)
  have g : ∀ k : ℕ, ∀ a b : JLab N, n3 (rk K X a b) * wS (jointLinkSites K.b) b ^ k ≤ C * wS (jointLinkSites K.b) a ^ (8 + k) ∧
      n3 (rk K X a b) * wS (jointLinkSites K.b) a ^ k ≤ C * wS (jointLinkSites K.b) b ^ (8 + k) := fun k a b => by
    by_cases e : a.1 = b.1
    · have e1 : wS (jointLinkSites K.b) b = wS (jointLinkSites K.b) a := by unfold wS; rw [e]
      have h1 : n3 (rk K X a b) ≤ C * wS (jointLinkSites K.b) a ^ 8 := by rw [rk, if_pos e]; exact h _ _ _
      rw [e1, pow_add, ← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_right h1 (hw.pow_pos a k).le, mul_le_mul_of_nonneg_right h1 (hw.pow_pos a k).le⟩
    · rw [rk_off K X e, n3_zero, zero_mul, zero_mul]
      exact ⟨mul_nonneg hC (hw.pow_pos a _).le, mul_nonneg hC (hw.pow_pos b _).le⟩
  exact ⟨fun k => ⟨8 + k, C, hC, fun a b => (g k a b).1⟩, fun k => ⟨8 + k, C, hC, fun b a => (g k a b).2⟩⟩

theorem mv_dl (A : JLab N → JLab N → T3) (b : JLab N) : (mv A fun i => if i = b then 1 else 0) = fun a => A a b := by
  funext a
  refine (tsum_eq_single b fun c hc => ?_).trans ?_
  · show A a c * (if c = b then 1 else 0) = 0
    rw [if_neg hc, mul_zero]
  · show A a b * (if b = b then 1 else 0) = _
    rw [if_pos rfl, mul_one]

theorem dl_vd (b : JLab N) : Vd (wS (jointLinkSites K.b)) (fun i : JLab N => if i = b then (1 : T3) else 0) := fun k => by
  have hw := wt_jl K (N := N)
  refine ⟨n3 1 * wS (jointLinkSites K.b) b ^ k, mul_nonneg (n3_nonneg _) (hw.pow_pos b k).le, fun a => ?_⟩
  beta_reduce
  split_ifs with h
  · rw [h]
  · rw [n3_zero, zero_mul]; exact mul_nonneg (n3_nonneg _) (hw.pow_pos b k).le

theorem mm_of_mv {A B : JLab N → JLab N → T3} (b : JLab N) : (fun a => mm A B a b) = mv A (mv B fun i => if i = b then 1 else 0) := by
  rw [mv_dl]; rfl

theorem ext_mv {A B : JLab N → JLab N → T3} (h : ∀ b, (mv A fun i => if i = b then 1 else 0) = mv B fun i => if i = b then 1 else 0) : A = B := by
  funext a b
  have := congrFun (h b) a
  rwa [mv_dl, mv_dl] at this

theorem mv_J1 (x : JLab N → T3) : mv J1 x = x := by
  funext a
  refine (tsum_eq_single a fun c hc => ?_).trans ?_
  · rw [J1_eq, I3, if_neg hc.symm, zero_mul]
  · rw [J1_eq, I3, if_pos rfl, one_mul]

theorem rk_rkt : mm (rk K X) (tp (rk K X)) = J1 := ext_mv fun b => by
  funext a
  have e : (mv (mm (rk K X) (tp (rk K X))) fun i => if i = b then 1 else 0) = mv (rk K X) (mv (tp (rk K X)) fun i => if i = b then 1 else 0) := by
    rw [← mm_of_mv, mv_dl]
  rw [e, mv_rkt, mv_rk, rv_inv, mv_J1]

/-- `rkᵀ A rk`. -/
def rm (A : JLab N → JLab N → T3) : JLab N → JLab N → T3 := mm (tp (rk K X)) (mm A (rk K X))

theorem rm_ap (A : JLab N → JLab N → T3) (a b : JLab N) :
    rm K X A a b = ∑ α, rT K X a.1 α a.2 * ∑ β, A (a.1, α) (b.1, β) * rT K X b.1 β b.2 := by
  refine (sum_fib a.1 fun c hc => ?_).trans (Finset.sum_congr rfl fun α _ => congrArg₂ (· * ·) (rk_at K X a.1 α a.2)
    ((sum_fib b.1 fun c hc => ?_).trans (Finset.sum_congr rfl fun β _ => congrArg _ (rk_at K X b.1 β b.2))))
  · show rk K X c a * _ = 0
    rw [rk_off K X hc, zero_mul]
  · show _ * rk K X c b = 0
    rw [rk_off K X hc, mul_zero]

variable {A B : JLab N → JLab N → T3}

theorem rm_ll (hA : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) A) : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) (rm K X A) := by
  have hw := wt_jl K (N := N)
  have r := rk_ll K X
  exact LL.mm_ll hw hw hw r.tp (hA.mm_ll hw hw hw r)

/-- **A rotated matrix applied to a vector.** -/
theorem mv_rm (hA : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) A) {x : JLab N → T3} (hx : Vd (wS (jointLinkSites K.b)) x) :
    mv (rm K X A) x = rv (rI K X) (mv A (rv (rT K X) x)) := by
  have hw := wt_jl K (N := N)
  have r := rk_ll K X
  rw [← mv_rk, ← mv_rkt]
  unfold rm
  rw [mv_mm hw hw hw r.tp (hA.mm_ll hw hw hw r) hx.vg, mv_mm hw hw hw hA r hx.vg]

/-- **The product of rotated matrices.** -/
theorem rm_mm (hA : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) A) (hB : LL (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) B) :
    mm (rm K X A) (rm K X B) = rm K X (mm A B) := by
  have hw := wt_jl K (N := N)
  have r := rk_ll K X
  have lB := hB.mm_ll hw hw hw r
  unfold rm
  rw [assoc_dlg hw hw hw hw r.tp (hA.mm_ll hw hw hw r) ((LL.mm_ll hw hw hw r.tp lB).gg hw hw), assoc_dlg hw hw hw hw hA r
    ((LL.mm_ll hw hw hw r.tp lB).gg hw hw), ← assoc_dlg hw hw hw hw r r.tp (lB.gg hw hw), rk_rkt, J1_mm, ← assoc_dlg hw hw hw hw hA hB (r.gg hw hw)]

/-- **The trace of a rotated matrix.** -/
theorem tr_rm (hA : DD (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) A) : tr (rm K X A) = tr A := by
  have hw := wt_jl K (N := N)
  have r := rk_ll K X
  unfold rm
  rw [tr_comm hw hw (r.tp.gg hw hw) (hA.mm_ll hw hw hw r), assoc_dlg hw hw hw hw (hA.ll hw hw) r (r.tp.gg hw hw), rk_rkt, mm_J1]

/-- A rotated vector which vanishes at a link. -/
theorem rI_zero {u : JLab N → T3} {s : JLink} (h : ∀ α, rv (rI K X) u (s, α) = 0) (α : LieIdx N) : u (s, α) = 0 := by
  rw [← rv_inv K X u]
  exact Finset.sum_eq_zero fun β _ => by rw [h β, mul_zero]

end YMFlow.M3.Proofs.Retained
