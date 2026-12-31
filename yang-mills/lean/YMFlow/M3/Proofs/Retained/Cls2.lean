module

public import YMFlow.M3.Proofs.Retained.Cls

/-!
# x.retained, stage B7: the second-order vector, the quartic energy in a gauge direction

`zG`: the solution `-𝒢Φ'''(x,y,·)` of the second-order equation. `Q4`: the fourth derivative of the energy along an on-shell system, and its
invariance in the first slot.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G G' : Ff → Ff → T3} {M M' : {ψ // int ψ} → Ff → T3}

/-- A vector on the fine labels, extended by zero. -/
def xt (f : Ff → F) (u : Ff → T3) : F → T3 := Function.extend f u 0

/-- `-𝒢Φ'''(x,y,·)`. -/
def zG (v : VD F Gp) (f : Ff → F) (G : Ff → Ff → T3) (x y : F → T3) : F → T3 := xt f fun a => -mv G (fun b => mv (Sx v x) y (f b)) a

/-- The fourth derivative of the energy along a system of on-shell vectors. -/
def Q4 (v : VD F Gp) (x0 x1 x2 x3 z23 z13 z12 : F → T3) : T3 := V4 v x0 x1 x2 x3 + V3 v x0 x1 z23 + V3 v x0 x2 z13 + V3 v x0 x3 z12

section
variable {w : F → ℝ} (hw : IsWt w) {A B : F → F → T3} {y u : F → T3}

include hw

theorem qf_add (hA : DD w w A) (hB : DD w w B) (hy : Vd w y) (hu : Vd w u) :
    pr (mv (fun a b => A a b + B a b) y) u = pr (mv A y) u + pr (mv B y) u := by
  have e : mv (fun a b => A a b + B a b) y = fun a => mv A y a + mv B y a := funext fun a => by
    unfold mv
    rw [← (sm_vd_vg hw (hA.row hw a) hy.vg).summable.tsum_add (sm_vd_vg hw (hB.row hw a) hy.vg).summable]
    exact tsum_congr fun b => add_mul _ _ _
  have s1 := sm_vd_vg hw (mv_vd hw hw (hA.ll hw hw) hy) hu.vg
  have s2 := sm_vd_vg hw (mv_vd hw hw (hB.ll hw hw) hy) hu.vg
  rw [e]; unfold pr
  rw [← s1.summable.tsum_add s2.summable]
  exact tsum_congr fun a => add_mul _ _ _

theorem qf_tp (hA : GG w w A) (hy : Vd w y) (hu : Vd w u) : pr (mv (tp A) y) u = pr (mv A u) y := by
  rw [← pr_mv hw hw hy hA hu, pr_comm]

theorem qf_mm (hA : LL w w A) (hA' : ∀ a b, A a b = A b a) (hB : DD w w B) (hy : Vd w y) (hu : Vd w u) :
    pr (mv (mm A B) y) u = pr (mv B y) (mv A u) := by
  have q : tp A = A := funext fun a => funext fun b => hA' b a
  have hB' := hB.ll hw hw
  have e := pr_mv hw hw (mv_vd hw hw hB' hy) (hA.gg hw hw) hu
  rw [q] at e
  rw [e, show mv (mm A B) y = mv A (mv B y) from mv_mm hw hw hw hA hB' hy.vg]

end

theorem qf_neg (A : F → F → T3) (y u : F → T3) : pr (mv (fun a b => -A a b) y) u = -pr (mv A y) u := by
  have e : mv (fun a b => -A a b) y = fun a => -mv A y a := funext fun a => (tsum_congr fun _ => neg_mul _ _).trans tsum_neg
  rw [e]; unfold pr
  exact (tsum_congr fun _ => neg_mul _ _).trans tsum_neg

namespace Loc

variable (h : Loc v f int)

include h

theorem xt_at (u : Ff → T3) (a : Ff) : xt f u (f a) = u a := h.inj.extend_apply _ _ _

omit h in
theorem xt_off (u : Ff → T3) {k : F} (hk : ∀ g, f g ≠ k) : xt f u k = 0 := Function.extend_apply' _ _ _ fun ⟨g, e⟩ => hk g e

theorem xt_vd {u : Ff → T3} (hu : Vd (fun a => v.wF (f a)) u) : Vd v.wF (xt f u) := fun K => by
  obtain ⟨C, hC, h1⟩ := hu K
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hk : ∃ g, f g = k
  · obtain ⟨g, rfl⟩ := hk; rw [h.xt_at]; exact h1 g
  · rw [xt_off _ fun g e => hk ⟨g, e⟩, n3_zero, zero_mul]; exact hC

theorem vd_res {x : F → T3} (hx : Vd v.wF x) : Vd (fun a => v.wF (f a)) fun a => x (f a) := fun K => by
  have := h
  obtain ⟨C, hC, h1⟩ := hx K; exact ⟨C, hC, fun a => h1 _⟩

/-- `𝒟*Φ'''(x,y,·) = 0` on the internal functions. -/
theorem S_D {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (s : Shell v f x) (s' : Shell v f y) (ψ : {ψ // int ψ}) :
    ∑' k, v.D k ψ.1 * mv (Sx v x) y k = 0 := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have e1 := mv_gauge_tp hF hF hG ((h.S_dd hx).ll hF hF) h.ok.D_ll hy ψ.1
  have e2 := mv_gauge_tp hF hF hG h.ok.K_ll ((h.E_dd hx).ll hF hG) hy ψ.1
  have r1 : ∑' k, v.D k ψ.1 * mv (Sx v x) y k = ∑' k, v.D k ψ.1 * ∑' a, Sx v x a k * y a :=
    tsum_congr fun k => congrArg _ (tsum_congr fun a => by rw [h.Sx_symm x k a])
  have r2 : ∑' k, Ex v x k ψ.1 * ∑' a, v.K a k * y a = 0 := by
    refine (tsum_congr fun k => ?_).trans tsum_zero
    by_cases hk : k ∈ v.supp ψ.1
    · have e : ∑' a, v.K a k * y a = mv v.K y k := tsum_congr fun a => by rw [h.ok.K_symm a k]
      rw [e, h.shell_supp s' ψ.2 hk, mul_zero]
    · rw [h.E_supp x ψ.1 k hk, zero_mul]
  rw [r1, ← e1, ← neg_zero, ← r2, ← e2, ← tsum_neg]
  refine tsum_congr fun a => ?_
  rw [h.ok.mm_supp _ v.D h.ok.D_supp, h.ok.mm_supp _ (Ex v x) (h.E_supp x), ← neg_mul]
  refine congrArg (· * y a) ?_
  rw [eq_neg_iff_add_eq_zero, ← h.one hx a ψ.1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h.shell_supp s ψ.2 hk, zero_mul, add_zero]

/-- The decomposition of a decaying vector by a pair. -/
theorem lp_one (hP : LP v f int G M) {u : Ff → T3} (hu : Vd (fun a => v.wF (f a)) u) (g : Ff) :
    u g = mv (mm (rF f v.K) G) u g + mv (mm (tp M) (tp (rH f int v.D))) u g := by
  have l := hP.M_ll.tp
  have l1 := h.K_r.mm_ll h.wFf h.wFf h.wFf hP.G_ll
  have l2 := l.mm_ll h.wFf h.wGi h.wFf h.D_r.tp
  have q : ∀ b, mm (rF f v.K) G g b + mm (tp M) (tp (rH f int v.D)) g b = J1 b g := fun b => by
    rw [← hP.GK b g]
    refine congrArg₂ (· + ·) (tsum_congr fun k => ?_) (tsum_congr fun k => mul_comm _ _)
    rw [mul_comm, hP.G_symm k b]; exact congrArg _ (h.ok.K_symm _ _)
  unfold mv
  rw [← (sm_vg_vd h.wFf ((l1.gg h.wFf h.wFf).row h.wFf g) hu).summable.tsum_add
    (sm_vg_vd h.wFf ((l2.gg h.wFf h.wFf).row h.wFf g) hu).summable]
  classical
  rw [tsum_congr fun b => by rw [← add_mul, q b], J1_eq, tsum_eq_single g fun b hb => by unfold I3; rw [if_neg hb, zero_mul]]
  unfold I3; rw [if_pos rfl, one_mul]

/-- **The solution of the second-order equation.** -/
theorem zG_ok (hP : LP v f int G M) {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (s : Shell v f x) (s' : Shell v f y) :
    Vd v.wF (zG v f G x y) ∧ (∀ k, (∀ g, f g ≠ k) → zG v f G x y k = 0) ∧ Shell2 v f x y (zG v f G x y) := by
  have hS := h.vd_res (h.S_vd hx hy)
  have hGS := mv_vd h.wFf h.wFf hP.G_ll hS
  refine ⟨h.xt_vd (Vd.neg hGS), fun k hk => xt_off _ hk, fun g => ?_⟩
  have e1 : mv v.K (zG v f G x y) (f g) = -mv (rF f v.K) (mv G fun b => mv (Sx v x) y (f b)) g := by
    refine (res_sum h.inj (u := fun k => v.K (f g) k * zG v f G x y k) fun k hk => ?_).symm.trans ?_
    · exact (congrArg (v.K (f g) k * ·) (xt_off _ hk)).trans (mul_zero _)
    · refine (tsum_congr fun a => ?_).trans tsum_neg
      rw [show zG v f G x y (f a) = _ from h.xt_at _ a, mul_neg]; rfl
  have e2 := congrFun (mv_mm h.wFf h.wFf h.wFf h.K_r hP.G_ll hS.vg) g
  have l := hP.M_ll.tp
  have e3 := congrFun (mv_mm h.wFf h.wGi h.wFf l h.D_r.tp hS.vg) g
  have z : mv (tp (rH f int v.D)) (fun b => mv (Sx v x) y (f b)) = fun _ => 0 := funext fun ψ => by
    refine (res_sum h.inj (u := fun k => v.D k ψ.1 * mv (Sx v x) y k) fun k hk => ?_).trans (h.S_D hx hy s s' ψ)
    rw [h.ok.D_supp ψ.1 k (h.not_supp ψ.2 hk), zero_mul]
  rw [z, show mv (tp M) (fun _ => 0) g = 0 from (tsum_congr fun _ => mul_zero _).trans tsum_zero] at e3
  have e5 := h.lp_one hP hS g
  rw [e3, add_zero, e2] at e5
  rw [e1, ← e5, neg_add_cancel]

end Loc

end YMFlow.M3.Proofs.Retained
