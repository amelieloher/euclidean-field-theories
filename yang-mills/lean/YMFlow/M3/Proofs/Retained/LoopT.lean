module

public import YMFlow.M3.Proofs.Retained.PrT
public import YMFlow.M3.Proofs.Retained.Loop4

/-!
# x.retained, stage L8: the traces of the one-loop energy in the tree gauge

`sup_tr`, `sup_mid`: traces with kernels supported on a set of labels. `lt3`, `lt4`, `lt33`: the traces at `(Ũ^{(t)}, U^{(t)})` are the traces on
the joint space with the inverse in the tree gauge. `E1_tree`, `T2_tree`: in the tree gauge the traces over the gauge directions vanish.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.Graphs (CV)
open YMFlow.M3.Retained (fl)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open VX

/-! ## Kernels supported on a set -/

section Supp

variable {α : Type} {P : α → Prop} {A M M' M2 M2' : α → α → T3} (h : ∀ a b, ¬ P a ∨ ¬ P b → A a b = 0)

include h

theorem sup_tr (hM : ∀ a b, P a → P b → M a b = M' a b) : tr (mm A M) = tr (mm A M') := by
  refine tsum_congr fun a => tsum_congr fun b => ?_
  by_cases ha : P a
  · by_cases hb : P b
    · rw [hM b a hb ha]
    · rw [h a b (.inr hb), zero_mul, zero_mul]
  · rw [h a b (.inl ha), zero_mul, zero_mul]

theorem sup_mid (hM : ∀ a b, P a → P b → M a b = M' a b) : mm (mm A M) A = mm (mm A M') A := by
  funext a b
  refine tsum_congr fun c => ?_
  by_cases hc : P c
  · refine congrArg (· * _) (tsum_congr fun d => ?_)
    by_cases hd : P d
    · rw [hM d c hd hc]
    · rw [h a d (.inr hd), zero_mul, zero_mul]
  · rw [h c b (.inl hc), mul_zero, mul_zero]

theorem sup_mid0 (a b : α) (hab : ¬ P a ∨ ¬ P b) : mm (mm A M) A a b = 0 := by
  refine (tsum_congr fun c => ?_).trans tsum_zero
  rcases hab with q | q
  · rw [show mm A M a c = 0 from (tsum_congr fun d => by rw [h a d (.inl q), zero_mul]).trans tsum_zero, zero_mul]
  · rw [h c b (.inr q), mul_zero]

theorem sup_tr2 (hM : ∀ a b, P a → P b → M a b = M' a b) (hM2 : ∀ a b, P a → P b → M2 a b = M2' a b) :
    tr (mm (mm (mm A M) A) M2) = tr (mm (mm (mm A M') A) M2') := by
  rw [sup_mid h hM]
  exact sup_tr (P := P) (sup_mid0 h) hM2

end Supp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (j : JB K W0 W1 H X)

/-! ## The traces -/

section Tr

theorem tT0_fine (h0 : IsTreeInv0 K W0 X G0) (a b : JLab N) (h : ¬ (∃ g, fl g = a) ∨ ¬ ∃ g, fl g = b) : tT0 h0 a b = 0 :=
  em_off _ (h.imp (fun q x e => q ⟨x, e⟩) fun q x e => q ⟨x, e⟩)

theorem rm0_sup (h0 : IsTreeInv0 K W0 X G0) (a b : JLab N) (h : ¬ Fr K.b a ∨ ¬ Fr K.b b) : rm K X (tT0 h0) a b = 0 := by
  rcases h with h | h
  · exact rm0_l h0 h b
  · rw [rm0_sym h0]; exact rm0_l h0 h a

theorem em_fine (S : JLab N → JLab N → T3) (a b : JLab N) (ha : ∃ g, fl g = a) (hb : ∃ g, fl g = b) : S a b = em fl fl (rF fl S) a b := by
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨g', rfl⟩ := hb
  exact (em_at fl_inj' fl_inj' (rF fl S) g g').symm

variable [Nontrivial (CV N)] (h0 : IsTreeInv0 K W0 X G0) {S S' M M' : JLab N → JLab N → T3}

include j

/-- One propagator. -/
theorem lt_one (hS : DD (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) S) (hM : ∀ a b, Fr K.b a → Fr K.b b → M a b = rm K X S a b) :
    tr (mm (rm K X (tT0 h0)) M) = tr (mm (tG h0) (rF fl S)) := by
  have hw := wt_jl K (N := N)
  have lT := tT0_ll j h0
  rw [sup_tr (rm0_sup h0) hM, rm_mm K X lT (hS.ll hw hw), tr_rm K X (lT.mm_dd hw hw hw hS), sup_tr (tT0_fine h0) (em_fine S)]
  unfold tT0
  rw [em_mm fl_inj' fl_inj' fl_inj', em_tr fl_inj']

/-- Two propagators. -/
theorem lt_two (hS : DD (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) S) (hS' : DD (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) S')
    (hM : ∀ a b, Fr K.b a → Fr K.b b → M a b = rm K X S a b) (hM' : ∀ a b, Fr K.b a → Fr K.b b → M' a b = rm K X S' a b) :
    tr (mm (mm (mm (rm K X (tT0 h0)) M) (rm K X (tT0 h0))) M') = tr (mm (mm (mm (tG h0) (rF fl S)) (tG h0)) (rF fl S')) := by
  have hw := wt_jl K (N := N)
  have lT := tT0_ll j h0
  have l1 := lT.mm_ll hw hw hw (hS.ll hw hw)
  have l2 := l1.mm_ll hw hw hw lT
  rw [sup_tr2 (rm0_sup h0) hM hM', rm_mm K X lT (hS.ll hw hw), rm_mm K X l1 lT, rm_mm K X l2 (hS'.ll hw hw), tr_rm K X (l2.mm_dd hw hw hw hS'),
    sup_tr2 (tT0_fine h0) (em_fine S) (em_fine S')]
  unfold tT0
  rw [em_mm fl_inj' fl_inj' fl_inj', em_mm fl_inj' fl_inj' fl_inj', em_mm fl_inj' fl_inj' fl_inj', em_tr fl_inj']

variable {y y' : JLab N → T3} (vy : Vd (wS (jointLinkSites K.b)) y) (zy : Zt K.b y) (vy' : Vd (wS (jointLinkSites K.b)) y') (zy' : Zt K.b y')

include vy zy

omit [Nontrivial (CV N)] in
theorem cx3 (a b : JLab N) (ha : Fr K.b a) (hb : Fr K.b b) : cx y (V3Z K X W0) a b = rm K X (Sx (vJS K W0 W1 H X) (rv (rT K X) y)) a b :=
  (tsum_congr fun k => by rw [V3Z_eq]).trans (ph3 j vy zy (fr_off ha) (fr_off hb))

theorem lt3 : tr (mm (rm K X (tT0 h0)) (cx y (V3Z K X W0))) = tr (mm (tG h0) (rF fl (Sx (vJS K W0 W1 H X) (rv (rT K X) y)))) :=
  lt_one j h0 (j.loc.S_dd (rv_vd K X vy)) (cx3 j vy zy)

include vy' zy'

theorem lt4 : tr (mm (rm K X (tT0 h0)) (cx (ox y y') fun p => V4Z K X W0 p.1 p.2)) =
    tr (mm (tG h0) (rF fl (Vx (vJS K W0 W1 H X) (rv (rT K X) y) (rv (rT K X) y')))) :=
  lt_one j h0 (j.loc.V_dd (rv_vd K X vy) (rv_vd K X vy')) fun a b ha hb =>
    (tsum_congr fun k : JLab N × JLab N => congrArg (ox y y' k * ·) (V4Z_eq K X W0 k.1 k.2 a b)).trans
      (ph4 j vy zy vy' zy' (fr_off ha) (fr_off hb))

theorem lt33 : tr (mm (mm (mm (rm K X (tT0 h0)) (cx y (V3Z K X W0))) (rm K X (tT0 h0))) (cx y' (V3Z K X W0))) =
    tr (mm (mm (mm (tG h0) (rF fl (Sx (vJS K W0 W1 H X) (rv (rT K X) y)))) (tG h0)) (rF fl (Sx (vJS K W0 W1 H X) (rv (rT K X) y')))) :=
  lt_two j h0 (j.loc.S_dd (rv_vd K X vy)) (j.loc.S_dd (rv_vd K X vy')) (cx3 j vy zy) (cx3 j vy' zy')

end Tr

/-! ## The gauge directions -/

section Ghost

omit j in
theorem jD_off {l : ℕ} (is : Fin l → JLab N) (k : JLab N) (φ : GLab N) {r : Fin l} (hr : (is r).1 ≠ k.1) :
    T3.mk (fun n => jointDker K.b X is n k.1 φ.1 k.2 φ.2) = 0 := by
  have e : vDl (vJ K.b X) (List.ofFn is) k φ = fun _ => 0 := funext fun t =>
    (gvf_joint (Lib.Misc.K_b_pos K) X).off_link (fun r => (is r).1) (fun r => (is r).2) k φ t hr
  rw [tT_jointDker (Lib.Misc.K_b_pos K) X is k φ, e, tT_const, zero_smul]

omit j in
theorem onT_at {b : ℕ} {a c : JLab N} (h : onT b a) (e : c.1 = a.1) : onT b c := by
  obtain ⟨l, α, rfl, t⟩ := h
  exact ⟨l, c.2, Prod.ext e rfl, t⟩

variable {x y z : JLab N → T3}

omit j in
theorem Ex_tree (zx : Zt K.b x) {k : JLab N} (hk : onT K.b k) (φ : GLab N) : Ex (vJS K W0 W1 H X) x k φ = 0 := by
  refine (tsum_congr fun i => ?_).trans tsum_zero
  by_cases h : i.1 = k.1
  · rw [zx i (onT_at hk h), zero_mul]
  · rw [show (vJS K W0 W1 H X).D1 i k φ = 0 from jD_off ![i] k φ (r := 0) h, mul_zero]

omit j in
theorem E2x_tree (zx : Zt K.b x) {k : JLab N} (hk : onT K.b k) (φ : GLab N) : E2x (vJS K W0 W1 H X) x y k φ = 0 := by
  refine (tsum_congr fun p => ?_).trans tsum_zero
  by_cases h : p.1.1 = k.1
  · show x p.1 * y p.2 * _ = 0
    rw [zx p.1 (onT_at hk h), zero_mul, zero_mul]
  · exact (congrArg (_ * ·) (jD_off ![p.1, p.2] k φ (r := 0) h)).trans (mul_zero _)

variable [Nontrivial (CV N)] (h0 : IsTreeInv0 K W0 X G0)

omit j in
/-- The inverse of `𝒟` on the tree does not see what vanishes on the tree. -/
theorem ghost {E : JLab N → GLab N → T3} (hE : ∀ k, onT K.b k → ∀ φ, E k φ = 0) : mm (tM K X) (rH fl (inn K.b) E) = fun _ _ => 0 := by
  funext ψ ψ'
  refine (tsum_congr fun a => ?_).trans tsum_zero
  by_cases ha : inTree K.b a.1
  · rw [show rH fl (inn K.b) E a ψ' = 0 from hE _ ⟨a.1, a.2, rfl, ha⟩ _, mul_zero]
  · rw [tM_r ψ ha, zero_mul]

omit j in
theorem tr_zero {α : Type} : tr (fun _ _ : α => (0 : T3)) = 0 := tsum_zero

omit j in
/-- **The first derivative in the tree gauge.** -/
theorem E1_tree (zx : Zt K.b x) : E1 (vJS K W0 W1 H X) fl (inn K.b) (tG h0) (tM K X) x = tr (mm (tG h0) (rF fl (Sx (vJS K W0 W1 H X) x))) := by
  unfold E1
  rw [ghost fun k hk φ => Ex_tree zx hk φ, tr_zero, add_zero, sub_zero]

omit j in
/-- **The second derivative in the tree gauge.** -/
theorem T2_tree (zx : Zt K.b x) (zy : Zt K.b y) (zz : Zt K.b z) : T2 (vJS K W0 W1 H X) fl (inn K.b) (tG h0) (tM K X) x y z =
    pr (mv (vJS K W0 W1 H X).W2 y) x + pr (mv (vJS K W0 W1 H X).W2 y) x +
      (tr (mm (tG h0) (rF fl fun a b => Vx (vJS K W0 W1 H X) x y a b + Sx (vJS K W0 W1 H X) z a b)) -
        tr (mm (mm (mm (tG h0) (rF fl (Sx (vJS K W0 W1 H X) y))) (tG h0)) (rF fl (Sx (vJS K W0 W1 H X) x)))) := by
  unfold T2 E2
  rw [ghost fun k hk φ => Ex_tree zy hk φ, ghost (E := fun k φ => E2x (vJS K W0 W1 H X) x y k φ + Ex (vJS K W0 W1 H X) z k φ) fun k hk φ => by
    rw [E2x_tree zx hk, Ex_tree zz hk, add_zero], zero_mm, zero_mm, tr_zero, sub_zero, add_zero, sub_zero]

end Ghost

end YMFlow.M3.Proofs.Retained
