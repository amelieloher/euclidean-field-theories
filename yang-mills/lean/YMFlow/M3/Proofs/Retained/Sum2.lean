module

public import YMFlow.M3.Proofs.Retained.Sum1
public import YMFlow.M3.Proofs.Retained.OnXi

/-!
# x.retained, stage C2: the classical energy

`sum_cubic`: the sum of the statement is `V3` at three columns of `Ξ_c`. `sum_quartic`: the quartic sum less the pairs is `QQ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

section Abstract

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop}

/-- Three labels, the last one first. -/
def eq3 (F : Type) : (Fin 3 → F) ≃ F × F × F where
  toFun i := (i 2, i 0, i 1)
  invFun p := ![p.2.1, p.2.2, p.1]
  left_inv i := by funext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- Four labels, the last one first. -/
def eq4 (F : Type) : (Fin 4 → F) ≃ F × (F × F) × F where
  toFun i := (i 3, (i 0, i 1), i 2)
  invFun p := ![p.2.1.1, p.2.1.2, p.2.2, p.1]
  left_inv i := by funext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- Two pairs of labels with two fine labels. -/
def eqP (A F : Type) : A × A × (Fin 4 → F) ≃ A × (F × F) × A × F × F where
  toFun x := (x.1, (x.2.2 0, x.2.2 1), x.2.1, x.2.2 2, x.2.2 3)
  invFun p := (p.1, p.2.2.1, ![p.2.1.1, p.2.1.2, p.2.2.2.1, p.2.2.2.2])
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext r; fin_cases r <;> rfl
  right_inv _ := rfl

variable (h : Loc v f int)

include h

/-- `Φ'''(x,y,·)` as one sum. -/
theorem S_sum {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (c : F) :
    Sm (fun q : F × F => x q.1 * (y q.2 * v.S q.1 q.2 c)) ∧ ∑' q : F × F, x q.1 * (y q.2 * v.S q.1 q.2 c) = mv (Sx v x) y c := by
  obtain ⟨s, e⟩ := cxv h.ok.hF h.ok.hF h.ok.hF hx h.okb.S_ud hy c
  refine ⟨s, e.trans (tsum_congr fun a => ?_)⟩
  rw [show Sx v x c a = cx x v.S a c from h.Sx_symm x c a]

theorem V_sum {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) (c : F) :
    Sm (fun q : (F × F) × F => ox x y q.1 * (z q.2 * v.V4 q.1.1 q.1.2 q.2 c)) ∧
      ∑' q : (F × F) × F, ox x y q.1 * (z q.2 * v.V4 q.1.1 q.1.2 q.2 c) = mv (Vx v x y) z c := by
  obtain ⟨s, e⟩ := cxv h.FF h.ok.hF h.ok.hF (ox_vd h.ok.hF hx hy) h.okb.V_ud hz c
  refine ⟨s, e.trans (tsum_congr fun a => ?_)⟩
  rw [show Vx v x y c a = cx (ox x y) (fun p => v.V4 p.1 p.2) a c from h.Vx_symm x y c a]

theorem V3_sum {x y w : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y)
    (s : Sm fun p : F × F × F => x p.2.1 * (y p.2.2 * v.S p.2.1 p.2.2 p.1) * w p.1) :
    ∑' p : F × F × F, x p.2.1 * (y p.2.2 * v.S p.2.1 p.2.2 p.1) * w p.1 = V3 v x y w := by
  rw [s.tsum_prod]
  refine tsum_congr fun c => ?_
  obtain ⟨s1, e1⟩ := S_sum h hx hy c
  rw [← e1]
  exact mulR s1 (w c)

theorem V4_sum {x y z w : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z)
    (s : Sm fun p : F × (F × F) × F => ox x y p.2.1 * (z p.2.2 * v.V4 p.2.1.1 p.2.1.2 p.2.2 p.1) * w p.1) :
    ∑' p : F × (F × F) × F, ox x y p.2.1 * (z p.2.2 * v.V4 p.2.1.1 p.2.1.2 p.2.2 p.1) * w p.1 = V4 v x y z w := by
  rw [s.tsum_prod]
  refine tsum_congr fun c => ?_
  obtain ⟨s1, e1⟩ := V_sum h hx hy hz c
  rw [← e1]
  exact mulR s1 (w c)

/-- A line from `Φ'''(z,w,·)`: minus `zG`. -/
theorem line_zG {G : Ff → Ff → T3} (z w : F → T3) (A : F → T3) :
    ∑' g, A (f g) * ∑' g', G g g' * mv (Sx v z) w (f g') = -pr A (zG v f G z w) := by
  unfold pr
  rw [← res_sum h.inj (u := fun k => A k * zG v f G z w k) fun k hk => by
    rw [show zG v f G z w k = 0 from Loc.xt_off _ hk, mul_zero], ← tsum_neg]
  refine tsum_congr fun g => ?_
  rw [show zG v f G z w (f g) = _ from h.xt_at _ g, mul_neg, neg_neg]; rfl

theorem pair_sum {G : Ff → Ff → T3} (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G) {x y z w : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y)
    (hz : Vd v.wF z) (hw : Vd v.wF w) (s : Sm fun p : Ff × (F × F) × Ff × F × F =>
      x p.2.1.1 * (y p.2.1.2 * v.S p.2.1.1 p.2.1.2 (f p.1)) * (G p.1 p.2.2.1 * (z p.2.2.2.1 * (w p.2.2.2.2 * v.S p.2.2.2.1 p.2.2.2.2 (f p.2.2.1))))) :
    ∑' p : Ff × (F × F) × Ff × F × F, x p.2.1.1 * (y p.2.1.2 * v.S p.2.1.1 p.2.1.2 (f p.1)) *
      (G p.1 p.2.2.1 * (z p.2.2.2.1 * (w p.2.2.2.2 * v.S p.2.2.2.1 p.2.2.2.2 (f p.2.2.1)))) = -V3 v x y (zG v f G z w) := by
  have q := fun g => S_sum h hx hy (f g)
  have r := fun g => S_sum h hz hw (f g)
  rw [nestA (a := fun g (p : F × F) => x p.1 * (y p.2 * v.S p.1 p.2 (f g))) (b := fun g (p : F × F) => z p.1 * (w p.2 * v.S p.1 p.2 (f g)))
    s (fun g => (q g).1) (fun g => (r g).1) fun g => ?_]
  · refine Eq.trans (tsum_congr fun g => ?_) (line_zG h z w (mv (Sx v x) y))
    rw [(q g).2]
    exact congrArg _ (tsum_congr fun g' => by rw [(r g').2])
  · refine sm_eq (sm_vd_vg h.wFf (hG.row h.wFf g) (h.vd_res (h.S_vd hz hw)).vg) fun g' => ?_
    rw [(r g').2]

end Abstract

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {J : JointData N}

/-- The column `Ξ_c(·,e)`. -/
def xc (K : Construction N ε) (X : Lie N) (J : JointData N) (e : FLab N) : JLab N → T3 := fun i => tl (XiC (J.Itil K X)).lab i e

/-- What the sums need. -/
structure Dat (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (J : JointData N) : Prop where
  j : JB K W0 W1 H X
  d : Dec3 K X J
  on : ∀ e, On (vJS K W0 W1 H X) fl (xc K X J e)
  lp : LP (vJS K W0 W1 H X) fl (inn K.b) (tl J.Go.lab) fun ψ a => tl (DcircPlus K X J.So).lab ψ.1 a
  nl : LL (wS (finePtSites K.b)) (wS (fineLinkSites K.b)) (tl (DcircPlus K X J.So).lab)
  n0 : ∀ φ a, ¬ inn K.b φ → tl (DcircPlus K X J.So).lab φ a = 0

variable (D : Dat K W0 W1 H X J)

include D

/-- **The cubic sum.** -/
theorem sum_cubic (a : Fin 3 → FLab N) :
    sT (cubicTerm K W0 X J a) = V3 (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1)) (xc K X J (a 2)) := by
  have s : Sm fun i => T3.mk (cubicTerm K W0 X J a i) := Sm.of_abs fun n => (cv_cubic W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eq3 (JLab N)) (g := fun p => xc K X J (a 0) p.2.1 * (xc K X J (a 1) p.2.2 * (vJS K W0 W1 H X).S p.2.1 p.2.2 p.1) *
    xc K X J (a 2) p.1) s fun i => by
      refine T3.ext fun m => (T3.coefProd_four _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
      rw [show (vJS K W0 W1 H X).S (eq3 _ i).2.1 (eq3 _ i).2.2 (eq3 _ i).1 = T3.mk (jointPhiVert K W0 X i) from
        congrArg (fun i => T3.mk (jointPhiVert K W0 X i)) ((eq3 (JLab N)).symm_apply_apply i)]
      show _ = xc K X J (a 0) (i 0) * (xc K X J (a 1) (i 1) * _) * xc K X J (a 2) (i 2)
      unfold xc
      simp only [← mk_xi]
      ring
  exact e1.trans (V3_sum D.j.loc (D.on _).vd (D.on _).vd s1)

theorem sum_four (a : Fin 4 → FLab N) :
    sT (quarticTerm K W0 X J a) = V4 (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1)) (xc K X J (a 2)) (xc K X J (a 3)) := by
  have s : Sm fun i => T3.mk (quarticTerm K W0 X J a i) := Sm.of_abs fun n => (cv_quartic W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eq4 (JLab N)) (g := fun p => ox (xc K X J (a 0)) (xc K X J (a 1)) p.2.1 *
    (xc K X J (a 2) p.2.2 * (vJS K W0 W1 H X).V4 p.2.1.1 p.2.1.2 p.2.2 p.1) * xc K X J (a 3) p.1) s fun i => by
      refine T3.ext fun m => (T3.coefProd_five _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
      rw [show (vJS K W0 W1 H X).V4 (eq4 _ i).2.1.1 (eq4 _ i).2.1.2 (eq4 _ i).2.2 (eq4 _ i).1 = T3.mk (jointPhiVert K W0 X i) from
        congrArg (fun i => T3.mk (jointPhiVert K W0 X i)) ((eq4 (JLab N)).symm_apply_apply i)]
      show _ = xc K X J (a 0) (i 0) * xc K X J (a 1) (i 1) * (xc K X J (a 2) (i 2) * _) * xc K X J (a 3) (i 3)
      unfold xc
      simp only [← mk_xi]
      ring
  exact e1.trans (V4_sum D.j.loc (D.on _).vd (D.on _).vd (D.on _).vd s1)

/-- A cyclic change of the labels of `Φ'''`. -/
theorem S_rot (i j k : JLab N) : T3.mk (jointPhiVert K W0 X ![k, i, j]) = (vJS K W0 W1 H X).S i j k :=
  (D.j.loc.ok.S_symm k i j).trans (D.j.loc.ok.S_symm' i k j)

theorem sum_pair (a : Fin 4 → FLab N) : sT (pairTerm K W0 X J a) = -V3 (vJS K W0 W1 H X) (xc K X J (a 0)) (xc K X J (a 1))
    (zG (vJS K W0 W1 H X) fl (tl J.Go.lab) (xc K X J (a 2)) (xc K X J (a 3))) := by
  have s : Sm fun i => T3.mk (pairTerm K W0 X J a i) := Sm.of_abs fun n => (cv_pair W0 D.d a n).1
  obtain ⟨s1, e1⟩ := via (eqP (FLab N) (JLab N)) (g := fun p => xc K X J (a 0) p.2.1.1 * (xc K X J (a 1) p.2.1.2 *
      (vJS K W0 W1 H X).S p.2.1.1 p.2.1.2 (fl p.1)) * (tl J.Go.lab p.1 p.2.2.1 * (xc K X J (a 2) p.2.2.2.1 * (xc K X J (a 3) p.2.2.2.2 *
      (vJS K W0 W1 H X).S p.2.2.2.1 p.2.2.2.2 (fl p.2.2.1))))) s fun x => by
      refine T3.ext fun m => (coefProd_seven _ _ _ _ _ _ _ m).trans (congrArg (fun z : T3 => z m) ?_)
      rw [S_rot D, S_rot D]
      show _ = xc K X J (a 0) (x.2.2 0) * (xc K X J (a 1) (x.2.2 1) * (vJS K W0 W1 H X).S (x.2.2 0) (x.2.2 1) (fl x.1)) *
        (tl J.Go.lab x.1 x.2.1 * (xc K X J (a 2) (x.2.2 2) * (xc K X J (a 3) (x.2.2 3) * (vJS K W0 W1 H X).S (x.2.2 2) (x.2.2 3) (fl x.2.1))))
      unfold xc
      simp only [← mk_xi, ← mk_gG]
      ring
  exact e1.trans (pair_sum D.j.loc D.lp.G_ll (D.on _).vd (D.on _).vd (D.on _).vd (D.on _).vd s1)

/-- **The quartic sum.** -/
theorem sum_quartic (a : Fin 4 → FLab N) : sT (quarticTerm K W0 X J a) - ∑ k : Fin 3, sT (pairTerm K W0 X J (a ∘ groupings k)) =
    QQ (vJS K W0 W1 H X) fl (tl J.Go.lab) (xc K X J (a 0)) (xc K X J (a 1)) (xc K X J (a 2)) (xc K X J (a 3)) := by
  rw [sum_four D a, Fin.sum_univ_three, sum_pair D, sum_pair D, sum_pair D]
  show _ - (-V3 _ (xc K X J (a 0)) (xc K X J (a 1)) (zG _ _ _ (xc K X J (a 2)) (xc K X J (a 3))) +
    -V3 _ (xc K X J (a 0)) (xc K X J (a 2)) (zG _ _ _ (xc K X J (a 1)) (xc K X J (a 3))) +
    -V3 _ (xc K X J (a 0)) (xc K X J (a 3)) (zG _ _ _ (xc K X J (a 1)) (xc K X J (a 2)))) = _
  unfold QQ Q4
  ring

end YMFlow.M3.Proofs.Retained
