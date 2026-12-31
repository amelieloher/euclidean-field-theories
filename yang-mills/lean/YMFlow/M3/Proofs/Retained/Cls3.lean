module

public import YMFlow.M3.Proofs.Retained.Cls2

/-!
# x.retained, stage B8: comparison of on-shell systems

Two on-shell systems with the same coarse parts have the same cubic energy (`V3_same`), quartic energy (`Q4_same`) and one-loop energy of second
order (`T2_same`). The second-order vectors are any solutions of their equations.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G G' : Ff → Ff → T3} {M M' : {ψ // int ψ} → Ff → T3}

/-- An on-shell decaying vector. -/
structure On (v : VD F Gp) (f : Ff → F) (x : F → T3) : Prop where
  vd : Vd v.wF x
  sh : Shell v f x

/-- A second-order vector of `x`, `y`. -/
structure On2 (v : VD F Gp) (f : Ff → F) (x y z : F → T3) : Prop where
  vd : Vd v.wF z
  off : ∀ k, (∀ g, f g ≠ k) → z k = 0
  sh : Loc.Shell2 v f x y z

/-- The same coarse part. -/
def SameC (f : Ff → F) (x x' : F → T3) : Prop := ∀ k, (∀ g, f g ≠ k) → x' k = x k

namespace Loc

variable (h : Loc v f int)

include h

theorem _root_.YMFlow.M3.Proofs.Retained.On2.symm' {x y z : F → T3} (hx : On v f x) (hy : On v f y) (hz : On2 v f x y z) : On2 v f y x z :=
  ⟨hz.vd, hz.off, fun g => by rw [← h.Sxy hx.vd hy.vd]; exact hz.sh g⟩

/-! ## Additivity in the first slot -/

section
variable {x x' y w u : F → T3} (hx : Vd v.wF x) (hx' : Vd v.wF x') (hy : Vd v.wF y) (hw : Vd v.wF w) (hu : Vd v.wF u)

include hx hx' hy hw

theorem V3_add : V3 v (fun i => x i + x' i) y w = V3 v x y w + V3 v x' y w := by
  unfold V3
  rw [← qf_add h.ok.hF (h.S_dd hx) (h.S_dd hx') hy hw,
    show Sx v (fun i => x i + x' i) = fun a b => Sx v x a b + Sx v x' a b from funext fun a => funext fun b => h.Sx_add hx hx' a b]

include hu

theorem V4_add : V4 v (fun i => x i + x' i) y w u = V4 v x y w u + V4 v x' y w u := by
  unfold V4
  rw [← qf_add h.ok.hF (h.V_dd hx hy) (h.V_dd hx' hy) hw hu,
    show Vx v (fun i => x i + x' i) y = fun a b => Vx v x y a b + Vx v x' y a b from funext fun a => funext fun b => h.Vx_add hx hx' hy a b]

end

/-- Additivity in the last slot of `Φ'''`. -/
theorem V3_add3 {x y w w' : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hw : Vd v.wF w) (hw' : Vd v.wF w') :
    V3 v x y (fun i => w i + w' i) = V3 v x y w + V3 v x y w' := h.pr_add (h.S_vd hx hy).vg hw hw'

/-- A cyclic change of the slots. -/
theorem V3_rot {x y w : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hw : Vd v.wF w) : V3 v x y w = V3 v w x y := by
  rw [h.V3_symm hx hy hw, h.V3_swap hx hw]

section
variable {φ : Gp → T3} (hφ : Vd v.wG φ) (hi : ∀ ψ, ¬ int ψ → φ ψ = 0)

include hφ hi

/-- **`Φ⁗` in a gauge direction.** -/
theorem V4_gauge {p q r : F → T3} (hp : On v f p) (hq : On v f q) (hr : On v f r) :
    V4 v (mv v.D φ) p q r = -(V3 v p r (mv (Ex v q) φ) + V3 v p q (mv (Ex v r) φ) + V3 v q r (mv (Ex v p) φ)) := by
  have hF := h.ok.hF
  have hD := h.Dφ_vd hφ
  have dB := h.Bf_dd hφ
  have dT := h.Bt_dd hφ hp.vd
  have lS := (h.S_dd hp.vd).ll hF hF
  have dP := (h.S_dd hp.vd).mm_dd hF hF hF dB
  have dQ := h.ok.K_ll.mm_dd hF hF hF dT
  have dβ := h.S_dd (h.β_vd hφ hp.vd)
  have e : Vx v (mv v.D φ) p = fun a b => -((mm (Sx v p) (Bf v φ) a b + tp (mm (Sx v p) (Bf v φ)) a b) + Sx v (mv (Ex v p) φ) a b +
      (mm v.K (Bt v p φ) a b + tp (mm v.K (Bt v p φ)) a b)) := by
    rw [h.Vx_swap]; exact funext fun a => funext fun b => h.gV hφ hi hp.vd hp.sh a b
  have d1 := dP.add hF hF dP.tp
  have d2 := d1.add hF hF dβ
  have d3 := dQ.add hF hF dQ.tp
  have z : ∀ {s t : F → T3}, On v f s → On v f t → pr (mv (Bt v p φ) s) (mv v.K t) = 0 := fun {s t} _ ht => by
    refine (tsum_congr fun k => ?_).trans tsum_zero
    by_cases hk : ∃ g, f g = k
    · obtain ⟨g, rfl⟩ := hk; rw [ht.sh g, mul_zero]
    · rw [show mv (Bt v p φ) s k = 0 from (tsum_congr fun b => by rw [h.Bt_fine p hi (fun g e => hk ⟨g, e⟩) b, zero_mul]).trans tsum_zero, zero_mul]
  have b : ∀ {s : F → T3}, On v f s → mv (Bf v φ) s = mv (Ex v s) φ := fun hs => funext fun k => h.Bf_mv hφ hs.vd k
  unfold V4
  rw [e, qf_neg, qf_add hF d2 d3 hq.vd hr.vd, qf_add hF d1 dβ hq.vd hr.vd, qf_add hF dP dP.tp hq.vd hr.vd, qf_add hF dQ dQ.tp hq.vd hr.vd,
    qf_tp hF (dP.gg hF hF) hq.vd hr.vd, qf_tp hF (dQ.gg hF hF) hq.vd hr.vd, qf_mm hF lS (h.Sx_symm p) dB hq.vd hr.vd,
    qf_mm hF lS (h.Sx_symm p) dB hr.vd hq.vd, qf_mm hF h.ok.K_ll h.ok.K_symm dT hq.vd hr.vd, qf_mm hF h.ok.K_ll h.ok.K_symm dT hr.vd hq.vd,
    z hq hr, z hr hq, b hq, b hr, pr_comm (mv (Ex v q) φ), pr_comm (mv (Ex v r) φ)]
  have r1 : pr (mv (Sx v (mv (Ex v p) φ)) q) r = V3 v q r (mv (Ex v p) φ) := (h.V3_rot hq.vd hr.vd (h.β_vd hφ hp.vd)).symm
  rw [r1]
  unfold V3
  ring

/-- **The quartic energy in a gauge direction of the first slot.** -/
theorem Q4_gauge {x0 x1 x2 x3 z23 z13 z12 : F → T3} (h0 : On v f x0) (h1 : On v f x1) (h2 : On v f x2) (h3 : On v f x3)
    (h23 : On2 v f x2 x3 z23) (h13 : On2 v f x1 x3 z13) (h12 : On2 v f x1 x2 z12) :
    Q4 v (fun i => x0 i + mv v.D φ i) x1 x2 x3 z23 z13 z12 = Q4 v x0 x1 x2 x3 z23 z13 z12 := by
  have hD := h.Dφ_vd hφ
  unfold Q4
  rw [h.V4_add h0.vd hD h1.vd h2.vd h3.vd, h.V3_add h0.vd hD h1.vd h23.vd, h.V3_add h0.vd hD h2.vd h13.vd, h.V3_add h0.vd hD h3.vd h12.vd,
    h.V4_gauge hφ hi h1 h2 h3, h.V3_gauge2 hφ hi h1.vd h1.sh h23.vd h23.sh, h.V3_gauge2 hφ hi h2.vd h2.sh h13.vd h13.sh,
    h.V3_gauge2 hφ hi h3.vd h3.sh h12.vd h12.sh]
  ring

end

/-- `Φ'''(p,q,z') = Φ'''(p',q',z)` for the second-order vectors `z` of `(p,q)` and `z'` of `(p',q')`. -/
theorem cross {p q p' q' z z' : F → T3} (hz : On2 v f p q z) (hz' : On2 v f p' q' z') : V3 v p q z' = V3 v p' q' z := by
  have e1 : ∀ {a b c d : F → T3}, On2 v f a b c → (∀ k, (∀ g, f g ≠ k) → d k = 0) → V3 v a b d = -pr (mv v.K c) d := fun {a b c d} hc hd => by
    unfold V3 pr
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    by_cases hk : ∃ g, f g = k
    · obtain ⟨g, rfl⟩ := hk
      rw [eq_neg_of_add_eq_zero_right (hc.sh g), neg_mul]
    · rw [hd k fun g e => hk ⟨g, e⟩, mul_zero, mul_zero, neg_zero]
  have q : tp v.K = v.K := funext fun a => funext fun b => h.ok.K_symm b a
  have e2 := pr_mv h.ok.hF h.ok.hF hz'.vd (h.ok.K_ll.gg h.ok.hF h.ok.hF) hz.vd
  rw [q] at e2
  rw [e1 hz hz'.off, e1 hz' hz.off, ← e2, pr_comm]

/-! ## The comparison theorems -/

variable (hP : LP v f int G M)

include hP

theorem ex2 {x y : F → T3} (hx : On v f x) (hy : On v f y) : On2 v f x y (zG v f G x y) := by
  obtain ⟨a, b, c⟩ := h.zG_ok hP hx.vd hy.vd hx.sh hy.sh; exact ⟨a, b, c⟩

theorem ex_gauge {x x' : F → T3} (hx : On v f x) (hx' : On v f x') (e : SameC f x x') :
    ∃ φ : Gp → T3, Vd v.wG φ ∧ (∀ ψ, ¬ int ψ → φ ψ = 0) ∧ x' = fun i => x i + mv v.D φ i :=
  h.diff hP hx.vd hx'.vd e fun g => (hx'.sh g).trans (hx.sh g).symm

theorem ex_gauge2 {x y z z' : F → T3} (hz : On2 v f x y z) (hz' : On2 v f x y z') :
    ∃ φ : Gp → T3, Vd v.wG φ ∧ (∀ ψ, ¬ int ψ → φ ψ = 0) ∧ z' = fun i => z i + mv v.D φ i :=
  h.diff hP hz.vd hz'.vd (fun k hk => (hz'.off k hk).trans (hz.off k hk).symm) fun g => by
    rw [eq_neg_of_add_eq_zero_left (hz'.sh g), eq_neg_of_add_eq_zero_left (hz.sh g)]

/-- The first vector of the cubic energy. -/
theorem V3_same1 {x x' y w : F → T3} (hx : On v f x) (hx' : On v f x') (e : SameC f x x') (hy : On v f y) (hw : On v f w) :
    V3 v x' y w = V3 v x y w := by
  obtain ⟨φ, a, b, rfl⟩ := h.ex_gauge hP hx hx' e
  rw [h.V3_add hx.vd (h.Dφ_vd a) hy.vd hw.vd, h.V3_gauge a b hy.vd hy.sh hw.vd hw.sh, add_zero]

/-- **The cubic energy depends on the coarse parts only.** -/
theorem V3_same {x x' y y' w w' : F → T3} (hx : On v f x) (hx' : On v f x') (e : SameC f x x') (hy : On v f y) (hy' : On v f y')
    (e' : SameC f y y') (hw : On v f w) (hw' : On v f w') (e'' : SameC f w w') : V3 v x' y' w' = V3 v x y w := by
  rw [h.V3_same1 hP hx hx' e hy' hw', h.V3_swap hx.vd hy'.vd, h.V3_same1 hP hy hy' e' hx hw', h.V3_rot hy.vd hx.vd hw'.vd,
    h.V3_same1 hP hw hw' e'' hy hx, ← h.V3_rot hy.vd hx.vd hw.vd, h.V3_swap hy.vd hx.vd]

/-- The second-order vectors of the quartic energy are arbitrary. -/
theorem V3_z {p q r x z z' : F → T3} (hp : On v f p) (hq : On v f q) (hz : On2 v f r x z) (hz' : On2 v f r x z') : V3 v p q z' = V3 v p q z := by
  obtain ⟨φ, a, b, rfl⟩ := h.ex_gauge2 hP hz hz'
  have hD := h.Dφ_vd a
  rw [h.V3_add3 hp.vd hq.vd hz.vd hD, h.V3_rot hp.vd hq.vd hD, h.V3_gauge a b hp.vd hp.sh hq.vd hq.sh, add_zero]

section
variable {x0 x1 x2 x3 : F → T3} (h0 : On v f x0) (h1 : On v f x1) (h2 : On v f x2) (h3 : On v f x3)

include h0 h1 h2 h3

/-- Any second-order vectors give the same quartic energy. -/
theorem Q4_z {z23 z13 z12 y23 y13 y12 : F → T3} (h23 : On2 v f x2 x3 z23) (h13 : On2 v f x1 x3 z13) (h12 : On2 v f x1 x2 z12)
    (k23 : On2 v f x2 x3 y23) (k13 : On2 v f x1 x3 y13) (k12 : On2 v f x1 x2 y12) :
    Q4 v x0 x1 x2 x3 y23 y13 y12 = Q4 v x0 x1 x2 x3 z23 z13 z12 := by
  unfold Q4
  rw [h.V3_z hP h0 h1 h23 k23, h.V3_z hP h0 h2 h13 k13, h.V3_z hP h0 h3 h12 k12]

/-- The first slot. -/
theorem Q4_same0 {x0' z23 z13 z12 : F → T3} (h0' : On v f x0') (e : SameC f x0 x0') (h23 : On2 v f x2 x3 z23) (h13 : On2 v f x1 x3 z13)
    (h12 : On2 v f x1 x2 z12) : Q4 v x0' x1 x2 x3 z23 z13 z12 = Q4 v x0 x1 x2 x3 z23 z13 z12 := by
  obtain ⟨φ, a, b, rfl⟩ := h.ex_gauge hP h0 h0' e
  exact h.Q4_gauge a b h0 h1 h2 h3 h23 h13 h12

omit hP in
/-- The exchange of the first two slots. -/
theorem Q4_swap {z23 z13 z12 z03 z02 : F → T3} (h13 : On2 v f x1 x3 z13) (h12 : On2 v f x1 x2 z12)
    (h03 : On2 v f x0 x3 z03) (h02 : On2 v f x0 x2 z02) : Q4 v x0 x1 x2 x3 z23 z13 z12 = Q4 v x1 x0 x2 x3 z23 z03 z02 := by
  have := h2; have := h3
  unfold Q4
  rw [h.V3_swap h0.vd h1.vd, h.cross h02 h13, h.cross h03 h12, show V4 v x0 x1 x2 x3 = V4 v x1 x0 x2 x3 by unfold V4; rw [h.Vx_swap]]
  ring

omit hP in
/-- The exchange of the last two slots. -/
theorem Q4_swap3 {z23 z13 z12 : F → T3} : Q4 v x0 x1 x2 x3 z23 z13 z12 = Q4 v x0 x1 x3 x2 z23 z12 z13 := by
  have := h0; have := h1
  have q : tp (Vx v x0 x1) = Vx v x0 x1 := funext fun a => funext fun b => h.Vx_symm x0 x1 b a
  have e := qf_tp h.ok.hF ((h.V_dd h0.vd h1.vd).gg h.ok.hF h.ok.hF) h2.vd h3.vd
  rw [q] at e
  unfold Q4 V4
  rw [e]; ring

omit hP in
/-- The exchange of the middle slots. -/
theorem Q4_swap2 {z23 z13 z12 : F → T3} : Q4 v x0 x1 x2 x3 z23 z13 z12 = Q4 v x0 x2 x1 x3 z13 z23 z12 := by
  have := h3
  have hF := h.ok.hF
  have e : mv (Vx v x0 x1) x2 = mv (Vx v x0 x2) x1 := funext fun a => by
    have hW : DD v.wF v.wF (Vt v x0 a) := cx_dd hF hF hF h0.vd (h.V_ud1 a)
    have q : tp (Vt v x0 a) = Vt v x0 a := funext fun b => funext fun c => h.Vt_symm x0 a c b
    have b1 : ∀ {p : F → T3}, Vd v.wF p → ∀ r : F → T3, mv (Vx v x0 p) r a = pr (mv (Vt v x0 a) p) r := fun {p} hp r =>
      tsum_congr fun b => congrArg (· * r b) ((h.Vx_eq h0.vd hp a b).trans (tsum_congr fun j => by
        rw [h.Vt_mid x0 j a b, h.Vt_symm x0 a j b, mul_comm]))
    have e := qf_tp hF (hW.gg hF hF) h1.vd h2.vd
    rw [q] at e
    rw [b1 h1.vd, b1 h2.vd, e]
  unfold Q4 V4
  rw [e]; ring

end

/-- The quartic energy with the second-order vectors `zG`. -/
def _root_.YMFlow.M3.Proofs.Retained.QQ (v : VD F Gp) (f : Ff → F) (G : Ff → Ff → T3) (x0 x1 x2 x3 : F → T3) : T3 :=
  Q4 v x0 x1 x2 x3 (zG v f G x2 x3) (zG v f G x1 x3) (zG v f G x1 x2)

section
variable {x0 x1 x2 x3 : F → T3} (h0 : On v f x0) (h1 : On v f x1) (h2 : On v f x2) (h3 : On v f x3)

include h0 h1 h2 h3

theorem QQ01 : QQ v f G x0 x1 x2 x3 = QQ v f G x1 x0 x2 x3 :=
  h.Q4_swap h0 h1 h2 h3 (h.ex2 hP h1 h3) (h.ex2 hP h1 h2) (h.ex2 hP h0 h3) (h.ex2 hP h0 h2)

theorem QQ12 : QQ v f G x0 x1 x2 x3 = QQ v f G x0 x2 x1 x3 := by
  unfold QQ
  rw [h.Q4_swap2 h0 h1 h2 h3]
  exact h.Q4_z hP h0 h2 h1 h3 (h.ex2 hP h1 h3) (h.ex2 hP h2 h3) (h.ex2 hP h2 h1) (h.ex2 hP h1 h3) (h.ex2 hP h2 h3)
    (On2.symm' h h1 h2 (h.ex2 hP h1 h2))

theorem QQ23 : QQ v f G x0 x1 x2 x3 = QQ v f G x0 x1 x3 x2 := by
  unfold QQ
  rw [h.Q4_swap3 h0 h1 h2 h3]
  exact h.Q4_z hP h0 h1 h3 h2 (h.ex2 hP h3 h2) (h.ex2 hP h1 h2) (h.ex2 hP h1 h3) (On2.symm' h h2 h3 (h.ex2 hP h2 h3)) (h.ex2 hP h1 h2)
    (h.ex2 hP h1 h3)

theorem QQ_0 {x0' : F → T3} (h0' : On v f x0') (e : SameC f x0 x0') : QQ v f G x0' x1 x2 x3 = QQ v f G x0 x1 x2 x3 :=
  h.Q4_same0 hP h0 h1 h2 h3 h0' e (h.ex2 hP h2 h3) (h.ex2 hP h1 h3) (h.ex2 hP h1 h2)

theorem QQ_1 {x1' : F → T3} (h1' : On v f x1') (e : SameC f x1 x1') : QQ v f G x0 x1' x2 x3 = QQ v f G x0 x1 x2 x3 := by
  rw [h.QQ01 hP h0 h1' h2 h3, h.QQ_0 hP h1 h0 h2 h3 h1' e, h.QQ01 hP h1 h0 h2 h3]

theorem QQ_2 {x2' : F → T3} (h2' : On v f x2') (e : SameC f x2 x2') : QQ v f G x0 x1 x2' x3 = QQ v f G x0 x1 x2 x3 := by
  rw [h.QQ12 hP h0 h1 h2' h3, h.QQ_1 hP h0 h2 h1 h3 h2' e, h.QQ12 hP h0 h2 h1 h3]

theorem QQ_3 {x3' : F → T3} (h3' : On v f x3') (e : SameC f x3 x3') : QQ v f G x0 x1 x2 x3' = QQ v f G x0 x1 x2 x3 := by
  rw [h.QQ23 hP h0 h1 h2 h3', h.QQ_2 hP h0 h1 h3 h2 h3' e, h.QQ23 hP h0 h1 h3 h2]

/-- **The quartic energy depends on the coarse parts only.** -/
theorem Q4_same {y0 y1 y2 y3 z23 z13 z12 : F → T3} (k0 : On v f y0) (k1 : On v f y1) (k2 : On v f y2) (k3 : On v f y3)
    (e0 : SameC f x0 y0) (e1 : SameC f x1 y1) (e2 : SameC f x2 y2) (e3 : SameC f x3 y3)
    (h23 : On2 v f y2 y3 z23) (h13 : On2 v f y1 y3 z13) (h12 : On2 v f y1 y2 z12) :
    Q4 v y0 y1 y2 y3 z23 z13 z12 = QQ v f G x0 x1 x2 x3 := by
  rw [h.Q4_z hP k0 k1 k2 k3 (h.ex2 hP k2 k3) (h.ex2 hP k1 k3) (h.ex2 hP k1 k2) h23 h13 h12]
  show QQ v f G y0 y1 y2 y3 = _
  rw [h.QQ_0 hP h0 k1 k2 k3 k0 e0, h.QQ_1 hP h0 h1 k2 k3 k1 e1, h.QQ_2 hP h0 h1 h2 k3 k2 e2, h.QQ_3 hP h0 h1 h2 h3 k3 e3]

end

/-! ## The one-loop energy -/

section
variable {x y z : F → T3} (hx : On v f x) (hy : On v f y) (hz : On2 v f x y z)

include hx hy hz

theorem T2_any {z' : F → T3} (hz' : On2 v f x y z') : T2 v f int G M x y z' = T2 v f int G M x y z := by
  obtain ⟨φ, a, b, rfl⟩ := h.ex_gauge2 hP hz hz'
  rw [h.T2_z hP hx.vd hy.vd hz.vd (h.Dφ_vd a), h.E1_gauge a b hP, add_zero]

theorem T2_same0 {x' z' : F → T3} (hx' : On v f x') (e : SameC f x x') (hz' : On2 v f x' y z') :
    T2 v f int G M x' y z' = T2 v f int G M x y z := by
  obtain ⟨φ, a, b, rfl⟩ := h.ex_gauge hP hx hx' e
  rw [← h.T2_gauge hP hx.vd hy.vd hz.vd hy.sh a b]
  refine h.T2_any hP hx' hy ⟨Vd.add h.ok.hF hz.vd (h.β_vd a hy.vd), fun k hk => ?_, h.Shell2_gauge a b hx.vd hy.vd hz.vd hy.sh hz.sh⟩ hz'
  rw [hz.off k hk, h.β_fine b y hk, add_zero]

/-- **The second derivative of the one-loop energy depends on the coarse parts only.** -/
theorem T2_same {x' y' z' : F → T3} (hx' : On v f x') (hy' : On v f y') (e : SameC f x x') (e' : SameC f y y') (hz' : On2 v f x' y' z') :
    T2 v f int G M x' y' z' = T2 v f int G M x y z := by
  have k := h.ex2 hP hx hy'
  rw [h.T2_same0 hP hx hy' k hx' e hz', h.T2_symm hP hx.vd hy'.vd k.vd,
    h.T2_same0 hP hy hx (On2.symm' h hx hy hz) hy' e' (On2.symm' h hx hy' k), h.T2_symm hP hy.vd hx.vd hz.vd]

/-- **It does not depend on the pair.** -/
theorem T2_indep {G₁ : Ff → Ff → T3} {M₁ : {ψ // int ψ} → Ff → T3} (hP₁ : LP v f int G₁ M₁) :
    T2 v f int G M x y z = T2 v f int G₁ M₁ x y z := by
  unfold T2
  rw [h.E2_indep hP hP₁ hx.vd hy.vd hz.vd hx.sh hy.sh hz.sh]

end

end Loc

end YMFlow.M3.Proofs.Retained
