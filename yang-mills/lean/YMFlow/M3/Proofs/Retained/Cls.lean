module

public import YMFlow.M3.Proofs.Retained.Loop4

/-!
# x.retained, stage B6: the cubic and quartic energies of an on-shell system

`V3 x y w = Φ'''(x,y,w)`, `V4 x y w u = Φ⁗(x,y,w,u)`, `Q4` the fourth derivative of the energy along an on-shell system. A gauge direction changes
neither; with it the second-order vectors move by `𝒟_yφ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G G' : Ff → Ff → T3} {M M' : {ψ // int ψ} → Ff → T3}

/-- `Φ'''(x,y,w)`. -/
def V3 (v : VD F Gp) (x y w : F → T3) : T3 := pr (mv (Sx v x) y) w

/-- `Φ⁗(x,y,w,u)`. -/
def V4 (v : VD F Gp) (x y w u : F → T3) : T3 := pr (mv (Vx v x y) w) u

/-- A contraction and a product with a vector. -/
theorem cx_vec {ι α β : Type} {ω : ι → ℝ} {w : α → ℝ} {u : β → ℝ} (hω : IsWt ω) (hw : IsWt w) (hu : IsWt u) {x : ι → T3} (hx : Vd ω x)
    {X : ι → α → β → T3} (hX : UD ω w u X) {y : β → T3} (hy : Vg u y) (a : α) :
    (Sm fun i => x i * mv (X i) y a) ∧ mv (cx x X) y a = ∑' i, x i * mv (X i) y a := by
  have s := cx_sm_left hω hu hw hx (UD.tp hX) hy a
  have e : ∀ i, x i * mv (X i) y a = ∑' b, x i * (y b * X i a b) := fun i => by
    unfold mv
    rw [← (sm_vd_vg hu ((hX.dd hω i).row hw a) hy).summable.tsum_mul_left]
    exact tsum_congr fun b => by ring
  refine ⟨sm_eq s.iter e, ?_⟩
  rw [tsum_congr e]
  refine (tsum_congr fun b => ?_).trans (s.tsum_comm (f := fun q : ι × β => x q.1 * (y q.2 * X q.1 a q.2))).symm
  unfold cx
  rw [← (cx_sm hω hx hX a b).summable.tsum_mul_right]
  exact tsum_congr fun i => by ring

theorem mv_gauge_tp {α β γ : Type} {w : α → ℝ} {u : β → ℝ} {z : γ → ℝ} (hw : IsWt w) (hu : IsWt u) (hz : IsWt z) {A : α → β → T3}
    {B : β → γ → T3} (hA : LL w u A) (hB : LL u z B) {y : α → T3} (hy : Vd w y) (c : γ) :
    ∑' a, mm A B a c * y a = ∑' b, B b c * ∑' a, A a b * y a := by
  have e := congrFun (mv_mm hz hu hw hB.tp hA.tp hy.vg) c
  rw [← tp_mm] at e; exact e

namespace Loc

variable (h : Loc v f int)

include h

theorem S_vd {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) : Vd v.wF (mv (Sx v x) y) :=
  mv_vd h.ok.hF h.ok.hF ((h.S_dd hx).ll h.ok.hF h.ok.hF) hy

/-- `Φ'''(x,y,·) = Φ'''(y,x,·)`. -/
theorem Sxy {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) : mv (Sx v x) y = mv (Sx v y) x := by
  funext a
  refine (cx_vec h.ok.hF h.ok.hF h.ok.hF hx h.okb.S_ud hy.vg a).2.trans (tsum_congr fun i => ?_)
  rw [mul_comm]
  refine congrArg (· * x i) (tsum_congr fun b => ?_)
  rw [h.ok.S_symm' i a b, h.ok.S_symm i b a, h.ok.S_symm' b i a, mul_comm]

theorem V3_swap {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (w : F → T3) : V3 v x y w = V3 v y x w := by
  unfold V3; rw [h.Sxy hx hy]

theorem V3_symm {x y w : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hw : Vd v.wF w) : V3 v x y w = V3 v x w y := by
  have e := pr_mv h.ok.hF h.ok.hF hy ((h.S_dd hx).gg h.ok.hF h.ok.hF) hw
  have q : tp (Sx v x) = Sx v x := funext fun a => funext fun b => h.Sx_symm x b a
  rw [q] at e
  unfold V3
  rw [← e, pr_comm]

/-- `Σ_b (Σφ_ψB_ψ)(k,b) y_b = 𝒟_yφ`. -/
theorem Bf_mv {φ : Gp → T3} (hφ : Vd v.wG φ) {y : F → T3} (hy : Vd v.wF y) (k : F) : mv (Bf v φ) y k = mv (Ex v y) φ k := by
  have e1 := (cx_vec h.ok.hG h.ok.hF h.ok.hF hφ h.okb.B_ud hy.vg k).2
  refine e1.trans (tsum_congr fun ψ => ?_)
  rw [mul_comm]
  exact congrArg (· * φ ψ) (tsum_congr fun b => mul_comm _ _)

theorem β_fine {φ : Gp → T3} (hi : ∀ ψ, ¬ int ψ → φ ψ = 0) (y : F → T3) {k : F} (hk : ∀ g, f g ≠ k) : mv (Ex v y) φ k = 0 := by
  refine (tsum_congr fun ψ => ?_).trans tsum_zero
  by_cases hψ : int ψ
  · rw [h.E_supp y ψ k (h.not_supp hψ hk), zero_mul]
  · rw [hi ψ hψ, mul_zero]

/-- A matrix with fine rows against an on-shell vector. -/
theorem fine_shell {B : F → F → T3} (hB : ∀ k, (∀ g, f g ≠ k) → ∀ b, B k b = 0) {y : F → T3} (s : Shell v f y) (a : F) :
    ∑' k, B k a * ∑' b, v.K b k * y b = 0 := by
  refine (tsum_congr fun k => ?_).trans tsum_zero
  by_cases hk : ∃ g, f g = k
  · obtain ⟨g, rfl⟩ := hk
    have e : ∑' b, v.K b (f g) * y b = 0 := (tsum_congr fun b => by rw [h.ok.K_symm b (f g)]).trans (s g)
    rw [e, mul_zero]
  · rw [hB k (fun g e => hk ⟨g, e⟩), zero_mul]

variable {φ : Gp → T3} (hφ : Vd v.wG φ) (hi : ∀ ψ, ¬ int ψ → φ ψ = 0)

include hφ hi

/-- **`Φ'''(𝒟φ,y,·) = -𝒦𝒟_yφ` for `y` on shell.** -/
theorem gSv {y : F → T3} (hy : Vd v.wF y) (s : Shell v f y) (a : F) : mv (Sx v (mv v.D φ)) y a = -mv v.K (mv (Ex v y) φ) a := by
  have hF := h.ok.hF
  have hB := (h.Bf_dd hφ).ll hF hF
  have l := h.ok.K_ll.mm_dd hF hF hF (h.Bf_dd hφ)
  have e : ∀ b, Sx v (mv v.D φ) a b * y b = -(mm v.K (Bf v φ) a b * y b) - mm v.K (Bf v φ) b a * y b := fun b => by rw [h.gS hφ]; ring
  have s1 := sm_vd_vg hF (l.row hF a) hy.vg
  have s2 := sm_vd_vg hF (l.col hF a) hy.vg
  show ∑' b, Sx v (mv v.D φ) a b * y b = _
  rw [tsum_congr e, s1.summable.neg.tsum_sub s2.summable, tsum_neg, mv_gauge_tp hF hF hF h.ok.K_ll hB hy,
    h.fine_shell (fun k hk b => h.Bf_fine hi hk b) s, sub_zero]
  refine congrArg _ ((congrFun (mv_mm hF hF hF h.ok.K_ll hB hy.vg) a).trans ?_)
  rw [show mv (Bf v φ) y = mv (Ex v y) φ from funext fun k => h.Bf_mv hφ hy k]

/-- `Φ'''` in a gauge direction, one of the other two vectors on shell. -/
theorem gV3 {y w : F → T3} (hy : Vd v.wF y) (s : Shell v f y) (hw : Vd v.wF w) :
    V3 v (mv v.D φ) y w = -pr (mv (Ex v y) φ) (mv v.K w) := by
  have e := pr_mv h.ok.hF h.ok.hF (h.β_vd hφ hy) (h.ok.K_ll.gg h.ok.hF h.ok.hF) hw
  have q : tp v.K = v.K := funext fun a => funext fun b => h.ok.K_symm b a
  rw [q] at e
  unfold V3
  rw [e, show mv (Sx v (mv v.D φ)) y = fun a => -mv v.K (mv (Ex v y) φ) a from funext (h.gSv hφ hi hy s)]
  unfold pr
  rw [← tsum_neg]
  exact tsum_congr fun a => neg_mul _ _

/-- A vector `𝒟_yφ` sees only the fine rows. -/
theorem β_pr (y : F → T3) {A B : F → T3} (e : ∀ g, A (f g) = B (f g)) : pr (mv (Ex v y) φ) A = pr (mv (Ex v y) φ) B := by
  have := hφ
  refine tsum_congr fun k => ?_
  by_cases hk : ∃ g, f g = k
  · obtain ⟨g, rfl⟩ := hk; rw [e g]
  · rw [h.β_fine hi y fun g q => hk ⟨g, q⟩, zero_mul, zero_mul]

/-- **The cubic energy is gauge invariant on shell.** -/
theorem V3_gauge {y w : F → T3} (hy : Vd v.wF y) (s : Shell v f y) (hw : Vd v.wF w) (s' : Shell v f w) : V3 v (mv v.D φ) y w = 0 := by
  rw [h.gV3 hφ hi hy s hw, h.β_pr hφ hi y (B := fun _ => 0) s']
  unfold pr; simp only [mul_zero, tsum_zero, neg_zero]

/-- With a second-order vector. -/
theorem V3_gauge2 {y p q z : F → T3} (hy : Vd v.wF y) (s : Shell v f y) (hz : Vd v.wF z) (s2 : Shell2 v f p q z) :
    V3 v (mv v.D φ) y z = V3 v p q (mv (Ex v y) φ) := by
  rw [h.gV3 hφ hi hy s hz, h.β_pr hφ hi y (B := fun k => -mv (Sx v p) q k) fun g => eq_neg_of_add_eq_zero_left (s2 g)]
  unfold V3 pr
  rw [← tsum_neg]
  exact tsum_congr fun k => by ring

/-- The second-order vector moves by `𝒟_yφ`. -/
theorem Shell2_gauge {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) (s : Shell v f y) (s2 : Shell2 v f x y z) :
    Shell2 v f (fun i => x i + mv v.D φ i) y fun i => z i + mv (Ex v y) φ i := fun g => by
  have hF := h.ok.hF
  have e1 := congrFun (mv_add hF (fun a => (h.ok.K_ll.gg hF hF).row hF a) hz (h.β_vd hφ hy)) (f g)
  have e2 : mv (Sx v fun i => x i + mv v.D φ i) y (f g) = mv (Sx v x) y (f g) + mv (Sx v (mv v.D φ)) y (f g) := by
    show ∑' b, Sx v (fun i => x i + mv v.D φ i) (f g) b * y b = ∑' b, Sx v x (f g) b * y b + ∑' b, Sx v (mv v.D φ) (f g) b * y b
    rw [← (sm_vd_vg hF ((h.S_dd hx).row hF (f g)) hy.vg).summable.tsum_add (sm_vd_vg hF ((h.S_dd (h.Dφ_vd hφ)).row hF (f g)) hy.vg).summable]
    exact tsum_congr fun b => by rw [← add_mul]; exact congrArg (· * y b) (h.Sx_add hx (h.Dφ_vd hφ) _ _)
  rw [e1, e2, h.gSv hφ hi hy s]
  linear_combination s2 g

end Loc

end YMFlow.M3.Proofs.Retained
