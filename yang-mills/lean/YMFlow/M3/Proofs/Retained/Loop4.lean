module

public import YMFlow.M3.Proofs.Retained.Loop3

/-!
# x.retained, stage C8: comparison of two on-shell systems

A decaying vector on the fine labels with `𝒦δ = 0` there is `𝒟φ` (`gaugeOf`). So two systems `(x, y, z)` of first- and second-order vectors with
the same coarse parts have the same one-loop energy at first and second order (`E1_same`, `T2_same`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

namespace TrR

variable {R A : Type} [Ring R] [AddCommGroup A] {T : TrR R A} {G M S E S' E' S2 E2 S₁ E₁ S3 E3 : R}

theorem e1_add (hS : S ∈ T.I) (hE : E ∈ T.I) (hS₁ : S₁ ∈ T.I) (hE₁ : E₁ ∈ T.I) :
    T.e1 G M (S + S₁) (E + E₁) = T.e1 G M S E + T.e1 G M S₁ E₁ := by
  unfold e1
  rw [mul_add, mul_add, T.tr_add _ _ (T.mul_l _ _ hS) (T.mul_l _ _ hS₁), T.tr_add _ _ (T.mul_l _ _ hE) (T.mul_l _ _ hE₁)]
  abel

theorem e2_add (hS : S ∈ T.I) (hE : E ∈ T.I) (hS₁ : S₁ ∈ T.I) (hE₁ : E₁ ∈ T.I) (hS2 : S2 ∈ T.I) (hE2 : E2 ∈ T.I) (hS3 : S3 ∈ T.I)
    (hE3 : E3 ∈ T.I) : T.e2 G M (S + S₁) (E + E₁) S' E' (S2 + S3) (E2 + E3) = T.e2 G M S E S' E' S2 E2 + T.e2 G M S₁ E₁ S' E' S3 E3 := by
  unfold e2
  rw [mul_add, mul_add, mul_add, mul_add, T.tr_add _ _ (T.mul_l _ _ hS) (T.mul_l _ _ hS₁), T.tr_add _ _ (T.mul_l _ _ hE) (T.mul_l _ _ hE₁),
    T.tr_add _ _ (T.mul_l _ _ hS2) (T.mul_l _ _ hS3), T.tr_add _ _ (T.mul_l _ _ hE2) (T.mul_l _ _ hE3)]
  abel

theorem e2_zero : T.e2 G M 0 0 S' E' S2 E2 = T.e1 G M S2 E2 := by
  unfold e2 e1
  rw [mul_zero, mul_zero, T.tr_zero, sub_zero, sub_zero]

end TrR

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G G' : Ff → Ff → T3} {M M' : {ψ // int ψ} → Ff → T3}

theorem cx_zero {ι α β : Type} (X : ι → α → β → T3) (a : α) (b : β) : cx (fun _ => 0) X a b = 0 :=
  (tsum_congr fun _ => zero_mul _).trans tsum_zero

theorem Vd.sub {α : Type} {w : α → ℝ} (hw : IsWt w) {x y : α → T3} (hx : Vd w x) (hy : Vd w y) : Vd w fun a => x a - y a := by
  simp only [sub_eq_add_neg]; exact Vd.add hw hx (Vd.neg hy)

namespace Loc

variable (h : Loc v f int)

include h

section
variable {x x' y z z' : F → T3} (hx : Vd v.wF x) (hx' : Vd v.wF x') (hy : Vd v.wF y) (hz : Vd v.wF z) (hz' : Vd v.wF z')

include hx hx'

theorem Sx_add (a b : F) : Sx v (fun i => x i + x' i) a b = Sx v x a b + Sx v x' a b :=
  congrFun (congrFun (cx_add h.ok.hF hx hx' h.okb.S_ud) a) b

theorem Ex_add (a : F) (ψ : Gp) : Ex v (fun i => x i + x' i) a ψ = Ex v x a ψ + Ex v x' a ψ :=
  congrFun (congrFun (cx_add h.ok.hF hx hx' h.okb.E_ud) a) ψ

theorem E1_add (hP : LP v f int G M) : E1 v f int G M (fun i => x i + x' i) = E1 v f int G M x + E1 v f int G M x' := by
  haveI := h.wt
  rw [h.E1_ring hP (Vd.add h.ok.hF hx hx'), h.E1_ring hP hx, h.E1_ring hP hx', ← TrR.e1_add (h.S_mem hx)
    (h.E_mem hx) (h.S_mem hx') (h.E_mem hx')]
  congr 1
  · exact (bl_add _ _ fun a b => (h.Sx_add hx hx' _ _).symm).symm
  · exact (bl_add _ _ fun a b => (h.Ex_add hx hx' _ _).symm).symm

include hy

theorem Vx_add (a b : F) : Vx v (fun i => x i + x' i) y a b = Vx v x y a b + Vx v x' y a b := by
  have e : ox (fun i => x i + x' i) y = fun p => ox x y p + ox x' y p := funext fun p => add_mul _ _ _
  unfold Vx
  rw [e]
  exact congrFun (congrFun (cx_add h.FF (ox_vd h.ok.hF hx hy) (ox_vd h.ok.hF hx' hy) h.okb.V_ud) a) b

theorem E2x_add (a : F) (ψ : Gp) : E2x v (fun i => x i + x' i) y a ψ = E2x v x y a ψ + E2x v x' y a ψ := by
  have e : ox (fun i => x i + x' i) y = fun p => ox x y p + ox x' y p := funext fun p => add_mul _ _ _
  unfold E2x
  rw [e]
  exact congrFun (congrFun (cx_add h.FF (ox_vd h.ok.hF hx hy) (ox_vd h.ok.hF hx' hy) h.okb.E2_ud) a) ψ

include hz hz'

theorem E2_add (hP : LP v f int G M) : E2 v f int G M (fun i => x i + x' i) y (fun i => z i + z' i) =
    E2 v f int G M x y z + E2 v f int G M x' y z' := by
  haveI := h.wt
  rw [h.E2_ring hP (Vd.add h.ok.hF hx hx') hy (Vd.add h.ok.hF hz hz'), h.E2_ring hP hx hy hz, h.E2_ring hP hx' hy hz',
    ← TrR.e2_add (h.S_mem hx) (h.E_mem hx) (h.S_mem hx')
      (h.E_mem hx') (h.VS_mem hx hy hz) (h.EE_mem hx hy hz)
      (h.VS_mem hx' hy hz') (h.EE_mem hx' hy hz')]
  congr 1
  · exact (bl_add _ _ fun a b => (h.Sx_add hx hx' _ _).symm).symm
  · exact (bl_add _ _ fun a b => (h.Ex_add hx hx' _ _).symm).symm
  · refine (bl_add _ _ fun a b => ?_).symm
    show Vx v x y _ _ + Sx v z _ _ + (Vx v x' y _ _ + Sx v z' _ _) = Vx v _ y _ _ + Sx v _ _ _
    rw [h.Vx_add hx hx' hy, h.Sx_add hz hz']; ring
  · refine (bl_add _ _ fun a b => ?_).symm
    show E2x v x y _ _ + Ex v z _ _ + (E2x v x' y _ _ + Ex v z' _ _) = E2x v _ y _ _ + Ex v _ _ _
    rw [h.E2x_add hx hx' hy, h.Ex_add hz hz']; ring

end

theorem vd_zero : Vd v.wF fun _ => 0 := by
  have := h; exact fun K => ⟨0, le_rfl, fun a => by rw [n3_zero, zero_mul]⟩

/-- The second-order vector alone. -/
theorem E2_zero {y z : F → T3} (hP : LP v f int G M) (hy : Vd v.wF y) (hz : Vd v.wF z) :
    E2 v f int G M (fun _ => 0) y z = E1 v f int G M z := by
  haveI := h.wt
  have z0 : ox (fun _ => 0) y = fun _ : F × F => (0 : T3) := funext fun p => zero_mul _
  rw [h.E2_ring hP h.vd_zero hy hz, h.E1_ring hP hz, ← TrR.e2_zero (S' := bF (rF f (Sx v y)) (h.lF (h.S_dd hy)))
    (E' := bH (rH f int (Ex v y)) (h.lH (h.E_dd hy)))]
  congr 1
  · refine LK.ext fun a b => em_ind (P := fun a b => em Sum.inl Sum.inl (rF f (Sx v fun _ => 0)) a b = 0) Sum.inl_injective Sum.inl_injective
      (fun a b => (em_at Sum.inl_injective Sum.inl_injective _ a b).trans (cx_zero _ _ _)) (fun a b q => em_off _ q) a b
  · refine LK.ext fun a b => em_ind (P := fun a b => em Sum.inl Sum.inr (rH f int (Ex v fun _ => 0)) a b = 0) Sum.inl_injective
      Sum.inr_injective (fun a b => (em_at Sum.inl_injective Sum.inr_injective _ a b).trans (cx_zero _ _ _)) (fun a b q => em_off _ q) a b
  · refine bl_congr _ _ (funext fun a => funext fun b => ?_)
    show Vx v _ y _ _ + Sx v z _ _ = _
    unfold Vx; rw [z0, cx_zero, zero_add]; rfl
  · refine bl_congr _ _ (funext fun a => funext fun b => ?_)
    show E2x v _ y _ _ + Ex v z _ _ = _
    unfold E2x; rw [z0, cx_zero, zero_add]; rfl

/-! ## Solutions of the homogeneous equation -/

/-- **A decaying vector on the fine labels with `𝒦δ = 0` there is a gauge direction.** -/
theorem gaugeOf (hP : LP v f int G M) {δ : F → T3} (hδ : Vd v.wF δ) (h0 : ∀ k, (∀ y, f y ≠ k) → δ k = 0) (s : Shell v f δ) :
    ∃ φ : Gp → T3, Vd v.wG φ ∧ (∀ ψ, ¬ int ψ → φ ψ = 0) ∧ δ = mv v.D φ := by
  classical
  have hd : Vd (fun a => v.wF (f a)) fun a => δ (f a) := fun K => by
    obtain ⟨C, hC, h1⟩ := hδ K; exact ⟨C, hC, fun a => h1 _⟩
  have hm := mv_vd h.wGi h.wFf hP.M_ll hd
  refine ⟨fun ψ => if q : int ψ then mv M (fun a => δ (f a)) ⟨ψ, q⟩ else 0, ?_, fun ψ q => dif_neg q, ?_⟩
  · intro K
    obtain ⟨C, hC, h1⟩ := hm K
    refine ⟨C, hC, fun ψ => ?_⟩
    show n3 (if q : int ψ then mv M (fun a => δ (f a)) ⟨ψ, q⟩ else 0) * _ ≤ C
    by_cases q : int ψ
    · rw [dif_pos q]; exact h1 ⟨ψ, q⟩
    · rw [dif_neg q, n3_zero, zero_mul]; exact hC
  · have e1 : ∀ k, mv v.D (fun ψ => if q : int ψ then mv M (fun a => δ (f a)) ⟨ψ, q⟩ else 0) k =
        ∑' ψ : {ψ // int ψ}, v.D k ψ.1 * mv M (fun a => δ (f a)) ψ := fun k => by
      unfold mv
      rw [← res_sum Subtype.val_injective (u := fun ψ => v.D k ψ * if q : int ψ then ∑' b, M ⟨ψ, q⟩ b * δ (f b) else 0) fun ψ hψ => by
        rw [dif_neg fun q => hψ ⟨ψ, q⟩ rfl, mul_zero]]
      exact tsum_congr fun ψ => by rw [dif_pos ψ.2]
    funext k
    rw [e1]
    by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      have a1 := congrFun (mv_mm h.wFf h.wFf h.wFf hP.G_ll h.K_r hd.vg) a
      have a2 := congrFun (mv_mm h.wFf h.wGi h.wFf h.D_r hP.M_ll hd.vg) a
      have k0 : mv (rF f v.K) (fun a => δ (f a)) = fun _ => 0 := funext fun b => by
        rw [← s b]
        exact res_sum h.inj (u := fun k => v.K (f b) k * δ k) fun k hk => by rw [h0 k hk, mul_zero]
      have g0 : mv G (fun _ => 0) a = 0 := (tsum_congr fun _ => mul_zero _).trans tsum_zero
      rw [k0, g0] at a1
      have l1 := hP.G_ll.mm_ll h.wFf h.wFf h.wFf h.K_r
      have l2 := h.D_r.mm_ll h.wFf h.wGi h.wFf hP.M_ll
      have e : δ (f a) = mv (mm G (rF f v.K)) (fun a => δ (f a)) a + mv (mm (rH f int v.D) M) (fun a => δ (f a)) a := by
        unfold mv
        rw [← (sm_vg_vd h.wFf ((l1.gg h.wFf h.wFf).row h.wFf a) hd).summable.tsum_add
          (sm_vg_vd h.wFf ((l2.gg h.wFf h.wFf).row h.wFf a) hd).summable]
        rw [tsum_congr fun b => by rw [← add_mul, hP.GK a b], J1_eq, tsum_eq_single a fun b hb => by
          unfold I3; rw [if_neg (Ne.symm hb), zero_mul]]
        unfold I3; rw [if_pos rfl, one_mul]
      rw [e, a1, zero_add, a2]; rfl
    · rw [h0 k fun y e => hk ⟨y, e⟩]
      refine ((tsum_congr fun ψ => ?_).trans tsum_zero).symm
      rw [h.ok.D_supp ψ.1 k (h.not_supp ψ.2 fun y e => hk ⟨y, e⟩), zero_mul]

/-- Two on-shell vectors with the same coarse part. -/
theorem diff (hP : LP v f int G M) {x x' : F → T3} (hx : Vd v.wF x) (hx' : Vd v.wF x') (h0 : ∀ k, (∀ y, f y ≠ k) → x' k = x k)
    (s : ∀ g, mv v.K x' (f g) = mv v.K x (f g)) :
    ∃ φ : Gp → T3, Vd v.wG φ ∧ (∀ ψ, ¬ int ψ → φ ψ = 0) ∧ x' = fun i => x i + mv v.D φ i := by
  have hK := fun k => (h.ok.K_ll.gg h.ok.hF h.ok.hF).row h.ok.hF k
  obtain ⟨φ, a, b, e⟩ := h.gaugeOf hP (Vd.sub h.ok.hF hx' hx) (fun k hk => by rw [h0 k hk, sub_self]) fun g => by
    have q : mv v.K (fun a => x' a - x a) (f g) = mv v.K x' (f g) - mv v.K x (f g) := by
      unfold mv
      rw [← (sm_vg_vd h.ok.hF (hK _) hx').summable.tsum_sub (sm_vg_vd h.ok.hF (hK _) hx).summable]
      exact tsum_congr fun k => mul_sub _ _ _
    rw [q, s g, sub_self]
  exact ⟨φ, a, b, funext fun i => by rw [← congrFun e i]; ring⟩

/-- **The first derivative of the one-loop energy depends on the coarse part only.** -/
theorem E1_same (hP : LP v f int G M) {x x' : F → T3} (hx : Vd v.wF x) (hx' : Vd v.wF x') (h0 : ∀ k, (∀ y, f y ≠ k) → x' k = x k)
    (s : Shell v f x) (s' : Shell v f x') : E1 v f int G M x' = E1 v f int G M x := by
  obtain ⟨φ, a, b, rfl⟩ := h.diff hP hx hx' h0 fun g => (s' g).trans (s g).symm
  rw [h.E1_add hx (h.Dφ_vd a) hP, h.E1_gauge a b hP, add_zero]

/-- The second derivative of twice the one-loop energy. -/
def _root_.YMFlow.M3.Proofs.Retained.T2 (v : VD F Gp) (f : Ff → F) (int : Gp → Prop) (G : Ff → Ff → T3) (M : {ψ // int ψ} → Ff → T3)
    (x y z : F → T3) : T3 := pr (mv v.W2 y) x + pr (mv v.W2 y) x + E2 v f int G M x y z

theorem W2_vg {y : F → T3} (hy : Vd v.wF y) : Vg v.wF (mv v.W2 y) := by
  have hF := h.ok.hF
  obtain ⟨K, C, hC, h1⟩ := h.okb.W2_gg
  obtain ⟨C', hC', h2⟩ := hy (K + 6)
  refine ⟨K, C * C' * IsWt.Z v.wF, mul_nonneg (mul_nonneg hC hC') hF.Z_nonneg, fun a => ?_⟩
  have ha := (hF.pow_pos a K).le
  refine ((hF.sm_of (C := C * C' * v.wF a ^ K) fun b => ?_).2).trans (le_of_eq (by ring))
  have p6 := (hF.pow_pos b 6).le
  calc n3 (v.W2 a b * y b) * v.wF b ^ 6 ≤ n3 (v.W2 a b) * n3 (y b) * v.wF b ^ 6 := mul_le_mul_of_nonneg_right (n3_mul_le _ _) p6
    _ ≤ C * (v.wF a ^ K * v.wF b ^ K) * n3 (y b) * v.wF b ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a b) (n3_nonneg _)) p6
    _ = C * v.wF a ^ K * (n3 (y b) * v.wF b ^ (K + 6)) := by ring
    _ ≤ C * v.wF a ^ K * C' := mul_le_mul_of_nonneg_left (h2 b) (mul_nonneg hC ha)
    _ = C * C' * v.wF a ^ K := by ring

theorem pr_add {A x x' : F → T3} (hA : Vg v.wF A) (hx : Vd v.wF x) (hx' : Vd v.wF x') : pr A (fun i => x i + x' i) = pr A x + pr A x' := by
  unfold pr
  rw [← (sm_vg_vd h.ok.hF hA hx).summable.tsum_add (sm_vg_vd h.ok.hF hA hx').summable]
  exact tsum_congr fun k => mul_add _ _ _

/-- The first vector moves in a gauge direction, the second-order vector with it. -/
theorem T2_gauge (hP : LP v f int G M) {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) (s : Shell v f y) {φ : Gp → T3}
    (hφ : Vd v.wG φ) (hi : ∀ ψ, ¬ int ψ → φ ψ = 0) :
    T2 v f int G M (fun i => x i + mv v.D φ i) y (fun i => z i + mv (Ex v y) φ i) = T2 v f int G M x y z := by
  unfold T2
  rw [h.E2_add hx (h.Dφ_vd hφ) hy hz (h.β_vd hφ hy) hP, h.E2_gauge hφ hi hP hy s, h.pr_add (h.W2_vg hy) hx (h.Dφ_vd hφ)]
  ring

theorem T2_symm (hP : LP v f int G M) {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) :
    T2 v f int G M x y z = T2 v f int G M y x z := by
  haveI := h.wt
  have e1 : pr (mv v.W2 y) x = pr (mv v.W2 x) y := by
    have t := pr_mv h.ok.hF h.ok.hF hx h.okb.W2_gg hy
    have q : tp v.W2 = v.W2 := funext fun a => funext fun b => h.ok.W2_symm b a
    rw [q] at t; rw [← t, pr_comm]
  unfold T2
  rw [e1, h.E2_ring hP hx hy hz, h.E2_ring hP hy hx hz, TrR.e2_symm (h.S_mem hx) (h.E_mem hx)]
  congr 2
  · exact bl_congr _ _ (by rw [h.Vx_swap])
  · exact bl_congr _ _ (by rw [h.E2x_swap])

/-- The second-order vector alone. -/
theorem T2_z (hP : LP v f int G M) {x y z z' : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) (hz' : Vd v.wF z') :
    T2 v f int G M x y (fun i => z i + z' i) = T2 v f int G M x y z + E1 v f int G M z' := by
  have e := h.E2_add (x := x) (x' := fun _ => 0) hx h.vd_zero hy hz hz' hP
  simp only [add_zero] at e
  unfold T2
  rw [e, h.E2_zero hP hy hz']
  ring

end Loc

end YMFlow.M3.Proofs.Retained
