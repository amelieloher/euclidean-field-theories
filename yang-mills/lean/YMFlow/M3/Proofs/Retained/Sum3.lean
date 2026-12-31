module

public import YMFlow.M3.Proofs.Retained.Sum2

/-!
# x.retained, stage C3: the traces of the one-loop energy, for a bundle

Each family of (W1) and (W2) over all its labels is a trace of `E1`, `E2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

theorem UD.res {ι α β α' β' : Type} {ω : ι → ℝ} {w : α → ℝ} {u : β → ℝ} {X : ι → α → β → T3} (h : UD ω w u X) (i : α' → α) (j : β' → β) :
    UD ω (fun a => w (i a)) (fun b => u (j b)) fun k a b => X k (i a) (j b) := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h K; exact ⟨m, C, hC, fun k a b => h1 _ _ _⟩

/-- Two labels. -/
def eq2 (F : Type) : (Fin 2 → F) ≃ F × F where
  toFun i := (i 0, i 1)
  invFun p := ![p.1, p.2]
  left_inv i := by funext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- The labels of the tadpoles. -/
def eqT (A B C F : Type) : A × A × (Fin 2 → F) × B × C ≃ A × (B × C) × A × F × F where
  toFun x := (x.1, (x.2.2.2.1, x.2.2.2.2), x.2.1, x.2.2.1 0, x.2.2.1 1)
  invFun p := (p.1, p.2.2.1, ![p.2.2.2.1, p.2.2.2.2], p.2.1.1, p.2.1.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- The labels of the loop with two vertices. -/
def eqL (A F : Type) : (Fin 2 → F) × (Fin 4 → A) ≃ (A × A) × A × A × F × F where
  toFun x := ((x.2 0, x.2 3), x.2 2, x.2 1, x.1 0, x.1 1)
  invFun p := (![p.2.2.2.1, p.2.2.2.2], ![p.1.1, p.2.2.1, p.2.1, p.1.2])
  left_inv x := by
    refine Prod.ext ?_ ?_
    · funext r; fin_cases r <;> rfl
    · funext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- The labels of the ghost loop. -/
def eqG (A B F : Type) : (Fin 2 → F) × B × A × B × A ≃ (B × A) × B × A × F × F where
  toFun x := ((x.2.1, x.2.2.2.2), x.2.2.2.1, x.2.2.1, x.1 0, x.1 1)
  invFun p := (![p.2.2.2.1, p.2.2.2.2], p.1.1, p.2.2.1, p.2.1, p.1.2)
  left_inv x := by
    refine Prod.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  right_inv _ := rfl

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G : Ff → Ff → T3} {M : Gp → Ff → T3}

/-! ## Internal and all gauge labels -/

theorem tr_int (n0 : ∀ φ a, ¬ int φ → M φ a = 0) (A : Ff → Gp → T3) :
    tr (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) fun a ψ => A a ψ.1) = tr (mm M A) :=
  res_sum Subtype.val_injective (u := fun φ => mm M A φ φ) fun φ hφ =>
    (tsum_congr fun a => by rw [n0 φ a fun q => hφ ⟨φ, q⟩ rfl, zero_mul]).trans tsum_zero

theorem tr_int4 (n0 : ∀ φ a, ¬ int φ → M φ a = 0) (A B : Ff → Gp → T3) :
    tr (mm (mm (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) fun a (ψ : {ψ // int ψ}) => A a ψ.1) fun (ψ : {ψ // int ψ}) a => M ψ.1 a) fun a (ψ : {ψ // int ψ}) => B a ψ.1) =
      tr (mm (mm (mm M A) M) B) := by
  have e : (mm (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) fun a (ψ : {ψ // int ψ}) => A a ψ.1) fun (ψ : {ψ // int ψ}) a => M ψ.1 a) = fun ψ a => mm (mm M A) M ψ.1 a := by
    funext ψ a
    exact res_sum Subtype.val_injective (u := fun φ => mm M A ψ.1 φ * M φ a) fun φ hφ => by
      show mm M A ψ.1 φ * M φ a = 0
      rw [n0 φ a fun q => hφ ⟨φ, q⟩ rfl, mul_zero]
  rw [e]
  refine tr_int (fun φ a q => ?_) B
  refine (tsum_congr fun ψ => ?_).trans tsum_zero
  rw [show mm M A φ ψ = 0 from (tsum_congr fun a => by rw [n0 φ a q, zero_mul]).trans tsum_zero, zero_mul]

variable (h : Loc v f int)

include h

section One

variable {x : F → T3} (hx : Vd v.wF x)

include hx

theorem trG (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G) :
    ∑' p : F × Ff × Ff, x p.1 * (G p.2.1 p.2.2 * v.S p.1 (f p.2.2) (f p.2.1)) = tr (mm G (rF f (Sx v x))) :=
  trcx h.ok.hF h.wFf h.wFf hx (UD.res h.okb.S_ud f f) (hG.gg h.wFf h.wFf)

theorem trM (hM : LL v.wG (fun a => v.wF (f a)) M) (n0 : ∀ φ a, ¬ int φ → M φ a = 0) :
    ∑' p : F × Gp × Ff, x p.1 * (M p.2.1 p.2.2 * v.D1 p.1 (f p.2.2) p.2.1) =
      tr (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) (rH f int (Ex v x))) :=
  (trcx h.ok.hF h.ok.hG h.wFf hx (UD.res h.okb.E_ud f id) (hM.gg h.ok.hG h.wFf)).trans (tr_int n0 fun a ψ => Ex v x (f a) ψ).symm

theorem trG' (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G) :
    pr (fun k => tr (mm G (rF f (v.S k)))) x = tr (mm G (rF f (Sx v x))) :=
  (pr_comm _ _).trans (trcx' h.ok.hF h.wFf h.wFf hx (UD.res h.okb.S_ud f f) (hG.gg h.wFf h.wFf))

theorem trM' (hM : LL v.wG (fun a => v.wF (f a)) M) (n0 : ∀ φ a, ¬ int φ → M φ a = 0) :
    pr (fun k => tr (mm M fun a ψ => v.D1 k (f a) ψ)) x = tr (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) (rH f int (Ex v x))) :=
  ((pr_comm _ _).trans (trcx' h.ok.hF h.ok.hG h.wFf hx (UD.res h.okb.E_ud f id) (hM.gg h.ok.hG h.wFf))).trans
    (tr_int n0 fun a ψ => Ex v x (f a) ψ).symm

end One

section Two

variable {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y)

include hx hy

theorem trV (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G) :
    ∑' p : (F × F) × Ff × Ff, ox x y p.1 * (G p.2.1 p.2.2 * v.V4 p.1.1 p.1.2 (f p.2.2) (f p.2.1)) = tr (mm G (rF f (Vx v x y))) :=
  trcx h.FF h.wFf h.wFf (ox_vd h.ok.hF hx hy) (UD.res h.okb.V_ud f f) (hG.gg h.wFf h.wFf)

theorem trE2 (hM : LL v.wG (fun a => v.wF (f a)) M) (n0 : ∀ φ a, ¬ int φ → M φ a = 0) :
    ∑' p : (F × F) × Gp × Ff, ox x y p.1 * (M p.2.1 p.2.2 * v.D2 p.1.1 p.1.2 (f p.2.2) p.2.1) =
      tr (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) (rH f int (E2x v x y))) :=
  (trcx h.FF h.ok.hG h.wFf (ox_vd h.ok.hF hx hy) (UD.res h.okb.E2_ud f id) (hM.gg h.ok.hG h.wFf)).trans
    (tr_int n0 fun a ψ => E2x v x y (f a) ψ).symm

theorem trSS (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G)
    (s : Sm fun p : (Ff × Ff) × Ff × Ff × F × F => (G p.1.1 p.2.2.1 * (G p.2.1 p.1.2)) *
      ((y p.2.2.2.1 * v.S p.2.2.2.1 (f p.2.2.1) (f p.2.1)) * (x p.2.2.2.2 * v.S p.2.2.2.2 (f p.1.2) (f p.1.1)))) :
    ∑' p : (Ff × Ff) × Ff × Ff × F × F, (G p.1.1 p.2.2.1 * (G p.2.1 p.1.2)) *
      ((y p.2.2.2.1 * v.S p.2.2.2.1 (f p.2.2.1) (f p.2.1)) * (x p.2.2.2.2 * v.S p.2.2.2.2 (f p.1.2) (f p.1.1))) =
      tr (mm (mm (mm G (rF f (Sx v y))) G) (rF f (Sx v x))) :=
  loop4 h.ok.hF h.ok.hF h.wFf h.wFf h.wFf h.wFf (A := fun i a b => v.S i (f a) (f b)) (B := fun i a b => v.S i (f a) (f b)) hG
    (UD.res h.okb.S_ud f f) hG (UD.res h.okb.S_ud f f) hy hx s

theorem trEE (hM : LL v.wG (fun a => v.wF (f a)) M) (n0 : ∀ φ a, ¬ int φ → M φ a = 0)
    (s : Sm fun p : (Gp × Ff) × Gp × Ff × F × F => (M p.1.1 p.2.2.1 * (M p.2.1 p.1.2)) *
      ((y p.2.2.2.1 * v.D1 p.2.2.2.1 (f p.2.2.1) p.2.1) * (x p.2.2.2.2 * v.D1 p.2.2.2.2 (f p.1.2) p.1.1))) :
    ∑' p : (Gp × Ff) × Gp × Ff × F × F, (M p.1.1 p.2.2.1 * (M p.2.1 p.1.2)) *
      ((y p.2.2.2.1 * v.D1 p.2.2.2.1 (f p.2.2.1) p.2.1) * (x p.2.2.2.2 * v.D1 p.2.2.2.2 (f p.1.2) p.1.1)) =
      tr (mm (mm (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) (rH f int (Ex v y))) fun ψ a => M ψ.1 a) (rH f int (Ex v x))) :=
  (loop4 h.ok.hF h.ok.hF h.ok.hG h.wFf h.ok.hG h.wFf (A := fun i a ψ => v.D1 i (f a) ψ) (B := fun i a ψ => v.D1 i (f a) ψ) hM
    (UD.res h.okb.E_ud f id) hM (UD.res h.okb.E_ud f id) hy hx s).trans (tr_int4 n0 (fun a ψ => Ex v y (f a) ψ) fun a ψ => Ex v x (f a) ψ).symm

omit hy in
/-- The sum of `∂²𝒲`. -/
theorem trW (s : Sm fun p : F × F => x p.1 * v.W2 p.1 p.2 * y p.2) : ∑' p : F × F, x p.1 * v.W2 p.1 p.2 * y p.2 = pr (mv v.W2 x) y := by
  rw [s.tsum_prod, s.tsum_comm (f := fun p : F × F => x p.1 * v.W2 p.1 p.2 * y p.2)]
  refine tsum_congr fun c => ?_
  have t := sm_vg_vd h.ok.hF (h.okb.W2_gg.row h.ok.hF c) hx
  have q : ∀ i, x i * v.W2 i c = v.W2 c i * x i := fun i => by rw [h.ok.W2_symm i c, mul_comm]
  exact (mulR (sm_eq t q) (y c)).trans (congrArg (· * y c) (tsum_congr q))

variable (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G)

include hG

/-- The tadpole of the loop. -/
theorem tdG (s : Sm fun p : Ff × (Ff × Ff) × Ff × F × F => (G p.2.1.1 p.2.1.2 * v.S (f p.1) (f p.2.1.2) (f p.2.1.1)) *
      (G p.1 p.2.2.1 * (x p.2.2.2.1 * (y p.2.2.2.2 * v.S p.2.2.2.1 p.2.2.2.2 (f p.2.2.1))))) :
    ∑' p : Ff × (Ff × Ff) × Ff × F × F, (G p.2.1.1 p.2.1.2 * v.S (f p.1) (f p.2.1.2) (f p.2.1.1)) *
      (G p.1 p.2.2.1 * (x p.2.2.2.1 * (y p.2.2.2.2 * v.S p.2.2.2.1 p.2.2.2.2 (f p.2.2.1)))) = -tr (mm G (rF f (Sx v (zG v f G x y)))) := by
  have r := fun g => S_sum h hx hy (f g)
  have hz : Vd v.wF (zG v f G x y) := h.xt_vd (Vd.neg (mv_vd h.wFf h.wFf hG (h.vd_res (h.S_vd hx hy))))
  have a1 := fun g => sm_tr h.wFf h.wFf (hG.gg h.wFf h.wFf) (Q := rF f (v.S (f g))) (h.dF (h.ok.S_dd (f g)))
  rw [nestA (a := fun g (p : Ff × Ff) => G p.1 p.2 * v.S (f g) (f p.2) (f p.1)) (b := fun g (p : F × F) => x p.1 * (y p.2 * v.S p.1 p.2 (f g)))
    s a1 (fun g => (r g).1) fun g => ?_]
  · refine Eq.trans (tsum_congr fun g => ?_) ((line_zG h x y fun k => tr (mm G (rF f (v.S k)))).trans (congrArg _ (trG' h hz hG)))
    rw [tr_eq_prod h.wFf h.wFf (hG.gg h.wFf h.wFf) (h.dF (h.ok.S_dd (f g)))]
    exact congrArg _ (tsum_congr fun g' => by rw [(r g').2])
  · refine sm_eq (sm_vd_vg h.wFf (hG.row h.wFf g) (h.vd_res (h.S_vd hx hy)).vg) fun g' => ?_
    rw [(r g').2]

/-- The tadpole of the ghosts. -/
theorem tdM (hM : LL v.wG (fun a => v.wF (f a)) M) (n0 : ∀ φ a, ¬ int φ → M φ a = 0)
    (s : Sm fun p : Ff × (Gp × Ff) × Ff × F × F => (M p.2.1.1 p.2.1.2 * v.D1 (f p.1) (f p.2.1.2) p.2.1.1) *
      (G p.1 p.2.2.1 * (x p.2.2.2.1 * (y p.2.2.2.2 * v.S p.2.2.2.1 p.2.2.2.2 (f p.2.2.1))))) :
    ∑' p : Ff × (Gp × Ff) × Ff × F × F, (M p.2.1.1 p.2.1.2 * v.D1 (f p.1) (f p.2.1.2) p.2.1.1) *
      (G p.1 p.2.2.1 * (x p.2.2.2.1 * (y p.2.2.2.2 * v.S p.2.2.2.1 p.2.2.2.2 (f p.2.2.1)))) =
      -tr (mm (fun (ψ : {ψ // int ψ}) a => M ψ.1 a) (rH f int (Ex v (zG v f G x y)))) := by
  have r := fun g => S_sum h hx hy (f g)
  have hz : Vd v.wF (zG v f G x y) := h.xt_vd (Vd.neg (mv_vd h.wFf h.wFf hG (h.vd_res (h.S_vd hx hy))))
  have d1 : ∀ g, DD (fun a => v.wF (f a)) v.wG fun a ψ => v.D1 (f g) (f a) ψ := fun g => DD.res (h.ok.E_dd (f g)) f id
  have a1 := fun g => sm_tr h.ok.hG h.wFf (hM.gg h.ok.hG h.wFf) (d1 g)
  rw [nestA (a := fun g (p : Gp × Ff) => M p.1 p.2 * v.D1 (f g) (f p.2) p.1) (b := fun g (p : F × F) => x p.1 * (y p.2 * v.S p.1 p.2 (f g)))
    s a1 (fun g => (r g).1) fun g => ?_]
  · refine Eq.trans (tsum_congr fun g => ?_) ((line_zG h x y fun k => tr (mm M fun a ψ => v.D1 k (f a) ψ)).trans (congrArg _ (trM' h hz hM n0)))
    rw [tr_eq_prod h.ok.hG h.wFf (hM.gg h.ok.hG h.wFf) (d1 g)]
    exact congrArg _ (tsum_congr fun g' => by rw [(r g').2])
  · refine sm_eq (sm_vd_vg h.wFf (hG.row h.wFf g) (h.vd_res (h.S_vd hx hy)).vg) fun g' => ?_
    rw [(r g').2]

end Two

end YMFlow.M3.Proofs.Retained
