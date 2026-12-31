module

public import YMFlow.M3.Proofs.Retained.Cls3
public import YMFlow.M3.Proofs.Retained.LimD

/-!
# x.retained, stage L7: finite combinations of on-shell vectors, the on-shell equations on the tree

`On.cmb`, `On2.cmb`: finite linear combinations of on-shell vectors and of second-order vectors. `eV3_cmb`, `eV_cmb`: the energies are
multilinear. `Loc.vanish`: a vector which is annihilated by `𝒟*` and vanishes off the tree is zero.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

/-- A finite combination. -/
def cmb {C I : Type} [Fintype C] (c : C → T3) (x : C → I → T3) : I → T3 := fun i => ∑ γ, c γ * x γ i

section Basic

variable {C D I α β : Type} [Fintype C] [Fintype D] {w : I → ℝ} {c : C → T3} {d : D → T3}

theorem Vd.cmb {x : C → I → T3} (hx : ∀ γ, Vd w (x γ)) (hw : IsWt w) : Vd w (cmb c x) := fun K => by
  choose B hB h1 using fun γ => hx γ K
  refine ⟨∑ γ, n3 (c γ) * B γ, Finset.sum_nonneg fun γ _ => mul_nonneg (n3_nonneg _) (hB γ), fun a => ?_⟩
  refine (mul_le_mul_of_nonneg_right (n3_sum_le _ _) (hw.pow_pos a K).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun γ _ => ?_
  calc _ ≤ n3 (c γ) * n3 (x γ a) * w a ^ K := mul_le_mul_of_nonneg_right (n3_mul_le _ _) (hw.pow_pos a K).le
    _ = n3 (c γ) * (n3 (x γ a) * w a ^ K) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1 γ a) (n3_nonneg _)

theorem tsum_cmb {f : C → I → T3} (hf : ∀ γ, Sm (f γ)) : ∑' i, ∑ γ, c γ * f γ i = ∑ γ, c γ * ∑' i, f γ i := by
  rw [Summable.tsum_finsetSum fun γ _ => (hf γ).summable.mul_left _]
  exact Finset.sum_congr rfl fun γ _ => (hf γ).summable.tsum_mul_left _

theorem mv_cmb {A : α → I → T3} {x : C → I → T3} {a : α} (h : ∀ γ, Sm fun i => A a i * x γ i) : mv A (cmb c x) a = ∑ γ, c γ * mv A (x γ) a := by
  refine Eq.trans (tsum_congr fun i => ?_) (tsum_cmb h)
  unfold cmb
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

theorem mv_cmbA {A : C → α → I → T3} {y : I → T3} {a : α} (h : ∀ γ, Sm fun i => A γ a i * y i) :
    mv (fun a b => ∑ γ, c γ * A γ a b) y a = ∑ γ, c γ * mv (A γ) y a := by
  refine Eq.trans (tsum_congr fun i => ?_) (tsum_cmb h)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun γ _ => by ring

theorem cx_cmb {X : I → α → β → T3} {x : C → I → T3} {a : α} {b : β} (h : ∀ γ, Sm fun i => x γ i * X i a b) :
    cx (cmb c x) X a b = ∑ γ, c γ * cx (x γ) X a b := by
  refine Eq.trans (tsum_congr fun i => ?_) (tsum_cmb h)
  unfold cmb
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun γ _ => by ring

end Basic

section Shell

variable {F Gp Ff C D : Type} [Fintype C] [Fintype D] {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G : Ff → Ff → T3}
  {M : {ψ // int ψ} → Ff → T3} (h : Loc v f int) {c : C → T3} {d : D → T3}

include h

/-- **Combinations of on-shell vectors.** -/
theorem On.cmb {x : C → F → T3} (hx : ∀ γ, On v f (x γ)) : On v f (cmb c x) := by
  have hw := h.ok.hF
  refine ⟨Vd.cmb (fun γ => (hx γ).vd) hw, fun g => ?_⟩
  refine (mv_cmb (A := v.K) (a := f g) fun γ => sm_vg_vd hw ((h.ok.K_ll.gg hw hw).row hw _) (hx γ).vd).trans ?_
  exact Finset.sum_eq_zero fun γ _ => by rw [show mv v.K (x γ) (f g) = 0 from (hx γ).sh g, mul_zero]

/-- **Combinations of second-order vectors.** -/
theorem On2.cmb {x : C → F → T3} {y : D → F → T3} {z : C × D → F → T3} (hx : ∀ γ, Vd v.wF (x γ)) (hy : ∀ δ, Vd v.wF (y δ))
    (hz : ∀ p : C × D, On2 v f (x p.1) (y p.2) (z p)) :
    On2 v f (cmb c x) (Retained.cmb d y) (Retained.cmb (fun p : C × D => c p.1 * d p.2) z) := by
  have hw := h.ok.hF
  refine ⟨Vd.cmb (fun p => (hz p).vd) hw, fun k hk => Finset.sum_eq_zero fun p _ => by rw [(hz p).off k hk, mul_zero], fun g => ?_⟩
  have e1 := mv_cmb (c := fun p : C × D => c p.1 * d p.2) (A := v.K) (x := z) (a := f g) fun γ =>
    sm_vg_vd hw ((h.ok.K_ll.gg hw hw).row hw _) (hz γ).vd
  have e2 : Sx v (Retained.cmb c x) = fun a b => ∑ γ, c γ * Sx v (x γ) a b := funext fun a => funext fun b =>
    cx_cmb fun γ => cx_sm hw (hx γ) h.okb.S_ud a b
  have e3 : mv (Sx v (Retained.cmb c x)) (Retained.cmb d y) (f g) = ∑ p : C × D, c p.1 * d p.2 * mv (Sx v (x p.1)) (y p.2) (f g) := by
    rw [e2, mv_cmbA fun γ => sm_vd_vg hw ((h.S_dd (hx γ)).row hw _) (Vd.cmb hy hw).vg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [mv_cmb fun δ => sm_vd_vg hw ((h.S_dd (hx γ)).row hw _) (hy δ).vg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => (mul_assoc _ _ _).symm
  rw [e1, e3, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ => by rw [← mul_add, (hz p).sh g, mul_zero]

/-- **A vector orthogonal to the gauge directions which the propagator does not see vanishes.** -/
theorem Loc.vanish (hP : LP v f int G M) {u : Ff → T3} (hu : Vd (fun a => v.wF (f a)) u) (h1 : ∀ a b, G a b * u b = 0)
    (h2 : ∀ ψ : {ψ // int ψ}, ∑' k, v.D (f k) ψ.1 * u k = 0) (g : Ff) : u g = 0 := by
  rw [h.lp_one hP hu g, mv_mm h.wFf h.wFf h.wFf h.K_r hP.G_ll hu.vg, mv_mm h.wFf h.wGi h.wFf hP.M_ll.tp h.D_r.tp hu.vg,
    show mv G u = fun _ => 0 from funext fun a => (tsum_congr (h1 a)).trans tsum_zero,
    show mv (tp (rH f int v.D)) u = fun _ => 0 from funext h2]
  have z : ∀ {α : Type} (A : Ff → α → T3), mv A (fun _ => 0) g = 0 := fun A => (tsum_congr fun _ => mul_zero _).trans tsum_zero
  rw [z, z, add_zero]

/-- The gauge directions are orthogonal to `𝒦x`. -/
theorem Loc.D_K (kd : ∀ i φ, mm v.K v.D i φ = 0) {x : F → T3} (hx : Vd v.wF x) (ψ : {ψ // int ψ}) :
    ∑' k, v.D (f k) ψ.1 * mv v.K x (f k) = 0 := by
  have hw := h.ok.hF
  have hG := h.ok.hG
  refine (res_sum h.inj (u := fun k => v.D k ψ.1 * mv v.K x k) fun k hk => by rw [h.ok.D_supp ψ.1 k (h.not_supp ψ.2 hk), zero_mul]).trans ?_
  have e := congrFun (mv_mm hG hw hw h.ok.D_ll.tp h.ok.K_ll hx.vg) ψ.1
  refine Eq.trans e.symm ((tsum_congr fun b => ?_).trans tsum_zero)
  have e1 : mm (tp v.D) v.K ψ.1 b = 0 := by
    rw [← kd b ψ.1]
    exact tsum_congr fun k => by rw [mul_comm, h.ok.K_symm b k]; rfl
  rw [e1, zero_mul]

end Shell

/-! ## The energies -/

section Energy

/-- The sum of a vertex against vectors, additive in every slot. -/
theorem eV3_cmb {I A B C : Type} [Fintype A] [Fintype B] [Fintype C] {V : (Fin 3 → I) → T3} {a : A → T3} {b : B → T3} {c : C → T3}
    {x : A → I → T3} {y : B → I → T3} {z : C → I → T3} (h : ∀ α β γ, Sm fun i => V i * ∏ r, (![x α, y β, z γ] : Fin 3 → I → T3) r (i r)) :
    ∑' i, V i * ∏ r, (![cmb a x, cmb b y, cmb c z] : Fin 3 → I → T3) r (i r) =
      ∑ α, ∑ β, ∑ γ, a α * b β * c γ * ∑' i, V i * ∏ r, (![x α, y β, z γ] : Fin 3 → I → T3) r (i r) := by
  have e := tsum_cmb (c := fun p : A × B × C => a p.1 * b p.2.1 * c p.2.2) fun p => h p.1 p.2.1 p.2.2
  simp only [Fintype.sum_prod_type] at e
  rw [← e]
  refine tsum_congr fun i => ?_
  simp only [Fin.prod_univ_three]
  show V i * ((∑ α, a α * x α (i 0)) * (∑ β, b β * y β (i 1)) * ∑ γ, c γ * z γ (i 2)) = _
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  show _ = a α * b β * c γ * (V i * (x α (i 0) * y β (i 1) * z γ (i 2)))
  ring

theorem eV_cmb {d : ℕ} {I C : Type} [Fintype C] {V : (Fin d → I) → T3} {c : Fin d → C → T3} {x : Fin d → C → I → T3}
    (h : ∀ γ : Fin d → C, Sm fun i => V i * ∏ r, x r (γ r) (i r)) :
    ∑' i, V i * ∏ r, cmb (c r) (x r) (i r) = ∑ γ : Fin d → C, (∏ r, c r (γ r)) * ∑' i, V i * ∏ r, x r (γ r) (i r) := by
  rw [← tsum_cmb (c := fun γ : Fin d → C => ∏ r, c r (γ r)) h]
  refine tsum_congr fun i => ?_
  unfold cmb
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem sum_pi4 {C : Type} [Fintype C] {R : Type} [AddCommMonoid R] (F : (Fin 4 → C) → R) : ∑ γ, F γ = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  let e : (Fin 4 → C) ≃ C × C × C × C := ⟨fun i => (i 0, i 1, i 2, i 3), fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
    fun i => by funext r; fin_cases r <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

end Energy

end YMFlow.M3.Proofs.Retained
