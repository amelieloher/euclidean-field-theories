module

public import YMFlow.M3.Proofs.Retained.Vtx2

/-!
# x.retained, stage B4: the gauge directions

For a decaying vector `φ` of gauge labels: `Bf φ = Σ φ_ψ B_ψ`, `Bt x φ` (the same for `𝒟_{x·}`), `Cf φ`. The vertices in the direction `𝒟φ`
(`gS`, `gE`, `gV`, `gE2`) and the traces (`gT1`, `gT2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type}

namespace VX

variable (v : VD F Gp)

/-- `𝒟_a(k,φ)` as a matrix in `(k,a)`. -/
def Bf (φ : Gp → T3) : F → F → T3 := cx φ v.B

/-- `𝒟_{xb}(k,φ)` as a matrix in `(k,b)`. -/
def Bt (x : F → T3) (φ : Gp → T3) : F → F → T3 := cx (ox x φ) fun p => v.Bi p.1 p.2

/-- `[φ,·]`. -/
def Cf (φ : Gp → T3) : Gp → Gp → T3 := cx φ v.CC

end VX

/-- The trace of a contraction. -/
theorem tr_cx {ι α : Type} {ω : ι → ℝ} {w : α → ℝ} (hω : IsWt ω) (hw : IsWt w) {x : ι → T3} (hx : Vd ω x) {X : ι → α → α → T3}
    (hX : UD ω w w X) : (Sm fun i => x i * tr (X i)) ∧ tr (cx x X) = ∑' i, x i * tr (X i) := by
  obtain ⟨C, -, hC⟩ := cx_bound hω hx hX 3
  have hs : Sm fun p : ι × α => x p.1 * X p.1 p.2 p.2 := ((hω.prod hw).sm_of (C := C) fun p => by
    refine (le_of_eq ?_).trans (hC p.1 p.2 p.2)
    ring).1
  have e : ∀ i, x i * tr (X i) = ∑' a, x i * X i a a := fun i => by
    unfold tr
    rw [← ((hX.dd hω i).sm_diag hw).summable.tsum_mul_left]
  refine ⟨sm_eq hs.iter e, ?_⟩
  rw [tsum_congr e]
  exact (hs.tsum_comm (f := fun p : ι × α => x p.1 * X p.1 p.2 p.2)).symm

namespace Loc

variable {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} (h : Loc v f int) {φ : Gp → T3} (hφ : Vd v.wG φ)

include h

theorem tsum_supp {ψ : Gp} {g : F → T3} (hg : ∀ k, k ∉ v.supp ψ → g k = 0) : ∑' k, g k = ∑ k ∈ v.supp ψ, g k := by
  have := h.inj
  exact tsum_eq_sum fun k hk => hg k hk

theorem Bi_ud1 (ψ : Gp) : UD v.wF v.wF v.wF fun i => v.Bi i ψ := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h.Bi_ud K
  refine ⟨m, C * v.wG ψ ^ m, mul_nonneg hC (h.ok.hG.pow_pos ψ m).le, fun i a b => (h1 (i, ψ) a b).trans (le_of_eq ?_)⟩
  rw [mul_pow]; ring

include hφ

theorem Bf_dd : DD v.wF v.wF (Bf v φ) := cx_dd h.ok.hG h.ok.hF h.ok.hF hφ h.okb.B_ud

theorem Bt_dd {x : F → T3} (hx : Vd v.wF x) : DD v.wF v.wF (Bt v x φ) :=
  cx_dd (h.ok.hF.prod h.ok.hG) h.ok.hF h.ok.hF (ox_vd h.ok.hF hx hφ) h.Bi_ud

theorem Cf_dd : DD v.wG v.wG (Cf v φ) := cx_dd h.ok.hG h.ok.hG h.ok.hG hφ h.C_ud

theorem Bt_eq {x : F → T3} (hx : Vd v.wF x) (k b : F) : Bt v x φ k b = ∑' ψ, φ ψ * Dt v x b k ψ :=
  cx_ox h.ok.hF h.ok.hG hx hφ h.Bi_ud (fun ψ => h.Bi_ud1 ψ) k b

theorem Dφ_vd : Vd v.wF (mv v.D φ) := mv_vd h.ok.hF h.ok.hG h.ok.D_ll hφ

theorem β_vd {x : F → T3} (hx : Vd v.wF x) : Vd v.wF (mv (Ex v x) φ) :=
  mv_vd h.ok.hF h.ok.hG ((h.E_dd hx).ll h.ok.hF h.ok.hG) hφ

theorem KB_sm (a b : F) : (Sm fun ψ => φ ψ * mm v.K (v.B ψ) a b) ∧ ∑' ψ, φ ψ * mm v.K (v.B ψ) a b = mm v.K (Bf v φ) a b := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have hK := h.ok.K_ll.gg hF hF
  refine ⟨?_, (congrFun (congrFun (mm_cx hG hF hF hF hφ h.okb.B_ud hK) a) b).symm⟩
  refine sm_eq (cx_sm_left hG hF hF hφ h.okb.B_ud (hK.row hF a) b).iter fun ψ => ?_
  unfold mm
  rw [← (sm_vg_vd hF (hK.row hF a) ((h.ok.B_dd ψ).col hF b)).summable.tsum_mul_left]

theorem S_col (a b : F) : Vd v.wF fun k => v.S k a b := by
  have := h.ok.hF
  have e : (fun k => v.S k a b) = fun k => v.S a k b := funext fun k => h.ok.S_symm k a b
  have := hφ
  rw [e]; exact (h.ok.S_dd a).col h.ok.hF b

/-- **`Φ'''` in a gauge direction.** -/
theorem gS (a b : F) : Sx v (mv v.D φ) a b = -(mm v.K (Bf v φ) a b + mm v.K (Bf v φ) b a) := by
  have e := (ex h.ok.hF h.ok.hG (h.S_col hφ a b).vg h.ok.D_ll hφ).2
  have e1 : ∀ ψ, φ ψ * ∑' k, v.S k a b * v.D k ψ = -(φ ψ * mm v.K (v.B ψ) a b + φ ψ * mm v.K (v.B ψ) b a) := fun ψ => by
    rw [h.tsum_supp (ψ := ψ) fun k hk => by rw [h.ok.D_supp ψ k hk, mul_zero], ← mul_add, ← mul_neg, ← h.ok.Sphi ψ a b]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have s1 := h.KB_sm hφ a b
  have s2 := h.KB_sm hφ b a
  rw [tsum_congr e1, tsum_neg, s1.1.summable.tsum_add s2.1.summable, s1.2, s2.2] at e
  rw [e]
  exact tsum_congr fun k => mul_comm _ _

/-- **`𝒟_i` in a gauge direction.** -/
theorem gE (k : F) (ψ : Gp) : Ex v (mv v.D φ) k ψ = mm (Bf v φ) v.D k ψ + mm v.D (Cf v φ) k ψ := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have hc : Vd v.wF fun j => v.D1 j k ψ := (h.ok.H_dd k).col hG ψ
  have e := (ex hF hG hc.vg h.ok.D_ll hφ).2
  have hDg := h.ok.D_ll.gg hF hG
  have hCu := h.C_ud
  have e1 : ∀ η, φ η * ∑' j, v.D1 j k ψ * v.D j η = φ η * mm (v.B η) v.D k ψ + φ η * mm v.D (v.CC η) k ψ := fun η => by
    rw [h.tsum_supp (ψ := η) fun j hj => by rw [h.ok.D_supp η j hj, mul_zero], ← mul_add, ← h.ok.Ephi η ψ k]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have s1 : Sm fun η => φ η * mm (v.B η) v.D k ψ := by
    refine sm_eq (cx_sm_left hG hF hF hφ (UD.tp h.okb.B_ud) (hDg.col hG ψ) k).iter fun η => ?_
    unfold mm
    rw [← (sm_vd_vg hF ((h.ok.B_dd η).row hF k) (hDg.col hG ψ)).summable.tsum_mul_left]
    exact tsum_congr fun j => congrArg _ (mul_comm _ _)
  have s2 : Sm fun η => φ η * mm v.D (v.CC η) k ψ := by
    refine sm_eq (cx_sm_left hG hG hG hφ hCu (hDg.row hF k) ψ).iter fun η => ?_
    unfold mm
    rw [← (sm_vg_vd hG (hDg.row hF k) ((h.ok.C_dd η).col hG ψ)).summable.tsum_mul_left]
  rw [tsum_congr e1, s1.summable.tsum_add s2.summable] at e
  have m1 : ∑' η, φ η * mm (v.B η) v.D k ψ = mm (Bf v φ) v.D k ψ :=
    (congrFun (congrFun (cx_mm hG hF hF hG hφ h.okb.B_ud hDg) k) ψ).symm
  have m2 : ∑' η, φ η * mm v.D (v.CC η) k ψ = mm v.D (Cf v φ) k ψ :=
    (congrFun (congrFun (mm_cx hG hG hG hF hφ hCu hDg) k) ψ).symm
  rw [← m1, ← m2, e]
  exact tsum_congr fun j => mul_comm _ _

/-- **`Φ⁗` in a gauge direction, on shell.** -/
theorem gV (hi : ∀ ψ, ¬ int ψ → φ ψ = 0) {x : F → T3} (hx : Vd v.wF x) (s : Shell v f x) (a b : F) :
    Vx v x (mv v.D φ) a b = -((mm (Sx v x) (Bf v φ) a b + mm (Sx v x) (Bf v φ) b a) + Sx v (mv (Ex v x) φ) a b +
      (mm v.K (Bt v x φ) a b + mm v.K (Bt v x φ) b a)) := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have hSg := (h.S_dd hx).gg hF hF
  have hKg := h.ok.K_ll.gg hF hF
  have hVt : Vg v.wF fun k => Vt v x k a b := by
    have e : (fun k => Vt v x k a b) = fun k => Vt v x a k b := funext fun k => h.Vt_mid x k a b
    rw [e]; exact ((cx_dd hF hF hF hx (h.V_ud1 a)).col hF b).vg
  have hSr : Vg v.wF fun k => v.S a b k := ((h.ok.S_dd a).row hF b).vg
  have q1 := ex hF hG hVt h.ok.D_ll hφ
  have q2 := fun a b => ex hF hG (hSg.row hF a) ((h.ok.E_dd b).ll hF hG) hφ
  have q4 := ex hF hG hSr ((h.E_dd hx).ll hF hG) hφ
  have q5 := fun a b => ex hF hG (hKg.row hF a) ((h.Dt_dd hx b).ll hF hG) hφ
  have e0 : ∀ ψ, φ ψ * ∑' k, Vt v x k a b * v.D k ψ + φ ψ * ∑' k, Sx v x a k * v.D1 b k ψ + φ ψ * ∑' k, Sx v x b k * v.D1 a k ψ +
      φ ψ * ∑' k, v.S a b k * Ex v x k ψ + φ ψ * ∑' k, v.K a k * Dt v x b k ψ + φ ψ * ∑' k, v.K b k * Dt v x a k ψ = 0 := fun ψ => by
    by_cases hψ : int ψ
    · have z1 : ∀ k, k ∉ v.supp ψ → Ex v x k ψ = 0 := fun k hk => by
        unfold Ex cx; exact (tsum_congr fun i => by rw [h.ok.D1_supp ψ i k hk, mul_zero]).trans tsum_zero
      have z2 : ∀ b k, k ∉ v.supp ψ → Dt v x b k ψ = 0 := fun b k hk => by
        unfold Dt cx
        exact (tsum_congr fun i => (congrArg (x i * ·) (h.ok.D2_supp ψ i b k hk)).trans (mul_zero _)).trans tsum_zero
      simp only [← mul_add]
      rw [h.tsum_supp (ψ := ψ) fun k hk => by rw [h.ok.D_supp ψ k hk, mul_zero],
        h.tsum_supp (ψ := ψ) fun k hk => by rw [h.ok.D1_supp ψ b k hk, mul_zero],
        h.tsum_supp (ψ := ψ) fun k hk => by rw [h.ok.D1_supp ψ a k hk, mul_zero],
        h.tsum_supp (ψ := ψ) fun k hk => by rw [z1 k hk, mul_zero],
        h.tsum_supp (ψ := ψ) fun k hk => by rw [z2 b k hk, mul_zero],
        h.tsum_supp (ψ := ψ) fun k hk => by rw [z2 a k hk, mul_zero]]
      simp only [← Finset.sum_add_distrib]
      rw [h.two hx s hψ a b, mul_zero]
    · simp only [hi ψ hψ, zero_mul, add_zero]
  have a2 := q1.1.add (q2 a b).1
  have a3 := a2.add (q2 b a).1
  have a4 := a3.add q4.1
  have a5 := a4.add (q5 a b).1
  have e := (tsum_congr (L := SummationFilter.unconditional Gp) e0).trans tsum_zero
  rw [a5.summable.tsum_add (q5 b a).1.summable, a4.summable.tsum_add (q5 a b).1.summable, a3.summable.tsum_add q4.1.summable,
    a2.summable.tsum_add (q2 b a).1.summable, q1.1.summable.tsum_add (q2 a b).1.summable, q1.2, (q2 a b).2, (q2 b a).2, q4.2,
    (q5 a b).2, (q5 b a).2] at e
  have r1 : ∑' k, Vt v x k a b * mv v.D φ k = Vx v x (mv v.D φ) a b := by
    rw [h.Vx_eq hx (h.Dφ_vd hφ)]; exact tsum_congr fun k => mul_comm _ _
  have r2 : ∀ a b, ∑' k, Sx v x a k * mv (v.D1 b) φ k = mm (Sx v x) (Bf v φ) a b := fun a b =>
    tsum_congr fun k => congrArg _ (tsum_congr fun ψ => mul_comm _ _)
  have r4 : ∑' k, v.S a b k * mv (Ex v x) φ k = Sx v (mv (Ex v x) φ) a b := tsum_congr fun k => by
    rw [mul_comm]; exact congrArg _ (by rw [h.ok.S_symm' a b k, h.ok.S_symm a k b])
  have r5 : ∀ a b, ∑' k, v.K a k * mv (Dt v x b) φ k = mm v.K (Bt v x φ) a b := fun a b =>
    tsum_congr fun k => by rw [h.Bt_eq hφ hx]; exact congrArg _ (tsum_congr fun ψ => mul_comm _ _)
  rw [r1, r2, r2, r4, r5, r5] at e
  rw [eq_neg_iff_add_eq_zero, ← e]
  ring

end Loc

end YMFlow.M3.Proofs.Retained
