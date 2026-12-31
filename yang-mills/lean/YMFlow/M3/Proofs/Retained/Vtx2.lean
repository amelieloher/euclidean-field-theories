module

public import YMFlow.M3.Proofs.Retained.Vtx

/-!
# x.retained, stage B3: the second identity on shell, and the gauge directions

`Loc.two`, `Loc.three`: S3 contracted in one and in two slots with vectors on shell. `Loc.ex`: the exchange of a sum over the gauge labels with
a sum over the field labels.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type}

/-- On shell: the first derivative of the action vanishes at the fine labels. -/
def Shell (v : VD F Gp) (f : Ff → F) (x : F → T3) : Prop := ∀ g, mv v.K x (f g) = 0

namespace Loc

variable {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} (h : Loc v f int)

include h

theorem shell_supp {x : F → T3} (s : Shell v f x) {φ : Gp} (hφ : int φ) {k : F} (hk : k ∈ v.supp φ) : mv v.K x k = 0 := by
  obtain ⟨g, rfl⟩ := h.fine φ hφ k hk; exact s g

/-- **S3 contracted in one slot, on shell.** -/
theorem two {x : F → T3} (hx : Vd v.wF x) (s : Shell v f x) {φ : Gp} (hφ : int φ) (a b : F) :
    ∑ k ∈ v.supp φ, (Vt v x k a b * v.D k φ + Sx v x a k * v.D1 b k φ + Sx v x b k * v.D1 a k φ + v.S a b k * Ex v x k φ +
      v.K a k * Dt v x b k φ + v.K b k * Dt v x a k φ) = 0 := by
  have hF := h.ok.hF
  have sS := fun a k => cx_sm hF hx h.okb.S_ud a k
  have s1 : ∀ k, Sm fun i => x i * (v.V4 i k a b * v.D k φ) := fun k =>
    sm_eq ((cx_sm hF hx (h.V_ud1 k) a b).mul_left (v.D k φ)) fun i => by ring
  have s2 : ∀ k, Sm fun i => x i * (v.S i a k * v.D1 b k φ) := fun k => sm_eq ((sS a k).mul_left (v.D1 b k φ)) fun i => by ring
  have s3 : ∀ k, Sm fun i => x i * (v.S i b k * v.D1 a k φ) := fun k => sm_eq ((sS b k).mul_left (v.D1 a k φ)) fun i => by ring
  have s4 : ∀ k, Sm fun i => x i * (v.S a b k * v.D1 i k φ) := fun k =>
    sm_eq ((cx_sm hF hx h.okb.E_ud k φ).mul_left (v.S a b k)) fun i => by ring
  have s5 : ∀ k, Sm fun i => x i * (v.K i k * v.D2 a b k φ) := fun k =>
    sm_eq ((sm_vd_vg hF hx (h.K_col k).vg).mul_left (v.D2 a b k φ)) fun i => by ring
  have s6 : ∀ k, Sm fun i => x i * (v.K a k * v.D2 i b k φ) := fun k =>
    sm_eq ((cx_sm hF hx (h.D_ud1 b) k φ).mul_left (v.K a k)) fun i => by ring
  have s7 : ∀ k, Sm fun i => x i * (v.K b k * v.D2 i a k φ) := fun k =>
    sm_eq ((cx_sm hF hx (h.D_ud1 a) k φ).mul_left (v.K b k)) fun i => by ring
  have e := sum_zero (x := x) (s := v.supp φ) (g := fun k i => v.V4 i k a b * v.D k φ + v.S i a k * v.D1 b k φ + v.S i b k * v.D1 a k φ +
    v.S a b k * v.D1 i k φ + v.K i k * v.D2 a b k φ + v.K a k * v.D2 i b k φ + v.K b k * v.D2 i a k φ)
    (fun i => h.ok.S3 φ i a b) fun k _ => by
      simp only [mul_add]; exact (((((s1 k).add (s2 k)).add (s3 k)).add (s4 k)).add (s5 k)).add (s6 k) |>.add (s7 k)
  rw [← e]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mul_add]
  have a2 := (s1 k).add (s2 k)
  have a3 := a2.add (s3 k)
  have a4 := a3.add (s4 k)
  have a5 := a4.add (s5 k)
  have a6 := a5.add (s6 k)
  rw [a6.summable.tsum_add (s7 k).summable, a5.summable.tsum_add (s6 k).summable, a4.summable.tsum_add (s5 k).summable,
    a3.summable.tsum_add (s4 k).summable, a2.summable.tsum_add (s3 k).summable, (s1 k).summable.tsum_add (s2 k).summable]
  have z : ∑' i, x i * (v.K i k * v.D2 a b k φ) = 0 := by
    have : (fun i => x i * (v.K i k * v.D2 a b k φ)) = fun i => x i * v.K i k * v.D2 a b k φ := funext fun i => by ring
    rw [this, (sm_vd_vg hF hx (h.K_col k).vg).summable.tsum_mul_right, h.mvK, h.shell_supp s hφ hk, zero_mul]
  rw [z, add_zero]
  unfold Vt Sx Ex Dt cx
  rw [← (cx_sm hF hx (h.V_ud1 k) a b).summable.tsum_mul_right, ← (sS a k).summable.tsum_mul_right, ← (sS b k).summable.tsum_mul_right,
    ← (cx_sm hF hx h.okb.E_ud k φ).summable.tsum_mul_left, ← (cx_sm hF hx (h.D_ud1 b) k φ).summable.tsum_mul_left,
    ← (cx_sm hF hx (h.D_ud1 a) k φ).summable.tsum_mul_left]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact tsum_congr fun i => by ring

theorem Vt_sm {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (k b : F) : Sm fun a => y a * Vt v x k a b :=
  sm_vd_vg h.ok.hF hy ((cx_dd h.ok.hF h.ok.hF h.ok.hF hx (h.V_ud1 k)).col h.ok.hF b).vg

/-- The middle slots of `Φ⁗` may be exchanged. -/
theorem Vt_mid (x : F → T3) (k a b : F) : Vt v x k a b = Vt v x a k b := tsum_congr fun i => congrArg (x i * ·) (h.V_mid i k a b)

theorem Vt_symm (x : F → T3) (k a b : F) : Vt v x k a b = Vt v x k b a := tsum_congr fun i => congrArg (x i * ·) (h.ok.V_symm i k a b)

/-- `Φ'''(x,y,·)` in the two orders. -/
theorem Sx_symm (x : F → T3) (a b : F) : Sx v x a b = Sx v x b a := tsum_congr fun i => by rw [h.ok.S_symm']

/-- **S3 contracted in two slots, on shell.** -/
theorem three {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (s : Shell v f x) (s' : Shell v f y) {φ : Gp} (hφ : int φ) (c : F) :
    ∑ k ∈ v.supp φ, (Vx v x y c k * v.D k φ + mv (Sx v x) y k * v.D1 c k φ + Sx v x c k * Ex v y k φ + Sx v y c k * Ex v x k φ +
      v.K c k * E2x v x y k φ) = 0 := by
  have hF := h.ok.hF
  have s1 : ∀ k, Sm fun a => y a * (Vt v x k a c * v.D k φ) := fun k =>
    sm_eq ((h.Vt_sm hx hy k c).mul_left (v.D k φ)) fun i => by ring
  have t2 : ∀ k, Sm fun a => Sx v x k a * y a := fun k => sm_vd_vg hF ((h.S_dd hx).row hF k) hy.vg
  have s2 : ∀ k, Sm fun a => y a * (Sx v x a k * v.D1 c k φ) := fun k =>
    sm_eq ((t2 k).mul_left (v.D1 c k φ)) fun a => by rw [h.Sx_symm x a k]; ring
  have s3 : ∀ k, Sm fun a => y a * (Sx v x c k * v.D1 a k φ) := fun k =>
    sm_eq ((cx_sm hF hy h.okb.E_ud k φ).mul_left (Sx v x c k)) fun a => by ring
  have s4 : ∀ k, Sm fun a => y a * (v.S a c k * Ex v x k φ) := fun k =>
    sm_eq ((cx_sm hF hy h.okb.S_ud c k).mul_left (Ex v x k φ)) fun a => by ring
  have t5 : ∀ k, Sm fun a => y a * v.K a k := fun k => sm_vd_vg hF hy (h.K_col k).vg
  have s5 : ∀ k, Sm fun a => y a * (v.K a k * Dt v x c k φ) := fun k =>
    sm_eq ((t5 k).mul_left (Dt v x c k φ)) fun a => by ring
  have t6 : ∀ k, Sm fun a => y a * Dt v x a k φ := fun k => by
    have hs := cx_sm h.FF (ox_vd hF hx hy) h.okb.E2_ud k φ
    refine sm_eq hs.iter' fun a => ?_
    unfold Dt cx
    rw [← (cx_sm hF hx (h.D_ud1 a) k φ).summable.tsum_mul_left]
    exact tsum_congr fun i => by unfold ox; ring
  have s6 : ∀ k, Sm fun a => y a * (v.K c k * Dt v x a k φ) := fun k => sm_eq ((t6 k).mul_left (v.K c k)) fun a => by ring
  have e := sum_zero (x := y) (s := v.supp φ) (g := fun k a => Vt v x k a c * v.D k φ + Sx v x a k * v.D1 c k φ + Sx v x c k * v.D1 a k φ +
    v.S a c k * Ex v x k φ + v.K a k * Dt v x c k φ + v.K c k * Dt v x a k φ) (fun a => h.two hx s hφ a c) fun k _ => by
      simp only [mul_add]; exact ((((s1 k).add (s2 k)).add (s3 k)).add (s4 k)).add (s5 k) |>.add (s6 k)
  rw [← e]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mul_add]
  have a2 := (s1 k).add (s2 k)
  have a3 := a2.add (s3 k)
  have a4 := a3.add (s4 k)
  have a5 := a4.add (s5 k)
  rw [a5.summable.tsum_add (s6 k).summable, a4.summable.tsum_add (s5 k).summable, a3.summable.tsum_add (s4 k).summable,
    a2.summable.tsum_add (s3 k).summable, (s1 k).summable.tsum_add (s2 k).summable]
  have z : ∑' a, y a * (v.K a k * Dt v x c k φ) = 0 := by
    have : (fun a => y a * (v.K a k * Dt v x c k φ)) = fun a => y a * v.K a k * Dt v x c k φ := funext fun i => by ring
    rw [this, (t5 k).summable.tsum_mul_right, h.mvK, h.shell_supp s' hφ hk, zero_mul]
  rw [z, add_zero, h.Vx_eq hx hy, h.E2x_eq hx hy, ← (t6 k).summable.tsum_mul_left]
  have r1 : ∑' a, y a * (Vt v x k a c * v.D k φ) = (∑' j, y j * Vt v x j c k) * v.D k φ := by
    have q : ∑' j, y j * Vt v x j c k = ∑' a, y a * Vt v x k a c := tsum_congr fun a => by rw [h.Vt_mid x k a c, h.Vt_symm x a k c]
    rw [q, ← (h.Vt_sm hx hy k c).summable.tsum_mul_right]
    exact tsum_congr fun a => by ring
  have r2 : ∑' a, y a * (Sx v x a k * v.D1 c k φ) = mv (Sx v x) y k * v.D1 c k φ := by
    unfold mv
    rw [← (t2 k).summable.tsum_mul_right]
    exact tsum_congr fun a => by rw [h.Sx_symm x a k]; ring
  have r3 : ∑' a, y a * (Sx v x c k * v.D1 a k φ) = Sx v x c k * Ex v y k φ := by
    unfold Ex cx
    rw [← (cx_sm hF hy h.okb.E_ud k φ).summable.tsum_mul_left]
    exact tsum_congr fun a => by ring
  have r4 : ∑' a, y a * (v.S a c k * Ex v x k φ) = Sx v y c k * Ex v x k φ := by
    rw [show Sx v y c k = ∑' a, y a * v.S a c k from rfl, ← (cx_sm hF hy h.okb.S_ud c k).summable.tsum_mul_right]
    exact tsum_congr fun a => by ring
  rw [r1, r2, r3, r4]
  exact congrArg _ (tsum_congr fun a => by ring)

/-! ## The exchange with the gauge labels -/

omit h in
theorem ex {β γ : Type} {w : β → ℝ} {z : γ → ℝ} (hw : IsWt w) (hz : IsWt z) {A : β → T3} {M : β → γ → T3} {φ : γ → T3} (hA : Vg w A)
    (hM : LL w z M) (hφ : Vd z φ) :
    (Sm fun ψ => φ ψ * ∑' k, A k * M k ψ) ∧ ∑' ψ, φ ψ * ∑' k, A k * M k ψ = ∑' k, A k * mv M φ k := by
  have t := trip_gld hw hz hA hM hφ
  have e : ∀ ψ, φ ψ * ∑' k, A k * M k ψ = ∑' k, A k * M k ψ * φ ψ := fun ψ => by
    rw [mul_comm, ← (t.1 ψ).summable.tsum_mul_right]
  refine ⟨sm_eq t.2.2.iter' e, ?_⟩
  exact (tsum_congr fun ψ => mul_comm _ _).trans t.assoc

end Loc

end YMFlow.M3.Proofs.Retained
