module

public import YMFlow.M3.Proofs.Retained.Ctr

/-!
# x.retained, stage B2: the vertices contracted with decaying vectors, on shell

For a bundle `v` of vertices: `Sx`, `Ex` (one slot of `Φ'''`, `𝒟_i` filled), `Vx`, `E2x` (two slots of `Φ⁗`, `𝒟_{ij}`). `Loc v f int`: the fine
labels are the image of `f`, the internal gauge labels are those with `int`. A vector is on shell if `𝒦x = 0` at the fine labels. The identities
S2, S3 of the bundle, contracted (`shell1`, `shell2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward

variable {F Gp Ff : Type}

/-- The product of two vectors. -/
def ox {α β : Type} (x : α → T3) (y : β → T3) : α × β → T3 := fun p => x p.1 * y p.2

theorem ox_vd {α β : Type} {w : α → ℝ} {v : β → ℝ} (hw : IsWt w) {x : α → T3} {y : β → T3} (hx : Vd w x) (hy : Vd v y) :
    Vd (fun p : α × β => w p.1 * v p.2) (ox x y) := fun K => by
  obtain ⟨C, hC, h⟩ := hx K
  obtain ⟨C', hC', h'⟩ := hy K
  refine ⟨C * C', mul_nonneg hC hC', fun p => ?_⟩
  have e := n3_mul_le (x p.1) (y p.2)
  have a := (hw.pow_pos p.1 K).le
  have b : 0 ≤ n3 (y p.2) := n3_nonneg _
  rcases le_total 0 (v p.2 ^ K) with c | c
  · calc n3 (x p.1 * y p.2) * (w p.1 * v p.2) ^ K ≤ n3 (x p.1) * n3 (y p.2) * (w p.1 * v p.2) ^ K := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right e (mul_nonneg a c)
      _ = n3 (x p.1) * w p.1 ^ K * (n3 (y p.2) * v p.2 ^ K) := by ring
      _ ≤ C * C' := mul_le_mul (h _) (h' _) (mul_nonneg b c) hC
  · rw [mul_pow, ← mul_assoc]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (n3_nonneg _) a) c).trans (mul_nonneg hC hC')

theorem cx_ox {ι κ α β : Type} {ω : ι → ℝ} {ω' : κ → ℝ} {w : α → ℝ} {u : β → ℝ} (hω : IsWt ω) (hω' : IsWt ω') {x : ι → T3}
    {y : κ → T3} (hx : Vd ω x) (hy : Vd ω' y) {Z : ι → κ → α → β → T3} (hZ : UD (fun p : ι × κ => ω p.1 * ω' p.2) w u fun p => Z p.1 p.2)
    (hZ' : ∀ j, UD ω w u fun i => Z i j) (a : α) (b : β) :
    cx (ox x y) (fun p => Z p.1 p.2) a b = ∑' j, y j * cx x (fun i => Z i j) a b := by
  have hs := cx_sm (hω.prod hω') (ox_vd hω hx hy) hZ a b
  have e1 : cx (ox x y) (fun p => Z p.1 p.2) a b = ∑' i, ∑' j, ox x y (i, j) * Z i j a b := hs.tsum_prod
  rw [e1, hs.tsum_comm]
  refine tsum_congr fun j => ?_
  unfold cx
  rw [← (cx_sm hω hx (hZ' j) a b).summable.tsum_mul_left]
  exact tsum_congr fun i => by unfold ox; ring

namespace VX

variable (v : VD F Gp)

/-- `Φ'''(x,·,·)`. -/
def Sx (x : F → T3) : F → F → T3 := cx x v.S

/-- `𝒟_x`. -/
def Ex (x : F → T3) : F → Gp → T3 := cx x v.D1

/-- `Φ⁗(x,y,·,·)`. -/
def Vx (x y : F → T3) : F → F → T3 := cx (ox x y) fun p => v.V4 p.1 p.2

/-- `𝒟_{xy}`. -/
def E2x (x y : F → T3) : F → Gp → T3 := cx (ox x y) fun p => v.D2 p.1 p.2

/-- `Φ⁗(x,k,·,·)`. -/
def Vt (x : F → T3) (k : F) : F → F → T3 := cx x fun i => v.V4 i k

/-- `𝒟_{xb}`. -/
def Dt (x : F → T3) (b : F) : F → Gp → T3 := cx x fun i => v.D2 i b

end VX

open VX

theorem sm_eq {ι : Type} {f g : ι → T3} (h : Sm f) (e : ∀ i, g i = f i) : Sm g := by rw [funext e]; exact h

/-- Fine labels and internal gauge labels of a bundle, with the bounds and symmetries used here beyond `Ok`, `Okb`. -/
structure Loc (v : VD F Gp) (f : Ff → F) (int : Gp → Prop) : Prop where
  ok : v.Ok
  okb : v.Okb
  inj : Function.Injective f
  fine : ∀ φ, int φ → ∀ k ∈ v.supp φ, ∃ g, f g = k
  Bi_ud : UD (fun p : F × Gp => v.wF p.1 * v.wG p.2) v.wF v.wF fun p => v.Bi p.1 p.2
  C_ud : UD v.wG v.wG v.wG v.CC
  C_int : ∀ φ ω ψ, int φ → (¬ int ω ∨ ¬ int ψ) → v.CC φ ω ψ = 0
  V_mid : ∀ i j a b, v.V4 i j a b = v.V4 i a j b
  W1_zero : ∀ k, v.W1 k = 0

namespace Loc

variable {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} (h : Loc v f int)

include h

theorem FF : IsWt fun p : F × F => v.wF p.1 * v.wF p.2 := h.ok.hF.prod h.ok.hF

theorem S_dd {x : F → T3} (hx : Vd v.wF x) : DD v.wF v.wF (Sx v x) := cx_dd h.ok.hF h.ok.hF h.ok.hF hx h.okb.S_ud

theorem E_dd {x : F → T3} (hx : Vd v.wF x) : DD v.wF v.wG (Ex v x) := cx_dd h.ok.hF h.ok.hF h.ok.hG hx h.okb.E_ud

theorem V_dd {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) : DD v.wF v.wF (Vx v x y) :=
  cx_dd h.FF h.ok.hF h.ok.hF (ox_vd h.ok.hF hx hy) h.okb.V_ud

theorem E2_dd {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) : DD v.wF v.wG (E2x v x y) :=
  cx_dd h.FF h.ok.hF h.ok.hG (ox_vd h.ok.hF hx hy) h.okb.E2_ud

omit h in
/-- A contraction of finite sums which vanish. -/
theorem sum_zero {ι κ : Type} {s : Finset κ} {x : ι → T3} {g : κ → ι → T3} (h0 : ∀ i, ∑ k ∈ s, g k i = 0)
    (hs : ∀ k ∈ s, Sm fun i => x i * g k i) : ∑ k ∈ s, ∑' i, x i * g k i = 0 := by
  rw [← Summable.tsum_finsetSum fun k hk => (hs k hk).summable]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [← Finset.mul_sum, h0, mul_zero]

theorem K_col (k : F) : Vd v.wF fun i => v.K i k := h.ok.K_ll.col h.ok.hF k

theorem mvK {x : F → T3} (k : F) : ∑' i, x i * v.K i k = mv v.K x k :=
  tsum_congr fun i => by rw [h.ok.K_symm i k, mul_comm]

/-- **S2 contracted in one slot.** -/
theorem one {x : F → T3} (hx : Vd v.wF x) (c : F) (φ : Gp) :
    ∑ k ∈ v.supp φ, (Sx v x c k * v.D k φ + v.K c k * Ex v x k φ + mv v.K x k * v.D1 c k φ) = 0 := by
  have s1 : ∀ k, Sm fun i => x i * (v.S i c k * v.D k φ) := fun k =>
    sm_eq ((cx_sm h.ok.hF hx h.okb.S_ud c k).mul_left (v.D k φ)) fun i => by ring
  have s2 : ∀ k, Sm fun i => x i * (v.D1 i k φ * v.K k c) := fun k =>
    sm_eq ((cx_sm h.ok.hF hx h.okb.E_ud k φ).mul_left (v.K k c)) fun i => by ring
  have s3 : ∀ k, Sm fun i => x i * (v.K i k * v.D1 c k φ) := fun k =>
    sm_eq ((sm_vd_vg h.ok.hF hx (h.K_col k).vg).mul_left (v.D1 c k φ)) fun i => by ring
  have e := sum_zero (x := x) (s := v.supp φ) (g := fun k i => v.S i c k * v.D k φ + v.D1 i k φ * v.K k c + v.K i k * v.D1 c k φ)
    (fun i => h.ok.S2 φ i c) fun k _ => by
      simp only [mul_add]; exact ((s1 k).add (s2 k)).add (s3 k)
  rw [← e]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_add]
  rw [((s1 k).add (s2 k)).summable.tsum_add (s3 k).summable, (s1 k).summable.tsum_add (s2 k).summable, ← h.mvK k]
  unfold Sx Ex cx
  rw [← (cx_sm h.ok.hF hx h.okb.S_ud c k).summable.tsum_mul_right, ← (cx_sm h.ok.hF hx h.okb.E_ud k φ).summable.tsum_mul_left,
    ← (sm_vd_vg h.ok.hF hx (h.K_col k).vg).summable.tsum_mul_right]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (tsum_congr fun i => by ring) (tsum_congr fun i => ?_)) (tsum_congr fun i => by ring)
  rw [h.ok.K_symm c k]; ring

/-- A family in two labels, one of them fixed. -/
theorem V_ud1 (k : F) : UD v.wF v.wF v.wF fun i => v.V4 i k := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h.okb.V_ud K
  refine ⟨m, C * v.wF k ^ m, mul_nonneg hC (h.ok.hF.pow_pos k m).le, fun i a b => (h1 (i, k) a b).trans (le_of_eq ?_)⟩
  rw [mul_pow]; ring

theorem D_ud1 (b : F) : UD v.wF v.wF v.wG fun i => v.D2 i b := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h.okb.E2_ud K
  refine ⟨m, C * v.wF b ^ m, mul_nonneg hC (h.ok.hF.pow_pos b m).le, fun i k φ => (h1 (i, b) k φ).trans (le_of_eq ?_)⟩
  rw [mul_pow]; ring

theorem Dt_dd {x : F → T3} (hx : Vd v.wF x) (b : F) : DD v.wF v.wG (Dt v x b) :=
  cx_dd h.ok.hF h.ok.hF h.ok.hG hx (h.D_ud1 b)

/-- The two-slot vertex as an iterated sum. -/
theorem Vx_eq {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (a b : F) :
    Vx v x y a b = ∑' j, y j * Vt v x j a b :=
  cx_ox h.ok.hF h.ok.hF hx hy h.okb.V_ud (fun j => h.V_ud1 j) a b

theorem E2x_eq {x y : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (k : F) (φ : Gp) :
    E2x v x y k φ = ∑' b, y b * Dt v x b k φ :=
  cx_ox h.ok.hF h.ok.hF hx hy h.okb.E2_ud (fun j => h.D_ud1 j) k φ

end Loc

end YMFlow.M3.Proofs.Retained
