module

public import YMFlow.Lib.Ward.Ward04

/-!
# x.retained, stage B1: contraction with decaying vectors

`cx x X = Σ_i x_i X_i` for a vector `x` which decays faster than every power and a family `X_i` of decaying matrices with constants polynomial in
`i` (`UD`); `mv A y = Ay`; `pr x y = Σ x_i y_i`. The contraction commutes with the products on both sides.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward

variable {ι α β γ : Type} {ω : ι → ℝ} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

/-- The contraction of the first label. -/
def cx (x : ι → T3) (X : ι → α → β → T3) : α → β → T3 := fun a b => ∑' i, x i * X i a b

/-- A matrix applied to a vector. -/
def mv (A : α → β → T3) (y : β → T3) : α → T3 := fun a => ∑' b, A a b * y b

/-- The pairing of two vectors. -/
def pr (x y : α → T3) : T3 := ∑' a, x a * y a

theorem pr_comm (x y : α → T3) : pr x y = pr y x := tsum_congr fun _ => mul_comm _ _

/-- The weighted bound of `x_i X_i(a,b)`. -/
theorem cx_bound (hω : IsWt ω) {x : ι → T3} (hx : Vd ω x) {X : ι → α → β → T3} (hX : UD ω w v X) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a b, n3 (x i * X i a b) * (w a ^ K * v b ^ K) * ω i ^ 6 ≤ C := by
  obtain ⟨m, C, hC, h1⟩ := hX K
  obtain ⟨C', hC', h2⟩ := hx (m + 6)
  refine ⟨C' * C, mul_nonneg hC' hC, fun i a b => ?_⟩
  have p6 := (hω.pow_pos i 6).le
  rcases le_total 0 (w a ^ K * v b ^ K) with hp | hp
  · calc _ ≤ n3 (x i) * n3 (X i a b) * (w a ^ K * v b ^ K) * ω i ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (n3_mul_le _ _) hp) p6
      _ = n3 (x i) * ω i ^ 6 * (n3 (X i a b) * (w a ^ K * v b ^ K)) := by ring
      _ ≤ n3 (x i) * ω i ^ 6 * (C * ω i ^ m) := mul_le_mul_of_nonneg_left (h1 i a b) (mul_nonneg (n3_nonneg _) p6)
      _ = n3 (x i) * ω i ^ (m + 6) * C := by ring
      _ ≤ C' * C := mul_le_mul_of_nonneg_right (h2 i) hC
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (n3_nonneg _) hp) p6).trans (mul_nonneg hC' hC)

theorem cx_sm (hω : IsWt ω) {x : ι → T3} (hx : Vd ω x) {X : ι → α → β → T3} (hX : UD ω w v X) (a : α) (b : β) :
    Sm fun i => x i * X i a b := by
  obtain ⟨C, -, h⟩ := cx_bound hω hx hX 0
  refine (hω.sm_of (C := C) fun i => ?_).1
  have := h i a b
  rwa [pow_zero, pow_zero, one_mul, mul_one] at this

/-- **The contraction decays.** -/
theorem cx_dd (hω : IsWt ω) (hw : IsWt w) (hv : IsWt v) {x : ι → T3} (hx : Vd ω x) {X : ι → α → β → T3} (hX : UD ω w v X) :
    DD w v (cx x X) := fun K => by
  obtain ⟨C, hC, h⟩ := cx_bound hω hx hX K
  refine ⟨C * IsWt.Z ω, mul_nonneg hC hω.Z_nonneg, fun a b => ?_⟩
  have hp := mul_pos (hw.pow_pos a K) (hv.pow_pos b K)
  rw [← le_div_iff₀ hp]
  refine ((hω.sm_of (C := C / (w a ^ K * v b ^ K)) fun i => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ hp]
  calc _ = n3 (x i * X i a b) * (w a ^ K * v b ^ K) * ω i ^ 6 := by ring
    _ ≤ C := h i a b

/-- The triple sums `Σ x_i p_a X_i(a,b)` converge. -/
theorem cx_sm_left (hω : IsWt ω) (hw : IsWt w) (hv : IsWt v) {x : ι → T3} (hx : Vd ω x) {X : ι → α → β → T3} (hX : UD ω w v X)
    {p : α → T3} (hp : Vg w p) (b : β) : Sm fun q : ι × α => x q.1 * (p q.2 * X q.1 q.2 b) := by
  obtain ⟨K, C, hC, h1⟩ := hp
  obtain ⟨C', hC', h2⟩ := cx_bound hω hx hX (K + 6)
  refine ((hω.prod hw).sm_of (C := C * C') fun q => ?_).1
  obtain ⟨i, a⟩ := q
  have p6 := ((hω.prod hw).pow_pos (i, a) 6).le
  have hb := hv.one_le_pow b (K + 6)
  have ha := hw.pow_pos a (K + 6)
  have e : x i * (p a * X i a b) = p a * (x i * X i a b) := by ring
  calc n3 (x i * (p a * X i a b)) * (ω i * w a) ^ 6 ≤ n3 (p a) * n3 (x i * X i a b) * (ω i * w a) ^ 6 := by
        rw [e]; exact mul_le_mul_of_nonneg_right (n3_mul_le _ _) p6
    _ ≤ C * w a ^ K * n3 (x i * X i a b) * (ω i * w a) ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a) (n3_nonneg _)) p6
    _ = C * (n3 (x i * X i a b) * (w a ^ (K + 6) * 1) * ω i ^ 6) := by ring
    _ ≤ C * (n3 (x i * X i a b) * (w a ^ (K + 6) * v b ^ (K + 6)) * ω i ^ 6) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb ha.le) (n3_nonneg _)) (hω.pow_pos i 6).le) hC
    _ ≤ C * C' := mul_le_mul_of_nonneg_left (h2 i a b) hC

theorem UD.tp {X : ι → α → β → T3} (hX : UD ω w v X) : UD ω v w fun i => tp (X i) := fun K => by
  obtain ⟨m, C, hC, h⟩ := hX K
  exact ⟨m, C, hC, fun i b a => by rw [mul_comm (v b ^ K)]; exact h i a b⟩

/-- `P(Σ x_i X_i) = Σ x_i (P X_i)`. -/
theorem mm_cx (hω : IsWt ω) (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {x : ι → T3} (hx : Vd ω x) {X : ι → α → β → T3}
    (hX : UD ω w v X) {P : γ → α → T3} (hP : GG z w P) : mm P (cx x X) = cx x fun i => mm P (X i) := by
  funext c b
  have h := cx_sm_left hω hw hv hx hX (hP.row hz c) b
  have e1 : ∀ a, P c a * cx x X a b = ∑' i, x i * (P c a * X i a b) := fun a => by
    unfold cx
    rw [← (cx_sm hω hx hX a b).summable.tsum_mul_left]
    exact tsum_congr fun i => by ring
  have e2 : ∀ i, x i * mm P (X i) c b = ∑' a, x i * (P c a * X i a b) := fun i => by
    have s : Sm fun a => P c a * X i a b := sm_vg_vd hw (hP.row hz c) ((hX.dd hω i).col hv b)
    unfold mm
    rw [← s.summable.tsum_mul_left]
  show ∑' a, P c a * cx x X a b = ∑' i, x i * mm P (X i) c b
  rw [tsum_congr e1, tsum_congr e2]
  exact (h.tsum_comm (f := fun q : ι × α => x q.1 * (P c q.2 * X q.1 q.2 b))).symm

/-- `(Σ x_i X_i)P = Σ x_i (X_i P)`. -/
theorem cx_mm (hω : IsWt ω) (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {x : ι → T3} (hx : Vd ω x) {X : ι → α → β → T3}
    (hX : UD ω w v X) {P : β → γ → T3} (hP : GG v z P) : mm (cx x X) P = cx x fun i => mm (X i) P := by
  have h := congrArg tp (mm_cx hω hv hw hz hx (UD.tp hX) hP.tp)
  have e : (fun i => mm (X i) P) = fun i => tp (mm (tp P) (tp (X i))) := funext fun i => (tp_mm (tp P) (tp (X i))).symm
  rw [e]
  exact (tp_mm (tp P) (cx x fun i => tp (X i))).symm.trans h

/-! ## Vectors -/

theorem mv_mm (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3} {y : γ → T3} (hA : LL w v A) (hB : LL v z B)
    (hy : Vg z y) : mv (mm A B) y = mv A (mv B y) := by
  funext a
  exact (trip_dlg hv hz (hA.row hw a) hB.1 hy).assoc

theorem pr_mv (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} {x : α → T3} {y : β → T3} (hx : Vd w x) (hA : GG w v A) (hy : Vd v y) :
    pr x (mv A y) = pr (mv (tp A) x) y := by
  have h := (trip_dgd hw hv hx hA hy).assoc
  unfold pr mv
  rw [← h]
  refine tsum_congr fun b => ?_
  congr 1
  exact tsum_congr fun a => mul_comm _ _

/-- A local matrix maps decaying vectors to decaying vectors. -/
theorem mv_vd (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} {y : β → T3} (hA : LL w v A) (hy : Vd v y) : Vd w (mv A y) := by
  intro K
  obtain ⟨m, C, hC, h1⟩ := hA.2 K
  obtain ⟨C', hC', h2⟩ := hy (m + 6)
  refine ⟨C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a => ?_⟩
  have ha := hw.pow_pos a K
  rw [← le_div_iff₀ ha]
  refine ((hv.sm_of (C := C * C' / w a ^ K) fun b => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ ha]
  have p6 := (hv.pow_pos b 6).le
  have q := mul_nonneg (n3_nonneg (y b)) p6
  calc n3 (A a b * y b) * v b ^ 6 * w a ^ K ≤ n3 (A a b) * n3 (y b) * v b ^ 6 * w a ^ K :=
        mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) ha.le
    _ = n3 (A a b) * w a ^ K * (n3 (y b) * v b ^ 6) := by ring
    _ ≤ C * v b ^ m * (n3 (y b) * v b ^ 6) := mul_le_mul_of_nonneg_right (h1 b a) q
    _ = C * (n3 (y b) * v b ^ (m + 6)) := by ring
    _ ≤ C * C' := mul_le_mul_of_nonneg_left (h2 b) hC

theorem Vd.add (hw : IsWt w) {x y : α → T3} (hx : Vd w x) (hy : Vd w y) : Vd w fun a => x a + y a := fun K => by
  obtain ⟨C, hC, h⟩ := hx K
  obtain ⟨C', hC', h'⟩ := hy K
  refine ⟨C + C', add_nonneg hC hC', fun a => ?_⟩
  calc _ ≤ (n3 (x a) + n3 (y a)) * w a ^ K := mul_le_mul_of_nonneg_right (n3_add_le _ _) (hw.pow_pos a K).le
    _ ≤ C + C' := by rw [add_mul]; exact add_le_add (h a) (h' a)

theorem Vd.neg {x : α → T3} (hx : Vd w x) : Vd w fun a => -x a := fun K => by
  obtain ⟨C, hC, h⟩ := hx K
  exact ⟨C, hC, fun a => by rw [n3_neg]; exact h a⟩

theorem mv_add (hv : IsWt v) {A : α → β → T3} (hA : ∀ a, Vg v (A a)) {x y : β → T3} (hx : Vd v x) (hy : Vd v y) :
    mv A (fun b => x b + y b) = fun a => mv A x a + mv A y a := by
  funext a; unfold mv
  simp only [mul_add]
  exact (sm_vg_vd hv (hA a) hx).summable.tsum_add (sm_vg_vd hv (hA a) hy).summable

theorem cx_add (hω : IsWt ω) {x y : ι → T3} (hx : Vd ω x) (hy : Vd ω y) {X : ι → α → β → T3} (hX : UD ω w v X) :
    cx (fun i => x i + y i) X = fun a b => cx x X a b + cx y X a b := by
  funext a b; unfold cx
  simp only [add_mul]
  exact (cx_sm hω hx hX a b).summable.tsum_add (cx_sm hω hy hX a b).summable

end YMFlow.M3.Proofs.Retained
