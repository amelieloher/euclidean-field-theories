module

public import YMFlow.M3.Proofs.Reduction.Shp
public import YMFlow.M3.Proofs.Reduction.VDef

/-!
# l.reduction, helper: the sums with one vertex

The sums of the first line of the functional and the inner sums of (V) with one vertex at a fixed label: the vertex
decays faster than every power from that label (`Str`), the lines grow polynomially (`GG`); `one_sm`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

/-- A line along labels bounded by the weight `W` up to a constant: polynomially bounded by `W`. -/
theorem gg_W {T α β : Type} {w : α → ℝ} {u : β → ℝ} {L : α → β → Lib.Ward.T3} (hL : Lib.Ward.GG w u L) {W : T → ℝ}
    {x : T → α} {y : T → β} {c : ℝ} (hw0 : ∀ a, 0 ≤ w a) (hu0 : ∀ b, 0 ≤ u b)
    (hx : ∀ t, w (x t) ≤ c * W t) (hy : ∀ t, u (y t) ≤ c * W t) (hc0 : 0 ≤ c) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L (x t) (y t)) ≤ C * W t ^ K := by
  obtain ⟨K, C, hC, hk⟩ := hL
  have hc : ∀ t, 0 ≤ c * W t := fun t => (hw0 _).trans (hx t)
  refine ⟨2 * K, C * c ^ (2 * K), by positivity, fun t => (hk _ _).trans ?_⟩
  have e1 := pow_le_pow_left₀ (hw0 _) (hx t) K
  have e2 := pow_le_pow_left₀ (hu0 _) (hy t) K
  calc C * (w (x t) ^ K * u (y t) ^ K) ≤ C * ((c * W t) ^ K * (c * W t) ^ K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (pow_nonneg (hu0 _) _) (pow_nonneg (hc t) _)) hC
    _ = _ := by ring

/-- Two lines bounded by powers of `W`. -/
theorem two_W {T : Type} {W : T → ℝ} (hW1 : ∀ t, 1 ≤ W t) {L1 L2 : T → Lib.Ward.T3}
    (h1 : ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L1 t) ≤ C * W t ^ K)
    (h2 : ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L2 t) ≤ C * W t ^ K) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L1 t) * Lib.Ward.n3 (L2 t) ≤ C * W t ^ K := by
  obtain ⟨K1, C1, hC1, k1⟩ := h1
  obtain ⟨K2, C2, hC2, k2⟩ := h2
  refine ⟨K1 + K2, C1 * C2, mul_nonneg hC1 hC2, fun t => ?_⟩
  have w0 : 0 ≤ W t := zero_le_one.trans (hW1 t)
  calc Lib.Ward.n3 (L1 t) * Lib.Ward.n3 (L2 t) ≤ (C1 * W t ^ K1) * (C2 * W t ^ K2) :=
        mul_le_mul (k1 t) (k2 t) (Lib.Ward.n3_nonneg _) (by positivity)
    _ = _ := by ring

theorem le_c3 {c a b d : ℝ} (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    a ≤ c * (a * (b * d)) ∧ b ≤ c * (a * (b * d)) ∧ d ≤ c * (a * (b * d)) ∧ c ≤ c * (a * (b * d)) := by
  have hbd : 1 ≤ b * d := one_le_mul_of_one_le_of_one_le hb hd
  have habd : 1 ≤ a * (b * d) := one_le_mul_of_one_le_of_one_le ha hbd
  have h1 : a ≤ a * (b * d) := le_mul_of_one_le_right (by linarith) hbd
  have h2 : b ≤ a * (b * d) := (le_mul_of_one_le_right (by linarith) hd).trans (le_mul_of_one_le_left (by linarith) ha)
  have h3 : d ≤ a * (b * d) := (le_mul_of_one_le_left (by linarith) hb).trans (le_mul_of_one_le_left (by linarith) ha)
  have hx : ∀ x, x ≤ a * (b * d) → x ≤ c * (a * (b * d)) := fun x hx =>
    hx.trans (le_mul_of_one_le_left (by linarith) hc)
  exact ⟨hx _ h1, hx _ h2, hx _ h3, le_mul_of_one_le_right (by linarith) habd⟩

theorem le_c1 {c a : ℝ} (hc : 1 ≤ c) (ha : 1 ≤ a) : a ≤ c * a ∧ c ≤ c * a :=
  ⟨le_mul_of_one_le_left (by linarith) hc, le_mul_of_one_le_right (by linarith) ha⟩

theorem n3_mul3 (a b c : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c) ≤ Lib.Ward.n3 a * Lib.Ward.n3 b * Lib.Ward.n3 c :=
  (Lib.Ward.n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (Lib.Ward.n3_mul_le a b) (Lib.Ward.n3_nonneg c))

theorem hWb3 {x y z : ℝ} : x * (y * z) ≤ (x * y * z) ^ 1 := le_of_eq (by ring)

theorem pow3 (x : ℝ) (K : ℕ) : (x * x * x) ^ K = x ^ (3 * K) := by rw [pow_mul]; ring

/-- `one_sm` with two polynomially bounded lines. -/
theorem one_sm2 {T : Type} {W : T → ℝ} (hW : Lib.Ward.IsWt W) {f V L1 L2 : T → Lib.Ward.T3} (x0 : Dir → ℝ) {a a' a'' : T → Dir → ℝ}
    {q : ℕ} (hV : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (V t) * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t)) ^ K ≤ C)
    (hWb : ∀ t, W t ≤ ((1 + enorm4 (a t)) * (1 + enorm4 (a' t)) * (1 + enorm4 (a'' t))) ^ q)
    (h1 : ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L1 t) ≤ C * W t ^ K)
    (h2 : ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L2 t) ≤ C * W t ^ K)
    (hf : ∀ t, Lib.Ward.n3 (f t) ≤ Lib.Ward.n3 (V t) * Lib.Ward.n3 (L1 t) * Lib.Ward.n3 (L2 t)) : Lib.Ward.Sm f := by
  obtain ⟨K, C, hC, hk⟩ := two_W hW.one_le h1 h2
  refine one_sm hW x0 (k := K) hC (fun t => (hf t).trans ?_) hV hWb
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hk t) (Lib.Ward.n3_nonneg _)

variable {F Gp : Type} {v : Lib.Ward.VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ}

namespace Str

variable (h : Lib.Ward.Str v pF pG)
include h

theorem W2s (i : F) : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
    Lib.Ward.n3 (v.W2 i j) * (Lib.Ward.dd (pF i) (pF j) * Lib.Ward.dd (pF i) (pF j) * Lib.Ward.dd (pF i) (pF j)) ^ K ≤ C := fun K => by
  obtain ⟨m, hm⟩ := h.W2
  obtain ⟨C, hC, hk⟩ := hm (3 * K)
  refine ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (zero_le_one.trans (h.F1 i)) m), fun j => ?_⟩
  rw [pow3]; exact hk (i, j)

theorem V4s (i : F) : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c,
    Lib.Ward.n3 (v.V4 i a b c) * (Lib.Ward.dd (pF i) (pF a) * Lib.Ward.dd (pF i) (pF b) * Lib.Ward.dd (pF i) (pF c)) ^ K ≤ C := fun K => by
  obtain ⟨m, hm⟩ := h.V4
  obtain ⟨C, hC, hk⟩ := hm K
  exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (zero_le_one.trans (h.F1 i)) m), fun a b c => hk (i, a, b, c)⟩

theorem D2s (i : F) : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k φ,
    Lib.Ward.n3 (v.D2 i j k φ) * (Lib.Ward.dd (pF i) (pF j) * Lib.Ward.dd (pF i) (pF k) * Lib.Ward.dd (pF i) (pG φ)) ^ K ≤ C := fun K => by
  obtain ⟨m, hm⟩ := h.D2
  obtain ⟨C, hC, hk⟩ := hm K
  exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (zero_le_one.trans (h.F1 i)) m), fun j k φ => hk (i, j, k, φ)⟩

theorem D2g (φ : Gp) : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j k,
    Lib.Ward.n3 (v.D2 i j k φ) * (Lib.Ward.dd (pG φ) (pF i) * Lib.Ward.dd (pG φ) (pF j) * Lib.Ward.dd (pG φ) (pF k)) ^ K ≤ C := by
  have d0 : ∀ x y : Dir → ℝ, 0 ≤ Lib.Ward.dd x y := fun x y => zero_le_one.trans (Lib.Ward.one_le_dd x y)
  obtain ⟨m, hm⟩ := Dec.re h.D2
    (fun p => one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
      (Lib.Ward.one_le_dd _ _))
    (D' := fun p : F × F × F × Gp => Lib.Ward.dd (pG p.2.2.2) (pF p.1) * Lib.Ward.dd (pG p.2.2.2) (pF p.2.1) *
      Lib.Ward.dd (pG p.2.2.2) (pF p.2.2.1))
    (w' := fun p => v.wG p.2.2.2) (fun p => mul_nonneg (mul_nonneg (d0 _ _) (d0 _ _)) (d0 _ _)) 5
    (fun p => by
      have a1 := Lib.Ward.one_le_dd (pF p.1) (pF p.2.1)
      have a2 := Lib.Ward.one_le_dd (pF p.1) (pF p.2.2.1)
      have a3 := Lib.Ward.one_le_dd (pF p.1) (pG p.2.2.2)
      have t1 : Lib.Ward.dd (pG p.2.2.2) (pF p.2.1) ≤ Lib.Ward.dd (pF p.1) (pG p.2.2.2) * Lib.Ward.dd (pF p.1) (pF p.2.1) := by
        rw [Lib.Ward.dd_comm (pF p.1) (pG p.2.2.2)]; exact Lib.Ward.dd_tri _ _ _
      have t2 : Lib.Ward.dd (pG p.2.2.2) (pF p.2.2.1) ≤ Lib.Ward.dd (pF p.1) (pG p.2.2.2) * Lib.Ward.dd (pF p.1) (pF p.2.2.1) := by
        rw [Lib.Ward.dd_comm (pF p.1) (pG p.2.2.2)]; exact Lib.Ward.dd_tri _ _ _
      rw [Lib.Ward.dd_comm (pG p.2.2.2) (pF p.1)]
      set D := Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pF p.2.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2.2)
      have h3 := Lib.Ward.fac3 a1 a2 a3
      have D1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
      have u1 : Lib.Ward.dd (pF p.1) (pG p.2.2.2) ≤ D := h3.2.2.1
      have u2 : Lib.Ward.dd (pG p.2.2.2) (pF p.2.1) ≤ D * D := t1.trans (mul_le_mul u1 h3.1 (by linarith) (by linarith))
      have u3 : Lib.Ward.dd (pG p.2.2.2) (pF p.2.2.1) ≤ D * D := t2.trans (mul_le_mul u1 h3.2.1 (by linarith) (by linarith))
      calc _ ≤ D * (D * D) * (D * D) := mul_le_mul (mul_le_mul u1 u2 (d0 _ _) (by linarith)) u3 (d0 _ _)
            (by positivity)
        _ = D ^ 5 := by ring)
    (fun p => zero_le_one.trans (h.F1 _))
    (fun p => Lib.Ward.le_up (h.GF _ _) (zero_le_one.trans (h.G1 _)) (Lib.Ward.fac3 (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)).2.2.1)
  intro K
  obtain ⟨C, hC, hk⟩ := hm K
  exact ⟨C * v.wG φ ^ m, mul_nonneg hC (pow_nonneg (zero_le_one.trans (h.G1 φ)) m), fun i j k => hk (i, j, k, φ)⟩

end Str

variable (h : Lib.Ward.Str v pF pG) (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG)
include h hF

theorem sm_W2 {L : F → F → Lib.Ward.T3} (hL : Lib.Ward.GG v.wF v.wF L) (i : F) : Lib.Ward.Sm fun j => v.W2 i j * L j i := by
  have w1 := h.F1
  obtain ⟨K, C, hC, hl⟩ := gg_W hL (W := v.wF) (x := fun j => j) (y := fun _ => i) (c := v.wF i)
    (fun a => zero_le_one.trans (w1 a)) (fun a => zero_le_one.trans (w1 a)) (fun j => (le_c1 (w1 i) (w1 j)).1)
    (fun j => (le_c1 (w1 i) (w1 j)).2) (zero_le_one.trans (w1 i))
  refine one_sm hF (pF i) (a := pF) (a' := pF) (a'' := pF) (k := K) (q := 1) hC (fun j => ?_) ((Str.W2s h) i) (fun j => ?_)
  · exact (Lib.Ward.n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hl j) (Lib.Ward.n3_nonneg _))
  · rw [pow_one, h.wF]
    have := Lib.Ward.wt_one (pF j)
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 + enorm4 (pF j) by linarith)]

/-- `Σ Φ''''_{pabc}L₁(p,a)L₂(b,c)`. -/
theorem sm_V4 {L1 L2 : F → F → Lib.Ward.T3} (hL1 : Lib.Ward.GG v.wF v.wF L1) (hL2 : Lib.Ward.GG v.wF v.wF L2) (p : F) :
    Lib.Ward.Sm fun t : Fin 3 → F => v.V4 p (t 0) (t 1) (t 2) * L1 p (t 0) * L2 (t 1) (t 2) := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have hW : Lib.Ward.IsWt fun t : Fin 3 → F => v.wF (t 0) * (v.wF (t 1) * v.wF (t 2)) :=
    (hF.prod (hF.prod hF)).comp (Lib.Ward.fin3Equiv F).symm.injective
  have c3 := fun t : Fin 3 → F => le_c3 (w1 p) (w1 (t 0)) (w1 (t 1)) (w1 (t 2))
  refine one_sm2 hW (pF p) (a := fun t => pF (t 0)) (a' := fun t => pF (t 1)) (a'' := fun t => pF (t 2)) (q := 1)
    (fun K => let ⟨C, hC, hk⟩ := (Str.V4s h) p K; ⟨C, hC, fun t => hk _ _ _⟩) (fun t => by simp only [h.wF]; exact hWb3)
    (gg_W hL1 (x := fun _ => p) (y := fun t => t 0) w0 w0 (fun t => (c3 t).2.2.2) (fun t => (c3 t).1) (w0 p))
    (gg_W hL2 (x := fun t => t 1) (y := fun t => t 2) w0 w0 (fun t => (c3 t).2.1) (fun t => (c3 t).2.2.1) (w0 p))
    (fun t => n3_mul3 _ _ _)

/-- `Σ Φ''''_{p b a c}L₁(p,b)L₂(a,c)` (`hq1`). -/
theorem sm_V4b {L1 L2 : F → F → Lib.Ward.T3} (hL1 : Lib.Ward.GG v.wF v.wF L1) (hL2 : Lib.Ward.GG v.wF v.wF L2) (p : F) :
    Lib.Ward.Sm fun x : F × (F × F) => v.V4 p x.2.1 x.1 x.2.2 * L1 p x.2.1 * L2 x.1 x.2.2 := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have c3 := fun x : F × (F × F) => le_c3 (w1 p) (w1 x.1) (w1 x.2.1) (w1 x.2.2)
  refine one_sm2 (hF.prod (hF.prod hF)) (pF p) (a := fun x => pF x.2.1) (a' := fun x => pF x.1)
    (a'' := fun x => pF x.2.2) (q := 1)
    (fun K => let ⟨C, hC, hk⟩ := (Str.V4s h) p K; ⟨C, hC, fun t => hk _ _ _⟩)
    (fun t => by simp only [h.wF]; exact le_of_eq (by ring))
    (gg_W hL1 (x := fun _ => p) (y := fun t => t.2.1) w0 w0 (fun t => (c3 t).2.2.2) (fun t => (c3 t).2.1) (w0 p))
    (gg_W hL2 (x := fun t => t.1) (y := fun t => t.2.2) w0 w0 (fun t => (c3 t).1) (fun t => (c3 t).2.2.1) (w0 p))
    (fun t => n3_mul3 _ _ _)

/-- `Σ Φ''''_{a b q c}L₁(a,b)L₂(q,c)` (`hq2`), by the symmetry `Φ''''_{ijab} = Φ''''_{abij}`. -/
theorem sm_V4c (hsw : ∀ i j a b, v.V4 i j a b = v.V4 a b i j) {L1 L2 : F → F → Lib.Ward.T3} (hL1 : Lib.Ward.GG v.wF v.wF L1)
    (hL2 : Lib.Ward.GG v.wF v.wF L2) (q : F) :
    Lib.Ward.Sm fun x : F × (F × F) => v.V4 x.1 x.2.1 q x.2.2 * L1 x.1 x.2.1 * L2 q x.2.2 := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have c3 := fun x : F × (F × F) => le_c3 (w1 q) (w1 x.1) (w1 x.2.1) (w1 x.2.2)
  refine one_sm2 (hF.prod (hF.prod hF)) (pF q) (V := fun x => v.V4 q x.2.2 x.1 x.2.1) (a := fun x => pF x.2.2)
    (a' := fun x => pF x.1) (a'' := fun x => pF x.2.1) (q := 1)
    (fun K => let ⟨C, hC, hk⟩ := (Str.V4s h) q K; ⟨C, hC, fun t => hk _ _ _⟩)
    (fun t => by simp only [h.wF]; exact le_of_eq (by ring))
    (gg_W hL1 (x := fun t => t.1) (y := fun t => t.2.1) w0 w0 (fun t => (c3 t).1) (fun t => (c3 t).2.1) (w0 q))
    (gg_W hL2 (x := fun _ => q) (y := fun t => t.2.2) w0 w0 (fun t => (c3 t).2.2.2) (fun t => (c3 t).2.2.1) (w0 q))
    (fun t => by rw [hsw]; exact n3_mul3 _ _ _)

include hG in
/-- `Σ M(φ,c)𝒟_{p b c φ}L(p,b)` (`hd1`). -/
theorem sm_D2a {M : Gp → F → Lib.Ward.T3} {L : F → F → Lib.Ward.T3} (hM : Lib.Ward.GG v.wG v.wF M) (hL : Lib.Ward.GG v.wF v.wF L) (p : F) :
    Lib.Ward.Sm fun x : Gp × (F × F) => M x.1 x.2.2 * v.D2 p x.2.1 x.2.2 x.1 * L p x.2.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have c3 := fun x : Gp × (F × F) => le_c3 (w1 p) (g1 x.1) (w1 x.2.1) (w1 x.2.2)
  refine one_sm2 (hG.prod (hF.prod hF)) (pF p) (V := fun x => v.D2 p x.2.1 x.2.2 x.1) (a := fun x => pF x.2.1)
    (a' := fun x => pF x.2.2) (a'' := fun x => pG x.1) (q := 1)
    (fun K => let ⟨C, hC, hk⟩ := (Str.D2s h) p K; ⟨C, hC, fun t => hk _ _ _⟩)
    (fun t => by simp only [h.wF, h.wG]; exact le_of_eq (by ring))
    (gg_W hM (x := fun t => t.1) (y := fun t => t.2.2) g0 w0 (fun t => (c3 t).1) (fun t => (c3 t).2.2.1) (w0 p))
    (gg_W hL (x := fun _ => p) (y := fun t => t.2.1) w0 w0 (fun t => (c3 t).2.2.2) (fun t => (c3 t).2.1) (w0 p))
    (fun t => (n3_mul3 _ _ _).trans (le_of_eq (by ring)))

/-- `Σ M(q,c)𝒟_{a b c q}L(a,b)` (`hd2`). -/
theorem sm_D2b {M : Gp → F → Lib.Ward.T3} {L : F → F → Lib.Ward.T3} (hM : Lib.Ward.GG v.wG v.wF M) (hL : Lib.Ward.GG v.wF v.wF L) (q : Gp) :
    Lib.Ward.Sm fun x : F × (F × F) => M q x.2.2 * v.D2 x.1 x.2.1 x.2.2 q * L x.1 x.2.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have c3 := fun x : F × (F × F) => le_c3 (g1 q) (w1 x.1) (w1 x.2.1) (w1 x.2.2)
  refine one_sm2 (hF.prod (hF.prod hF)) (pG q) (V := fun x => v.D2 x.1 x.2.1 x.2.2 q) (a := fun x => pF x.1)
    (a' := fun x => pF x.2.1) (a'' := fun x => pF x.2.2) (q := 1)
    (fun K => let ⟨C, hC, hk⟩ := (Str.D2g h) q K; ⟨C, hC, fun t => hk _ _ _⟩)
    (fun t => by simp only [h.wF]; exact le_of_eq (by ring))
    (gg_W hM (x := fun _ => q) (y := fun t => t.2.2) g0 w0 (fun t => (c3 t).2.2.2) (fun t => (c3 t).2.2.1) (g0 q))
    (gg_W hL (x := fun t => t.1) (y := fun t => t.2.1) w0 w0 (fun t => (c3 t).1) (fun t => (c3 t).2.1) (g0 q))
    (fun t => (n3_mul3 _ _ _).trans (le_of_eq (by ring)))

include hG in
/-- `Σ M(φ,c)𝒟_{p b c φ}L(p,b)`, labels `(b,φ,c)` (`hd3`, the first line). -/
theorem sm_D2c {M : Gp → F → Lib.Ward.T3} {L : F → F → Lib.Ward.T3} (hM : Lib.Ward.GG v.wG v.wF M) (hL : Lib.Ward.GG v.wF v.wF L) (p : F) :
    Lib.Ward.Sm fun x : F × Gp × F => M x.2.1 x.2.2 * v.D2 p x.1 x.2.2 x.2.1 * L p x.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have c3 := fun x : F × Gp × F => le_c3 (w1 p) (w1 x.1) (g1 x.2.1) (w1 x.2.2)
  refine one_sm2 (hF.prod (hG.prod hF)) (pF p) (V := fun x => v.D2 p x.1 x.2.2 x.2.1) (a := fun x => pF x.1)
    (a' := fun x => pF x.2.2) (a'' := fun x => pG x.2.1) (q := 1)
    (fun K => let ⟨C, hC, hk⟩ := (Str.D2s h) p K; ⟨C, hC, fun t => hk _ _ _⟩)
    (fun t => by simp only [h.wF, h.wG]; exact le_of_eq (by ring))
    (gg_W hM (x := fun t => t.2.1) (y := fun t => t.2.2) g0 w0 (fun t => (c3 t).2.1) (fun t => (c3 t).2.2.1) (w0 p))
    (gg_W hL (x := fun _ => p) (y := fun t => t.1) w0 w0 (fun t => (c3 t).2.2.2) (fun t => (c3 t).1) (w0 p))
    (fun t => (n3_mul3 _ _ _).trans (le_of_eq (by ring)))

end YMFlow.M3.Proofs.Reduction
