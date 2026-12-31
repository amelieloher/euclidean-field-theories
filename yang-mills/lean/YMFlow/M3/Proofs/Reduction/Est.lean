module

public import YMFlow.M3.Proofs.Reduction.Loc

/-!
# l.reduction, helper: bounds linear in the size of the lines

The sums of the first line of the functional varied, bounded linearly by the sizes `ε` of lines with
`|L(a,b)| ≤ ε w(a)^K w(b)^K` (`LB`), with constants depending only on the vertices and `K`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

/-- `A` is bounded by `ε` times powers of the weights. -/
def LB {α β : Type} (w : α → ℝ) (u : β → ℝ) (K : ℕ) (ε : ℝ) (A : α → β → Lib.Ward.T3) : Prop :=
  ∀ a b, Lib.Ward.n3 (A a b) ≤ ε * (w a ^ K * u b ^ K)

/-- **One vertex around a fixed label, with a bound linear in the size of the rest.** -/
theorem one_bd {T : Type} {W : T → ℝ} (hW : Lib.Ward.IsWt W) {V : T → Lib.Ward.T3} (x0 : Dir → ℝ) {a a' a'' : T → Dir → ℝ}
    {q : ℕ} (k : ℕ)
    (h1 : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (V t) * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t)) ^ K ≤ C)
    (hWb : ∀ t, W t ≤ ((1 + enorm4 (a t)) * (1 + enorm4 (a' t)) * (1 + enorm4 (a'' t))) ^ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ε : ℝ) (f : T → Lib.Ward.T3), 0 ≤ ε → (∀ t, Lib.Ward.n3 (f t) ≤ Lib.Ward.n3 (V t) * (ε * W t ^ k)) →
      Lib.Ward.Sm f ∧ Lib.Ward.n3 (∑' t, f t) ≤ ε * B := by
  set c := 1 + enorm4 x0
  have c1 : 1 ≤ c := Lib.Ward.wt_one x0
  have c0 : 0 ≤ c := by linarith
  obtain ⟨C, hC, hk⟩ := h1 (3 * q * (k + 6))
  have key : ∀ t, Lib.Ward.n3 (V t) * W t ^ (k + 6) ≤ c ^ (3 * q * (k + 6)) * C := by
    intro t
    have h3 := Lib.Ward.fac3 (Lib.Ward.one_le_dd x0 (a t)) (Lib.Ward.one_le_dd x0 (a' t)) (Lib.Ward.one_le_dd x0 (a'' t))
    have D1 : 1 ≤ Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)) (Lib.Ward.one_le_dd _ _)
    set D := Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t)
    have e1 : 1 + enorm4 (a t) ≤ c * D := (Lib.Ward.w_le_dd x0 (a t)).trans (mul_le_mul_of_nonneg_left h3.1 c0)
    have e2 : 1 + enorm4 (a' t) ≤ c * D := (Lib.Ward.w_le_dd x0 (a' t)).trans (mul_le_mul_of_nonneg_left h3.2.1 c0)
    have e3 : 1 + enorm4 (a'' t) ≤ c * D := (Lib.Ward.w_le_dd x0 (a'' t)).trans (mul_le_mul_of_nonneg_left h3.2.2.1 c0)
    have hW0 : 0 ≤ W t := zero_le_one.trans (hW.one_le t)
    have hcD : 0 ≤ c * D := mul_nonneg c0 (by linarith)
    have eW : W t ≤ (c * D) ^ (3 * q) := by
      refine (hWb t).trans ?_
      rw [pow_mul]
      have := Lib.Ward.wt_nn (a t); have := Lib.Ward.wt_nn (a' t); have := Lib.Ward.wt_nn (a'' t)
      refine pow_le_pow_left₀ (by positivity) ?_ q
      calc _ ≤ (c * D) * (c * D) * (c * D) :=
            mul_le_mul (mul_le_mul e1 e2 (Lib.Ward.wt_nn _) hcD) e3 (Lib.Ward.wt_nn _) (mul_nonneg hcD hcD)
        _ = (c * D) ^ 3 := by ring
    have eW' : W t ^ (k + 6) ≤ c ^ (3 * q * (k + 6)) * D ^ (3 * q * (k + 6)) := by
      rw [← mul_pow, pow_mul]
      exact pow_le_pow_left₀ hW0 eW _
    calc Lib.Ward.n3 (V t) * W t ^ (k + 6) ≤ Lib.Ward.n3 (V t) * (c ^ (3 * q * (k + 6)) * D ^ (3 * q * (k + 6))) :=
          mul_le_mul_of_nonneg_left eW' (Lib.Ward.n3_nonneg _)
      _ = c ^ (3 * q * (k + 6)) * (Lib.Ward.n3 (V t) * D ^ (3 * q * (k + 6))) := by ring
      _ ≤ c ^ (3 * q * (k + 6)) * C := mul_le_mul_of_nonneg_left (hk t) (pow_nonneg c0 _)
  refine ⟨c ^ (3 * q * (k + 6)) * C * Lib.Ward.IsWt.Z W, mul_nonneg (mul_nonneg (pow_nonneg c0 _) hC) hW.Z_nonneg,
    fun ε f hε hf => ?_⟩
  have hs := hW.sm_of (f := f) (C := ε * (c ^ (3 * q * (k + 6)) * C)) fun t => by
    have hW0 : 0 ≤ W t := zero_le_one.trans (hW.one_le t)
    calc Lib.Ward.n3 (f t) * W t ^ 6 ≤ Lib.Ward.n3 (V t) * (ε * W t ^ k) * W t ^ 6 :=
          mul_le_mul_of_nonneg_right (hf t) (pow_nonneg hW0 6)
      _ = ε * (Lib.Ward.n3 (V t) * W t ^ (k + 6)) := by ring
      _ ≤ ε * (c ^ (3 * q * (k + 6)) * C) := mul_le_mul_of_nonneg_left (key t) hε
  exact ⟨hs.1, hs.2.trans (le_of_eq (by ring))⟩

theorem LB.mono {α β : Type} {w : α → ℝ} {u : β → ℝ} {K : ℕ} {ε ε' : ℝ} {A : α → β → Lib.Ward.T3} (h : LB w u K ε A)
    (he : ε ≤ ε') (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) : LB w u K ε' A := fun a b =>
  (h a b).trans (mul_le_mul_of_nonneg_right he (mul_nonneg (pow_nonneg (hw a) K) (pow_nonneg (hu b) K)))

section Bd

variable {F Gp : Type} {v : Lib.Ward.VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ}
variable (h : Lib.Ward.Str v pF pG) (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG)
include h hF

theorem bd_W2 (i : F) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (ε : ℝ) (L : F → F → Lib.Ward.T3), 0 ≤ ε → LB v.wF v.wF K ε L →
    Lib.Ward.Sm (fun j => v.W2 i j * L j i) ∧ Lib.Ward.n3 (∑' j, v.W2 i j * L j i) ≤ ε * B := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  obtain ⟨B, hB, hb⟩ := one_bd hF (pF i) (a := pF) (a' := pF) (a'' := pF) (q := 1) (V := fun j => v.W2 i j) K
    ((Str.W2s h) i) (fun j => by
      rw [pow_one, h.wF]
      have := Lib.Ward.wt_one (pF j)
      nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 + enorm4 (pF j) by linarith)])
  refine ⟨v.wF i ^ K * B, mul_nonneg (pow_nonneg (w0 i) K) hB, fun ε L hε hL => ?_⟩
  have := hb (ε * v.wF i ^ K) _ (mul_nonneg hε (pow_nonneg (w0 i) K)) fun j => by
    refine (Lib.Ward.n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((hL j i).trans (le_of_eq (by ring))) (Lib.Ward.n3_nonneg _))
  exact ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

theorem bd_V4 (p : F) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (e1 e2 : ℝ) (L1 L2 : F → F → Lib.Ward.T3), 0 ≤ e1 → 0 ≤ e2 →
    LB v.wF v.wF K e1 L1 → LB v.wF v.wF K e2 L2 →
    Lib.Ward.Sm (fun t : Fin 3 → F => v.V4 p (t 0) (t 1) (t 2) * L1 p (t 0) * L2 (t 1) (t 2)) ∧
    Lib.Ward.n3 (∑' t : Fin 3 → F, v.V4 p (t 0) (t 1) (t 2) * L1 p (t 0) * L2 (t 1) (t 2)) ≤ e1 * e2 * B := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have hW : Lib.Ward.IsWt fun t : Fin 3 → F => v.wF (t 0) * (v.wF (t 1) * v.wF (t 2)) :=
    (hF.prod (hF.prod hF)).comp (Lib.Ward.fin3Equiv F).symm.injective
  obtain ⟨B, hB, hb⟩ := one_bd hW (pF p) (a := fun t => pF (t 0)) (a' := fun t => pF (t 1))
    (a'' := fun t => pF (t 2)) (q := 1) (V := fun t => v.V4 p (t 0) (t 1) (t 2)) K
    (fun K => let ⟨C, hC, hk⟩ := (Str.V4s h) p K; ⟨C, hC, fun t => hk _ _ _⟩) (fun t => by simp only [h.wF]; exact hWb3)
  refine ⟨v.wF p ^ K * B, mul_nonneg (pow_nonneg (w0 p) K) hB, fun e1 e2 L1 L2 h1 h2 hL1 hL2 => ?_⟩
  have := hb (e1 * e2 * v.wF p ^ K) (fun t => v.V4 p (t 0) (t 1) (t 2) * L1 p (t 0) * L2 (t 1) (t 2))
    (mul_nonneg (mul_nonneg h1 h2) (pow_nonneg (w0 p) K)) fun t => by
    refine (n3_mul3 _ _ _).trans ?_
    have a1 := hL1 p (t 0)
    have a2 := hL2 (t 1) (t 2)
    calc Lib.Ward.n3 (v.V4 p (t 0) (t 1) (t 2)) * Lib.Ward.n3 (L1 p (t 0)) * Lib.Ward.n3 (L2 (t 1) (t 2)) ≤
        Lib.Ward.n3 (v.V4 p (t 0) (t 1) (t 2)) * (e1 * (v.wF p ^ K * v.wF (t 0) ^ K)) *
          (e2 * (v.wF (t 1) ^ K * v.wF (t 2) ^ K)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a1 (Lib.Ward.n3_nonneg _)) a2 (Lib.Ward.n3_nonneg _)
            (mul_nonneg (Lib.Ward.n3_nonneg _) (mul_nonneg h1 (mul_nonneg (pow_nonneg (w0 _) K) (pow_nonneg (w0 _) K))))
      _ = _ := by rw [mul_pow, mul_pow]; ring
  exact ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

include hG in
theorem bd_D2 (p : F) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (e1 e2 : ℝ) (M : Gp → F → Lib.Ward.T3) (L : F → F → Lib.Ward.T3), 0 ≤ e1 →
    0 ≤ e2 → LB v.wG v.wF K e1 M → LB v.wF v.wF K e2 L →
    Lib.Ward.Sm (fun x : F × Gp × F => M x.2.1 x.2.2 * v.D2 p x.1 x.2.2 x.2.1 * L p x.1) ∧
    Lib.Ward.n3 (∑' x : F × Gp × F, M x.2.1 x.2.2 * v.D2 p x.1 x.2.2 x.2.1 * L p x.1) ≤ e1 * e2 * B := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  obtain ⟨B, hB, hb⟩ := one_bd (hF.prod (hG.prod hF)) (pF p) (V := fun x => v.D2 p x.1 x.2.2 x.2.1)
    (a := fun x => pF x.1) (a' := fun x => pF x.2.2) (a'' := fun x => pG x.2.1) (q := 1) K
    (fun K => let ⟨C, hC, hk⟩ := (Str.D2s h) p K; ⟨C, hC, fun t => hk _ _ _⟩)
    (fun t => by simp only [h.wF, h.wG]; exact le_of_eq (by ring))
  refine ⟨v.wF p ^ K * B, mul_nonneg (pow_nonneg (w0 p) K) hB, fun e1 e2 M L h1 h2 hM hL => ?_⟩
  have := hb (e1 * e2 * v.wF p ^ K) (fun x => M x.2.1 x.2.2 * v.D2 p x.1 x.2.2 x.2.1 * L p x.1)
    (mul_nonneg (mul_nonneg h1 h2) (pow_nonneg (w0 p) K)) fun x => by
    refine (n3_mul3 _ _ _).trans ?_
    have a1 := hM x.2.1 x.2.2
    have a2 := hL p x.1
    calc Lib.Ward.n3 (M x.2.1 x.2.2) * Lib.Ward.n3 (v.D2 p x.1 x.2.2 x.2.1) * Lib.Ward.n3 (L p x.1) ≤
        (e1 * (v.wG x.2.1 ^ K * v.wF x.2.2 ^ K)) * Lib.Ward.n3 (v.D2 p x.1 x.2.2 x.2.1) *
          (e2 * (v.wF p ^ K * v.wF x.1 ^ K)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right a1 (Lib.Ward.n3_nonneg _)) a2 (Lib.Ward.n3_nonneg _)
            (mul_nonneg (mul_nonneg h1 (mul_nonneg (pow_nonneg (g0 _) K) (pow_nonneg (w0 _) K))) (Lib.Ward.n3_nonneg _))
      _ = _ := by rw [mul_pow, mul_pow]; ring
  exact ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

end Bd

section DL

variable {N : ℕ} {v : Lib.Ward.VD (FLab N) (GLab N)} {pF : FLab N → Dir → ℝ} {pG : GLab N → Dir → ℝ}

theorem n3_cell_le {T : Type} {f : Lib.Misc.Ix N × T → Lib.Ward.T3} (hs : ∀ c, Lib.Ward.Sm fun t => f (c, t)) {X : Lib.Misc.Ix N → ℝ}
    (hb : ∀ c, Lib.Ward.n3 (∑' t, f (c, t)) ≤ X c) : Lib.Ward.Sm f ∧ Lib.Ward.n3 (∑' p, f p) ≤ ∑ c, X c := by
  have hS : Lib.Ward.Sm f := Sm.of_slices hs
  refine ⟨hS, ?_⟩
  rw [tsum_cell hS]
  exact (Lib.Ward.n3_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hb c)

theorem n3_comb (a b c d e : Lib.Ward.T3) :
    Lib.Ward.n3 ((1 / 2 : ℝ) • a + (1 / 8 : ℝ) • (b + c) - (1 / 2 : ℝ) • (d + e)) ≤ Lib.Ward.n3 a + Lib.Ward.n3 b + Lib.Ward.n3 c + Lib.Ward.n3 d + Lib.Ward.n3 e := by
  refine (Lib.Ward.n3_sub_le _ _).trans ?_
  have h1 := (Lib.Ward.n3_add_le ((1 / 2 : ℝ) • a) ((1 / 8 : ℝ) • (b + c)))
  rw [Lib.Ward.n3_smul, Lib.Ward.n3_smul] at h1
  rw [Lib.Ward.n3_smul]
  have h2 := Lib.Ward.n3_add_le b c
  have h3 := Lib.Ward.n3_add_le d e
  have := Lib.Ward.n3_nonneg a; have := Lib.Ward.n3_nonneg b; have := Lib.Ward.n3_nonneg c; have := Lib.Ward.n3_nonneg d; have := Lib.Ward.n3_nonneg e
  norm_num [abs_of_pos] at h1 ⊢
  linarith

/-- **The variation of the first line, bounded by the sizes of the lines.** -/
theorem dL_bd (h : Lib.Ward.Str v pF pG) (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ea ee eb ef : ℝ) (g E : FLab N → FLab N → Lib.Ward.T3) (n F : GLab N → FLab N → Lib.Ward.T3),
      0 ≤ ea → 0 ≤ ee → 0 ≤ eb → 0 ≤ ef → LB v.wF v.wF K ea g → LB v.wF v.wF K ee E → LB v.wG v.wF K eb n →
      LB v.wG v.wF K ef F → Lib.Ward.n3 (VI.dL v g E n F) ≤ B * (ee + ee * ea + ef * ea + eb * ee) := by
  choose B1 hB1 hb1 using fun c : Lib.Misc.Ix N => bd_W2 h hF (cellF c) K
  choose B2 hB2 hb2 using fun c : Lib.Misc.Ix N => bd_V4 h hF (cellF c) K
  choose B3 hB3 hb3 using fun c : Lib.Misc.Ix N => bd_D2 h hF hG (cellF c) K
  refine ⟨2 * (∑ c, B1 c + ∑ c, B2 c + ∑ c, B3 c), mul_nonneg zero_le_two (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun c _ => hB1 c) (Finset.sum_nonneg fun c _ => hB2 c)) (Finset.sum_nonneg fun c _ => hB3 c)),
    fun ea ee eb ef g E n F ha he hb hf hg hE hn hFl => ?_⟩
  have t1 := n3_cell_le (f := fun p : Lib.Misc.Ix N × FLab N => v.W2 (cellF p.1) p.2 * E p.2 (cellF p.1))
    (fun c => (hb1 c ee E he hE).1) (fun c => (hb1 c ee E he hE).2)
  have t2 := n3_cell_le (f := fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) *
      E (cellF p.1) (p.2 0) * g (p.2 1) (p.2 2))
    (fun c => (hb2 c ee ea E g he ha hE hg).1) (fun c => (hb2 c ee ea E g he ha hE hg).2)
  have t3 := n3_cell_le (f := fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) *
      g (cellF p.1) (p.2 0) * E (p.2 1) (p.2 2))
    (fun c => (hb2 c ea ee g E ha he hg hE).1) (fun c => (hb2 c ea ee g E ha he hg hE).2)
  have t4 := n3_cell_le (f := fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => F p.2.2.1 p.2.2.2 *
      v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * g (cellF p.1) p.2.1)
    (fun c => (hb3 c ef ea F g hf ha hFl hg).1) (fun c => (hb3 c ef ea F g hf ha hFl hg).2)
  have t5 := n3_cell_le (f := fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => n p.2.2.1 p.2.2.2 *
      v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * E (cellF p.1) p.2.1)
    (fun c => (hb3 c eb ee n E hb he hn hE).1) (fun c => (hb3 c eb ee n E hb he hn hE).2)
  have s1 : ∑ c, ee * B1 c = ee * ∑ c, B1 c := (Finset.mul_sum _ _ _).symm
  have s2 : ∑ c, ee * ea * B2 c = ee * ea * ∑ c, B2 c := (Finset.mul_sum _ _ _).symm
  have s3 : ∑ c, ea * ee * B2 c = ee * ea * ∑ c, B2 c := by rw [← Finset.mul_sum]; ring
  have s4 : ∑ c, ef * ea * B3 c = ef * ea * ∑ c, B3 c := (Finset.mul_sum _ _ _).symm
  have s5 : ∑ c, eb * ee * B3 c = eb * ee * ∑ c, B3 c := (Finset.mul_sum _ _ _).symm
  have u1 : Lib.Ward.n3 (VI.L1 v E) ≤ ee * ∑ c, B1 c := s1 ▸ t1.2
  have u2 : Lib.Ward.n3 (VI.L2 v E g) ≤ ee * ea * ∑ c, B2 c := s2 ▸ t2.2
  have u3 : Lib.Ward.n3 (VI.L2 v g E) ≤ ee * ea * ∑ c, B2 c := s3 ▸ t3.2
  have u4 : Lib.Ward.n3 (VI.L3 v F g) ≤ ef * ea * ∑ c, B3 c := s4 ▸ t4.2
  have u5 : Lib.Ward.n3 (VI.L3 v n E) ≤ eb * ee * ∑ c, B3 c := s5 ▸ t5.2
  have P1 := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hB1 c
  have P2 := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hB2 c
  have P3 := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hB3 c
  unfold VI.dL
  refine (n3_comb _ _ _ _ _).trans ?_
  have hea := mul_nonneg he ha
  have hfa := mul_nonneg hf ha
  have hbe := mul_nonneg hb he
  nlinarith [mul_nonneg he P1, mul_nonneg he P2, mul_nonneg he P3, mul_nonneg hea P1, mul_nonneg hea P2,
    mul_nonneg hea P3, mul_nonneg hfa P1, mul_nonneg hfa P2, mul_nonneg hfa P3, mul_nonneg hbe P1, mul_nonneg hbe P2,
    mul_nonneg hbe P3]

end DL

end YMFlow.M3.Proofs.Reduction
