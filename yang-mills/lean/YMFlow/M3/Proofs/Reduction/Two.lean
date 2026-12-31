module

public import YMFlow.M3.Proofs.Reduction.Loc

/-!
# l.reduction, helper: the sums with two vertices

The cubic and ghost graphs with one line decaying faster than every power (`DecL`) and the other lines of polynomial
growth, around a fixed label: the engines of `Shp` with the polynomial lines bounded by the weights.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

theorem DecL.flip {α β : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {L : α → β → Lib.Ward.T3} (h : Lib.Ward.DecL pa pb L) :
    Lib.Ward.DecL pb pa fun b a => L a b := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun K => ?_⟩
  obtain ⟨C, hC, hk⟩ := hm (K + m)
  refine ⟨C, hC, fun b a => ?_⟩
  have d1 := Lib.Ward.one_le_dd (pa a) (pb b)
  have hdm : 0 < Lib.Ward.dd (pa a) (pb b) ^ m := by positivity
  refine le_of_mul_le_mul_right ?_ hdm
  rw [Lib.Ward.dd_comm (pb b) (pa a)]
  calc Lib.Ward.n3 (L a b) * Lib.Ward.dd (pa a) (pb b) ^ K * Lib.Ward.dd (pa a) (pb b) ^ m = Lib.Ward.n3 (L a b) * Lib.Ward.dd (pa a) (pb b) ^ (K + m) := by ring
    _ ≤ C * (1 + enorm4 (pa a)) ^ m := hk a b
    _ ≤ C * ((1 + enorm4 (pb b)) * Lib.Ward.dd (pa a) (pb b)) ^ m := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lib.Ward.wt_nn _) ?_ m) hC
        rw [Lib.Ward.dd_comm]; exact Lib.Ward.w_le_dd _ _
    _ = _ := by rw [mul_pow]; ring

theorem fac5 {c a b d e f : ℝ} (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) :
    let P := c * (a * (b * (d * (e * f))))
    a ≤ P ∧ b ≤ P ∧ d ≤ P ∧ e ≤ P ∧ f ≤ P ∧ c ≤ P := by
  intro P
  have ef : 1 ≤ e * f := one_le_mul_of_one_le_of_one_le he hf
  have def' : 1 ≤ d * (e * f) := one_le_mul_of_one_le_of_one_le hd ef
  have bdef : 1 ≤ b * (d * (e * f)) := one_le_mul_of_one_le_of_one_le hb def'
  have abdef : 1 ≤ a * (b * (d * (e * f))) := one_le_mul_of_one_le_of_one_le ha bdef
  have up : ∀ x y : ℝ, 0 ≤ x → 1 ≤ y → x ≤ x * y := fun x y hx hy => le_mul_of_one_le_right hx hy
  have upl : ∀ x y : ℝ, 0 ≤ x → 1 ≤ y → x ≤ y * x := fun x y hx hy => le_mul_of_one_le_left hx hy
  have c0 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_, up c _ (by linarith) abdef⟩
  · exact (up a _ (by linarith) bdef).trans (upl _ c (by positivity) hc)
  · exact ((up b _ (by linarith) def').trans (upl _ a (by positivity) ha)).trans (upl _ c (by positivity) hc)
  · exact (((up d _ (by linarith) ef).trans (upl _ b (by positivity) hb)).trans (upl _ a (by positivity) ha)).trans
      (upl _ c (by positivity) hc)
  · exact ((((up e _ (by linarith) hf).trans (upl _ d (by positivity) hd)).trans (upl _ b (by positivity) hb)).trans
      (upl _ a (by positivity) ha)).trans (upl _ c (by positivity) hc)
  · exact ((((upl f e (by linarith) he).trans (upl _ d (by positivity) hd)).trans (upl _ b (by positivity) hb)).trans
      (upl _ a (by positivity) ha)).trans (upl _ c (by positivity) hc)

theorem n3_five (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 a * Lib.Ward.n3 c * Lib.Ward.n3 b * (Lib.Ward.n3 d * Lib.Ward.n3 e) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))

theorem n3_5b (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 a * Lib.Ward.n3 d * Lib.Ward.n3 b * (Lib.Ward.n3 c * Lib.Ward.n3 e) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))
theorem n3_5c (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 a * Lib.Ward.n3 e * Lib.Ward.n3 b * (Lib.Ward.n3 c * Lib.Ward.n3 d) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))
theorem n3_5gA (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 b * Lib.Ward.n3 e * Lib.Ward.n3 d * (Lib.Ward.n3 a * Lib.Ward.n3 c) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))
theorem n3_5gB (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 b * Lib.Ward.n3 a * Lib.Ward.n3 d * (Lib.Ward.n3 c * Lib.Ward.n3 e) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))
theorem n3_5gC (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 b * Lib.Ward.n3 c * Lib.Ward.n3 d * (Lib.Ward.n3 a * Lib.Ward.n3 e) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))

theorem n3_5g2 (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 d * Lib.Ward.n3 a * Lib.Ward.n3 b * (Lib.Ward.n3 c * Lib.Ward.n3 e) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))
theorem n3_5g4 (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 b * Lib.Ward.n3 c * Lib.Ward.n3 d * (Lib.Ward.n3 a * Lib.Ward.n3 e) :=
  (Lib.Ward.n3_mul_five a b c d e).trans (le_of_eq (by ring))

variable {F Gp : Type} {v : Lib.Ward.VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ}
variable (h : Lib.Ward.Str v pF pG) (hF : Lib.Ward.IsWt v.wF)
include h hF

/-- The cubic graph with the line at the fixed label decaying. -/
theorem cubA {G1 G2 G3 : F → F → Lib.Ward.T3} (h1 : Lib.Ward.DecL pF pF G1) (h2 : Lib.Ward.GG v.wF v.wF G2) (h3 : Lib.Ward.GG v.wF v.wF G3) (i : F) :
    Lib.Ward.Sm fun l : Fin 5 → F => v.S i (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * G1 i (l 2) * G2 (l 0) (l 3) * G3 (l 1) (l 4) := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have c5 := fun l : Fin 5 → F => fac5 (w1 i) (w1 (l 0)) (w1 (l 1)) (w1 (l 2)) (w1 (l 3)) (w1 (l 4))
  obtain ⟨K, C, hC, hk⟩ := two_W (W := Wc v) (fun l => (isWt_Wc hF).one_le l)
    (gg_W h2 (x := fun l => l 0) (y := fun l => l 3) w0 w0 (fun l => (c5 l).1) (fun l => (c5 l).2.2.2.1) (w0 i))
    (gg_W h3 (x := fun l => l 1) (y := fun l => l 4) w0 w0 (fun l => (c5 l).2.1) (fun l => (c5 l).2.2.2.2.1) (w0 i))
  obtain ⟨m, hm⟩ := h1
  refine cub_d1 h hF i (L := fun l => G1 i (l 2)) (k := K) hC ⟨m, fun K' => ?_⟩ (fun l => ?_)
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun l => hk' _ _⟩
  · refine (n3_five _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk l) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))

/-- The cubic graph with the line between the two second labels decaying. -/
theorem cubB (hS1 : ∀ a b c, v.S a b c = v.S b a c) {G1 G2 G3 : F → F → Lib.Ward.T3} (h1 : Lib.Ward.GG v.wF v.wF G1)
    (h2 : Lib.Ward.DecL pF pF G2) (h3 : Lib.Ward.GG v.wF v.wF G3) (i : F) :
    Lib.Ward.Sm fun l : Fin 5 → F => v.S i (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * G1 i (l 2) * G2 (l 0) (l 3) * G3 (l 1) (l 4) := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have c5 := fun l : Fin 5 → F => fac5 (w1 i) (w1 (l 0)) (w1 (l 1)) (w1 (l 2)) (w1 (l 3)) (w1 (l 4))
  obtain ⟨K, C, hC, hk⟩ := two_W (W := Wc v) (fun l => (isWt_Wc hF).one_le l)
    (gg_W h1 (x := fun _ => i) (y := fun l => l 2) w0 w0 (fun l => (c5 l).2.2.2.2.2) (fun l => (c5 l).2.2.1) (w0 i))
    (gg_W h3 (x := fun l => l 1) (y := fun l => l 4) w0 w0 (fun l => (c5 l).2.1) (fun l => (c5 l).2.2.2.2.1) (w0 i))
  obtain ⟨m, hm⟩ := h2
  refine cub_d2 h hF hS1 i (L := fun l => G2 (l 0) (l 3)) (k := K) hC ⟨m, fun K' => ?_⟩ (fun l => ?_)
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun l => hk' _ _⟩
  · refine (n3_5b _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk l) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))

/-- The cubic graph with the line between the two third labels decaying. -/
theorem cubC (hS1 : ∀ a b c, v.S a b c = v.S b a c) (hS2 : ∀ a b c, v.S a b c = v.S a c b) {G1 G2 G3 : F → F → Lib.Ward.T3}
    (h1 : Lib.Ward.GG v.wF v.wF G1) (h2 : Lib.Ward.GG v.wF v.wF G2) (h3 : Lib.Ward.DecL pF pF G3) (i : F) :
    Lib.Ward.Sm fun l : Fin 5 → F => v.S i (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * G1 i (l 2) * G2 (l 0) (l 3) * G3 (l 1) (l 4) := by
  have w1 := h.F1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have c5 := fun l : Fin 5 → F => fac5 (w1 i) (w1 (l 0)) (w1 (l 1)) (w1 (l 2)) (w1 (l 3)) (w1 (l 4))
  obtain ⟨K, C, hC, hk⟩ := two_W (W := Wc v) (fun l => (isWt_Wc hF).one_le l)
    (gg_W h1 (x := fun _ => i) (y := fun l => l 2) w0 w0 (fun l => (c5 l).2.2.2.2.2) (fun l => (c5 l).2.2.1) (w0 i))
    (gg_W h2 (x := fun l => l 0) (y := fun l => l 3) w0 w0 (fun l => (c5 l).1) (fun l => (c5 l).2.2.2.1) (w0 i))
  obtain ⟨m, hm⟩ := h3
  refine cub_d3 h hF hS1 hS2 i (L := fun l => G3 (l 1) (l 4)) (k := K) hC ⟨m, fun K' => ?_⟩ (fun l => ?_)
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun l => hk' _ _⟩
  · refine (n3_5c _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk l) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))

variable (hG : Lib.Ward.IsWt v.wG)
include hG

/-- The ghost graph with the line `G(i,j)` decaying. -/
theorem ghA {N1 N2 : Gp → F → Lib.Ward.T3} {G : F → F → Lib.Ward.T3} (h1 : Lib.Ward.GG v.wG v.wF N1) (h2 : Lib.Ward.GG v.wG v.wF N2) (h3 : Lib.Ward.DecL pF pF G)
    (i : F) : Lib.Ward.Sm fun p : F × Gp × F × Gp × F => N1 p.2.1 p.2.2.1 * v.D1 i p.2.2.1 p.2.2.2.1 *
      N2 p.2.2.2.1 p.2.2.2.2 * v.D1 p.1 p.2.2.2.2 p.2.1 * G i p.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have c5 := fun p : F × Gp × F × Gp × F => fac5 (w1 i) (w1 p.1) (g1 p.2.1) (w1 p.2.2.1) (g1 p.2.2.2.1) (w1 p.2.2.2.2)
  obtain ⟨K, C, hC, hk⟩ := two_W (W := Wg v) (fun p => (isWt_Wg hF hG).one_le p)
    (gg_W h1 (x := fun p => p.2.1) (y := fun p => p.2.2.1) g0 w0 (fun p => (c5 p).2.1) (fun p => (c5 p).2.2.1) (w0 i))
    (gg_W h2 (x := fun p => p.2.2.2.1) (y := fun p => p.2.2.2.2) g0 w0 (fun p => (c5 p).2.2.2.1)
      (fun p => (c5 p).2.2.2.2.1) (w0 i))
  obtain ⟨m, hm⟩ := h3
  refine gh_dG h hF hG i (L := fun p => G i p.1) (k := K) hC ⟨m, fun K' => ?_⟩ (fun p => ?_)
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun p => hk' _ _⟩
  · refine (n3_5gA _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk p) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))

/-- The ghost graph with the line `N₁(φ,k)` decaying. -/
theorem ghB {N1 N2 : Gp → F → Lib.Ward.T3} {G : F → F → Lib.Ward.T3} (h1 : Lib.Ward.DecL pG pF N1) (h2 : Lib.Ward.GG v.wG v.wF N2) (h3 : Lib.Ward.GG v.wF v.wF G)
    (i : F) : Lib.Ward.Sm fun p : F × Gp × F × Gp × F => N1 p.2.1 p.2.2.1 * v.D1 i p.2.2.1 p.2.2.2.1 *
      N2 p.2.2.2.1 p.2.2.2.2 * v.D1 p.1 p.2.2.2.2 p.2.1 * G i p.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have c5 := fun p : F × Gp × F × Gp × F => fac5 (w1 i) (w1 p.1) (g1 p.2.1) (w1 p.2.2.1) (g1 p.2.2.2.1) (w1 p.2.2.2.2)
  obtain ⟨K, C, hC, hk⟩ := two_W (W := Wg v) (fun p => (isWt_Wg hF hG).one_le p)
    (gg_W h2 (x := fun p => p.2.2.2.1) (y := fun p => p.2.2.2.2) g0 w0 (fun p => (c5 p).2.2.2.1)
      (fun p => (c5 p).2.2.2.2.1) (w0 i))
    (gg_W h3 (x := fun _ => i) (y := fun p => p.1) w0 w0 (fun p => (c5 p).2.2.2.2.2) (fun p => (c5 p).1) (w0 i))
  obtain ⟨m, hm⟩ := (DecL.flip h1)
  refine gh_dN1 h hF hG i (L := fun p => N1 p.2.1 p.2.2.1) (k := K) hC ⟨m, fun K' => ?_⟩ (fun p => ?_)
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun p => hk' _ _⟩
  · refine (n3_5gB _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk p) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))

/-- The ghost graph with the line `N₂(φ',l)` decaying. -/
theorem ghC {N1 N2 : Gp → F → Lib.Ward.T3} {G : F → F → Lib.Ward.T3} (h1 : Lib.Ward.GG v.wG v.wF N1) (h2 : Lib.Ward.DecL pG pF N2) (h3 : Lib.Ward.GG v.wF v.wF G)
    (i : F) : Lib.Ward.Sm fun p : F × Gp × F × Gp × F => N1 p.2.1 p.2.2.1 * v.D1 i p.2.2.1 p.2.2.2.1 *
      N2 p.2.2.2.1 p.2.2.2.2 * v.D1 p.1 p.2.2.2.2 p.2.1 * G i p.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have c5 := fun p : F × Gp × F × Gp × F => fac5 (w1 i) (w1 p.1) (g1 p.2.1) (w1 p.2.2.1) (g1 p.2.2.2.1) (w1 p.2.2.2.2)
  obtain ⟨K, C, hC, hk⟩ := two_W (W := Wg v) (fun p => (isWt_Wg hF hG).one_le p)
    (gg_W h1 (x := fun p => p.2.1) (y := fun p => p.2.2.1) g0 w0 (fun p => (c5 p).2.1) (fun p => (c5 p).2.2.1) (w0 i))
    (gg_W h3 (x := fun _ => i) (y := fun p => p.1) w0 w0 (fun p => (c5 p).2.2.2.2.2) (fun p => (c5 p).1) (w0 i))
  obtain ⟨m, hm⟩ := h2
  refine gh_dN2 h hF hG i (L := fun p => N2 p.2.2.2.1 p.2.2.2.2) (k := K) hC ⟨m, fun K' => ?_⟩ (fun p => ?_)
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun p => hk' _ _⟩
  · refine (n3_5gC _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk p) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))

/-- The ghost graph at a fixed gauge label `φ` with the line `M(φ,k)` decaying (`hg2`). -/
theorem gh2 {M N : Gp → F → Lib.Ward.T3} {G : F → F → Lib.Ward.T3} (h1 : Lib.Ward.DecL pG pF M) (h2 : Lib.Ward.GG v.wG v.wF N) (h3 : Lib.Ward.GG v.wF v.wF G)
    (q : Gp) : Lib.Ward.Sm fun x : F × (F × F × Gp × F) => M q x.2.2.1 * v.D1 x.1 x.2.2.1 x.2.2.2.1 *
      N x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 q * G x.1 x.2.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have hW := hF.prod (hF.prod (hF.prod (hG.prod hF)))
  have c5 := fun x : F × (F × F × Gp × F) => fac5 (g1 q) (w1 x.1) (w1 x.2.1) (w1 x.2.2.1) (g1 x.2.2.2.1)
    (w1 x.2.2.2.2)
  obtain ⟨K, C, hC, hk⟩ := two_W hW.one_le
    (gg_W h2 (x := fun x => x.2.2.2.1) (y := fun x => x.2.2.2.2) g0 w0 (fun x => (c5 x).2.2.2.1)
      (fun x => (c5 x).2.2.2.2.1) (g0 q))
    (gg_W h3 (x := fun x => x.1) (y := fun x => x.2.1) w0 w0 (fun x => (c5 x).1) (fun x => (c5 x).2.1) (g0 q))
  obtain ⟨mG, hG'⟩ := (Str.D1g h)
  obtain ⟨mK, hK⟩ := (Str.D1k h)
  obtain ⟨m, hm⟩ := h1
  refine theta_sm hW (pG q) (V1 := fun x => v.D1 x.2.1 x.2.2.2.2 q) (L := fun x => M q x.2.2.1)
    (V2 := fun x => v.D1 x.1 x.2.2.1 x.2.2.2.1) (a := fun x => pF x.2.1) (a' := fun x => pF x.2.2.2.2)
    (pA := fun _ => pG q) (pB := fun x => pF x.2.2.1) (b := fun x => pF x.1) (b' := fun x => pG x.2.2.2.1) (k := K)
    (q := 1) hC (fun x => ?_) (fun K' => ?_) ⟨m, fun K' => ?_⟩ ⟨mK, fun K' => ?_⟩ (fun x => ?_) (fun x => ?_)
  · refine (n3_5g2 _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk x) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))
  · obtain ⟨C', hC', hk'⟩ := hG' K'
    exact ⟨C' * (1 + enorm4 (pG q)) ^ mG, mul_nonneg hC' (pow_nonneg (Lib.Ward.wt_nn _) _), fun x => hk' _ _ _⟩
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun x => hk' _ _⟩
  · obtain ⟨C', hC', hk'⟩ := hK K'; exact ⟨C', hC', fun x => hk' _ _ _⟩
  · exact le_mul_of_one_le_right (Lib.Ward.wt_nn _) (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
  · simp only [h.wF, h.wG, pow_one]; exact le_of_eq (by ring)

/-- The ghost graph at a fixed gauge label `φ'` with the line `M(φ',l)` decaying (`hg4`). -/
theorem gh4 {M N : Gp → F → Lib.Ward.T3} {G : F → F → Lib.Ward.T3} (h1 : Lib.Ward.DecL pG pF M) (h2 : Lib.Ward.GG v.wG v.wF N) (h3 : Lib.Ward.GG v.wF v.wF G)
    (q : Gp) : Lib.Ward.Sm fun x : F × (F × Gp × F × F) => N x.2.2.1 x.2.2.2.1 * v.D1 x.1 x.2.2.2.1 q *
      M q x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * G x.1 x.2.1 := by
  have w1 := h.F1
  have g1 := h.G1
  have w0 : ∀ a, 0 ≤ v.wF a := fun a => zero_le_one.trans (w1 a)
  have g0 : ∀ a, 0 ≤ v.wG a := fun a => zero_le_one.trans (g1 a)
  have hW := hF.prod (hF.prod (hG.prod (hF.prod hF)))
  have c5 := fun x : F × (F × Gp × F × F) => fac5 (g1 q) (w1 x.1) (w1 x.2.1) (g1 x.2.2.1) (w1 x.2.2.2.1)
    (w1 x.2.2.2.2)
  obtain ⟨K, C, hC, hk⟩ := two_W hW.one_le
    (gg_W h2 (x := fun x => x.2.2.1) (y := fun x => x.2.2.2.1) g0 w0 (fun x => (c5 x).2.2.1)
      (fun x => (c5 x).2.2.2.1) (g0 q))
    (gg_W h3 (x := fun x => x.1) (y := fun x => x.2.1) w0 w0 (fun x => (c5 x).1) (fun x => (c5 x).2.1) (g0 q))
  obtain ⟨mG, hG'⟩ := (Str.D1g h)
  obtain ⟨mK, hK⟩ := (Str.D1k h)
  obtain ⟨m, hm⟩ := h1
  refine theta_sm hW (pG q) (V1 := fun x => v.D1 x.1 x.2.2.2.1 q) (L := fun x => M q x.2.2.2.2)
    (V2 := fun x => v.D1 x.2.1 x.2.2.2.2 x.2.2.1) (a := fun x => pF x.1) (a' := fun x => pF x.2.2.2.1)
    (pA := fun _ => pG q) (pB := fun x => pF x.2.2.2.2) (b := fun x => pF x.2.1) (b' := fun x => pG x.2.2.1) (k := K)
    (q := 1) hC (fun x => ?_) (fun K' => ?_) ⟨m, fun K' => ?_⟩ ⟨mK, fun K' => ?_⟩ (fun x => ?_) (fun x => ?_)
  · refine (n3_5g4 _ _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk x) (mul_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (Lib.Ward.n3_nonneg _))
  · obtain ⟨C', hC', hk'⟩ := hG' K'
    exact ⟨C' * (1 + enorm4 (pG q)) ^ mG, mul_nonneg hC' (pow_nonneg (Lib.Ward.wt_nn _) _), fun x => hk' _ _ _⟩
  · obtain ⟨C', hC', hk'⟩ := hm K'; exact ⟨C', hC', fun x => hk' _ _⟩
  · obtain ⟨C', hC', hk'⟩ := hK K'; exact ⟨C', hC', fun x => hk' _ _ _⟩
  · exact le_mul_of_one_le_right (Lib.Ward.wt_nn _) (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
  · simp only [h.wF, h.wG, pow_one]; exact le_of_eq (by ring)

end YMFlow.M3.Proofs.Reduction
