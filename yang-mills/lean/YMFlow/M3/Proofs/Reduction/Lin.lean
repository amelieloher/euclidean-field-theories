module

public import YMFlow.M3.Proofs.Reduction.Der
public import YMFlow.M3.Proofs.Reduction.Est
public import YMFlow.M3.Proofs.Reduction.Brg

/-!
# l.reduction, helper: the functional along affine lines

Majorants of the summands (`cubU`, `ghU`, the lines `bar`), the absolute convergence of the graphs with a weight
of compact support, and the derivative of `ℱ` along `g₀ + (r - r₀)ġ`, `n₀ + (r - r₀)ṅ` with a weight `ψ_r`.
-/

@[expose] public section

noncomputable section

open Set

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

/-- The constant line `A w(a)^K u(b)^K`. -/
def bar {α β : Type} (w : α → ℝ) (u : β → ℝ) (K : ℕ) (A : ℝ) : α → β → Lib.Ward.T3 :=
  fun a b => (A * (w a ^ K * u b ^ K)) • (1 : Lib.Ward.T3)

theorem gg_bar {α β : Type} {w : α → ℝ} {u : β → ℝ} (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (K : ℕ) (A : ℝ) :
    Lib.Ward.GG w u (bar w u K A) :=
  ⟨K, |A|, abs_nonneg _, fun a b => by
    rw [bar, Lib.Ward.n3_smul, n3_one, mul_one, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (hw a) K) (pow_nonneg (hu b) K))]⟩

theorem n3_mul_smul_one (x : Lib.Ward.T3) {c : ℝ} (hc : 0 ≤ c) : Lib.Ward.n3 (x * (c • (1 : Lib.Ward.T3))) = c * Lib.Ward.n3 x := by
  rw [mul_smul_comm, mul_one, Lib.Ward.n3_smul, abs_of_nonneg hc]

theorem summable_of_sm1 {ι : Type} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (h : Lib.Ward.Sm fun i => u i • (1 : Lib.Ward.T3)) : Summable u := by
  have e : (fun i => Lib.Ward.n3 (u i • (1 : Lib.Ward.T3))) = u := funext fun i => by rw [Lib.Ward.n3_smul, n3_one, mul_one, abs_of_nonneg (hu i)]
  exact e ▸ h

theorem n3_mul5 (a b c d e : Lib.Ward.T3) : Lib.Ward.n3 (a * b * c * d * e) ≤ Lib.Ward.n3 a * Lib.Ward.n3 b * Lib.Ward.n3 c * Lib.Ward.n3 d * Lib.Ward.n3 e := by
  have h1 := Lib.Ward.n3_mul_le (a * b * c * d) e
  have h2 := Lib.Ward.n3_mul_le (a * b * c) d
  have h3 := Lib.Ward.n3_mul_le (a * b) c
  have h4 := Lib.Ward.n3_mul_le a b
  have := Lib.Ward.n3_nonneg e; have := Lib.Ward.n3_nonneg d; have := Lib.Ward.n3_nonneg c
  calc _ ≤ Lib.Ward.n3 (a * b * c * d) * Lib.Ward.n3 e := h1
    _ ≤ Lib.Ward.n3 (a * b * c) * Lib.Ward.n3 d * Lib.Ward.n3 e := mul_le_mul_of_nonneg_right h2 (Lib.Ward.n3_nonneg e)
    _ ≤ Lib.Ward.n3 (a * b) * Lib.Ward.n3 c * Lib.Ward.n3 d * Lib.Ward.n3 e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Lib.Ward.n3_nonneg d)) (Lib.Ward.n3_nonneg e)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Lib.Ward.n3_nonneg c))
        (Lib.Ward.n3_nonneg d)) (Lib.Ward.n3_nonneg e)

theorem prod5_le {a b c d e a' c' e' : ℝ} (ha0 : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hd : 0 ≤ d) (he0 : 0 ≤ e)
    (ha : a ≤ a') (hc : c ≤ c') (he : e ≤ e') : a * b * c * d * e ≤ a' * b * c' * d * e' := by
  have h1 : a * b ≤ a' * b := mul_le_mul_of_nonneg_right ha hb
  have h2 : a * b * c ≤ a' * b * c' := mul_le_mul h1 hc hc0 (mul_nonneg (ha0.trans ha) hb)
  have h3 : a * b * c * d ≤ a' * b * c' * d := mul_le_mul_of_nonneg_right h2 hd
  exact mul_le_mul h3 he he0 (mul_nonneg (mul_nonneg (mul_nonneg (ha0.trans ha) hb) (hc0.trans hc)) hd)

theorem LB.aff {α β : Type} {w : α → ℝ} {u : β → ℝ} {K : ℕ} {C : ℝ} {g0 dg : α → β → Lib.Ward.T3} (h0 : LB w u K C g0)
    (h1 : LB w u K C dg) (s : ℝ) : LB w u K (C * (1 + |s|)) fun a b => g0 a b + s • dg a b := fun a b => by
  have := h0 a b
  have := h1 a b
  have hp : 0 ≤ C * (w a ^ K * u b ^ K) := (Lib.Ward.n3_nonneg _).trans (h0 a b)
  calc Lib.Ward.n3 (g0 a b + s • dg a b) ≤ Lib.Ward.n3 (g0 a b) + |s| * Lib.Ward.n3 (dg a b) := by
        rw [← Lib.Ward.n3_smul]; exact Lib.Ward.n3_add_le _ _
    _ ≤ C * (w a ^ K * u b ^ K) + |s| * (C * (w a ^ K * u b ^ K)) := by gcongr
    _ = _ := by ring

namespace VI

variable {v : Lib.Ward.VD (FLab N) (GLab N)}

/-! ### Majorants of the graphs -/

/-- The majorant of the summand of the cubic graph. -/
def cubU (v : Lib.Ward.VD (FLab N) (GLab N)) (ρ A : ℝ) (K : ℕ) (p : Lib.Misc.Ix N × (Fin 5 → FLab N)) : ℝ :=
  if enorm4 (cpos (cellF p.1) p.2) ≤ 2 * ρ then
    Lib.Ward.n3 (v.S (cellF p.1) (p.2 0) (p.2 1)) * Lib.Ward.n3 (v.S (p.2 2) (p.2 3) (p.2 4)) *
      (A * v.wF (cellF p.1) ^ K * Wc v p.2 ^ K)
  else 0

/-- The majorant of the summand of the ghost graph. -/
def ghU (v : Lib.Ward.VD (FLab N) (GLab N)) (ρ A : ℝ) (K : ℕ) (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N) : ℝ :=
  if enorm4 (midpt (cellF p.1).1 - midpt p.2.1.1) ≤ 2 * ρ then
    Lib.Ward.n3 (v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1) * Lib.Ward.n3 (v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1) *
      (A * v.wF (cellF p.1) ^ K * Wg v p.2 ^ K)
  else 0

/-- The summand of the cubic graph is below its majorant. -/
theorem cubT_le {ψ : (Dir → ℝ) → ℝ} {B ρ : ℝ} (hψ : ∀ x, |ψ x| ≤ B) (hz : ∀ x, 2 * ρ < enorm4 x → ψ x = 0)
    {K : ℕ} {A1 A2 A3 : ℝ} {G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3} (h1 : LB v.wF v.wF K A1 G1)
    (h2 : LB v.wF v.wF K A2 G2) (h3 : LB v.wF v.wF K A3 G3) (p : Lib.Misc.Ix N × (Fin 5 → FLab N)) :
    Lib.Ward.n3 (cubT v ψ G1 G2 G3 p) ≤ cubU v ρ (B * (A1 * A2 * A3)) K p := by
  unfold cubT cubU
  split_ifs with hc
  · set i := cellF p.1
    set l := p.2
    rw [Lib.Ward.n3_smul]
    have b1 := h1 i (l 2); have b2 := h2 (l 0) (l 3); have b3 := h3 (l 1) (l 4)
    have k := n3_mul5 (v.S i (l 0) (l 1)) (v.S (l 2) (l 3) (l 4)) (G1 i (l 2)) (G2 (l 0) (l 3)) (G3 (l 1) (l 4))
    have k2 := prod5_le (Lib.Ward.n3_nonneg (G1 i (l 2))) (Lib.Ward.n3_nonneg (v.S i (l 0) (l 1))) (Lib.Ward.n3_nonneg (G2 (l 0) (l 3)))
      (Lib.Ward.n3_nonneg (v.S (l 2) (l 3) (l 4))) (Lib.Ward.n3_nonneg (G3 (l 1) (l 4))) b1 b2 b3
    have e1 : Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * Lib.Ward.n3 (G1 i (l 2)) * Lib.Ward.n3 (G2 (l 0) (l 3)) *
        Lib.Ward.n3 (G3 (l 1) (l 4)) = Lib.Ward.n3 (G1 i (l 2)) * Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (G2 (l 0) (l 3)) *
        Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * Lib.Ward.n3 (G3 (l 1) (l 4)) := by ring
    have e2 : A1 * (v.wF i ^ K * v.wF (l 2) ^ K) * Lib.Ward.n3 (v.S i (l 0) (l 1)) * (A2 * (v.wF (l 0) ^ K * v.wF (l 3) ^ K)) *
        Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A3 * (v.wF (l 1) ^ K * v.wF (l 4) ^ K)) =
        Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A1 * A2 * A3 * v.wF i ^ K * Wc v l ^ K) := by
      unfold Wc; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    have hB : 0 ≤ B := (abs_nonneg _).trans (hψ 0)
    have hX : 0 ≤ Lib.Ward.n3 (v.S i (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * G1 i (l 2) * G2 (l 0) (l 3) * G3 (l 1) (l 4)) :=
      Lib.Ward.n3_nonneg _
    calc |ψ (cpos i l)| * Lib.Ward.n3 (v.S i (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * G1 i (l 2) * G2 (l 0) (l 3) * G3 (l 1) (l 4))
        ≤ B * (Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A1 * A2 * A3 * v.wF i ^ K * Wc v l ^ K)) :=
          mul_le_mul (hψ _) (k.trans (e1 ▸ e2 ▸ k2)) hX hB
      _ = _ := by ring
  · rw [hz _ (not_le.1 hc), zero_smul, Lib.Ward.n3_zero]

/-- The summand of the ghost graph is below its majorant. -/
theorem ghT_le {ψ : (Dir → ℝ) → ℝ} {B ρ : ℝ} (hψ : ∀ x, |ψ x| ≤ B) (hz : ∀ x, 2 * ρ < enorm4 x → ψ x = 0)
    {K : ℕ} {A1 A2 A3 : ℝ} {N1 N2 : GLab N → FLab N → Lib.Ward.T3} {G : FLab N → FLab N → Lib.Ward.T3} (h1 : LB v.wG v.wF K A1 N1)
    (h2 : LB v.wG v.wF K A2 N2) (h3 : LB v.wF v.wF K A3 G) (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N) :
    Lib.Ward.n3 (ghT v ψ N1 N2 G p) ≤ ghU v ρ (B * (A1 * A2 * A3)) K p := by
  unfold ghT ghU
  split_ifs with hc
  · set i := cellF p.1
    obtain ⟨j, φ, k, φ', l⟩ := p.2
    rw [Lib.Ward.n3_smul]
    have b1 := h1 φ k; have b2 := h2 φ' l; have b3 := h3 i j
    have k1 := n3_mul5 (N1 φ k) (v.D1 i k φ') (N2 φ' l) (v.D1 j l φ) (G i j)
    have k2 := prod5_le (Lib.Ward.n3_nonneg (N1 φ k)) (Lib.Ward.n3_nonneg (v.D1 i k φ')) (Lib.Ward.n3_nonneg (N2 φ' l))
      (Lib.Ward.n3_nonneg (v.D1 j l φ)) (Lib.Ward.n3_nonneg (G i j)) b1 b2 b3
    have e2 : A1 * (v.wG φ ^ K * v.wF k ^ K) * Lib.Ward.n3 (v.D1 i k φ') * (A2 * (v.wG φ' ^ K * v.wF l ^ K)) *
        Lib.Ward.n3 (v.D1 j l φ) * (A3 * (v.wF i ^ K * v.wF j ^ K)) =
        Lib.Ward.n3 (v.D1 i k φ') * Lib.Ward.n3 (v.D1 j l φ) * (A1 * A2 * A3 * v.wF i ^ K * Wg v (j, φ, k, φ', l) ^ K) := by
      unfold Wg; simp only [mul_pow]; ring
    have hB : 0 ≤ B := (abs_nonneg _).trans (hψ 0)
    calc |ψ (midpt i.1 - midpt j.1)| * Lib.Ward.n3 (N1 φ k * v.D1 i k φ' * N2 φ' l * v.D1 j l φ * G i j)
        ≤ B * (Lib.Ward.n3 (v.D1 i k φ') * Lib.Ward.n3 (v.D1 j l φ) * (A1 * A2 * A3 * v.wF i ^ K * Wg v (j, φ, k, φ', l) ^ K)) :=
          mul_le_mul (hψ _) (k1.trans (e2 ▸ k2)) (Lib.Ward.n3_nonneg _) hB
      _ = _ := by ring
  · rw [hz _ (not_le.1 hc), zero_smul, Lib.Ward.n3_zero]

variable (h : Lib.Ward.Str v (fun p => midpt p.1) (fun p => ptR p.1)) (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG)
include h

theorem cubU_nonneg {A : ℝ} (hA : 0 ≤ A) (ρ : ℝ) (K : ℕ) (p : Lib.Misc.Ix N × (Fin 5 → FLab N)) : 0 ≤ cubU v ρ A K p := by
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  unfold cubU Wc
  split_ifs
  · have := w0 (cellF p.1); have := w0 (p.2 0); have := w0 (p.2 1); have := w0 (p.2 2); have := w0 (p.2 3)
    have := w0 (p.2 4); have := Lib.Ward.n3_nonneg (v.S (cellF p.1) (p.2 0) (p.2 1)); have := Lib.Ward.n3_nonneg (v.S (p.2 2) (p.2 3) (p.2 4))
    positivity
  · exact le_rfl

theorem ghU_nonneg {A : ℝ} (hA : 0 ≤ A) (ρ : ℝ) (K : ℕ) (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N) :
    0 ≤ ghU v ρ A K p := by
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have g0 : ∀ j, 0 ≤ v.wG j := fun j => zero_le_one.trans (h.G1 j)
  unfold ghU Wg
  split_ifs
  · have := w0 (cellF p.1); have := w0 p.2.1; have := g0 p.2.2.1; have := w0 p.2.2.2.1; have := g0 p.2.2.2.2.1
    have := w0 p.2.2.2.2.2; have := Lib.Ward.n3_nonneg (v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1)
    have := Lib.Ward.n3_nonneg (v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1)
    positivity
  · exact le_rfl

include hF in
theorem cubU_summable {ρ A : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (K : ℕ) : Summable (cubU v ρ A K) := by
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  refine summable_of_sm1 (cubU_nonneg h hA ρ K) (Sm.of_slices fun c => ?_)
  refine cub_w h hF hρ (cellF c) (A := A * v.wF (cellF c) ^ K) (k := K) (mul_nonneg hA (pow_nonneg (w0 _) K))
    (fun l hl => ?_) fun l => ?_
  · have hl' : ¬ enorm4 (cpos (cellF c) l) ≤ 2 * ρ := not_le.2 hl
    simp only [cubU, hl', if_false, zero_smul]
  · rw [Lib.Ward.n3_smul, n3_one, mul_one, abs_of_nonneg (cubU_nonneg h hA ρ K (c, l))]
    unfold cubU
    split_ifs
    · exact le_rfl
    · have := Lib.Ward.n3_nonneg (v.S (cellF c) (l 0) (l 1)); have := Lib.Ward.n3_nonneg (v.S (l 2) (l 3) (l 4))
      have := zero_le_one.trans ((isWt_Wc hF).one_le l)
      have := w0 (cellF c)
      positivity

include hF hG in
theorem ghU_summable {ρ A : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (K : ℕ) : Summable (ghU v ρ A K) := by
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  refine summable_of_sm1 (ghU_nonneg h hA ρ K) (Sm.of_slices fun c => ?_)
  refine gh_w h hF hG hρ (cellF c) (A := A * v.wF (cellF c) ^ K) (k := K) (mul_nonneg hA (pow_nonneg (w0 _) K))
    (fun l hl => ?_) fun l => ?_
  · have hl' : ¬ enorm4 (midpt (cellF c).1 - midpt l.1.1) ≤ 2 * ρ := not_le.2 hl
    simp only [ghU, hl', if_false, zero_smul]
  · rw [Lib.Ward.n3_smul, n3_one, mul_one, abs_of_nonneg (ghU_nonneg h hA ρ K (c, l))]
    unfold ghU
    split_ifs
    · exact le_rfl
    · have := Lib.Ward.n3_nonneg (v.D1 (cellF c) l.2.2.1 l.2.2.2.1); have := Lib.Ward.n3_nonneg (v.D1 l.1 l.2.2.2.2 l.2.1)
      have := zero_le_one.trans ((isWt_Wg hF hG).one_le l)
      have := w0 (cellF c)
      positivity

include hF in
theorem cubT_sm {ψ : (Dir → ℝ) → ℝ} {B ρ : ℝ} (hρ : 0 ≤ ρ) (hψ : ∀ x, |ψ x| ≤ B)
    (hz : ∀ x, 2 * ρ < enorm4 x → ψ x = 0) {K : ℕ} {A1 A2 A3 : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    {G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3} (h1 : LB v.wF v.wF K A1 G1) (h2 : LB v.wF v.wF K A2 G2)
    (h3 : LB v.wF v.wF K A3 G3) : Lib.Ward.Sm (cubT v ψ G1 G2 G3) :=
  Lib.Ward.Sm.of_le (cubU_summable h hF hρ (mul_nonneg ((abs_nonneg _).trans (hψ 0)) (by positivity)) K)
    (cubT_le hψ hz h1 h2 h3)

include hF hG in
theorem ghT_sm {ψ : (Dir → ℝ) → ℝ} {B ρ : ℝ} (hρ : 0 ≤ ρ) (hψ : ∀ x, |ψ x| ≤ B)
    (hz : ∀ x, 2 * ρ < enorm4 x → ψ x = 0) {K : ℕ} {A1 A2 A3 : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    {N1 N2 : GLab N → FLab N → Lib.Ward.T3} {G : FLab N → FLab N → Lib.Ward.T3} (h1 : LB v.wG v.wF K A1 N1)
    (h2 : LB v.wG v.wF K A2 N2) (h3 : LB v.wF v.wF K A3 G) : Lib.Ward.Sm (ghT v ψ N1 N2 G) :=
  Lib.Ward.Sm.of_le (ghU_summable h hF hG hρ (mul_nonneg ((abs_nonneg _).trans (hψ 0)) (by positivity)) K)
    (ghT_le hψ hz h1 h2 h3)

end VI

end YMFlow.M3.Proofs.Reduction
