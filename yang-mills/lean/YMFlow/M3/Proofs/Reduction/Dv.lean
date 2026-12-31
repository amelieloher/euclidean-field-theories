module

public import YMFlow.M3.Proofs.Reduction.Lin

/-!
# l.reduction, helper: the derivative of the functional along affine lines

Along `g₀ + (r - r₀)ġ`, `n₀ + (r - r₀)ṅ` the first line `LT` has the derivative `∂L[ġ,ṅ]` (`hd_LT`), and the
second line `ℱ^{ψ_r}` the derivative `ℱ^{∂ψ} + ∂ℱ^ψ[ġ,ṅ]` (`hd_Psi`): every series is differentiated term by term,
with the majorants of `Lin`.
-/

@[expose] public section

noncomputable section

open Set

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

theorem HD.prod5 {x y z : ℝ → Lib.Ward.T3} {x' y' z' : Lib.Ward.T3} {r : ℝ} (S1 S2 : Lib.Ward.T3) (hx : HD x x' r) (hy : HD y y' r)
    (hz : HD z z' r) : HD (fun r => S1 * S2 * x r * y r * z r)
      (S1 * S2 * x' * y r * z r + S1 * S2 * x r * y' * z r + S1 * S2 * x r * y r * z') r :=
  (((((HD.const S1 r).mul (HD.const S2 r)).mul hx).mul hy).mul hz).congr (by ring)

theorem HD.gh5 {x y z : ℝ → Lib.Ward.T3} {x' y' z' : Lib.Ward.T3} {r : ℝ} (c1 c2 : Lib.Ward.T3) (hx : HD x x' r) (hy : HD y y' r)
    (hz : HD z z' r) : HD (fun r => x r * c1 * y r * c2 * z r)
      (x' * c1 * y r * c2 * z r + x r * c1 * y' * c2 * z r + x r * c1 * y r * c2 * z') r :=
  ((((hx.mul (HD.const c1 r)).mul hy).mul (HD.const c2 r)).mul hz).congr (by ring)

theorem HD.v3 {y z : ℝ → Lib.Ward.T3} {y' z' : Lib.Ward.T3} {r : ℝ} (c : Lib.Ward.T3) (hy : HD y y' r) (hz : HD z z' r) :
    HD (fun r => c * y r * z r) (c * y' * z r + c * y r * z') r :=
  (((HD.const c r).mul hy).mul hz).congr (by ring)

theorem HD.v3m {y z : ℝ → Lib.Ward.T3} {y' z' : Lib.Ward.T3} {r : ℝ} (c : Lib.Ward.T3) (hy : HD y y' r) (hz : HD z z' r) :
    HD (fun r => y r * c * z r) (y' * c * z r + y r * c * z') r :=
  ((hy.mul (HD.const c r)).mul hz).congr (by ring)

theorem HD.v2 {z : ℝ → Lib.Ward.T3} {z' : Lib.Ward.T3} {r : ℝ} (c : Lib.Ward.T3) (hz : HD z z' r) : HD (fun r => c * z r) (c * z') r :=
  ((HD.const c r).mul hz).congr (by ring)

section Bar

variable {α β γ δ : Type} {w : α → ℝ} {u : β → ℝ} {w' : γ → ℝ} {u' : δ → ℝ} {K : ℕ} {A : ℝ}

theorem bar_nn (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (hA : 0 ≤ A) (a : α) (b : β) :
    0 ≤ A * (w a ^ K * u b ^ K) := by
  have := hw a; have := hu b; positivity

theorem le_bar1 (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (hA : 0 ≤ A) {L : α → β → Lib.Ward.T3} (hL : LB w u K A L) (x : Lib.Ward.T3)
    (a : α) (b : β) : Lib.Ward.n3 (x * L a b) ≤ Lib.Ward.n3 (x * bar w u K A a b) := by
  rw [bar, n3_mul_smul_one _ (bar_nn hw hu hA a b)]
  calc Lib.Ward.n3 (x * L a b) ≤ Lib.Ward.n3 x * Lib.Ward.n3 (L a b) := Lib.Ward.n3_mul_le _ _
    _ ≤ Lib.Ward.n3 x * (A * (w a ^ K * u b ^ K)) := mul_le_mul_of_nonneg_left (hL a b) (Lib.Ward.n3_nonneg x)
    _ = _ := mul_comm _ _

theorem le_bar2 (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (hw' : ∀ a, 0 ≤ w' a) (hu' : ∀ b, 0 ≤ u' b) (hA : 0 ≤ A)
    {L : α → β → Lib.Ward.T3} {L' : γ → δ → Lib.Ward.T3} (hL : LB w u K A L) (hL' : LB w' u' K A L') (x : Lib.Ward.T3) (a : α) (b : β)
    (c : γ) (d : δ) : Lib.Ward.n3 (x * L a b * L' c d) ≤ Lib.Ward.n3 (x * bar w u K A a b * bar w' u' K A c d) := by
  calc Lib.Ward.n3 (x * L a b * L' c d) ≤ Lib.Ward.n3 (x * L a b) * Lib.Ward.n3 (L' c d) := Lib.Ward.n3_mul_le _ _
    _ ≤ Lib.Ward.n3 (x * bar w u K A a b) * (A * (w' c ^ K * u' d ^ K)) :=
        mul_le_mul (le_bar1 hw hu hA hL x a b) (hL' c d) (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)
    _ = _ := by rw [bar, bar, n3_mul_smul_one _ (bar_nn hw' hu' hA c d)]; ring

theorem le_bar2m (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (hw' : ∀ a, 0 ≤ w' a) (hu' : ∀ b, 0 ≤ u' b) (hA : 0 ≤ A)
    {L : α → β → Lib.Ward.T3} {L' : γ → δ → Lib.Ward.T3} (hL : LB w u K A L) (hL' : LB w' u' K A L') (x : Lib.Ward.T3) (a : α) (b : β)
    (c : γ) (d : δ) : Lib.Ward.n3 (L a b * x * L' c d) ≤ Lib.Ward.n3 (bar w u K A a b * x * bar w' u' K A c d) := by
  rw [mul_comm (L a b) x, mul_comm (bar w u K A a b) x]
  exact le_bar2 hw hu hw' hu' hA hL hL' x a b c d

end Bar

namespace VI

theorem near_le {C r0 r1 r : ℝ} (hC : 0 ≤ C) (hr : r ∈ Ioo (r1 - 1) (r1 + 1)) :
    C * (1 + |r - r0|) ≤ C * (2 + |r1 - r0|) := by
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 := abs_sub_le r r1 r0
  have h2 : |r - r1| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
  linarith

section D

variable {v : Lib.Ward.VD (FLab N) (GLab N)} (h : Lib.Ward.Str v (fun p => midpt p.1) (fun p => ptR p.1)) (hF : Lib.Ward.IsWt v.wF)
  (hG : Lib.Ward.IsWt v.wG)
include h hF hG

omit hF hG in
/-- The lines along the segment, and their derivatives, are bounded by one constant. -/
theorem lb_near {K : ℕ} {C : ℝ} (hC : 0 ≤ C) {g0 dg : FLab N → FLab N → Lib.Ward.T3} {n0 dn : GLab N → FLab N → Lib.Ward.T3}
    (hg0 : LB v.wF v.wF K C g0) (hdg : LB v.wF v.wF K C dg) (hn0 : LB v.wG v.wF K C n0) (hdn : LB v.wG v.wF K C dn)
    (r0 r1 : ℝ) :
    LB v.wF v.wF K (C * (2 + |r1 - r0|)) dg ∧ LB v.wG v.wF K (C * (2 + |r1 - r0|)) dn ∧
      ∀ r ∈ Ioo (r1 - 1) (r1 + 1), LB v.wF v.wF K (C * (2 + |r1 - r0|)) (fun a b => g0 a b + (r - r0) • dg a b) ∧
        LB v.wG v.wF K (C * (2 + |r1 - r0|)) (fun a b => n0 a b + (r - r0) • dn a b) := by
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have g0' : ∀ j, 0 ≤ v.wG j := fun j => zero_le_one.trans (h.G1 j)
  have hCA : C ≤ C * (2 + |r1 - r0|) := le_mul_of_one_le_right hC (by linarith [abs_nonneg (r1 - r0)])
  exact ⟨hdg.mono hCA w0 w0, hdn.mono hCA g0' w0, fun r hr =>
    ⟨((hg0.aff hdg (r - r0)).mono (near_le hC hr) w0 w0), ((hn0.aff hdn (r - r0)).mono (near_le hC hr) g0' w0)⟩⟩

/-- **The derivative of the first line.** -/
theorem hd_LT {K : ℕ} {A : ℝ} (hA : 0 ≤ A) {r1 : ℝ} {gl : ℝ → FLab N → FLab N → Lib.Ward.T3} {dg : FLab N → FLab N → Lib.Ward.T3}
    {nl : ℝ → GLab N → FLab N → Lib.Ward.T3} {dn : GLab N → FLab N → Lib.Ward.T3}
    (Dg : ∀ r a b, HD (fun r => gl r a b) (dg a b) r) (Dn : ∀ r a b, HD (fun r => nl r a b) (dn a b) r)
    (Ld : LB v.wF v.wF K A dg) (Ln : LB v.wG v.wF K A dn)
    (Lr : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), LB v.wF v.wF K A (gl r) ∧ LB v.wG v.wF K A (nl r)) :
    HD (fun r => LT v (gl r) (nl r)) (dL v (gl r1) dg (nl r1) dn) r1 := by
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have g0' : ∀ j, 0 ≤ v.wG j := fun j => zero_le_one.trans (h.G1 j)
  have hr1 : r1 ∈ Ioo (r1 - 1) (r1 + 1) := ⟨by linarith, by linarith⟩
  have Bg := gg_bar (K := K) (A := A) w0 w0
  have Bn := gg_bar (K := K) (A := A) g0' w0
  -- the first sum
  have S1 : Summable fun p : Lib.Misc.Ix N × FLab N => Lib.Ward.n3 (v.W2 (cellF p.1) p.2 * bar v.wF v.wF K A p.2 (cellF p.1)) :=
    Sm.of_slices fun c => sm_W2 h hF Bg (cellF c)
  have T1 : ∀ (p : Lib.Misc.Ix N × FLab N), ∀ r ∈ Ioo (r1 - 1) (r1 + 1), HD (fun r => v.W2 (cellF p.1) p.2 * gl r p.2 (cellF p.1))
      (v.W2 (cellF p.1) p.2 * dg p.2 (cellF p.1)) r := fun p r _ => HD.v2 _ (Dg r _ _)
  have B1 : ∀ (p : Lib.Misc.Ix N × FLab N), ∀ r ∈ Ioo (r1 - 1) (r1 + 1), Lib.Ward.n3 (v.W2 (cellF p.1) p.2 * dg p.2 (cellF p.1)) ≤
      Lib.Ward.n3 (v.W2 (cellF p.1) p.2 * bar v.wF v.wF K A p.2 (cellF p.1)) := fun p r _ => le_bar1 w0 w0 hA Ld _ _ _
  have M1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N => v.W2 (cellF p.1) p.2 * gl r1 p.2 (cellF p.1) :=
    Lib.Ward.Sm.of_le S1 fun p => le_bar1 w0 w0 hA (Lr r1 hr1).1 _ _ _
  have d1 : HD (fun r => L1 v (gl r)) (L1 v dg) r1 := HD.tsum S1 hr1 T1 B1 M1
  -- the quartic sum
  have S2 : Summable fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => Lib.Ward.n3 (v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) *
      bar v.wF v.wF K A (cellF p.1) (p.2 0) * bar v.wF v.wF K A (p.2 1) (p.2 2)) :=
    Sm.of_slices fun c => sm_V4 h hF Bg Bg (cellF c)
  have s2 : ∀ {L1 L2 : FLab N → FLab N → Lib.Ward.T3}, LB v.wF v.wF K A L1 → LB v.wF v.wF K A L2 →
      Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * L1 (cellF p.1) (p.2 0) *
        L2 (p.2 1) (p.2 2) := fun h1 h2 =>
    Lib.Ward.Sm.of_le S2 fun p => le_bar2 w0 w0 w0 w0 hA h1 h2 _ _ _ _ _
  have T2 : ∀ (p : Lib.Misc.Ix N × (Fin 3 → FLab N)), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      HD (fun r => v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * gl r (cellF p.1) (p.2 0) * gl r (p.2 1) (p.2 2))
        (v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * dg (cellF p.1) (p.2 0) * gl r (p.2 1) (p.2 2) +
          v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * gl r (cellF p.1) (p.2 0) * dg (p.2 1) (p.2 2)) r :=
    fun p r _ => HD.v3 _ (Dg r _ _) (Dg r _ _)
  have B2 : ∀ (p : Lib.Misc.Ix N × (Fin 3 → FLab N)), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      Lib.Ward.n3 (v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * dg (cellF p.1) (p.2 0) * gl r (p.2 1) (p.2 2) +
          v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * gl r (cellF p.1) (p.2 0) * dg (p.2 1) (p.2 2)) ≤
        2 * Lib.Ward.n3 (v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * bar v.wF v.wF K A (cellF p.1) (p.2 0) *
          bar v.wF v.wF K A (p.2 1) (p.2 2)) := fun p r hr => by
    refine (Lib.Ward.n3_add_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (le_bar2 w0 w0 w0 w0 hA Ld (Lr r hr).1 _ _ _ _ _) (le_bar2 w0 w0 w0 w0 hA (Lr r hr).1 Ld _ _ _ _ _)
  have d2 : HD (fun r => L2 v (gl r) (gl r)) (L2 v dg (gl r1) + L2 v (gl r1) dg) r1 := by
    have := HD.tsum (S2.mul_left 2) hr1 T2 B2 (s2 (Lr r1 hr1).1 (Lr r1 hr1).1)
    rw [L2, L2, ← (s2 Ld (Lr r1 hr1).1).summable.tsum_add (s2 (Lr r1 hr1).1 Ld).summable]
    exact this
  -- the gauge sum
  have S3 : Summable fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => Lib.Ward.n3 (bar v.wG v.wF K A p.2.2.1 p.2.2.2 *
      v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * bar v.wF v.wF K A (cellF p.1) p.2.1) :=
    Sm.of_slices fun c => sm_D2c h hF hG Bn Bg (cellF c)
  have s3 : ∀ {M : GLab N → FLab N → Lib.Ward.T3} {L : FLab N → FLab N → Lib.Ward.T3}, LB v.wG v.wF K A M → LB v.wF v.wF K A L →
      Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => M p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 *
        L (cellF p.1) p.2.1 := fun h1 h2 =>
    Lib.Ward.Sm.of_le S3 fun p => le_bar2m g0' w0 w0 w0 hA h1 h2 _ _ _ _ _
  have T3' : ∀ (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      HD (fun r => nl r p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * gl r (cellF p.1) p.2.1)
        (dn p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * gl r (cellF p.1) p.2.1 +
          nl r p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * dg (cellF p.1) p.2.1) r :=
    fun p r _ => HD.v3m _ (Dn r _ _) (Dg r _ _)
  have B3 : ∀ (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      Lib.Ward.n3 (dn p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * gl r (cellF p.1) p.2.1 +
          nl r p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * dg (cellF p.1) p.2.1) ≤
        2 * Lib.Ward.n3 (bar v.wG v.wF K A p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 *
          bar v.wF v.wF K A (cellF p.1) p.2.1) := fun p r hr => by
    refine (Lib.Ward.n3_add_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (le_bar2m g0' w0 w0 w0 hA Ln (Lr r hr).1 _ _ _ _ _)
      (le_bar2m g0' w0 w0 w0 hA (Lr r hr).2 Ld _ _ _ _ _)
  have d3 : HD (fun r => L3 v (nl r) (gl r)) (L3 v dn (gl r1) + L3 v (nl r1) dg) r1 := by
    have := HD.tsum (S3.mul_left 2) hr1 T3' B3 (s3 (Lr r1 hr1).2 (Lr r1 hr1).1)
    rw [L3, L3, ← (s3 Ln (Lr r1 hr1).1).summable.tsum_add (s3 (Lr r1 hr1).2 Ld).summable]
    exact this
  exact ((d1.const_smul (1 / 2)).add (d2.const_smul (1 / 8))).sub (d3.const_smul (1 / 2))

omit h hF hG in
theorem tsum_add4 {ι : Type} {f1 f2 f3 f4 : ι → Lib.Ward.T3} (h1 : Lib.Ward.Sm f1) (h2 : Lib.Ward.Sm f2) (h3 : Lib.Ward.Sm f3) (h4 : Lib.Ward.Sm f4) :
    ∑' i, (f1 i + f2 i + f3 i + f4 i) = ∑' i, f1 i + ∑' i, f2 i + ∑' i, f3 i + ∑' i, f4 i := by
  rw [((h1.add h2).add h3).summable.tsum_add h4.summable, (h1.add h2).summable.tsum_add h3.summable,
    h1.summable.tsum_add h2.summable]

/-- **The derivative of the second line.** -/
theorem hd_Psi {K : ℕ} {A B ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) {r1 : ℝ} {gl : ℝ → FLab N → FLab N → Lib.Ward.T3}
    {dg : FLab N → FLab N → Lib.Ward.T3} {nl : ℝ → GLab N → FLab N → Lib.Ward.T3} {dn : GLab N → FLab N → Lib.Ward.T3}
    (Dg : ∀ r a b, HD (fun r => gl r a b) (dg a b) r) (Dn : ∀ r a b, HD (fun r => nl r a b) (dn a b) r)
    (Ld : LB v.wF v.wF K A dg) (Ln : LB v.wG v.wF K A dn)
    (Lr : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), LB v.wF v.wF K A (gl r) ∧ LB v.wG v.wF K A (nl r))
    {ψ ψ' : ℝ → (Dir → ℝ) → ℝ} (Dψ : ∀ x r, HasDerivAt (fun r => ψ r x) (ψ' r x) r)
    (Bψ : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), ∀ x, |ψ r x| ≤ B ∧ |ψ' r x| ≤ B)
    (Zψ : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), ∀ x, 2 * ρ < enorm4 x → ψ r x = 0 ∧ ψ' r x = 0) :
    HD (fun r => PsiT v (ψ r) (gl r) (nl r))
      (PsiT v (ψ' r1) (gl r1) (nl r1) + PsiVT v (ψ r1) (gl r1) dg (nl r1) dn) r1 := by
  have hr1 : r1 ∈ Ioo (r1 - 1) (r1 + 1) := ⟨by linarith, by linarith⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (Bψ r1 hr1 0).1
  have hA3 : 0 ≤ B * (A * A * A) := by positivity
  have b0 : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), ∀ x, |ψ r x| ≤ B := fun r hr x => (Bψ r hr x).1
  have b1 : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), ∀ x, |ψ' r x| ≤ B := fun r hr x => (Bψ r hr x).2
  have z0 : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), ∀ x, 2 * ρ < enorm4 x → ψ r x = 0 := fun r hr x hx => (Zψ r hr x hx).1
  have z1 : ∀ r ∈ Ioo (r1 - 1) (r1 + 1), ∀ x, 2 * ρ < enorm4 x → ψ' r x = 0 := fun r hr x hx => (Zψ r hr x hx).2
  -- the cubic graph
  have Uc : Summable fun p => 4 * cubU v ρ (B * (A * A * A)) K p := (cubU_summable h hF hρ hA3 K).mul_left 4
  have Tc : ∀ (p : Lib.Misc.Ix N × (Fin 5 → FLab N)), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      HD (fun r => cubT v (ψ r) (gl r) (gl r) (gl r) p)
        (cubT v (ψ' r) (gl r) (gl r) (gl r) p + cubT v (ψ r) dg (gl r) (gl r) p + cubT v (ψ r) (gl r) dg (gl r) p +
          cubT v (ψ r) (gl r) (gl r) dg p) r := fun p r _ =>
    (HD.smul (Dψ (cpos (cellF p.1) p.2) r) (HD.prod5 _ _ (Dg r _ _) (Dg r _ _) (Dg r _ _))).congr
      (by unfold cubT; rw [smul_add, smul_add]; abel)
  have Bc : ∀ (p : Lib.Misc.Ix N × (Fin 5 → FLab N)), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      Lib.Ward.n3 (cubT v (ψ' r) (gl r) (gl r) (gl r) p + cubT v (ψ r) dg (gl r) (gl r) p + cubT v (ψ r) (gl r) dg (gl r) p +
          cubT v (ψ r) (gl r) (gl r) dg p) ≤ 4 * cubU v ρ (B * (A * A * A)) K p := fun p r hr => by
    have L := (Lr r hr).1
    have e1 := cubT_le (b1 r hr) (z1 r hr) L L L p
    have e2 := cubT_le (b0 r hr) (z0 r hr) Ld L L p
    have e3 := cubT_le (b0 r hr) (z0 r hr) L Ld L p
    have e4 := cubT_le (b0 r hr) (z0 r hr) L L Ld p
    have a1 := Lib.Ward.n3_add_le (cubT v (ψ' r) (gl r) (gl r) (gl r) p + cubT v (ψ r) dg (gl r) (gl r) p +
      cubT v (ψ r) (gl r) dg (gl r) p) (cubT v (ψ r) (gl r) (gl r) dg p)
    have a2 := Lib.Ward.n3_add_le (cubT v (ψ' r) (gl r) (gl r) (gl r) p + cubT v (ψ r) dg (gl r) (gl r) p)
      (cubT v (ψ r) (gl r) dg (gl r) p)
    have a3 := Lib.Ward.n3_add_le (cubT v (ψ' r) (gl r) (gl r) (gl r) p) (cubT v (ψ r) dg (gl r) (gl r) p)
    linarith
  have sc : ∀ {φ : (Dir → ℝ) → ℝ} {G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3}, (∀ x, |φ x| ≤ B) →
      (∀ x, 2 * ρ < enorm4 x → φ x = 0) → LB v.wF v.wF K A G1 → LB v.wF v.wF K A G2 → LB v.wF v.wF K A G3 →
      Lib.Ward.Sm (cubT v φ G1 G2 G3) := fun hb hz h1 h2 h3 => cubT_sm h hF hρ hb hz hA hA hA h1 h2 h3
  have L1 := (Lr r1 hr1).1
  have dc := HD.tsum Uc hr1 Tc Bc (sc (b0 r1 hr1) (z0 r1 hr1) L1 L1 L1)
  rw [tsum_add4 (sc (b1 r1 hr1) (z1 r1 hr1) L1 L1 L1) (sc (b0 r1 hr1) (z0 r1 hr1) Ld L1 L1)
    (sc (b0 r1 hr1) (z0 r1 hr1) L1 Ld L1) (sc (b0 r1 hr1) (z0 r1 hr1) L1 L1 Ld)] at dc
  -- the ghost graph
  have Ug : Summable fun p => 4 * ghU v ρ (B * (A * A * A)) K p := (ghU_summable h hF hG hρ hA3 K).mul_left 4
  have Tg : ∀ (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      HD (fun r => ghT v (ψ r) (nl r) (nl r) (gl r) p)
        (ghT v (ψ' r) (nl r) (nl r) (gl r) p + ghT v (ψ r) dn (nl r) (gl r) p + ghT v (ψ r) (nl r) dn (gl r) p +
          ghT v (ψ r) (nl r) (nl r) dg p) r := fun p r _ =>
    (HD.smul (Dψ (midpt (cellF p.1).1 - midpt p.2.1.1) r) (HD.gh5 _ _ (Dn r _ _) (Dn r _ _) (Dg r _ _))).congr
      (by unfold ghT; rw [smul_add, smul_add]; abel)
  have Bg : ∀ (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N), ∀ r ∈ Ioo (r1 - 1) (r1 + 1),
      Lib.Ward.n3 (ghT v (ψ' r) (nl r) (nl r) (gl r) p + ghT v (ψ r) dn (nl r) (gl r) p + ghT v (ψ r) (nl r) dn (gl r) p +
          ghT v (ψ r) (nl r) (nl r) dg p) ≤ 4 * ghU v ρ (B * (A * A * A)) K p := fun p r hr => by
    have L := (Lr r hr).1
    have M := (Lr r hr).2
    have e1 := ghT_le (b1 r hr) (z1 r hr) M M L p
    have e2 := ghT_le (b0 r hr) (z0 r hr) Ln M L p
    have e3 := ghT_le (b0 r hr) (z0 r hr) M Ln L p
    have e4 := ghT_le (b0 r hr) (z0 r hr) M M Ld p
    have a1 := Lib.Ward.n3_add_le (ghT v (ψ' r) (nl r) (nl r) (gl r) p + ghT v (ψ r) dn (nl r) (gl r) p +
      ghT v (ψ r) (nl r) dn (gl r) p) (ghT v (ψ r) (nl r) (nl r) dg p)
    have a2 := Lib.Ward.n3_add_le (ghT v (ψ' r) (nl r) (nl r) (gl r) p + ghT v (ψ r) dn (nl r) (gl r) p)
      (ghT v (ψ r) (nl r) dn (gl r) p)
    have a3 := Lib.Ward.n3_add_le (ghT v (ψ' r) (nl r) (nl r) (gl r) p) (ghT v (ψ r) dn (nl r) (gl r) p)
    linarith
  have sg : ∀ {φ : (Dir → ℝ) → ℝ} {N1 N2 : GLab N → FLab N → Lib.Ward.T3} {G : FLab N → FLab N → Lib.Ward.T3}, (∀ x, |φ x| ≤ B) →
      (∀ x, 2 * ρ < enorm4 x → φ x = 0) → LB v.wG v.wF K A N1 → LB v.wG v.wF K A N2 → LB v.wF v.wF K A G →
      Lib.Ward.Sm (ghT v φ N1 N2 G) := fun hb hz h1 h2 h3 => ghT_sm h hF hG hρ hb hz hA hA hA h1 h2 h3
  have M1 := (Lr r1 hr1).2
  have dgh := HD.tsum Ug hr1 Tg Bg (sg (b0 r1 hr1) (z0 r1 hr1) M1 M1 L1)
  rw [tsum_add4 (sg (b1 r1 hr1) (z1 r1 hr1) M1 M1 L1) (sg (b0 r1 hr1) (z0 r1 hr1) Ln M1 L1)
    (sg (b0 r1 hr1) (z0 r1 hr1) M1 Ln L1) (sg (b0 r1 hr1) (z0 r1 hr1) M1 M1 Ld)] at dgh
  refine ((dc.const_smul (-(1 / 12 : ℝ))).add (dgh.const_smul (1 / 2 : ℝ))).congr ?_
  unfold PsiT PsiVT
  module

end D

end VI

end YMFlow.M3.Proofs.Reduction
