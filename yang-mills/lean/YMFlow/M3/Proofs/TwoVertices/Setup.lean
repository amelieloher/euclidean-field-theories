module

public import YMFlow.M3.Proofs.TwoVertices.Bounds
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor17

/-!
# l.twovertices, helper: the setting

Uniform constants of the representations of the lines and of the leads on the annulus (finitely many realised
types). The summand at `Φ q` (`TT`), the region of small configurations `Gd` (`R ≥ 8c₀`, `d₁, d₂ ≤ R/(32c₀)`,
`c₀ = 1 + |C₀|`) and the shell `Yd` (`R/2 ≤ |y| ≤ 3R`). Outside `Gd`, `R ≤ 40c₀(1 + D)`. Sums of the pieces
(`pieceSum`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-! ## Uniform constants -/

theorem AnnB.mono {F : (Dir → ℝ) → ℝ} {R M M' : ℝ} (h : AnnB F R M) (hR : 0 ≤ R) (hM : M ≤ M') : AnnB F R M' :=
  fun z h1 h2 => ⟨(h z h1 h2).1, fun q hq => ((h z h1 h2).2 q hq).trans
    (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hR _))⟩

theorem annB_of {F : (Dir → ℝ) → ℝ} {R M S C : ℝ} {j : ℕ}
    (h : ∀ z, R / 4 ≤ enorm4 z → enorm4 z ≤ 4 * R → ContDiffAt ℝ ∞ F z ∧ ∀ q : ℕ, q ≤ 2 →
      ‖iteratedFDeriv ℝ q F z‖ ≤ M * S * R ^ (-(q : ℝ)) * R ^ (2 * j) * (1 + Real.log R) ^ C) :
    AnnB F R (M * S * (1 + Real.log R) ^ C * (R ^ 2) ^ j) :=
  fun z h1 h2 => ⟨(h z h1 h2).1, fun q hq => ((h z h1 h2).2 q hq).trans (le_of_eq (by rw [← pow_mul]; ring))⟩

/-- A natural number at most `2` as an element of `Fin 3`. -/
def f3 (j : ℕ) : Fin 3 := ⟨min j 2, by omega⟩

theorem fin3_cast {j : ℕ} (hj : j ≤ 2) : ((f3 j) : ℕ) = j := by simp [f3, hj]

/-- **The representation of a line on the annulus**, with uniform constants. -/
theorem rep_unif (hb : 1 ≤ b) (X : Lie N) {F : ℝ → TKer N JSite JSite} {S : ℝ → ℝ}
    (hF : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) F S) :
    ∃ (Fn : TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ) (M C : ℝ),
      0 ≤ M ∧ 0 ≤ C ∧
      (∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β,
        R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
        enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
        taylorCoeff j (fun t => (F R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
          Fn (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s')) ∧
      ∀ R : ℝ, 2 ≤ R → ∀ (s s' : JSite) (α β : LieIdx N) (j : ℕ), j ≤ 2 →
        AnnB (Fn (sType b s) (sType b s') α β R (f3 j)) R (M * S R * (1 + Real.log R) ^ C * (R ^ 2) ^ j) := by
  obtain ⟨-, ⟨Fn, hrep, hsz⟩, -⟩ := hF
  set s : Set (TwoVertices.STyp × TwoVertices.STyp × LieIdx N × LieIdx N) :=
    Set.range (sType b) ×ˢ (Set.range (sType b) ×ˢ Set.univ)
  have hs : s.Finite := (sType_finite hb).prod ((sType_finite hb).prod Set.finite_univ)
  obtain ⟨C, M, hC, hM, h⟩ := sizeFun_uniform
    (F := fun i : TwoVertices.STyp × TwoVertices.STyp × LieIdx N × LieIdx N => Fn i.1 i.2.1 i.2.2.1 i.2.2.2)
    (Sz := S) hs (fun i _ => hsz _ _ _ _)
  refine ⟨Fn, M, C, hM, hC, hrep, fun R hR s₁ s₂ α β j hj => ?_⟩
  have hmem : (sType b s₁, sType b s₂, α, β) ∈ s := ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩, Set.mem_univ _⟩
  refine annB_of fun z h1 h2 => ?_
  have := h _ hmem R hR (f3 j) z h1 h2
  rwa [fin3_cast hj] at this

/-- **Uniform constants for three families of smooth functions.** -/
theorem lead_unif_gen {ι : Type*} {s : Fin 3 → Set ι} (hs : ∀ a, (s a).Finite)
    {F : Fin 3 → ι → ℝ → Fin 3 → (Dir → ℝ) → ℝ} {Sz : Fin 3 → ℝ → ℝ} (hSz : ∀ a R, 2 ≤ R → 0 ≤ Sz a R)
    (h : ∀ a, ∀ i ∈ s a, HasSizeFun (F a i) (Sz a)) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ a, ∀ i ∈ s a, ∀ j : ℕ, j ≤ 2 →
      AnnB (F a i R (f3 j)) R (M * Sz a R * (1 + Real.log R) ^ C * (R ^ 2) ^ j) := by
  choose C M hC hM hb using fun a => sizeFun_uniform (hs a) (h a)
  refine ⟨∑ a, M a, ∑ a, C a, Finset.sum_nonneg fun a _ => hM a, Finset.sum_nonneg fun a _ => hC a,
    fun R hR a i hi j hj => ?_⟩
  have h1 : AnnB (F a i R (f3 j)) R (M a * Sz a R * (1 + Real.log R) ^ C a * (R ^ 2) ^ j) := by
    refine annB_of fun z h1 h2 => ?_
    have := hb a i hi R hR (f3 j) z h1 h2
    rwa [fin3_cast hj] at this
  refine h1.mono (by linarith) ?_
  have hMa : M a ≤ ∑ a, M a := Finset.single_le_sum (fun a _ => hM a) (Finset.mem_univ a)
  have hCa : C a ≤ ∑ a, C a := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)
  have hS := hSz a R hR
  have hl := logpow_mono (R := R) hR hCa
  have hl0 := logpow_nonneg R (C a) hR
  have hp : (0 : ℝ) ≤ (R ^ 2) ^ j := by positivity
  have hMS : 0 ≤ (∑ a, M a) * Sz a R := mul_nonneg (Finset.sum_nonneg fun a _ => hM a) hS
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hMa hS) hl hl0 hMS) hp

/-! ## Geometry -/

theorem ann_of {Y P Q : Dir → ℝ} {R : ℝ} (h1 : R / 2 ≤ enorm4 Y) (h2 : enorm4 Y ≤ 3 * R)
    (h : enorm4 (P - Q + Y) ≤ R / 8) : 3 * R / 8 ≤ enorm4 (P - Q) ∧ enorm4 (P - Q) ≤ 7 * R / 2 := by
  have e1 : P - Q = (P - Q + Y) + -Y := by abel
  have e2 : Y = (P - Q + Y) - (P - Q) := by abel
  have a1 : enorm4 (P - Q) ≤ enorm4 (P - Q + Y) + enorm4 Y := by
    rw [e1]; exact (Lib.Taylor.enorm4_add_le _ _).trans (by rw [Lib.Taylor.enorm4_neg]; simp)
  have a2 : enorm4 Y ≤ enorm4 (P - Q + Y) + enorm4 (P - Q) := by
    conv_lhs => rw [e2]
    exact enorm4_sub_le _ _
  constructor <;> linarith

theorem pos_c₂_le (hb : 1 ≤ b) {k : ℕ} (y : Pt ℤ) (c : Cfg0 N b k) (r : Fin (k + 1)) :
    enorm4 ((jointSiteSites b).pos ((shiftCfg b y c.1) r).1 - ptR y) ≤ cfgDist b c.1 := by
  rw [pos_shiftCfg hb, add_sub_cancel_right]; exact enorm4_pos_le c r

/-! ## The summand at `Φ q` -/

/-- The second configuration. -/
def cB {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : Fin (k₂ + 3) → JSlot N := shiftCfg b q.2.1 q.2.2.1

/-- The summand at `Φ q`. -/
def TT (b : ℕ) {k₁ k₂ : ℕ} (V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ) (L : Fin 3 → ℝ → TKer N JSite JSite)
    (w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (R : ℝ) (n : Fin 3)
    (q : QI N b k₁ k₂) : ℝ :=
  twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n (Φ b q)

theorem TT_eq {k₁ k₂ : ℕ} (V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ) (L : Fin 3 → ℝ → TKer N JSite JSite)
    (w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (R : ℝ) (n : Fin 3)
    (q : QI N b k₁ k₂) :
    TT b V₁ V₂ L w R n q = w R q.1.1 (cB q) * coefProd ![V₁ R q.1.1, V₂ R (cB q),
      fun m => (L 0 R).lab m (q.1.1 0) (cB q 0), fun m => (L 1 R).lab m (q.1.1 1) (cB q 1),
      fun m => (L 2 R).lab m (q.1.1 2) (cB q 2)] n := by
  unfold TT twoVertexSummand Φ
  rw [if_pos q.1.2]
  rfl

theorem sum_TT (hb : 1 ≤ b) {k₁ k₂ : ℕ} (V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ) (L : Fin 3 → ℝ → TKer N JSite JSite)
    (w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (R : ℝ) (n : Fin 3) :
    twoVertexSum b (V₁ R) (V₂ R) (fun a => L a R) (w R) n = ∑' q : QI N b k₁ k₂, TT b V₁ V₂ L w R n q := by
  set f := fun P => twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n P with hf
  have hs : Function.support f ⊆ Set.range (Φ (N := N) b (k₁ := k₁) (k₂ := k₂)) := by
    refine support_sub_range hb f fun P hP => ?_
    simp only [hf]; unfold twoVertexSummand; rw [if_neg hP]
  exact ((Φ_injective (N := N) hb k₁ k₂).tsum_eq hs).symm

theorem summable_TT_iff (hb : 1 ≤ b) {k₁ k₂ : ℕ} (V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ) (L : Fin 3 → ℝ → TKer N JSite JSite)
    (w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (R : ℝ) (n : Fin 3) :
    Summable (fun q : QI N b k₁ k₂ => |TT b V₁ V₂ L w R n q|) ↔
      Summable fun p => |twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n p| :=
  (Φ_injective (N := N) hb k₁ k₂).summable_iff
    (f := fun P => |twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n P|) fun P hP => by
    have h : sCellPt b (P.1 0).1 ≠ 0 := fun h => hP (mem_range_Φ hb P h)
    unfold twoVertexSummand; rw [if_neg h, abs_zero]

/-! ## The regions -/

/-- The small configurations. -/
abbrev Gd (C₀ R : ℝ) {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : Prop :=
  8 * (1 + |C₀|) ≤ R ∧ 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R

/-- The shell of the cell points of the second vertex. -/
abbrev Yd (R : ℝ) {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : Prop :=
  R / 2 ≤ enorm4 (ptR q.2.1) ∧ enorm4 (ptR q.2.1) ≤ 3 * R

theorem Gd_d {C₀ R : ℝ} {k₁ k₂ : ℕ} {q : QI N b k₁ k₂} (h : Gd C₀ R q) :
    32 * cfgDist b q.1.1 ≤ R ∧ 32 * cfgDist b q.2.2.1 ≤ R ∧ 16 * qD q ≤ R := by
  obtain ⟨-, h1, h2⟩ := h
  have e1 := cfgDist_nonneg (b := b) q.1.1
  have e2 := cfgDist_nonneg (b := b) q.2.2.1
  have hc := abs_nonneg C₀
  have a1 : 32 * cfgDist b q.1.1 ≤ R := by nlinarith
  have a2 : 32 * cfgDist b q.2.2.1 ≤ R := by nlinarith
  refine ⟨a1, a2, ?_⟩
  unfold qD; linarith

theorem Gd_Y {C₀ R : ℝ} {k₁ k₂ : ℕ} {q : QI N b k₁ k₂} (h : Gd C₀ R q)
    (hs : R - C₀ * (1 + max (cfgDist b q.1.1) (cfgDist b q.2.2.1)) ≤ enorm4 (ptR q.2.1) ∧
      enorm4 (ptR q.2.1) ≤ 2 * R + C₀ * (1 + max (cfgDist b q.1.1) (cfgDist b q.2.2.1))) : Yd R q := by
  obtain ⟨h0, h1, h2⟩ := h
  set M := max (cfgDist b q.1.1) (cfgDist b q.2.2.1)
  have hM0 : 0 ≤ M := (cfgDist_nonneg _).trans (le_max_left _ _)
  have hc := abs_nonneg C₀
  have hM : 32 * (1 + |C₀|) * M ≤ R := by
    rcases le_total (cfgDist b q.1.1) (cfgDist b q.2.2.1) with h | h
    · rw [show M = cfgDist b q.2.2.1 from max_eq_right h]; exact h2
    · rw [show M = cfgDist b q.1.1 from max_eq_left h]; exact h1
  have a1 : C₀ * (1 + M) ≤ |C₀| * (1 + M) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have a2 : -(|C₀| * (1 + M)) ≤ C₀ * (1 + M) := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le C₀) (by linarith : (0 : ℝ) ≤ 1 + M)
    linarith
  have a3 : |C₀| * M ≤ R / 32 := by nlinarith
  obtain ⟨l, u⟩ := hs
  constructor <;> nlinarith

theorem not_Gd {C₀ R : ℝ} {k₁ k₂ : ℕ} {q : QI N b k₁ k₂} (h : ¬ Gd C₀ R q) :
    R ≤ 40 * (1 + |C₀|) * (1 + qD q) := by
  have e1 := cfgDist_nonneg (b := b) q.1.1
  have e2 := cfgDist_nonneg (b := b) q.2.2.1
  have hc := abs_nonneg C₀
  unfold Gd at h
  unfold qD
  by_cases a : 8 * (1 + |C₀|) ≤ R
  · by_cases b' : 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R
    · have : ¬ 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R := fun c => h ⟨a, b', c⟩
      nlinarith
    · nlinarith
  · nlinarith

theorem Yd_y {C₀ R : ℝ} (hR : 1 ≤ R) {k₁ k₂ : ℕ} {q : QI N b k₁ k₂} (h : Yd R q) :
    enorm4 (ptR q.2.1) ≤ 3 * (1 + |C₀|) * R * (1 + qD q) := by
  have := qD_nonneg q
  have hc := abs_nonneg C₀
  have : 3 * R ≤ 3 * (1 + |C₀|) * R * (1 + qD q) := by
    have h1 : (1 : ℝ) ≤ (1 + |C₀|) * (1 + qD q) := by nlinarith
    nlinarith
  linarith [h.2]

theorem supp_y {C₀ R : ℝ} (hR : 1 ≤ R) {k₁ k₂ : ℕ} {q : QI N b k₁ k₂}
    (h : enorm4 (ptR q.2.1) ≤ 2 * R + C₀ * (1 + max (cfgDist b q.1.1) (cfgDist b q.2.2.1))) :
    enorm4 (ptR q.2.1) ≤ 3 * (1 + |C₀|) * R * (1 + qD q) := by
  set M := max (cfgDist b q.1.1) (cfgDist b q.2.2.1)
  have e1 := cfgDist_nonneg (b := b) q.1.1
  have e2 := cfgDist_nonneg (b := b) q.2.2.1
  have hM : M ≤ qD q := by unfold qD; exact max_le (by linarith) (by linarith)
  have hM0 : 0 ≤ M := e1.trans (le_max_left _ _)
  have hD := qD_nonneg q
  have hc := abs_nonneg C₀
  have a1 : C₀ * (1 + M) ≤ |C₀| * (1 + qD q) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans (by nlinarith)
  have a2 : |C₀| * (1 + qD q) ≤ |C₀| * R * (1 + qD q) := by
    have := mul_le_mul_of_nonneg_left hR (mul_nonneg hc (by linarith : (0 : ℝ) ≤ 1 + qD q))
    nlinarith
  have a3 : 2 * R ≤ 2 * R * (1 + qD q) := by nlinarith
  nlinarith

/-- The support condition at `Φ q`. -/
theorem supp_TT (hb : 1 ≤ b) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ} {L : Fin 3 → ℝ → TKer N JSite JSite}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ} {C₀ : ℝ}
    (hsupp : ∀ R n c₁ c₂, 2 ≤ R → twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n (c₁, c₂) ≠ 0 →
      R - C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤
          enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
        enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤
          2 * R + C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)))
    {R : ℝ} (hR : 2 ≤ R) (n : Fin 3) (q : QI N b k₁ k₂) (h : TT b V₁ V₂ L w R n q ≠ 0) :
    R - C₀ * (1 + max (cfgDist b q.1.1) (cfgDist b q.2.2.1)) ≤ enorm4 (ptR q.2.1) ∧
      enorm4 (ptR q.2.1) ≤ 2 * R + C₀ * (1 + max (cfgDist b q.1.1) (cfgDist b q.2.2.1)) := by
  have := hsupp R n q.1.1 (shiftCfg b q.2.1 q.2.2.1) hR h
  have e : sCellPt b (q.1.1 0).1 - sCellPt b ((shiftCfg b q.2.1 q.2.2.1) 0).1 = -q.2.1 := by
    rw [q.1.2, cellPt_shiftCfg hb, zero_sub]
  rw [e, Lib.Misc.ptR_neg, Lib.Taylor.enorm4_neg, cfgDist_shift hb] at this
  exact this

/-! ## Sums of the pieces -/

theorem pieceSum (hb : 1 ≤ b) (k₁ k₂ : ℕ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (P : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (F : QI N b k₁ k₂ → ℝ) (K R : ℝ), 1 ≤ R → 0 ≤ K →
      (∀ q, |F q| ≤ K * ((1 + qD q) ^ P * Real.exp (-(a * qD q)))) →
      (∀ q, F q ≠ 0 → enorm4 (ptR q.2.1) ≤ σ * R * (1 + qD q)) →
      Summable F ∧ |∑' q, F q| ≤ M * K * R ^ 4 := by
  obtain ⟨M₀, hM₀, h⟩ := dom_sum (N := N) hb k₁ k₂ ha P
  refine ⟨M₀ * (2 * σ + 1) ^ 4, by positivity, fun F K R hR hK hF hy => ?_⟩
  obtain ⟨hs, ht⟩ := h F K (σ * R) hK (by positivity) hF hy
  refine ⟨hs, ht.trans ?_⟩
  have h1 : (2 * (σ * R) + 1) ^ 4 ≤ ((2 * σ + 1) * R) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  calc K * M₀ * (2 * (σ * R) + 1) ^ 4 ≤ K * M₀ * ((2 * σ + 1) * R) ^ 4 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hM₀)
    _ = _ := by ring

end YMFlow.M3.Proofs.TwoVertices
