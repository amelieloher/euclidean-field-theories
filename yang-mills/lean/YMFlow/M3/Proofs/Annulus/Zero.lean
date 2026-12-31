module

public import YMFlow.M3.Statements.Slope
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Misc.PI1

/-!
# l.annulus, helper: `𝔄_R` vanishes off the annulus `R ≤ |x| ≤ 2R` (B:955)

`χ` is one on `[0,1]` and zero on `[4,∞)`, so `χ^{⟨q⟩}` (`q ≥ 1`) vanishes for `0 < |x| < R` and `|x| > 2R`, and
`χ_R(x) - χ_R(y)` vanishes for `x`, `y` both inside or both outside. Every term of `𝔄_R(x)` contains one of these:
`χ^{⟨1⟩}(x)`, `G̊^χ(x)`, `N̊^χ(±x)`, or the line `G̊^χ_x`, which vanishes near `x` with its derivatives.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ} {R : ℝ}

/-! ## The cutoff -/

lemma enorm4_lt_iff {y : Dir → ℝ} (hR : 0 < R) : enorm4 y < R ↔ esq y / R ^ 2 < 1 := by
  rw [enorm4, Real.sqrt_lt' hR, div_lt_one (by positivity)]

lemma lt_enorm4_iff {y : Dir → ℝ} (hR : 0 < R) : 2 * R < enorm4 y ↔ 4 < esq y / R ^ 2 := by
  rw [enorm4, Real.lt_sqrt (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma chiR_in (hχ : IsCutoff χ) (hR : 0 < R) {y : Dir → ℝ} (hy : enorm4 y < R) : chiR χ R y = 1 :=
  hχ.2.2.1 _ (div_nonneg (YMFlow.Lib.Misc.esq_nonneg y) (by positivity)) ((enorm4_lt_iff hR).1 hy).le

lemma chiR_out (hχ : IsCutoff χ) (hR : 0 < R) {y : Dir → ℝ} (hy : 2 * R < enorm4 y) : chiR χ R y = 0 :=
  hχ.2.2.2 _ ((lt_enorm4_iff hR).1 hy).le

private lemma iteratedDeriv_chi_zero (hχ : IsCutoff χ) {q : ℕ} (hq : q ≠ 0) {s : ℝ}
    (hs : (0 < s ∧ s < 1) ∨ 4 < s) : iteratedDeriv q χ s = 0 := by
  rcases hs with ⟨h0, h1⟩ | h4
  · have : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds h0 h1] with u hu
      exact hχ.2.2.1 u hu.1.le hu.2.le
    rw [this.iteratedDeriv_eq, iteratedDeriv_const, if_neg hq]
  · have : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h4] with u hu
      exact hχ.2.2.2 u (le_of_lt hu)
    rw [this.iteratedDeriv_eq, iteratedDeriv_const, if_neg hq]

/-- The region off the annulus: `0 < |y| < R` or `|y| > 2R`. -/
def OffA (R : ℝ) (y : Dir → ℝ) : Prop := (y ≠ 0 ∧ enorm4 y < R) ∨ 2 * R < enorm4 y

lemma chiBr_off (hχ : IsCutoff χ) (hR : 0 < R) {q : ℕ} (hq : q ≠ 0) {y : Dir → ℝ} (hy : OffA R y) :
    chiBr χ R q y = 0 := by
  unfold chiBr
  rw [iteratedDeriv_chi_zero hχ hq, mul_zero]
  rcases hy with ⟨h0, h1⟩ | h2
  · exact Or.inl ⟨div_pos (YMFlow.Lib.Misc.esq_pos h0) (by positivity), (enorm4_lt_iff hR).1 h1⟩
  · exact Or.inr ((lt_enorm4_iff hR).1 h2)

lemma offA_neg {y : Dir → ℝ} (hy : OffA R y) : OffA R (-y) := by
  unfold OffA at *
  rw [YMFlow.Lib.Taylor.enorm4_neg, neg_ne_zero]; exact hy

/-! ## Lines which vanish near a point -/

lemma posDeriv_zero {ι κ : Type} {f : (Dir → ℝ) → Matrix ι κ ℝ} {y : Dir → ℝ} (h : f =ᶠ[𝓝 y] 0) (i : Dir) :
    posDeriv f i y = 0 := by
  funext a c
  have ht : Tendsto (fun s : ℝ => y + s • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun s : ℝ => y + s • Pi.single i (1 : ℝ)) := by fun_prop
    simpa using this.tendsto 0
  have h2 : (fun s : ℝ => f (y + s • Pi.single i 1) a c) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually h] with s hs
    simp [hs]
  simp only [posDeriv, h2.deriv_eq, deriv_const, Matrix.zero_apply]

lemma Dop1_zero {κ : Type} {X : Lie N} {t : ℝ} {f : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ} {y : Dir → ℝ}
    (h : f =ᶠ[𝓝 y] 0) (i : Dir) : Dop1 X t f i y = 0 := by
  simp [Dop1, posDeriv_zero h, h.eq_of_nhds]

lemma Dop2_zero {κ : Type} {X : Lie N} {t : ℝ} {f : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ} {y : Dir → ℝ}
    (h : f =ᶠ[𝓝 y] 0) (i : Dir) : Dop2 X t f i y = 0 := by
  simp [Dop2, posDeriv_zero h, h.eq_of_nhds]

lemma Dop2_zero_nhds {κ : Type} {X : Lie N} {t : ℝ} {f : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ}
    {y : Dir → ℝ} (h : f =ᶠ[𝓝 y] 0) (i : Dir) : (fun z => Dop2 X t f i z) =ᶠ[𝓝 y] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact Dop2_zero hz i

lemma vgraphFactor_zero {X : Lie N} {L : MatLine N} {x : Dir → ℝ} {t : ℝ}
    (h : ∀ k l : Dir, L t k l =ᶠ[𝓝 x] 0) (b : Fin 3) (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) :
    vgraphFactor X L b σ i j i' j' t x = 0 := by
  unfold vgraphFactor
  simp only
  set f0 := L t (![j, i, j] b) (![j', i', j'] (σ b))
  have h0 : f0 =ᶠ[𝓝 x] 0 := h _ _
  have h2 : (fun y => Dop2 X t f0 i' y) =ᶠ[𝓝 x] 0 := Dop2_zero_nhds h0 i'
  by_cases hs : σ b = 0 <;> simp only [hs, ↓reduceIte] <;> by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte]
  · exact Dop1_zero h2 i
  · exact h2.eq_of_nhds
  · exact Dop1_zero h0 i
  · exact h0.eq_of_nhds

lemma cPair_zero₀ (L1 L2 : LieEnd N) : cPair 0 L1 L2 = 0 := by simp [cPair]
lemma cPair_zero₁ (L0 L2 : LieEnd N) : cPair L0 0 L2 = 0 := by simp [cPair]
lemma cPair_zero₂ (L0 L1 : LieEnd N) : cPair L0 L1 0 = 0 := by simp [cPair]

/-! ## The terms of `𝔄_R` -/

lemma gchiCirc_off (hχ : IsCutoff χ) (hR : 0 < R) {y : Dir → ℝ} (hy : OffA R y) (X : Lie N) (t : ℝ)
    (i j : Dir) : GchiCirc χ X t R i j y = 0 := by
  simp [GchiCirc, chiBr_off hχ hR one_ne_zero hy]

lemma nchiCirc_off (hχ : IsCutoff χ) (hR : 0 < R) {y : Dir → ℝ} (hy : OffA R y) (X : Lie N) (t : ℝ)
    (j : Dir) : NchiCirc χ X t R j y = 0 := by
  simp [NchiCirc, chiBr_off hχ hR one_ne_zero hy, chiBr_off hχ hR two_ne_zero hy]

lemma gx_zero (hχ : IsCutoff χ) (hR : 0 < R) {x : Dir → ℝ} (hx : OffA R x) (X : Lie N) (t : ℝ)
    (k l : Dir) : GchiLine χ X t R x k l =ᶠ[𝓝 x] 0 := by
  rcases hx with ⟨h0, h1⟩ | h2
  · have hU : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ enorm4 y < R :=
      (isOpen_ne.inter (isOpen_lt YMFlow.Lib.Misc.continuous_enorm4 continuous_const)).mem_nhds ⟨h0, h1⟩
    filter_upwards [hU] with y hy
    simp [GchiLine, gchiCirc_off hχ hR (Or.inl hy), chiR_in hχ hR h1, chiR_in hχ hR hy.2]
  · have hU : ∀ᶠ y in 𝓝 x, 2 * R < enorm4 y :=
      (isOpen_lt continuous_const YMFlow.Lib.Misc.continuous_enorm4).mem_nhds h2
    filter_upwards [hU] with y hy
    simp [GchiLine, gchiCirc_off hχ hR (Or.inr hy), chiR_out hχ hR h2, chiR_out hχ hR hy]

lemma Vgraph_zero {X : Lie N} {x : Dir → ℝ} {G : Fin 3 → MatLine N} {b₀ : Fin 3}
    (h : ∀ t k l, G b₀ t k l =ᶠ[𝓝 x] 0) : Vgraph X x G = 0 := by
  have : ∀ σ i j i' j', (fun t => cPair (vgraphFactor X (G 0) 0 σ i j i' j' t x)
      (vgraphFactor X (G 1) 1 σ i j i' j' t x) (vgraphFactor X (G 2) 2 σ i j i' j' t x)) = fun _ => 0 := by
    intro σ i j i' j'
    funext t
    obtain rfl | rfl | rfl : b₀ = 0 ∨ b₀ = 1 ∨ b₀ = 2 := by fin_cases b₀ <;> simp
    · rw [vgraphFactor_zero (h t) 0 σ i j i' j', cPair_zero₀]
    · rw [vgraphFactor_zero (h t) 1 σ i j i' j', cPair_zero₁]
    · rw [vgraphFactor_zero (h t) 2 σ i j i' j', cPair_zero₂]
  simp only [Vgraph, this, YMFlow.Lib.Taylor.taylorCoeff_zero_fun, Finset.sum_const_zero, mul_zero]

/-- **`𝔄_R` vanishes off the annulus** `R ≤ |x| ≤ 2R` (B:955). -/
theorem Aint_off (hχ : IsCutoff χ) (hR : 0 < R) (X : Lie N) {x : Dir → ℝ}
    (hx : ¬(R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R)) : Aint χ X R x = 0 := by
  by_cases h0 : x = 0
  · simp [Aint, h0]
  have hoff : OffA R x := by
    rw [not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr h
  have hG : ∀ t k l, GchiLine χ X t R x k l =ᶠ[𝓝 x] 0 := gx_zero hχ hR hoff X
  rw [Aint, if_neg h0]
  simp only
  rw [Vgraph_zero (b₀ := 0) (fun t k l => hG t k l), Vgraph_zero (b₀ := 1) (fun t k l => hG t k l),
    Vgraph_zero (b₀ := 2) (fun t k l => hG t k l), chiBr_off hχ hR one_ne_zero hoff]
  simp [Ngraph, NchiStar, nchiCirc_off hχ hR (offA_neg hoff), nchiCirc_off hχ hR hoff,
    gchiCirc_off hχ hR hoff, cPair_zero₀, cPair_zero₁, cPair_zero₂, YMFlow.Lib.Taylor.taylorCoeff_zero_fun]

end YMFlow.M3.Proofs.Annulus
