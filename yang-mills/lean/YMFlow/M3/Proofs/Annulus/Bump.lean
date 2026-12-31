module

public import YMFlow.M3.Proofs.Annulus.IdGen
public import YMFlow.M3.Proofs.Annulus.Smooth
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Misc.PI1

/-!
# l.annulus, helper: lines made smooth away from `x`, and the locality of `𝔙_x`

`bumpX χ x y = 1 - χ(16|y|²/|x|²)` vanishes for `|y| ≤ |x|/4` and is one for `|y| ≥ |x|/2`; a line smooth at
`y ≠ 0` times `bumpX` is smooth everywhere (`cd_bump_line`). `𝔙_x` only depends on the lines near `x`
(`Vgraph_congr`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The bump: zero near `0`, one near `x`. -/
def bumpX (χ : ℝ → ℝ) (x y : Dir → ℝ) : ℝ := 1 - χ (16 * esq y / esq x)

lemma cd_bumpX (hχ : IsCutoff χ) (x : Dir → ℝ) : ContDiff ℝ ∞ (bumpX χ x) :=
  contDiff_const.sub (hχ.1.comp ((contDiff_const.mul Lib.Torus.contDiff_esq).div_const _))

lemma bumpX_one (hχ : IsCutoff χ) {x y : Dir → ℝ} (hx : x ≠ 0) (h : enorm4 x / 2 ≤ enorm4 y) :
    bumpX χ x y = 1 := by
  have hx0 : 0 < esq x := YMFlow.Lib.Misc.esq_pos hx
  have h4 : 4 ≤ 16 * esq y / esq x := by
    rw [le_div_iff₀ hx0, Lib.Misc.esq_eq_sq, Lib.Misc.esq_eq_sq]
    have h0 : 0 ≤ enorm4 x := YMFlow.Lib.Misc.enorm4_nonneg x
    nlinarith
  unfold bumpX
  rw [hχ.2.2.2 _ h4, sub_zero]

lemma bumpX_zero (hχ : IsCutoff χ) {x y : Dir → ℝ} (h : enorm4 y < enorm4 x / 4) : bumpX χ x y = 0 := by
  have h0 : 0 ≤ 16 * esq y / esq x :=
    div_nonneg (mul_nonneg (by norm_num) (YMFlow.Lib.Misc.esq_nonneg y)) (YMFlow.Lib.Misc.esq_nonneg x)
  have h1 : 16 * esq y / esq x ≤ 1 := by
    rcases (YMFlow.Lib.Misc.esq_nonneg x).eq_or_lt with hx | hx
    · rw [← hx, div_zero]; norm_num
    · rw [div_le_iff₀ hx, Lib.Misc.esq_eq_sq, Lib.Misc.esq_eq_sq]
      have hy : 0 ≤ enorm4 y := YMFlow.Lib.Misc.enorm4_nonneg y
      nlinarith
  unfold bumpX
  rw [hχ.2.2.1 _ h0 h1, sub_self]

/-- A line smooth at `y ≠ 0`, times the bump, is smooth. -/
lemma cd_bump_line (hχ : IsCutoff χ) (x : Dir → ℝ) {M : ℝ → (Dir → ℝ) → ℝ}
    (hM : ∀ t y, y ≠ 0 → ContDiffAt ℝ ∞ (fun z : ℝ × (Dir → ℝ) => M z.1 z.2) (t, y)) :
    ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => bumpX χ x z.2 * M z.1 z.2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have e : (fun z : ℝ × (Dir → ℝ) => bumpX χ 0 z.2 * M z.1 z.2) = fun _ => 0 := by
      funext z
      have : esq (0 : Dir → ℝ) = 0 := by simp [esq]
      simp [bumpX, this, hχ.2.2.1 0 le_rfl zero_le_one]
    rw [e]; exact contDiff_const
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, y⟩
  rcases eq_or_ne y 0 with rfl | hy
  · have hpos : 0 < enorm4 x / 4 := by
      have := YMFlow.Lib.Misc.esq_pos hx
      have : 0 < enorm4 x := Real.sqrt_pos.2 this
      linarith
    have hO : IsOpen {z : ℝ × (Dir → ℝ) | enorm4 z.2 < enorm4 x / 4} :=
      isOpen_lt (YMFlow.Lib.Misc.continuous_enorm4.comp continuous_snd) continuous_const
    have hmem : ((t, 0) : ℝ × (Dir → ℝ)) ∈ {z : ℝ × (Dir → ℝ) | enorm4 z.2 < enorm4 x / 4} := by
      show enorm4 (0 : Dir → ℝ) < enorm4 x / 4
      rw [YMFlow.Lib.Misc.enorm4_zero]; exact hpos
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hmem] with z hz
    rw [bumpX_zero hχ hz, zero_mul]
  · exact ((cd_bumpX hχ x).comp contDiff_snd).contDiffAt.mul (hM t y hy)

/-! ## Locality of the derivatives and of `𝔙_x` -/

lemma posDeriv_congr {ι κ : Type} {f f' : (Dir → ℝ) → Matrix ι κ ℝ} {O : Set (Dir → ℝ)} (hO : IsOpen O)
    (h : ∀ z ∈ O, f z = f' z) (i : Dir) {y : Dir → ℝ} (hy : y ∈ O) : posDeriv f i y = posDeriv f' i y := by
  funext a c
  unfold posDeriv
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Continuous fun s : ℝ => y + s • (Pi.single i 1 : Dir → ℝ) := by fun_prop
  have : (fun s : ℝ => y + s • (Pi.single i 1 : Dir → ℝ)) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hy)
  filter_upwards [this] with s hs
  rw [h _ hs]

lemma Dop1_congr {κ : Type} (X : Lie N) (t : ℝ) {f f' : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ} {O : Set (Dir → ℝ)}
    (hO : IsOpen O) (h : ∀ z ∈ O, f z = f' z) (i : Dir) {y : Dir → ℝ} (hy : y ∈ O) :
    Dop1 X t f i y = Dop1 X t f' i y := by
  unfold Dop1; rw [posDeriv_congr hO h i hy, h y hy]

lemma Dop2_congr {κ : Type} (X : Lie N) (t : ℝ) {f f' : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ} {O : Set (Dir → ℝ)}
    (hO : IsOpen O) (h : ∀ z ∈ O, f z = f' z) (i : Dir) {y : Dir → ℝ} (hy : y ∈ O) :
    Dop2 X t f i y = Dop2 X t f' i y := by
  unfold Dop2; rw [posDeriv_congr hO h i hy, h y hy]

lemma vgraphFactor_congr (X : Lie N) {G G' : MatLine N} {O : Set (Dir → ℝ)} (hO : IsOpen O)
    (h : ∀ t i j, ∀ z ∈ O, G t i j z = G' t i j z) (b : Fin 3) (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir)
    (t : ℝ) {x : Dir → ℝ} (hx : x ∈ O) : vgraphFactor X G b σ i j i' j' t x = vgraphFactor X G' b σ i j i' j' t x := by
  unfold vgraphFactor
  have h0 : ∀ z ∈ O, G t ((![j, i, j] : Fin 3 → Dir) b) ((![j', i', j'] : Fin 3 → Dir) (σ b)) z =
      G' t ((![j, i, j] : Fin 3 → Dir) b) ((![j', i', j'] : Fin 3 → Dir) (σ b)) z := fun z hz => h t _ _ z hz
  have h1 : ∀ z ∈ O, (if σ b = 0 then fun y => Dop2 X t (G t ((![j, i, j] : Fin 3 → Dir) b)
      ((![j', i', j'] : Fin 3 → Dir) (σ b))) i' y else G t ((![j, i, j] : Fin 3 → Dir) b)
        ((![j', i', j'] : Fin 3 → Dir) (σ b))) z =
      (if σ b = 0 then fun y => Dop2 X t (G' t ((![j, i, j] : Fin 3 → Dir) b)
        ((![j', i', j'] : Fin 3 → Dir) (σ b))) i' y else G' t ((![j, i, j] : Fin 3 → Dir) b)
          ((![j', i', j'] : Fin 3 → Dir) (σ b))) z := fun z hz => by
    split_ifs
    · exact Dop2_congr X t hO h0 i' hz
    · exact h0 z hz
  simp only
  by_cases hb : b = 0
  · rw [if_pos hb, if_pos hb]; exact Dop1_congr X t hO h1 i hx
  · rw [if_neg hb, if_neg hb]; exact h1 x hx

/-- **`𝔙_x` depends only on the lines near `x`.** -/
lemma Vgraph_congr (X : Lie N) {G G' : Fin 3 → MatLine N} {O : Set (Dir → ℝ)} (hO : IsOpen O)
    (h : ∀ b t i j, ∀ z ∈ O, G b t i j z = G' b t i j z) {x : Dir → ℝ} (hx : x ∈ O) :
    Vgraph X x G = Vgraph X x G' := by
  have e : ∀ (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) (t : ℝ),
      cPair (vgraphFactor X (G 0) 0 σ i j i' j' t x) (vgraphFactor X (G 1) 1 σ i j i' j' t x)
        (vgraphFactor X (G 2) 2 σ i j i' j' t x) =
      cPair (vgraphFactor X (G' 0) 0 σ i j i' j' t x) (vgraphFactor X (G' 1) 1 σ i j i' j' t x)
        (vgraphFactor X (G' 2) 2 σ i j i' j' t x) := fun σ i j i' j' t => by
    rw [vgraphFactor_congr X hO (h 0) 0 σ i j i' j' t hx, vgraphFactor_congr X hO (h 1) 1 σ i j i' j' t hx,
      vgraphFactor_congr X hO (h 2) 2 σ i j i' j' t hx]
  unfold Vgraph
  simp only [e]

end YMFlow.M3.Proofs.Annulus
