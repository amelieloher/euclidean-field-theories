module

public import YMFlow.M1.Defs.GaussStep
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Periodic kernels and the Gaussian step on a pair of tori

the working note for M1, Definition 6.2 ("Periodic kernels": `F^Λ(e_1,…,e_l) = Σ_{e_2',…,e_l'} F(e_1',e_2',…)`,
with a fixed link `e_1'` above `e_1` and the sum over all links above `e_2, …, e_l`), and Statement
4.9(vi) (the step on a torus whose side is a multiple of `b`).

* `perKern L₁ L₂ K` is the periodic kernel of a kernel `K` of `ℤ⁴`, with first argument on the torus of
  side `L₁` (the fixed lift is the representative in `{0,…,L₁-1}⁴`) and second argument on the torus of
  side `L₂`; it is a `tsum` over the fibre of the projection, total. `perKern_act`: on torus fields it
  acts as `K` acts on their periodic extensions; `perKern_eq_tsum_translates`: the fibre sum is the sum
  over the translates by `L₂ ℤ⁴`.
* The torus step is finite-dimensional linear algebra: `stepMatT` is the compression of
  `K^Λ + T̄*T̄` to the links outside the tree, `gammaT` its inverse (`Matrix.inv`, total) extended by
  zero, `jmapT = Γ^Λ T̄*`, `primeT = 1 - T̄ J^Λ`. `stepEnergyT_min`: if `stepMatT` is positive definite,
  the torus energy `½⟨A,K^ΛA⟩ + ½‖B - T̄A‖²` on the fields vanishing on the tree is minimal exactly at
  `J^Λ B`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace YMFlow

/-! ## Lifts and periodic kernels -/

/-- The lift of a torus link to `ℤ⁴`: base point in `{0,…,L-1}⁴`, the direction kept. -/
def liftLink {L : ℕ+} (e : Link (Torus L)) : Link ℤ := (liftPt e.1, e.2)

theorem projLink_liftLink {L : ℕ+} (e : Link (Torus L)) : projLink L (liftLink e) = e := by
  obtain ⟨x, i⟩ := e
  show (proj L (liftPt x), i) = (x, i)
  congr 1
  funext k
  simp [proj, liftPt]

/-- The periodic kernel `K^Λ(e, f) = Σ_{f' above f} K(e', f')` of a kernel of `ℤ⁴` (note,
Definition 6.2), with `e'` the lift of `e` in `{0,…,L₁-1}⁴`; the first argument lives on the torus of
side `L₁`, the second on the torus of side `L₂` (fine and coarse sides for `J`, `T̄`; equal sides for
`K`, `Γ`). The note uses it only for kernels invariant under the translations of the relevant period,
for which the choice of `e'` does not matter, and with summable rows, for which the `tsum` converges. -/
def perKern (L₁ L₂ : ℕ+) (K : Link ℤ → Link ℤ → ℝ) (e : Link (Torus L₁)) (f : Link (Torus L₂)) :
    ℝ :=
  ∑' f' : (projLink L₂ ⁻¹' {f}), K (liftLink e) f'

/-- The periodic kernel acts on torus fields as the kernel on `ℤ⁴` acts on their periodic extensions
(note, Definition 6.2), when the row of `K` against the periodic field is summable. -/
theorem perKern_act (L₁ L₂ : ℕ+) (K : Link ℤ → Link ℤ → ℝ) (e : Link (Torus L₁))
    (A : Link (Torus L₂) → ℝ)
    (hs : Summable fun f' : Link ℤ => K (liftLink e) f' * periodic L₂ A f') :
    ∑ f, perKern L₁ L₂ K e f * A f = ∑' f', K (liftLink e) f' * periodic L₂ A f' := by
  have h := hs.hasSum.tsum_fiberwise (projLink L₂)
  rw [← (hasSum_fintype _).unique h]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold perKern
  rw [← tsum_mul_right]
  refine tsum_congr fun b => ?_
  have hb : projLink L₂ b.1 = f := b.2
  simp [periodic, hb]

/-- The element of the fibre above `f` at the translate by `L v`. -/
def fibreOf (L : ℕ+) (f : Link (Torus L)) (v : Pt ℤ) : (projLink L ⁻¹' {f}) :=
  ⟨(liftPt f.1 + (L : ℤ) • v, f.2), by
    obtain ⟨x, i⟩ := f
    show (proj L (liftPt x + (L : ℤ) • v), i) = (x, i)
    congr 1
    funext k
    simp [proj, liftPt]⟩

/-- The fibre of the projection above `f` is the set of translates of the lift of `f` by `L ℤ⁴`. -/
def fibreEquiv (L : ℕ+) (f : Link (Torus L)) : Pt ℤ ≃ (projLink L ⁻¹' {f}) where
  toFun := fibreOf L f
  invFun g := fun k => (g.1.1 k - liftPt f.1 k) / (L : ℤ)
  left_inv v := by
    funext k
    simp [fibreOf, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (PNat.ne_zero L))]
  right_inv g := by
    obtain ⟨⟨y, i⟩, hg⟩ := g
    have hg' : projLink L (y, i) = f := hg
    apply Subtype.ext
    simp only [fibreOf]
    have hi : i = f.2 := by rw [← hg']; rfl
    have hy : ∀ k, (L : ℤ) ∣ y k - liftPt f.1 k := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : ((y k : ℤ) : ZMod L) = f.1 k := by rw [← hg']; rfl
      simp [liftPt, this]
    refine Prod.ext ?_ hi.symm
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hy k)]
    ring

/-- The periodic kernel is the sum over the translates of the second argument by the period:
`K^Λ(e,f) = Σ_{v ∈ ℤ⁴} K(e', f' + L₂ v)` with `e'`, `f'` the lifts (the form used in the proof of
Statement 8.7, Step 4). -/
theorem perKern_eq_tsum_translates (L₁ L₂ : ℕ+) (K : Link ℤ → Link ℤ → ℝ) (e : Link (Torus L₁))
    (f : Link (Torus L₂)) :
    perKern L₁ L₂ K e f = ∑' v : Pt ℤ, K (liftLink e) (liftPt f.1 + (L₂ : ℤ) • v, f.2) := by
  unfold perKern
  rw [← (fibreEquiv L₂ f).tsum_eq]
  rfl

/-! ## The tree, `T̄` and the step on a pair of tori -/

/-- The tree `𝒯` on a torus whose side is a multiple of `b`: the image of the tree of `ℤ⁴` (whose
residues modulo `b` are well defined there). -/
def inTreeT (b : ℕ) {L : ℕ+} (e : Link (Torus L)) : Prop := inTree b (liftLink e)

instance (b : ℕ) (L : ℕ+) : DecidablePred (inTreeT b (L := L)) := fun e => by
  unfold inTreeT; infer_instance

/-- The links of the fine torus outside the tree. -/
abbrev FreeT (b : ℕ) (L : ℕ+) : Type := {e : Link (Torus L) // ¬ inTreeT b e}

/-- The periodic kernel of `T̄` (note, Definition 6.2: "`(T̄A)_f = (T̄ per A)_{f'}` for a link `f'`
of `ℤ⁴` above the coarse link `f`; this is the periodic kernel of `T̄`"): the coefficient of the fine
link `e` in `(T̄A)_f`. Used with `Lf = b Lc`. -/
def TbT (p : BlockParams) (Lc Lf : ℕ+) (f : Link (Torus Lc)) (e : Link (Torus Lf)) : ℝ :=
  p.Tb (periodic Lf (Pi.single e 1)) (liftLink f)

/-- The matrix of `T̄` from the free fine links to the coarse links. -/
def TbMat (p : BlockParams) (Lc Lf : ℕ+) : Matrix (Link (Torus Lc)) (FreeT p.b Lf) ℝ :=
  fun f e => TbT p Lc Lf f e.1

/-- The periodic kernel `K^Λ` restricted to the free links. -/
def KMat (p : BlockParams) (Lf : ℕ+) (K : Kern) : Matrix (FreeT p.b Lf) (FreeT p.b Lf) ℝ :=
  fun e e' => perKern Lf Lf K e.1 e'.1

/-- The compression `M^Λ` of `K^Λ + T̄*T̄` to the free links of the fine torus (note, Definition 4.1,
Statement 4.9(vi)). -/
def stepMatT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) : Matrix (FreeT p.b Lf) (FreeT p.b Lf) ℝ :=
  KMat p Lf K + (TbMat p Lc Lf)ᵀ * TbMat p Lc Lf

/-- `Γ^Λ = (M^Λ)⁻¹`, extended by zero to the links of the tree. `Matrix.inv` is total (it is `0` if
the matrix is singular); 4.9(vi) states that `M^Λ` is invertible, and `stepEnergyT_min` shows the
meaning when `M^Λ` is positive definite. -/
def gammaT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (e e' : Link (Torus Lf)) : ℝ :=
  if h : ¬ inTreeT p.b e ∧ ¬ inTreeT p.b e' then (stepMatT p Lc Lf K)⁻¹ ⟨e, h.1⟩ ⟨e', h.2⟩ else 0

/-- `J^Λ = Γ^Λ T̄*` (Statement 4.9(i),(vi)). -/
def jmapT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (e : Link (Torus Lf)) (f : Link (Torus Lc)) :
    ℝ :=
  ∑ e', gammaT p Lc Lf K e e' * TbT p Lc Lf f e'

/-- `(K')^Λ = 1 - T̄ J^Λ` (Statement 4.9(i),(vi), (e.square)). -/
def primeT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (f f' : Link (Torus Lc)) : ℝ :=
  (if f = f' then 1 else 0) - ∑ e, TbT p Lc Lf f e * jmapT p Lc Lf K e f'

/-- The torus energy `½⟨A, K^Λ A⟩ + ½‖B - T̄A‖²` of a fine field `A` vanishing on the tree (given by
its values `x` on the free links) and a coarse field `B` (note, Definition 6.2, `Y_0`). -/
def stepEnergyT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (B : Link (Torus Lc) → ℝ)
    (x : FreeT p.b Lf → ℝ) : ℝ :=
  x ⬝ᵥ (KMat p Lf K *ᵥ x) / 2 + (B - TbMat p Lc Lf *ᵥ x) ⬝ᵥ (B - TbMat p Lc Lf *ᵥ x) / 2

/-- The field `J^Λ B` on the free links. -/
def jFieldT (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (B : Link (Torus Lc) → ℝ) :
    FreeT p.b Lf → ℝ :=
  fun e => ∑ f, jmapT p Lc Lf K e.1 f * B f

theorem jFieldT_eq (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (B : Link (Torus Lc) → ℝ) :
    jFieldT p Lc Lf K B = (stepMatT p Lc Lf K)⁻¹ *ᵥ ((TbMat p Lc Lf)ᵀ *ᵥ B) := by
  funext e
  simp only [jFieldT, jmapT, Matrix.mulVec, dotProduct, Matrix.transpose_apply, TbMat,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e' : Link (Torus Lf) => ¬ inTreeT p.b e')]
  have h0 : ∑ e' : {e' : Link (Torus Lf) // ¬¬ inTreeT p.b e'},
      ∑ f, gammaT p Lc Lf K e.1 e'.1 * TbT p Lc Lf f e'.1 * B f = 0 := by
    refine Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun f _ => ?_
    simp [gammaT, e'.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun f _ => ?_
  simp [gammaT, e.2, e'.2]
  ring

/-- **The minimum of the torus step is attained exactly at `J^Λ B`** (note, Definition 4.1 and
Statement 4.9(i),(vi)): if `M^Λ` is positive definite, then for every field `x` on the free links
`E(J^Λ B) ≤ E(x)`, with equality only for `x = J^Λ B`. -/
theorem stepEnergyT_min (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (B : Link (Torus Lc) → ℝ)
    (hM : (stepMatT p Lc Lf K).PosDef) (x : FreeT p.b Lf → ℝ) :
    stepEnergyT p Lc Lf K B (jFieldT p Lc Lf K B) ≤ stepEnergyT p Lc Lf K B x ∧
      (stepEnergyT p Lc Lf K B x = stepEnergyT p Lc Lf K B (jFieldT p Lc Lf K B) →
        x = jFieldT p Lc Lf K B) := by
  classical
  set M := stepMatT p Lc Lf K with hMdef
  set T := TbMat p Lc Lf
  set Kf := KMat p Lf K
  set c := Tᵀ *ᵥ B with hc
  set x0 := jFieldT p Lc Lf K B with hx0
  have hx0' : x0 = M⁻¹ *ᵥ c := jFieldT_eq p Lc Lf K B
  have hTt : ∀ v w, v ⬝ᵥ (Tᵀ *ᵥ w) = (T *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  -- the energy as a quadratic function
  have hE : ∀ y, stepEnergyT p Lc Lf K B y = y ⬝ᵥ (M *ᵥ y) / 2 - y ⬝ᵥ c + B ⬝ᵥ B / 2 := by
    intro y
    have hMy : M *ᵥ y = Kf *ᵥ y + Tᵀ *ᵥ (T *ᵥ y) := by
      rw [hMdef, stepMatT, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    simp only [stepEnergyT]
    rw [hMy, dotProduct_add, hTt, hc, hTt]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm B (T *ᵥ y)]
    ring
  -- symmetry and the normal equation
  have hsymm : ∀ u v, u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    intro u v
    have hH : Mᵀ = M := by
      have := hM.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  have hnorm : M *ᵥ x0 = c := by
    rw [hx0', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  -- the square completion
  have hsq : stepEnergyT p Lc Lf K B x - stepEnergyT p Lc Lf K B x0 =
      (x - x0) ⬝ᵥ (M *ᵥ (x - x0)) / 2 := by
    rw [hE, hE]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [hsymm x0 x, hnorm]
    rw [dotProduct_comm x0 c]
    ring
  have hpos : ∀ y : FreeT p.b Lf → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (M *ᵥ y) := by
    intro y hy
    have := hM.dotProduct_mulVec_pos hy
    simpa using this
  refine ⟨?_, fun heq => ?_⟩
  · by_cases hxy : x - x0 = 0
    · rw [sub_eq_zero.1 hxy]
    · have := hpos _ hxy
      linarith
  · by_contra hne
    have := hpos (x - x0) (sub_ne_zero.2 hne)
    linarith

end YMFlow
