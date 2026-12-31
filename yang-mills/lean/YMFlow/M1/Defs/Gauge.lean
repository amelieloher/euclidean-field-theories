module

public import YMFlow.Defs.Field
public import YMFlow.Defs.Group
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Paths, the tree gauge, the logarithm, and the fields of Definition 8.1 and Statement 8.4

the working note for M1, Definition 5.12 (the tree gauge, quoting sections/12-local.tex:30-38), Definition
8.1 (`𝒲^s`, `𝒲_0`, `φ_A`), Statement 8.4 (the fields `B_{m'}`), and the logarithm of Statement 2.8.

* `segProd`, `pathProd`: the ordered product of a field with values in any group along the path from
  `o` to `o + z` which changes the coordinates `x_1, …, x_4` one after the other; a link traversed
  against its orientation contributes the inverse. With the group `Multiplicative M` of an additive
  group the product is the signed sum (`phiA`).
* `treeGaugeZ`: the tree gauge of a cube of `ℤ⁴`; `treeGaugeZ_tree` shows that the gauged field is one
  on the links of the tree (`x_l = o_l` for `l > i`).
* `loopHol`: the holonomy `U[o,x] U_e U[o,x']⁻¹` of the loop of a link.
* `logSU`: the logarithm, the power series `Σ_k (-1)^k (V-1)^{k+1}/(k+1)` projected to the Lie algebra
  (`skewPart`, the identity on the Lie algebra: `skewPart_of_mem`); `LogRadius N c₁` records the
  properties of the radius `c₁` of Statement 2.8.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {R : Type} [CommRing R]

/-! ## Products along paths -/

/-- The product `U(p,i) U(p+e_i,i) ⋯ U(p+(k-1)e_i,i)` along `k` steps in the direction `+e_i`. -/
def segPos {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) : ℕ → G
  | 0 => 1
  | k + 1 => segPos U p i k * U (p + (k : R) • unit i, i)

/-- The product `U(p-e_i,i)⁻¹ U(p-2e_i,i)⁻¹ ⋯ U(p-k e_i,i)⁻¹` along `k` steps in the direction `-e_i`. -/
def segNeg {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) : ℕ → G
  | 0 => 1
  | k + 1 => segNeg U p i k * (U (p - ((k + 1 : ℕ) : R) • unit i, i))⁻¹

/-- The product along the straight path from `p` to `p + t e_i`, `t ∈ ℤ`. -/
def segProd {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) (t : ℤ) : G :=
  if 0 ≤ t then segPos U p i t.toNat else segNeg U p i (-t).toNat

/-- The point `o + Σ_{l<k} z_l e_l` reached after the first `k` coordinates. -/
def pathPt (o : Pt R) (z : Pt ℤ) (k : ℕ) : Pt R :=
  o + ∑ l : Dir, if (l : ℕ) < k then ((z l : ℤ) : R) • unit l else 0

/-- `U[o, o+z]`: the product of `U` along the path from `o` to `o + z` which changes the coordinates
`x_1, …, x_4` one after the other, in this order (note, Definition 5.12). -/
def pathProd {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) : G :=
  segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1) *
    segProd U (pathPt o z 2) 2 (z 2) * segProd U (pathPt o z 3) 3 (z 3)

/-- The holonomy `U[o,x] U_e U[o,x']⁻¹` of the loop of the link `e = (o + z, i)` from `x = o + z` to
`x' = x + e_i` (note, Definition 5.12). -/
def loopHol {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) (i : Dir) : G :=
  pathProd U o z * U (o + (fun k => ((z k : ℤ) : R)), i) * (pathProd U o (z + unit i))⁻¹

theorem segProd_zero {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) :
    segProd U p i 0 = 1 := by
  simp [segProd, segPos]

/-- One more step in the direction `+e_i`. -/
theorem segProd_succ {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) {t : ℤ}
    (ht : 0 ≤ t) : segProd U p i (t + 1) = segProd U p i t * U (p + ((t : ℤ) : R) • unit i, i) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  have h1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
  simp only [segProd, if_pos h1, if_pos ht]
  have e1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [e1, Int.toNat_natCast, segPos]
  simp

/-- One step back from a negative end point. -/
theorem segProd_neg {G : Type} [Group G] (U : Link R → G) (p : Pt R) (i : Dir) {t : ℤ}
    (ht : t < 0) :
    segProd U p i t = segProd U p i (t + 1) * (U (p + ((t : ℤ) : R) • unit i, i))⁻¹ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = -((k : ℤ) + 1) := ⟨(-t - 1).toNat, by omega⟩
  subst hk
  have hneg : ¬ (0 ≤ -((k : ℤ) + 1)) := by omega
  have e1 : (-(-((k : ℤ) + 1))).toNat = k + 1 := by omega
  rw [segProd, if_neg hneg, e1, segNeg]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp [segProd, segNeg, segPos, sub_eq_add_neg]
  · have hneg' : ¬ (0 ≤ -((k : ℤ) + 1) + 1) := by omega
    have e2 : (-(-((k : ℤ) + 1) + 1)).toNat = k := by omega
    rw [segProd, if_neg hneg', e2]
    congr 3
    push_cast
    rw [sub_eq_add_neg, neg_smul]

/-! ## The tree gauge on `ℤ⁴` -/

/-- The cube of the points `x` with `|x_α - o_α| ≤ R` (note, Definition 5.12). -/
def InCube (o : Pt ℤ) (R : ℕ) (x : Pt ℤ) : Prop := ∀ α, |x α - o α| ≤ (R : ℤ)

instance (o : Pt ℤ) (R : ℕ) : DecidablePred (InCube o R) := fun x => by
  unfold InCube
  infer_instance

/-- The tree gauge `g_U` of the cube with centre `o` and radius `R` in `ℤ⁴`: `g_U(x) = U[o,x]` on the
cube and `1` elsewhere (note, Definition 5.12). -/
def treeGaugeZ {N : ℕ} (o : Pt ℤ) (R : ℕ) (U : Field ℤ (SU N)) : Gauge ℤ N := fun x =>
  if InCube o R x then pathProd U o (x - o) else 1

/-- The tree of the cube: the links `(x, i)` of the cube with `x_l = o_l` for `l > i`. -/
def InTreeZ (o : Pt ℤ) (R : ℕ) (e : Link ℤ) : Prop :=
  InCube o R e.1 ∧ InCube o R e.tgt ∧ ∀ l : Dir, e.2 < l → e.1 l = o l

theorem pathPt_congr (o : Pt R) {z z' : Pt ℤ} {k : ℕ} (h : ∀ l : Dir, (l : ℕ) < k → z l = z' l) :
    pathPt o z k = pathPt o z' k := by
  unfold pathPt
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [h l hl]
  · rfl

/-- The step identity behind the tree: `P·[p→p+te_i]·U(p+te_i,i)·(P·[p→p+(t+1)e_i])⁻¹ = 1`. -/
theorem seg_step {G : Type} [Group G] (U : Link R → G) (P : G) (p : Pt R) (i : Dir) (t : ℤ) :
    P * segProd U p i t * U (p + ((t : ℤ) : R) • unit i, i) * (P * segProd U p i (t + 1))⁻¹ = 1 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [segProd_succ U p i ht]
    group
  · rw [segProd_neg U p i ht]
    group

/-- If `z_l = 0` for `l > i`, the paths to `o + z` and to `o + z + e_i` share all segments before the
`i`-th, and differ by one step in the `i`-th. -/
theorem pathProd_split {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) (i : Dir)
    (hz : ∀ l : Dir, i < l → z l = 0) : ∃ P : G,
      pathProd U o z = P * segProd U (pathPt o z i) i (z i) ∧
      pathProd U o (z + unit i) = P * segProd U (pathPt o z i) i (z i + 1) := by
  have hc : ∀ k : ℕ, k ≤ (i : ℕ) → pathPt o (z + Pi.single i 1) k = pathPt o z k := fun k hk =>
    pathPt_congr o fun l hl => by
      have hne : l ≠ i := by
        intro h
        subst h
        omega
      simp [hne]
  simp only [unit]
  fin_cases i <;> simp only at hc hz ⊢
  · refine ⟨1, ?_, ?_⟩
    · simp [pathProd, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), segProd_zero]
    · simp only [pathProd]
      rw [hc 0 (by simp)]
      simp [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), segProd_zero]
  · refine ⟨segProd U (pathPt o z 0) 0 (z 0), ?_, ?_⟩
    · simp [pathProd, hz 2 (by decide), hz 3 (by decide), segProd_zero]
    · simp only [pathProd]
      rw [hc 0 (by simp), hc 1 (by simp)]
      simp [hz 2 (by decide), hz 3 (by decide), segProd_zero]
  · refine ⟨segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1), ?_, ?_⟩
    · simp [pathProd, hz 3 (by decide), segProd_zero]
    · simp only [pathProd]
      rw [hc 0 (by simp), hc 1 (by simp), hc 2 (by simp)]
      simp [hz 3 (by decide), segProd_zero]
  · refine ⟨segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1) *
      segProd U (pathPt o z 2) 2 (z 2), ?_, ?_⟩
    · simp [pathProd]
    · simp only [pathProd]
      rw [hc 0 (by simp), hc 1 (by simp), hc 2 (by simp), hc 3 (by simp)]
      simp

/-- The loop of a link of the tree is trivial: if `z_l = 0` for every `l > i`, then
`U[o,o+z] U(o+z,i) U[o,o+z+e_i]⁻¹ = 1`. With `z = x - o` this is the statement that the gauged field
`g_U U` is one on the tree (note, Definition 5.12, "So `g_UU` is one on the tree"). -/
theorem loopHol_tree {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) (i : Dir)
    (hz : ∀ l : Dir, i < l → z l = 0) : loopHol U o z i = 1 := by
  obtain ⟨P, h1, h2⟩ := pathProd_split U o z i hz
  have hp : (o + fun k => ((z k : ℤ) : R)) = pathPt o z i + ((z i : ℤ) : R) • unit i := by
    funext k
    fin_cases i <;> fin_cases k <;>
      simp [pathPt, unit, Fin.sum_univ_four, hz]
  rw [loopHol, h1, h2, hp]
  exact seg_step U P _ i (z i)

/-- On `ℤ⁴`: the field gauged by the tree gauge of the cube is one on the links of the tree (note,
Definition 5.12). -/
theorem treeGaugeZ_tree {N : ℕ} (o : Pt ℤ) (R : ℕ) (U : Field ℤ (SU N)) (e : Link ℤ)
    (he : InTreeZ o R e) : gaugeAct (treeGaugeZ o R U) U e = 1 := by
  obtain ⟨h1, h2, h3⟩ := he
  have hz : ∀ l : Dir, e.2 < l → (e.1 - o) l = 0 := fun l hl => by
    simp [h3 l hl]
  have ht : e.tgt - o = (e.1 - o) + unit e.2 := by
    simp only [Link.tgt]
    abel
  have hl := loopHol_tree U o (e.1 - o) e.2 hz
  unfold loopHol at hl
  have hpt : (o + fun k => (Int.cast ((e.1 - o) k) : ℤ)) = e.1 := by
    funext k
    simp
  rw [hpt, ← ht] at hl
  simp only [gaugeAct, treeGaugeZ, if_pos h1, if_pos h2]
  exact hl

/-! ## The logarithm (Statement 2.8) -/

theorem skewPart_mem {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    (2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1 ∈ lieSub N := by
  set Y := X - star X with hYdef
  set c : ℂ := (N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * Y.trace) with hcdef
  have hY : star Y = -Y := by simp [Y]
  have htr : star Y.trace = -Y.trace := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, hY, Matrix.trace_neg]
  have hc : star c = -c := by
    simp only [c, star_mul', star_inv₀, star_natCast, htr]
    simp
  refine ⟨?_, ?_⟩
  · rw [star_sub, star_smul, star_smul, hY, hc, star_one]
    simp only [star_inv₀, star_ofNat, smul_neg, neg_smul]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp [Matrix.trace]
    · have hN : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      simp only [c, smul_eq_mul]
      field_simp
      ring

/-- The projection of a complex matrix to the Lie algebra: the skew-Hermitian part minus its trace
part. It is the identity on the Lie algebra (`skewPart_of_mem`). -/
def skewPart {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Lie N :=
  ⟨(2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1, skewPart_mem X⟩

theorem skewPart_of_mem {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ lieSub N) :
    (skewPart X).mat = X := by
  obtain ⟨hs, ht⟩ := hX
  show (2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1 = X
  rw [hs, sub_neg_eq_add, Matrix.trace_add, ht, add_zero, mul_zero, mul_zero, zero_smul, sub_zero,
    ← two_smul ℂ X, smul_smul]
  norm_num

/-- The logarithm series `Σ_{k≥0} (-1)^k (V-1)^{k+1}/(k+1)` of a matrix; it converges absolutely when
`‖V - 1‖ < 1` in an operator norm. -/
def logSeries {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑' k : ℕ, ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • (V - 1) ^ (k + 1)

/-- `log V ∈ su(N)` (note, Statement 2.8): the logarithm series projected to the Lie algebra. For `V`
near the identity the series lies in the Lie algebra (`LogRadius`), and then `logSU V` is the series
itself (`skewPart_of_mem`). -/
def logSU {N : ℕ} (V : SU N) : Lie N := skewPart (logSeries (V : Matrix (Fin N) (Fin N) ℂ))

open scoped Matrix.Norms.Frobenius in
/-- The logarithm series at `V` converges absolutely (in the Frobenius norm; all norms of the
matrices are equivalent). -/
def LogSeriesSummable {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Summable (fun k : ℕ => ‖((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • (V - 1) ^ (k + 1)‖)

open scoped Matrix.Norms.Frobenius in
/-- The radius `c₁ ∈ (0,1]` of Statement 2.8 (note:302), with the properties which the note fixes for
it: on `{V : |V| < c₁}` the logarithm series converges absolutely and lies in the Lie algebra,
`exp(log V) = V` and `|log V| ≤ π|V|/2`; `log exp(A) = A` for `A ∈ su(N)` with `|A| < c₁`; and the
logarithm is there the restriction of a `C^∞` local inverse `logMat` of `exp` near `1` in the `N × N`
matrices (`logMat ∘ exp = id` near `0`, `exp ∘ logMat = id` near `1`, `logMat` is `C^∞` at every
`V` with `|V| < c₁`). `C^∞` is `((⊤ : ℕ∞) : WithTop ℕ∞)`, as in the note
("the `C^∞` local inverse"); `⊤ : WithTop ℕ∞` would be analyticity, which is also true for the
logarithm but not used. The note fixes one such number depending only on `N`; a statement which uses
it is written for every `c₁` with these properties. -/
def LogRadius (N : ℕ) (c₁ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ 1 ∧
    (∀ V : SU N, absSU V < c₁ →
      logSeries (V : Matrix (Fin N) (Fin N) ℂ) ∈ lieSub N ∧ expSU (logSU V) = V ∧
        ‖logSU V‖ ≤ Real.pi / 2 * absSU V) ∧
    (∀ A : Lie N, ‖A‖ < c₁ → logSU (expSU A) = A) ∧
    ∃ logMat : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ,
      (∀ᶠ X in nhds 0, logMat (NormedSpace.exp X) = X) ∧
      (∀ᶠ V in nhds 1, NormedSpace.exp (logMat V) = V) ∧
      ∀ V : SU N, absSU V < c₁ →
        LogSeriesSummable (V : Matrix (Fin N) (Fin N) ℂ) ∧
        logMat (V : Matrix (Fin N) (Fin N) ℂ) = (logSU V).mat ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat (V : Matrix (Fin N) (Fin N) ℂ)

/-- The tree gauge of the cube with centre `o` and radius `R` of a torus (note, Definitions 5.12 and
6.6; Step 1 of the proof of 8.7): `g(x) = U[o, o+z]` for `x = o + z` with `|z_α| ≤ R`, the
representative `z` of least absolute value, and `1` elsewhere. It is the tree gauge of the cube when
`2R + 1` is less than the side, so that `z ↦ o + z` is injective on the cube. -/
def torusTreeGauge {N : ℕ} {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (U : Field (Torus L) (SU N)) :
    Gauge (Torus L) N := fun x =>
  let z : Pt ℤ := fun i => (x i - o i).valMinAbs
  if InCube 0 R z then pathProd U o z else 1

/-! ## The fields of Definition 8.1 and Statement 8.4 -/

/-- `φ_A(x)`: the sum of `±A` along the path from `0` to `x` (note, Definition 8.1). -/
def phiA {N : ℕ} (A : Field ℤ (Lie N)) (x : Pt ℤ) : Lie N :=
  Multiplicative.toAdd (pathProd (fun e => Multiplicative.ofAdd (A e)) 0 x)

/-- `𝒲_0(A)_e`: the sum of `±A_{e'}` over the links `e'` of the loop of `e` (note, Definition 8.1). -/
def W0 {N : ℕ} (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun e =>
  Multiplicative.toAdd (loopHol (fun e => Multiplicative.ofAdd (A e)) 0 e.1 e.2)

/-- `𝒲_0(A) = A - ∇φ_A`. -/
theorem W0_eq {N : ℕ} (A : Field ℤ (Lie N)) : W0 A = A - grad (phiA A) := by
  funext e
  have hz : ((0 : Pt ℤ) + fun k => (Int.cast (e.1 k) : ℤ)) = e.1 := by
    funext k
    simp
  simp only [W0, loopHol, hz, toAdd_mul, toAdd_inv, toAdd_ofAdd, Pi.sub_apply, grad, phiA, Link.tgt]
  abel

/-- `𝒲^s(A)_e = s⁻¹ log(g_V V)_e` if `|(g_V V)_e| < c₁` and `0` otherwise, with `V = exp(sA)` and the
tree gauge `g_V(x) = V[0,x]` (note, Definition 8.1). -/
def Wlog {N : ℕ} (s c₁ : ℝ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun e =>
  if absSU (loopHol (expField (s • A)) 0 e.1 e.2) < c₁ then
    s⁻¹ • logSU (loopHol (expField (s • A)) 0 e.1 e.2)
  else 0

/-- The links of `ℤ⁴` with both endpoints in the box `{x : |x_α| ≤ R}`. -/
def InBox (R : ℕ) (e : Link ℤ) : Prop := InCube 0 R e.1 ∧ InCube 0 R e.tgt

instance (R : ℕ) : DecidablePred (InBox R) := fun e => by
  unfold InBox
  infer_instance

/-- The field `B_{m'}(U)` of Statement 8.4 on `ℤ⁴`, for a field `U` of a torus, the coefficient
`β = β_{m'}`, the radius `R_Y` and a unit vector `X₀`: `β^{1/2} log(g_U U)_e` on the links of the cube
`Y` (identified with the links of the box) with `|(g_U U)_e| < c₁`, `β^{1/2} X₀` on the other links of
`Y`, `0` outside. The tree gauge of the cube with centre `0` is the path product along the projected
paths of `ℤ⁴`. -/
def Bfield {N : ℕ} {L : ℕ+} (β c₁ : ℝ) (X₀ : Lie N) (RY : ℕ) (U : Field (Torus L) (SU N)) :
    Field ℤ (Lie N) := fun e =>
  if InBox RY e then
    (if absSU (loopHol U 0 e.1 e.2) < c₁ then Real.sqrt β • logSU (loopHol U 0 e.1 e.2)
      else Real.sqrt β • X₀)
  else 0

end YMFlow
