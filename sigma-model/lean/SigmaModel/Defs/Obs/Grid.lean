module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Pi.Interval
public import SigmaModel.Defs.Observations
public import SigmaModel.Statements.Bg.Kernels.BlockFourier

/-!
# The grid of one observation (paper, L327-L329, L762-L763, L6644-L6656)

One datum describes the block average of one observation: the side `ℓ` of the blocks, the matrix `𝖶
= ℓ O` with integer entries, the centre of the block at zero, and the bump. The index of the block
of a site, the block at zero and the weights are formulas in these data. The ordinary grid has `ℓ =
L`, `𝖶 = L I` and centre `((L-1)/2, (L-1)/2)`; the inclined grid has `ℓ = 5 L`, `𝖶 = 5 L O_+` and
centre `(1/2, 1/2)`.

`IsLawful` collects the algebraic facts which both grids share. The symmetry is that of quarter
turns only. The exchange of the axes, which the ordinary grid has in addition, is the separate
predicate `IsReflective`. `IsRegular A` collects the bounds. No constant in `A` depends on the side.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

export Bg (Lattice)

/-- The unit step `e_μ` of the plane. -/
def unitStep (μ : Fin 2) : Lattice := Pi.single μ 1

/-- The quarter turn `(x₁, x₂) ↦ (-x₂, x₁)`. -/
def quarterTurn (x : Lattice) : Lattice := ![-x 1, x 0]

/-- The exchange of the axes. With the quarter turn it generates the symmetries `D_4` of the square.
-/
def swapAxes (x : Lattice) : Lattice := ![x 1, x 0]

/-- Euclidean length of a displacement. -/
noncomputable def euclNorm (x : Lattice) : ℝ := √((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)

/-- Graph distance from zero. -/
def stepNorm (x : Lattice) : ℕ := (x 0).natAbs + (x 1).natAbs

/-- The data of one grid of blocks. -/
structure StepGrid where
  /-- the side `ℓ` of a block -/
  side : ℕ
  /-- `𝖶 = ((re, -im), (im, re))` -/
  re : ℤ
  /-- see `re` -/
  im : ℤ
  /-- the quarter turn about the centre of the block at zero is `x ↦ quarterTurn x + offset` -/
  offset : Lattice
  /-- the bump `φ` -/
  bump : ℝ → ℝ

namespace StepGrid

variable (g : StepGrid)

/-- The matrix `𝖶`: the block with index `Y` is the block at zero moved by `𝖶 Y`. -/
def mat : Matrix (Fin 2) (Fin 2) ℤ := !![g.re, -g.im; g.im, g.re]

/-- The quarter turn about the centre `x_*` of the block at zero. -/
def turn (x : Lattice) : Lattice := quarterTurn x + g.offset

/-- Twice the centre `x_*` of the block at zero, the fixed point of `turn`. -/
def twiceCentre : Lattice := ![g.offset 0 - g.offset 1, g.offset 0 + g.offset 1]

/-- The centre `x_Y = x_* + 𝖶 Y` of a block, a point of the real plane (L763). -/
noncomputable def centre (Y : Lattice) (μ : Fin 2) : ℝ := (g.twiceCentre μ : ℝ) / 2 + (g.mat *ᵥ Y) μ

/-- Euclidean distance `|x - x_Y|` of a site from the centre of a block (L797). -/
noncomputable def centreDist (x Y : Lattice) : ℝ := √((x 0 - g.centre Y 0) ^ 2 +
    (x 1 - g.centre Y 1) ^ 2)

/-- `2 𝖶ᵀ (x - x_*)`, an integer vector. -/
def slope (x : Lattice) : Lattice := g.matᵀ *ᵥ fun μ => 2 * x μ - g.twiceCentre μ

/-- The coordinates `Oᵀ (x - x_*) / ℓ` of a site in the block at zero; the block is `[-1/2, 1/2)²`.
-/
noncomputable def coord (x : Lattice) (μ : Fin 2) : ℝ := (g.slope x μ : ℝ) / (2 * (g.side : ℝ) ^ 2)

/-- The index `[x]` of the block of `x`: `Oᵀ (x - x_*) / ℓ` rounded to the nearest integer point. -/
def index (x : Lattice) : Lattice := fun μ => (g.slope x μ + (g.side : ℤ) ^ 2) /
    (2 * (g.side : ℤ) ^ 2)

/-- The block at zero. -/
def block : Finset Lattice :=
  (Finset.Icc (fun μ => -(2 * (g.side : ℤ) + |g.twiceCentre μ|)) fun μ => 2 * (g.side : ℤ) +
      |g.twiceCentre μ|).filter
    fun x => g.index x = 0

/-- The product bump sampled at `Oᵀ (x - x_*) / ℓ` on the block at zero, before normalisation. -/
noncomputable def rawWeight (x : Lattice) : ℝ :=
  if g.index x = 0 then g.bump (g.coord x 0) * g.bump (g.coord x 1) else 0

/-- The weights `Q_{0x}` (L763). -/
noncomputable def weight (x : Lattice) : ℝ := g.rawWeight x / ∑ z ∈ g.block, g.rawWeight z

/-- The average as a kernel from coarse to fine sites, `Q_{Yx}`. -/
noncomputable def avg (Y x : Lattice) : ℝ := g.weight (x - g.mat *ᵥ Y)

/-- The algebraic facts shared by the grids. The displayed consequences are proved below. -/
structure IsLawful : Prop where
  /-- the side is positive -/
  side_pos : 0 < g.side
  /-- `𝖶ᵀ 𝖶 = ℓ² I` -/
  norm_sq : g.re ^ 2 + g.im ^ 2 = (g.side : ℤ) ^ 2
  /-- no site lies on the common face of two blocks (L6654) -/
  no_tie : ∀ x μ, ¬ 2 * (g.side : ℤ) ^ 2 ∣ g.slope x μ + (g.side : ℤ) ^ 2
  /-- the site zero lies in the block at zero, so that the block with index `Y` contains `𝖶 Y`,
  the site from which distances to a block are measured -/
  origin : g.index 0 = 0
  /-- neighbouring sites lie in one block or in blocks with a common face; hence connected sets of
  sites have connected sets of blocks -/
  neighbour : ∀ x μ, stepNorm (g.index (x + unitStep μ) - g.index x) ≤ 1

/-- The grid has the exchange of the axes as a further symmetry, and with it all symmetries of the
square. The ordinary grid has this property, an inclined grid does not: a reflection exchanges `O_+`
and `O_-` (L6654). -/
def IsReflective : Prop := g.im = 0 ∧ g.offset 1 = 0

end StepGrid

/-- Iterated forward differences in the directions of a list. -/
def latticeDiff {V : Type*} [AddCommGroup V] : List (Fin 2) → (Lattice → V) → Lattice → V
  | [], f => f
  | μ :: ds, f => latticeDiff ds fun x => f (x + unitStep μ) - f x

/-- The bounds of a grid, uniform in the side: `A j` bounds the absolute sum of the differences of
order `j` of the weights, in units of the block (L853, L6683). Paths inside the block are asked for
because an inclined block is not a coordinate square (L6663). -/
structure StepGrid.IsRegular (g : StepGrid) (A : ℕ → ℝ) : Prop where
  /-- the algebraic facts -/
  lawful : g.IsLawful
  /-- the bump of Definition 2.1 -/
  bump : IsBump g.bump
  /-- the weights are normalised by a positive number -/
  mass_pos : 0 < ∑ z ∈ g.block, g.rawWeight z
  /-- `Q_{Yx} ≤ C/ℓ²` -/
  weight_le : ∀ x, g.weight x ≤ A 0 / (g.side : ℝ) ^ 2
  /-- differences of the weights -/
  diff_le : ∀ (ds : List (Fin 2)) (S : Finset Lattice),
    ∑ x ∈ S, |latticeDiff ds g.weight x| ≤ A ds.length / (g.side : ℝ) ^ ds.length
  /-- lattice paths inside the block -/
  path : ∀ x ∈ g.block, ∀ y ∈ g.block, ∃ (k : ℕ) (v : ℕ → Lattice), (k : ℝ) ≤ A 0 * g.side ∧
      v 0 = x ∧ v k = y ∧
    (∀ j ≤ k, v j ∈ g.block) ∧ ∀ j < k, stepNorm (v (j + 1) - v j) = 1

/-- The ordinary grid: squares of side `L`, `x_* = ((L-1)/2, (L-1)/2)` (L327-L329). -/
def ordinaryGrid (φ : ℝ → ℝ) (L : ℕ) : StepGrid where
  side := L
  re := L
  im := 0
  offset := ![(L : ℤ) - 1, 0]
  bump := φ

/-- The inclined grid with `O = O_+` (L6644-L6654): side `5 L`, `𝖶 = L ((3,-4),(4,3))`, `x_* = (1/2,
1/2)`. A reflection in the first axis carries every statement to `O_-`. Used for even `L`; then
there are no ties. -/
def inclinedGrid (φ : ℝ → ℝ) (L : ℕ) : StepGrid where
  side := 5 * L
  re := 3 * L
  im := 4 * L
  offset := ![1, 0]
  bump := φ

/-! ### Consequences of the algebraic facts -/

namespace StepGrid

variable {g : StepGrid}

theorem slope_apply (g : StepGrid) (x : Lattice) :
    g.slope x 0 = g.re * (2 * x 0 - (g.offset 0 - g.offset 1)) + g.im *
        (2 * x 1 - (g.offset 0 + g.offset 1)) ∧
      g.slope x 1 = -g.im * (2 * x 0 - (g.offset 0 - g.offset 1)) + g.re *
          (2 * x 1 - (g.offset 0 + g.offset 1)) := by
  constructor <;> simp [slope, mat, twiceCentre, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The index of a moved site: the blocks tile the plane. -/
theorem IsLawful.index_add (h : g.IsLawful) (x Y : Lattice) : g.index (x + g.mat *ᵥ Y) =
    g.index x + Y := by
  have hs : (0 : ℤ) < 2 * (g.side : ℤ) ^ 2 := by have := h.side_pos; positivity
  have hW0 : (g.mat *ᵥ Y) 0 = g.re * Y 0 - g.im * Y 1 := by
    simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW1 : (g.mat *ᵥ Y) 1 = g.im * Y 0 + g.re * Y 1 := by
    simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ μ, g.slope (x + g.mat *ᵥ Y) μ = g.slope x μ + 2 * (g.side : ℤ) ^ 2 * Y μ := by
    intro μ
    obtain ⟨a0, a1⟩ := slope_apply g (x + g.mat *ᵥ Y)
    obtain ⟨b0, b1⟩ := slope_apply g x
    rw [← h.norm_sq]
    fin_cases μ
    · change g.slope _ 0 = g.slope x 0 + _ * Y 0
      rw [a0, b0, Pi.add_apply, Pi.add_apply, hW0, hW1]; ring
    · change g.slope _ 1 = g.slope x 1 + _ * Y 1
      rw [a1, b1, Pi.add_apply, Pi.add_apply, hW0, hW1]; ring
  funext μ
  simp only [index, key, Pi.add_apply]
  rw [show g.slope x μ + 2 * (g.side : ℤ) ^ 2 * Y μ + (g.side : ℤ) ^ 2 =
    g.slope x μ + (g.side : ℤ) ^ 2 + 2 * (g.side : ℤ) ^ 2 * Y μ by ring,
        Int.add_mul_ediv_left _ _ hs.ne']

/-- The slope of a turned site. -/
theorem slope_turn (g : StepGrid) (x : Lattice) : g.slope (g.turn x) = quarterTurn (g.slope x) := by
  obtain ⟨a0, a1⟩ := slope_apply g (g.turn x)
  obtain ⟨b0, b1⟩ := slope_apply g x
  have h0 : g.turn x 0 = -x 1 + g.offset 0 := by simp [turn, quarterTurn]
  have h1 : g.turn x 1 = x 0 + g.offset 1 := by simp [turn, quarterTurn]
  funext μ
  fin_cases μ
  · change g.slope _ 0 = -g.slope x 1
    rw [a0, b1, h0, h1]; ring
  · change g.slope _ 1 = g.slope x 0
    rw [a1, b0, h0, h1]; ring

/-- The quarter turn about the centre permutes the blocks. -/
theorem IsLawful.index_turn (h : g.IsLawful) (x : Lattice) : g.index (g.turn x) = quarterTurn
    (g.index x) := by
  have hs : (0 : ℤ) < (g.side : ℤ) ^ 2 := by have := h.side_pos; positivity
  have neg : ∀ a m : ℤ, 0 < m → ¬ 2 * m ∣ a + m → (-a + m) / (2 * m) = -((a + m) / (2 * m)) := by
    intro a m hm hd
    have h1 := Int.emod_nonneg (a + m) (by omega : 2 * m ≠ 0)
    have h2 := Int.emod_lt_of_pos (a + m) (by omega : 0 < 2 * m)
    have h3 : (a + m) % (2 * m) ≠ 0 := fun h3 => hd (Int.dvd_of_emod_eq_zero h3)
    have h4 := Int.mul_ediv_add_emod (a + m) (2 * m)
    have h5 : -a + m = (2 * m - (a + m) % (2 * m)) + (2 * m) * (-((a + m) / (2 * m))) := by linarith
    rw [h5, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
        (by omega)]; ring
  funext μ
  simp only [index, slope_turn]
  fin_cases μ
  · exact neg _ _ hs (h.no_tie x 1)
  · rfl

/-- The weights are invariant under the quarter turn about the centre. -/
theorem IsLawful.rawWeight_turn (h : g.IsLawful) (hφ : IsBump g.bump) (x : Lattice) :
    g.rawWeight (g.turn x) = g.rawWeight x := by
  have hq : quarterTurn (g.index x) = 0 ↔ g.index x = 0 := by
    constructor
    · intro hh
      have h0 := congrFun hh 0
      have h1 := congrFun hh 1
      simp only [quarterTurn, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      funext μ; fin_cases μ
      · exact h1
      · simpa using h0
    · intro hh; rw [hh]; funext μ; fin_cases μ <;> simp [quarterTurn]
  have c0 : g.coord (g.turn x) 0 = -g.coord x 1 := by
    simp only [coord, slope_turn, quarterTurn, Matrix.cons_val_zero]; push_cast; ring
  have c1 : g.coord (g.turn x) 1 = g.coord x 0 := by
    simp only [coord, slope_turn]; rfl
  simp only [rawWeight, h.index_turn, hq, c0, c1, hφ.even]
  split_ifs <;> ring

end StepGrid

/-- The ordinary grid satisfies the algebraic facts. -/
theorem ordinaryGrid_isLawful (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) : (ordinaryGrid φ L).IsLawful := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs : ∀ x μ, (ordinaryGrid φ L).slope x μ + ((ordinaryGrid φ L).side : ℤ) ^ 2 = L *
      (2 * x μ + 1) := by
    intro x μ
    obtain ⟨a0, a1⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases μ
    · refine (congrArg (· + _) a0).trans ?_; simp [ordinaryGrid]; ring
    · refine (congrArg (· + _) a1).trans ?_; simp [ordinaryGrid]; ring
  have hi : ∀ x, (ordinaryGrid φ L).index x = fun μ => x μ / L := by
    intro x; funext μ
    have : (2 * (((ordinaryGrid φ L).side : ℕ) : ℤ) ^ 2) = L * (2 * L) := by
      simp [ordinaryGrid]; ring
    simp only [StepGrid.index, hs, this]
    rw [Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    congr 1
    omega
  refine ⟨hL, by simp [ordinaryGrid], fun x μ => ?_, by rw [hi]; funext μ; simp, fun x μ => ?_⟩
  · have h2 : (2 * (((ordinaryGrid φ L).side : ℕ) : ℤ) ^ 2) = L * (2 * L) := by
      simp [ordinaryGrid]; ring
    rw [hs, h2]
    intro h
    have := (Dvd.intro (L : ℤ) rfl : (2 : ℤ) ∣ 2 * L).trans (Int.dvd_of_mul_dvd_mul_left hL'.ne' h)
    omega
  · rw [hi, hi]
    have key : ∀ a : ℤ, ((a + 1) / (L : ℤ) - a / L).natAbs ≤ 1 := by
      intro a
      have h1 := Int.ediv_le_ediv hL' (by omega : a ≤ a + 1)
      have h2 : (a + 1) / (L : ℤ) ≤ a / L + 1 := by
        rw [← Int.add_mul_ediv_left a 1 hL'.ne', mul_one]
        exact Int.ediv_le_ediv hL' (by omega)
      omega
    fin_cases μ <;> simp [stepNorm, unitStep, key]

end SigmaModel
