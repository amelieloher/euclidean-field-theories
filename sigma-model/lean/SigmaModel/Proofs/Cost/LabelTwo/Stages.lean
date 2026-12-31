module

public import SigmaModel.Proofs.Cost.LabelTwo.Averages
public import SigmaModel.Proofs.Cost.LabelTwo.Counting

/-! The first-separation coefficient telescope of CostLabelTwoCopy, L4876–L4909. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

open CostTuples

variable {n L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config G n
local notation "Label" => Site (t (0 + k)) (t (0 + k))

/-- A single pair of rotation planes after taking the forward average. The resampling norm
bound is supplied by LiftResample, and the collar is required only for nonzero coefficients. -/
structure CopyData (n L J k : ℕ) (φ : ℝ → ℝ) (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (β q acc C : ℝ) (Q inner : Finset (Site (t 0) (t 0))) where
  largeL : 2 ≤ L
  compatible : (rectChain t t).IsCompatible (fun _ => ordinaryGrid φ L) J
  level : k ≤ J
  dimension : 0 < n
  exponent : 1 ≤ q
  accuracy : 0 ≤ acc
  constant_nonneg : 0 ≤ C
  collar : ∀ x ∈ inner, ∀ y, siteMaxDist y x ≤ L ^ k → y ∈ Q
  f : Site (t (0 + k)) (t (0 + k)) → Site (t (0 + k)) (t (0 + k)) →
    Config (Site (t 0) (t 0)) n → ℝ
  bound : Site (t (0 + k)) (t (0 + k)) → Site (t (0 + k)) (t (0 + k)) → ℝ
  nonneg : ∀ a b, 0 ≤ bound a b
  measurable : ∀ a b, Measurable (f a b)
  moments : ∀ a b, MemLp (f a b) (ENNReal.ofReal q) (torusLaw β (t 0) (t 0) n) ∧
    lpNorm (f a b) (ENNReal.ofReal q) (torusLaw β (t 0) (t 0) n) ≤ bound a b
  support : ∀ a b η, f a b η ≠ 0 →
    square (blockOrigin (φ := φ) (L := L) k a) (L ^ k) ⊆ inner ∧
    square (blockOrigin (φ := φ) (L := L) k b) (L ^ k) ⊆ inner
  resample : ∀ a b l, l ≤ k → ∀ x y : Site (t (0 + l)) (t (0 + l)),
    let D := expandedCell (φ := φ) (L := L) l x ∪ expandedCell (φ := φ) (L := L) l y
    let e := f a b - liftExteriorAvg β D (f a b)
    lpNorm e (ENNReal.ofReal q) (torusLaw β (t 0) (t 0) n) ≤
      C * (1 + (k - l : ℕ) : ℝ) ^ (-acc) * bound a b

variable {β q acc C : ℝ} {Q inner : Finset (Site (t 0) (t 0))}
variable (D : CopyData n L J k φ t β q acc C Q inner)
local notation "ν" => torusLaw β (t 0) (t 0) n
local notation "owner" => TorusChain.liftAncestor (rectChain t t)
  (fun _ : ℕ => ordinaryGrid φ L) 0

@[expose] def CopyData.raw (_D : CopyData n L J k φ t β q acc C Q inner) (x y : G) : Ω → ℝ :=
  _D.f (owner k x) (owner k y)

@[expose] def CopyData.size (_D : CopyData n L J k φ t β q acc C Q inner) (x y : G) : ℝ :=
  _D.bound (owner k x) (owner k y)

@[expose] def pairRegion (l : ℕ) (x y : G) : Finset G :=
  expandedCell (φ := φ) (L := L) l (owner l x) ∪
    expandedCell (φ := φ) (L := L) l (owner l y)

@[expose] noncomputable def CopyData.mean (l : ℕ) (x y : G) : Ω → ℝ :=
  liftExteriorAvg β (pairRegion (φ := φ) (L := L) l x y) (D.raw x y)

@[expose] noncomputable def CopyData.stage (i l : ℕ) (x y : G) : Ω → ℝ :=
  if costLevel 0 L k x y = some i then
    if l = i then D.mean l x y else D.mean l x y - D.mean (l + 1) x y
  else 0

@[expose] noncomputable def CopyData.remainder (x y : G) : Ω → ℝ :=
  if costLevel 0 L k x y = none then D.raw x y else D.raw x y - D.mean 0 x y

include D in
private theorem region_nested {l i : ℕ} (hli : l ≤ i) (hi : i ≤ k) (x y : G) :
    pairRegion (φ := φ) (L := L) l x y ⊆ pairRegion (φ := φ) (L := L) i x y := by
  unfold pairRegion
  exact Finset.union_subset_union
    (expanded_nested (by have := D.largeL; omega) D.compatible hli (hi.trans D.level) x)
    (expanded_nested (by have := D.largeL; omega) D.compatible hli (hi.trans D.level) y)

theorem CopyData.mean_control (l : ℕ) (x y : G) :
    Measurable (D.mean l x y) ∧ MemLp (D.mean l x y) (ENNReal.ofReal q) ν ∧
      lpNorm (D.mean l x y) (ENNReal.ofReal q) ν ≤ D.size x y := by
  exact (exteriorAvg_memLp D.dimension _ (D.measurable _ _) D.exponent
    (D.moments _ _).1).imp_right fun h => ⟨h.1, h.2.trans (D.moments _ _).2⟩

theorem CopyData.error_control {l : ℕ} (hl : l ≤ k) (x y : G) :
    MemLp (D.raw x y - D.mean l x y) (ENNReal.ofReal q) ν ∧
      lpNorm (D.raw x y - D.mean l x y) (ENNReal.ofReal q) ν ≤
        C * (1 + (k - l : ℕ) : ℝ) ^ (-acc) * D.size x y := by
  exact ⟨(D.moments _ _).1.sub (D.mean_control l x y).2.1,
    D.resample _ _ l hl _ _⟩

theorem CopyData.stage_control {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) (x y : G) :
    Measurable (D.stage i l x y) ∧ MemLp (D.stage i l x y) (ENNReal.ofReal q) ν ∧
      lpNorm (D.stage i l x y) (ENNReal.ofReal q) ν ≤
        if costLevel 0 L k x y = some i then
          max 1 (C * (1 + 2 ^ acc)) *
            (if l = i then 1 else (1 + (k - l : ℕ) : ℝ) ^ (-acc)) * D.size x y
        else 0 := by
  unfold CopyData.stage
  by_cases h : costLevel 0 L k x y = some i
  · rw [ite_eq_left h, ite_eq_left h]
    rcases lt_or_eq_of_le hli with hlt | rfl
    · rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne]
      have h1 := D.mean_control l x y
      have h2 := D.mean_control (l + 1) x y
      have e1 := D.error_control (hli.trans hi) x y
      have e2 := D.error_control (show l + 1 ≤ k by omega) x y
      have hb := exteriorAvg_difference D.exponent D.accuracy (D.nonneg _ _) D.constant_nonneg
        (show l < k by omega) (D.raw x y) (pairRegion (φ := φ) (L := L) l x y)
        (pairRegion (φ := φ) (L := L) (l + 1) x y) e1.1 e2.1 e1.2 e2.2
      exact ⟨h1.1.sub h2.1, hb.1, hb.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right (1 : ℝ) _) (Real.rpow_nonneg (by positivity) _))
          (D.nonneg _ _))⟩
    · rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      have h1 := D.mean_control l x y
      exact ⟨h1.1, h1.2.1, h1.2.2.trans
        (le_mul_of_one_le_left (D.nonneg _ _) (le_max_left _ _))⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨measurable_const, by simp, by simp⟩

theorem CopyData.remainder_control (x y : G) :
    Measurable (D.remainder x y) ∧ MemLp (D.remainder x y) (ENNReal.ofReal q) ν ∧
      lpNorm (D.remainder x y) (ENNReal.ofReal q) ν ≤
        if costLevel 0 L k x y = none then D.size x y
        else C * (1 + (k : ℝ)) ^ (-acc) * D.size x y := by
  unfold CopyData.remainder
  by_cases h : costLevel 0 L k x y = none
  · simp only [h, ite_true]
    exact ⟨D.measurable _ _, D.moments _ _⟩
  · simp only [h, ite_false]
    have h1 := (D.mean_control 0 x y).1
    have h2 := D.error_control (Nat.zero_le k) x y
    exact ⟨(D.measurable _ _).sub h1, by simpa using h2⟩

/-- Each step coefficient is exterior to the two enlarged cells of its level. -/
theorem CopyData.stage_exterior {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) (x y : G) :
    DependsOn (D.stage i l x y) ((pairRegion (φ := φ) (L := L) l x y : Set G)ᶜ) := by
  unfold CopyData.stage
  split_ifs with hs he
  · exact exteriorAvg_dependsOn _ _
  · intro η ζ h
    have h1 := exteriorAvg_dependsOn (β := β) (pairRegion (φ := φ) (L := L) l x y)
      (D.raw x y) h
    have h2 := exteriorAvg_dependsOn (β := β) (pairRegion (φ := φ) (L := L) (l + 1) x y)
      (D.raw x y) (fun z hz => h z (fun hz' => hz
        (region_nested D (Nat.le_succ l) (by omega) x y hz')))
    change D.mean l x y η - D.mean (l + 1) x y η =
      D.mean l x y ζ - D.mean (l + 1) x y ζ
    exact congrArg₂ Sub.sub h1 h2
  · intro _ _ _
    rfl

theorem CopyData.stage_nonzero {i l : ℕ} (x y : G) {η : Ω}
    (h : D.stage i l x y η ≠ 0) :
    costLevel 0 L k x y = some i ∧ ∃ ζ, D.raw x y ζ ≠ 0 := by
  have hs : costLevel 0 L k x y = some i := by
    by_contra! hn
    exact h (by simp [CopyData.stage, hn])
  refine ⟨hs, ?_⟩
  by_contra! hn
  have he : D.raw x y = 0 := funext hn
  have hzero (j : ℕ) : D.mean j x y = 0 := by
    unfold CopyData.mean liftExteriorAvg
    simp only [he, Pi.zero_apply, integral_zero]
    rfl
  apply h
  simp [CopyData.stage, hs, hzero]

/-- The collar guarantees that every nonzero exterior coefficient is supported in Q. -/
theorem CopyData.region_inside {l : ℕ} (hl : l ≤ k) (x y : G)
    (h : ∃ η, D.raw x y η ≠ 0) :
    pairRegion (φ := φ) (L := L) l x y ⊆ Q := by
  have hL : 0 < L := by have := D.largeL; omega
  obtain ⟨η, hη⟩ := h
  have hs := D.support _ _ η hη
  unfold pairRegion
  apply Finset.union_subset
  · intro z hz
    obtain ⟨a, ha, hd⟩ := near_cell_of_mem_expanded (t := t) (pow_pos hL l) hz
    exact D.collar a (hs.1 (blockSquare_nested hL D.compatible hl D.level x ha)) z
      (hd.trans (Nat.pow_le_pow_right hL hl))
  · intro z hz
    obtain ⟨a, ha, hd⟩ := near_cell_of_mem_expanded (t := t) (pow_pos hL l) hz
    exact D.collar a (hs.2 (blockSquare_nested hL D.compatible hl D.level y ha)) z
      (hd.trans (Nat.pow_le_pow_right hL hl))

/-- Coefficient stages are constant on the product of their own level's cells. -/
theorem CopyData.stage_owner {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) (x y : G) :
    let o := blockOrigin (φ := φ) (L := L) l
    D.stage i l (o (owner l x)) (o (owner l y)) = D.stage i l x y := by
  intro o
  have hL : 0 < L := by have := D.largeL; omega
  have hl := hli.trans (hi.trans D.level)
  have ho (z : G) : owner l (o (owner l z)) = owner l z :=
    owner_origin hL D.compatible hl _
  have howner {j : ℕ} (hlj : l ≤ j) (hj : j ≤ k) (z : G) :
      owner j (o (owner l z)) = owner j z :=
    owner_nested hL D.compatible hlj (hj.trans D.level) (ho z)
  have he (j : ℕ) (hlj : l ≤ j) (hj : j ≤ k) :
      D.mean j (o (owner l x)) (o (owner l y)) = D.mean j x y := by
    unfold CopyData.mean CopyData.raw pairRegion
    rw [howner hlj hj x, howner hlj hj y, howner (hli.trans hi) le_rfl x,
      howner (hli.trans hi) le_rfl y]
  have hs := level_owner_iff D.largeL D.compatible hli hi D.level x y
  unfold CopyData.stage
  by_cases h : costLevel 0 L k x y = some i
  · have h' := hs.mp h
    rw [ite_eq_left h, ite_eq_left h']
    rcases lt_or_eq_of_le hli with hlt | rfl
    · rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne, he l le_rfl (hli.trans hi),
        he (l + 1) (Nat.le_succ l) (by omega)]
    · simp only [ite_true]
      exact he l le_rfl hi
  · have hn : ¬costLevel 0 L k (o (owner l x)) (o (owner l y)) = some i :=
      fun h' => h (hs.mpr h')
    simp [h, hn]

/-- The coefficient splits into its exterior pieces and a single microscopic remainder. -/
theorem CopyData.decompose (x y : G) (η : Ω) :
    D.raw x y η = D.remainder x y η +
      ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (i + 1), D.stage i l x y η := by
  classical
  cases he : costLevel 0 L k x y with
  | none => simp [CopyData.remainder, CopyData.stage, he]
  | some i =>
    have hd : L ^ k ∣ t 0 := ⟨t k, side_eq D.compatible D.level⟩
    have hx (z : G) : z ∈ square (0 : G) (t 0) :=
      mem_square_coords.mpr ⟨z.1.val, ZMod.val_lt _, z.2.val, ZMod.val_lt _, by
        simp [squareCorner]⟩
    have hpart := CostLevelPartition.proof L (t 0) (t 0) (t 0) k D.largeL
      (NeZero.pos _) hd (Or.inr le_rfl) (Or.inr le_rfl) (0 : G)
    have hi := ((hpart.2 x (hx x) y (hx y)).2 i he).1
    rw [Finset.sum_eq_single i]
    · unfold CopyData.remainder
      simp only [he, Option.some_ne_none, ite_false, Pi.sub_apply]
      have hsum :
          (∑ l ∈ Finset.range (i + 1), D.stage i l x y η) =
            D.mean i x y η + ∑ l ∈ Finset.range i,
              (D.mean l x y η - D.mean (l + 1) x y η) := by
        rw [Finset.sum_range_succ, add_comm]
        congr 1
        · simp [CopyData.stage, he]
        · apply Finset.sum_congr rfl
          intro l hl
          have hli := Finset.mem_range.mp hl
          simp [CopyData.stage, he, hli.ne]
      rw [hsum]
      have h := congrFun (exteriorAvg_telescope (β := β) (D.raw x y)
        (fun l => pairRegion (φ := φ) (L := L) l x y) i) η
      change D.raw x y η =
        D.mean i x y η + (∑ l ∈ Finset.range i, (D.mean l x y η - D.mean (l + 1) x y η)) +
          (D.raw x y η - D.mean 0 x y η) at h
      linarith only [h]
    · intro j _ hj
      simp [CopyData.stage, he, Ne.symm hj]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim

end SigmaModel.CostLabelTwo

