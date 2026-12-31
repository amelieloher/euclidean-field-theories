module

public import SigmaModel.Proofs.Obs.Loads.SmallSupport
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.Linarith

/-!
# Lifts of the small supports in `DriftFiniteSide`

L2671–L2673 separates supports with small lifts from the exponential tail.
For a small lift, a graph whose endpoints lie in the support also lifts inside it.
-/

public section

namespace SigmaModel.DriftFiniteSide

open ObsLoads

variable {G : Type} [AddCommGroup G] {T : Periods G}

/-- Any two points of a support in a ball of radius `w / 4` are at most `w / 2` apart. -/
theorem smallSupport_diameter {w : ℝ} {P : Finset Lattice} (hP : IsSmallSet w P)
    {x y : Lattice} (hx : x ∈ P) (hy : y ∈ P) : euclNorm (y - x) ≤ w / 2 := by
  obtain ⟨o, ho⟩ := hP
  have h := euclNorm_add_le (y - o) (-(x - o))
  rw [euclNorm_neg, show y - o + -(x - o) = y - x by abel] at h
  linarith only [ho x hx, ho y hy, h]

theorem smallSupport_step {w : ℝ} (hw : 4 ≤ w) (hT : T.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) {x y : Lattice} (hx : x ∈ P) (hy : y ∈ P)
    (μ : Fin 2) (h : T.proj y = T.proj x + T.step μ) :
    y = x + unitStep μ := by
  by_contra hne
  have hp : T.proj ((y - x) - unitStep μ) = 0 := by
    rw [map_sub, map_sub, h, Periods.step]
    abel
  have hn : (y - x) - unitStep μ ≠ 0 := by
    intro he
    apply hne
    have h := sub_eq_zero.mp he
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  have hd := euclNorm_add_le (y - x) (-unitStep μ)
  rw [euclNorm_neg, ← sub_eq_add_neg] at hd
  have hμ : euclNorm (unitStep μ) ≤ 1 := by
    simpa only [stepNorm_unit, Nat.cast_one] using euclNorm_le_stepNorm (unitStep μ)
  linarith only [hT _ hn hp, hd, hμ, smallSupport_diameter hP hx hy, hw]

open Classical in
/-- A graph with both ends inside a small support lifts together with the support. -/
theorem smallSupport_lift_graph {w : ℝ} (hw : 4 ≤ w) (hT : T.Long w)
    {Q : Finset Lattice} (hQ : IsSmallSet w Q) {P : Finset G} (hP : Q.image T.proj = P)
    {X : Finset (EdgeOf G)} (hX : T.sites X ⊆ P) :
    ∃ Y : Finset (EdgeOf Lattice), Periods.plane.sites Y ⊆ Q ∧ Y.image T.projEdge = X := by
  classical
  let Y := (Q.product (Finset.univ : Finset (Fin 2))).filter (fun f => T.projEdge f ∈ X)
  have htip {f : EdgeOf Lattice} (hbase : f.1 ∈ Q) (hf : T.projEdge f ∈ X) :
      Periods.plane.tip f ∈ Q := by
    have hmem : T.tip (T.projEdge f) ∈ P := hX (Finset.mem_union_right _
      (Finset.mem_image_of_mem T.tip hf))
    rw [← hP] at hmem
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hmem
    change T.proj y = T.proj f.1 + T.step f.2 at he
    have h := smallSupport_step hw hT hQ hbase hy f.2 he
    simpa only [Periods.tip, Periods.step, Periods.plane, AddMonoidHom.id_apply, ← h] using hy
  refine ⟨Y, ?_, ?_⟩
  · intro y hy
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hy
    obtain ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ := hy
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hf).1).1
    · exact htip (Finset.mem_product.mp (Finset.mem_filter.mp hf).1).1 (Finset.mem_filter.mp hf).2
  · ext f
    constructor
    · intro hf
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
      exact (Finset.mem_filter.mp ha).2
    · intro hf
      have hbase : f.1 ∈ P := hX (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst hf))
      rw [← hP] at hbase
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hbase
      have he' : T.projEdge (x, f.2) = f := Prod.ext he rfl
      exact Finset.mem_image.mpr ⟨(x, f.2),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, he' ▸ hf⟩, he'⟩

private theorem cast_valMinAbs_sq_le {w : ℕ} [NeZero w] (z : ℤ) :
    ((z : ZMod w).valMinAbs : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by
  have hn := ZMod.natAbs_min_of_le_div_two w _ z
    (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le (z : ZMod w))
  have h : |((z : ZMod w).valMinAbs : ℝ)| ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hn
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sqNorm_proj_le {w : ℕ} [NeZero w] (x : Lattice) :
    sqNorm ((Periods.square w w).proj x) ≤ euclNorm x ^ 2 := by
  rw [euclNorm, Real.sq_sqrt (by positivity)]
  exact add_le_add (cast_valMinAbs_sq_le (w := w) (x 0)) (cast_valMinAbs_sq_le (w := w) (x 1))

private theorem cast_valMinAbs_sq_eq {w : ℕ} [NeZero w] (z : ℤ)
    (hz : |(z : ℝ)| ≤ (w : ℝ) / 2) :
    ((z : ZMod w).valMinAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
  have hn : z.natAbs ≤ w / 2 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, le_div_iff₀ (by norm_num)] at hz
    have h : z.natAbs * 2 ≤ w := by exact_mod_cast hz
    omega
  have hm := ZMod.natAbs_min_of_le_div_two w z (z : ZMod w).valMinAbs
    (ZMod.coe_valMinAbs (z : ZMod w)).symm hn
  have h : |(z : ℝ)| ≤ |((z : ZMod w).valMinAbs : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hm
  exact le_antisymm (cast_valMinAbs_sq_le z) (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)

theorem sqNorm_proj_eq_of_near {w : ℕ} [NeZero w] (x : Lattice)
    (hx : euclNorm x ≤ (w : ℝ) / 2) :
    sqNorm ((Periods.square w w).proj x) = euclNorm x ^ 2 := by
  have hx₀ : |(x 0 : ℝ)| ≤ euclNorm x :=
    Real.abs_le_sqrt (by linarith only [sq_nonneg (x 1 : ℝ)])
  have hx₁ : |(x 1 : ℝ)| ≤ euclNorm x :=
    Real.abs_le_sqrt (by linarith only [sq_nonneg (x 0 : ℝ)])
  rw [euclNorm, Real.sq_sqrt (by positivity)]
  exact congrArg₂ (· + ·) (cast_valMinAbs_sq_eq (x 0) (hx₀.trans hx))
    (cast_valMinAbs_sq_eq (x 1) (hx₁.trans hx))

end SigmaModel.DriftFiniteSide
