module

public import SigmaModel.Statements.Point.Limit
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Cluster.Routing.RelativeArc

/-! Fixed square and collar identification, L7458–L7463.
Patch injectivity adapts this project's Model/Closable/PlaneGibbs.lean. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.PointLimit

theorem toTorus_add (R : ℕ) (x y : Site 0 0) :
    toTorus R (x + y) = toTorus R x + toTorus R y := by
  exact Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)

theorem toTorus_step (R : ℕ) (i : Fin 2) :
    toTorus R (step 0 0 i) = step R R i := by
  fin_cases i <;> apply Prod.ext
  · exact Int.cast_one
  · exact Int.cast_zero
  · exact Int.cast_zero
  · exact Int.cast_one

theorem toTorus_sub (R : ℕ) (x y : Site 0 0) :
    toTorus R (x - y) = toTorus R x - toTorus R y := by
  exact Prod.ext (Int.cast_sub _ _) (Int.cast_sub _ _)

theorem eventually_injOn_toTorus (B : Finset (Site 0 0)) :
    ∀ᶠ R : ℕ in atTop, Set.InjOn (toTorus (R + 3)) (B : Set (Site 0 0)) := by
  apply (B.eventually_all).2
  intro x _
  apply (B.eventually_all).2
  intro y _
  filter_upwards [eventually_gt_atTop ((coordInt y.1 - coordInt x.1).natAbs),
    eventually_gt_atTop ((coordInt y.2 - coordInt x.2).natAbs)] with R h₁ h₂ he
  have coord {a b : ℤ} (h : (a : ZMod (R + 3)) = b) (hR : (b - a).natAbs < R) :
      a = b := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (R + 3)).mp h
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      change (b - a).natAbs < ((R + 3 : ℕ) : ℤ).natAbs
      rw [Int.natAbs_natCast]
      omega))).symm
  exact Prod.ext (coord (congrArg Prod.fst he) h₁) (coord (congrArg Prod.snd he) h₂)

theorem square_image (o : Site 0 0) (m R : ℕ) :
    (square o m).image (toTorus R) = square (toTorus R o) m := by
  classical
  unfold square
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rw [Function.comp_apply, toTorus_add]
  congr 1
  apply Prod.ext
  · exact Int.cast_natCast k.1
  · exact Int.cast_natCast k.2

/-- The fixed patch containing a region and the endpoints of all bonds incident to it. -/
def neighbourPatch (I : Finset (Site 0 0)) : Finset (Site 0 0) :=
  I ∪ Finset.univ.biUnion fun i : Fin 2 =>
    I.image (fun x => x + step 0 0 i) ∪ I.image (fun x => x - step 0 0 i)

theorem mem_neighbourPatch {I : Finset (Site 0 0)} {x : Site 0 0} (hx : x ∈ I) :
    x ∈ neighbourPatch I := Finset.mem_union_left _ hx

theorem add_mem_neighbourPatch {I : Finset (Site 0 0)} {x : Site 0 0}
    (hx : x ∈ I) (i : Fin 2) : x + step 0 0 i ∈ neighbourPatch I :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩)

/-- Relabel a finite set by an injective projection. -/
noncomputable def imageEquiv {α γ : Type*} [DecidableEq γ]
    (I : Finset α) (g : α → γ) (hg : Set.InjOn g (I : Set α)) : I ≃ I.image g :=
  Equiv.ofBijective (fun x => ⟨g x, Finset.mem_image_of_mem _ x.2⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (hg x.2 y.2 (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

theorem eventually_dist_eq (x y : Site 0 0) : ∀ᶠ R : ℕ in atTop,
    siteDist (toTorus (R + 3) x) (toTorus (R + 3) y) = siteDist x y := by
  filter_upwards [eventually_gt_atTop (2 * (coordInt x.1 - coordInt y.1).natAbs),
    eventually_gt_atTop (2 * (coordInt x.2 - coordInt y.2).natAbs)] with R h₁ h₂
  have hd₁ := Bg.PathGeometry.centered_cast (n := R + 3) (coordInt x.1 - coordInt y.1)
    (Or.inr (by constructor <;> omega))
  have hd₂ := Bg.PathGeometry.centered_cast (n := R + 3) (coordInt x.2 - coordInt y.2)
    (Or.inr (by constructor <;> omega))
  unfold siteDist toTorus
  rw [← Int.cast_sub, ← Int.cast_sub, hd₁, hd₂]
  rfl

theorem collar_image {A I : Finset (Site 0 0)} {b : ℝ}
    (h : RangeCollar A I b) : ∀ᶠ R : ℕ in atTop,
    RangeCollar (A.image (toTorus (R + 3))) (I.image (toTorus (R + 3))) b := by
  have hd : ∀ᶠ R : ℕ in atTop, ∀ x ∈ A, ∀ y ∈ I,
      siteDist (toTorus (R + 3) x) (toTorus (R + 3) y) = siteDist x y :=
    (A.eventually_all).mpr fun x _ => (I.eventually_all).mpr fun y _ => eventually_dist_eq x y
  filter_upwards [hd] with R hR
  refine ⟨Finset.image_subset_image h.1, ?_⟩
  intro x hx y hy hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
  rw [hR a ha c hc]
  apply h.2 a ha c hc
  obtain ⟨z, hz, hdist⟩ := hz
  rcases ScreenRouting.unit_bond hdist with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨c + step 0 0 i, ?_, ?_⟩
    · intro hh
      apply hz
      rw [hi, ← toTorus_step, ← toTorus_add]
      exact Finset.mem_image_of_mem _ hh
    · have hle := Bg.PathGeometry.dist_step_le (c, i)
      change siteDist c (c + step 0 0 i) ≤ 1 at hle
      have hne : c ≠ c + step 0 0 i := by
        fin_cases i <;> simp [step, Prod.ext_iff]
      have hz0 := (Bg.PathGeometry.dist_zero_iff c (c + step 0 0 i)).not.mpr hne
      omega
  · refine ⟨c - step 0 0 i, ?_, ?_⟩
    · intro hh
      apply hz
      rw [← sub_eq_of_eq_add hi, ← toTorus_step, ← toTorus_sub]
      exact Finset.mem_image_of_mem _ hh
    · have hle := Bg.PathGeometry.dist_step_le (c - step 0 0 i, i)
      rw [sub_add_cancel, Bg.PathGeometry.dist_comm] at hle
      change siteDist c (c - step 0 0 i) ≤ 1 at hle
      have hne : c ≠ c - step 0 0 i := by
        intro he
        have he' := sub_eq_self.mp he.symm
        fin_cases i <;> simp [step, Prod.ext_iff] at he'
      have hz0 := (Bg.PathGeometry.dist_zero_iff c (c - step 0 0 i)).not.mpr hne
      omega

/-- Centered squares, with their supports a quarter of the side length from the boundary. -/
theorem eventually_centered_collar (A : Finset (Site 0 0)) :
    ∀ᶠ k : ℕ in atTop, RangeCollar A (square ((-(k : ℤ), -(k : ℤ)) : Site 0 0)
      (2 * k + 1)) ((1 / 4 : ℝ) * (2 * k + 1)) := by
  have hA : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A,
      2 * (coordInt x.1).natAbs + 2 ≤ k ∧ 2 * (coordInt x.2).natAbs + 2 ≤ k :=
    (A.eventually_all).mpr fun x _ =>
      (eventually_ge_atTop (2 * (coordInt x.1).natAbs + 2)).and
        (eventually_ge_atTop (2 * (coordInt x.2).natAbs + 2))
  filter_upwards [hA] with k hk
  let o : Site 0 0 := (-(k : ℤ), -(k : ℤ))
  have mem_square (z : Site 0 0) : z ∈ square o (2*k+1) ↔
      -(k : ℤ) ≤ coordInt z.1 ∧ coordInt z.1 ≤ k ∧
        -(k : ℤ) ≤ coordInt z.2 ∧ coordInt z.2 ≤ k := by
    constructor
    · intro hz
      obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      simp only [Finset.mem_range] at hi hj
      change -(k : ℤ) ≤ -(k : ℤ) + (i : ℤ) ∧ -(k : ℤ) + (i : ℤ) ≤ k ∧
        -(k : ℤ) ≤ -(k : ℤ) + (j : ℤ) ∧ -(k : ℤ) + (j : ℤ) ≤ k
      omega
    · intro hz
      refine Finset.mem_image.mpr ⟨((coordInt z.1 + (k : ℤ)).toNat,
        (coordInt z.2 + (k : ℤ)).toNat),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, ?_⟩
      apply Prod.ext
      · change -(k : ℤ) + ((coordInt z.1 + (k : ℤ)).toNat : ℤ) = coordInt z.1
        omega
      · change -(k : ℤ) + ((coordInt z.2 + (k : ℤ)).toNat : ℤ) = coordInt z.2
        omega
  refine ⟨fun x hx => (mem_square x).mpr (by have := hk x hx; omega), ?_⟩
  intro x hx y hy hz
  obtain ⟨z, hz, hd⟩ := hz
  have hy' := (mem_square y).mp hy
  have hz' := fun hh => hz ((mem_square z).mpr hh)
  have hboundary : coordInt y.1 = k ∨ coordInt y.1 = -(k : ℤ) ∨
      coordInt y.2 = k ∨ coordInt y.2 = -(k : ℤ) := by
    rcases ScreenRouting.unit_bond hd with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hi] at hz'
      fin_cases i <;> simp [step] at hz'
      · have ha : coordInt (y.1 + 1) = coordInt y.1 + 1 := rfl
        rw [ha] at hz'
        omega
      · have ha : coordInt (y.2 + 1) = coordInt y.2 + 1 := rfl
        rw [ha] at hz'
        omega
    · have he := sub_eq_of_eq_add hi
      rw [← he] at hz'
      fin_cases i <;> simp [step] at hz'
      · have ha : coordInt (y.1 - 1) = coordInt y.1 - 1 := rfl
        rw [ha] at hz'
        omega
      · have ha : coordInt (y.2 - 1) = coordInt y.2 - 1 := rfl
        rw [ha] at hz'
        omega
  have hdist : siteDist x y = (coordInt x.1 - coordInt y.1).natAbs +
      (coordInt x.2 - coordInt y.2).natAbs := rfl
  have hx' := hk x hx
  -- The extra unit of clearance is retained in hk.
  have hstrong : k + 1 ≤ 2 * siteDist x y := by rw [hdist]; omega
  have hstrong' : (k : ℝ) + 1 ≤ 2 * (siteDist x y : ℝ) := by exact_mod_cast hstrong
  linarith

end SigmaModel.PointLimit

