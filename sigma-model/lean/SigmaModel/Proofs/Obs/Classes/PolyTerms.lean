module

public import SigmaModel.Statements.Obs.Density
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PolyTerms (paper, L1063–L1072)

The common mask supplies every spin used by a polynomial. The symmetry average
is invariant, and its quadratic affine coefficient is canceled by the unit-bond term.
-/

public section

open scoped Matrix

namespace SigmaModel
namespace PolyTerms

variable {n h : ℕ}

private theorem base_mem_sites {X : Finset (Bond 0)} {e : Bond 0} (he : e ∈ X) :
    e.1 ∈ bondSites X :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)

private theorem tip_mem_sites {X : Finset (Bond 0)} {e : Bond 0} (he : e ∈ X) :
    e.tip ∈ bondSites X :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Bond.tip he)

private theorem path_end_mem {o r : Site 0 0} (hr : r ≠ 0) :
    o + r ∈ bondSites (pathBonds o r) := by
  obtain ⟨a, b⟩ := r
  rcases lt_trichotomy (coordInt a) 0 with ha | ha | ha
  · refine base_mem_sites (e := (o + (a, b), 0)) (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨(coordInt a, coordInt b), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨min_le_right _ _, ha.trans_le (le_max_left _ _)⟩, by simp⟩, rfl⟩
  · have ha' : a = 0 := ha
    subst a
    have hb : coordInt b ≠ 0 := by
      intro hb
      exact hr (Prod.ext rfl hb)
    rcases lt_or_gt_of_ne hb with hb | hb
    · refine base_mem_sites (e := (o + (0, b), 1)) (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨(0, coordInt b), Finset.mem_product.mpr
        ⟨by simp, Finset.mem_Ico.mpr ⟨min_le_right _ _, hb.trans_le (le_max_left _ _)⟩⟩, rfl⟩
    · let b' : ZMod 0 := (coordInt b - 1 : ℤ)
      have he : (o + (0, b'), 1) ∈ pathBonds o (0, b) := by
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(0, coordInt b - 1), ?_, rfl⟩)
        refine Finset.mem_product.mpr ⟨by simp, Finset.mem_Ico.mpr ?_⟩
        change min 0 (coordInt b) ≤ coordInt b - 1 ∧ coordInt b - 1 < max 0 (coordInt b)
        omega
      have hs : b' + 1 = b := by
        change coordInt b - 1 + 1 = coordInt b
        omega
      simpa [Bond.tip, step, add_assoc, Prod.mk_add_mk, hs] using tip_mem_sites he
  · let a' : ZMod 0 := (coordInt a - 1 : ℤ)
    have he : (o + (a', b), 0) ∈ pathBonds o (a, b) := by
      refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(coordInt a - 1, coordInt b), ?_, rfl⟩)
      refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, by simp⟩
      change min 0 (coordInt a) ≤ coordInt a - 1 ∧ coordInt a - 1 < max 0 (coordInt a)
      omega
    have hs : a' + 1 = a := by
      change coordInt a - 1 + 1 = coordInt a
      omega
    simpa [Bond.tip, step, add_assoc, Prod.mk_add_mk, hs] using tip_mem_sites he

private theorem sites_mono {X Y : Finset (Bond 0)} (hXY : X ⊆ Y) :
    bondSites X ⊆ bondSites Y :=
  Finset.union_subset_union (Finset.image_subset_image hXY) (Finset.image_subset_image hXY)

private theorem unit_paths_le (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (i : Fin 2) :
    pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i) ⊆ polyGraphOn sym r o := by
  intro e he
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)

private theorem anchor_mem (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) :
    o ∈ bondSites (polyGraphOn sym r o) := by
  apply base_mem_sites (e := (o, 0))
  apply unit_paths_le sym r o 0
  apply Finset.mem_union_left _
  apply Finset.mem_union_left _
  refine Finset.mem_image.mpr ⟨((0, 0) : ℤ × ℤ), ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, by simp⟩
    change min (0 : ℤ) 1 ≤ 0 ∧ 0 < max 0 1
    decide
  · change (o + (0 : Site 0 0), (0 : Fin 2)) = (o, 0)
    rw [add_zero]

private theorem endpoint_mem {X : Finset (Bond 0)} {o d : Site 0 0}
    (ho : o ∈ bondSites X) (hd : pathBonds o d ⊆ X) : o + d ∈ bondSites X := by
  by_cases hz : d = 0
  · simpa [hz] using ho
  · exact sites_mono hd (path_end_mem hz)

private theorem unitSquare_local {X : Finset (Site 0 0)} {o : Site 0 0}
    (ho : o ∈ X) (hp : ∀ i, o + step 0 0 i ∈ X) (hm : ∀ i, o - step 0 0 i ∈ X) :
    DependsOn (fun q : Config (Site 0 0) n => unitSquare q o) (X : Set (Site 0 0)) := by
  intro q q' hq
  change unitSquare q o = unitSquare q' o
  unfold unitSquare
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    simp only [tangAt, hq o ho, hq _ (hp i), hq _ (hm i)]

private theorem term_local (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) :
    DependsOn (polyTermOn (n := n) sym r o) (bondSites (polyGraphOn sym r o) : Set (Site 0 0)) := by
  intro q q' hq
  have ho := anchor_mem sym r o
  have hu := unitSquare_local (n := n) ho
    (fun i => endpoint_mem ho ((Finset.subset_union_left).trans (unit_paths_le sym r o i)))
    (fun i => by
      rw [sub_eq_add_neg]
      exact endpoint_mem ho ((Finset.subset_union_right).trans (unit_paths_le sym r o i)))
    hq
  change unitSquare q o = unitSquare q' o at hu
  unfold polyTermOn
  rw [hu]
  congr 2
  refine Finset.sum_congr rfl fun g hg => Finset.prod_congr rfl fun i _ => ?_
  have paths : pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2) ⊆
      polyGraphOn sym r o := fun e he => Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
  have h₁ := endpoint_mem ho (Finset.subset_union_left.trans paths)
  have h₂ := endpoint_mem ho (Finset.subset_union_right.trans paths)
  simp only [tangAt, hq o ho, hq _ h₁, hq _ h₂]

private theorem tangAt_rotate (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n)
    (o x : Site 0 0) : tangAt (rotConfig g q) o x = g (tangAt q o x) := by
  change tang (g (q o)) (g (q x)) = g (tang (q o) (q x))
  simp [tang, g.inner_map_map]

private theorem term_rotate (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n) :
    polyTermOn sym r o (rotConfig g q) = polyTermOn sym r o q := by
  simp only [polyTermOn, unitSquare, tangAt_rotate, g.inner_map_map, g.norm_map]

private theorem term_translate (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o a : Site 0 0) (q : Config (Site 0 0) n) :
    polyTermOn sym r (o + a) q = polyTermOn sym r o (fun x => q (x + a)) := by
  simp only [polyTermOn, unitSquare, tangAt, sub_eq_add_neg, add_assoc, add_comm a]

private abbrev SquareCode := Bool × Bool × Bool

private def composeCode (g k : SquareCode) : SquareCode :=
  let signs := if g.1 then (k.2.2, k.2.1) else k.2
  (g.1 ^^ k.1, g.2.1 ^^ signs.1, g.2.2 ^^ signs.2)

private theorem sqMap_comp (g k : SquareCode) (x : Site 0 0) :
    sqMap g (sqMap k x) = sqMap (composeCode g k) x := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rcases k with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [sqMap, composeCode]

private theorem sqMap_add (g : SquareCode) (x y : Site 0 0) :
    sqMap g (x + y) = sqMap g x + sqMap g y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [sqMap, add_comm]

private theorem composeCode_injective (g : SquareCode) : Function.Injective (composeCode g) := by
  have h : ∀ (g k j : SquareCode), composeCode g k = composeCode g j → k = j := by decide
  exact fun k j => h g k j

private theorem image_composeCode {sym : Finset SquareCode}
    (hs : sym = Finset.univ ∨ sym = turnCodes) {g : SquareCode} (hg : g ∈ sym) :
    sym.image (composeCode g) = sym := by
  apply Finset.eq_of_subset_of_card_le
  · rcases hs with rfl | rfl
    · exact Finset.subset_univ _
    · have hclosed : ∀ g k : SquareCode, g ∈ turnCodes → k ∈ turnCodes →
          composeCode g k ∈ turnCodes := by
        rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> simp [turnCodes, composeCode]
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact hclosed g j hg hj
  · rw [Finset.card_image_of_injective _ (composeCode_injective g)]

private theorem unit_sum_square (g : SquareCode) (F : Site 0 0 → ℝ) :
    (∑ i, (F (sqMap g (step 0 0 i)) + F (sqMap g (-step 0 0 i)))) =
      ∑ i, (F (step 0 0 i) + F (-step 0 0 i)) := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [Fin.sum_univ_two, sqMap, step] <;> ring

private theorem unitSquare_square (g : SquareCode) (q : Config (Site 0 0) n) (o : Site 0 0) :
    unitSquare q (sqMap g o) = unitSquare (fun x => q (sqMap g x)) o := by
  simp only [unitSquare, tangAt, sub_eq_add_neg, sqMap_add]
  let F (d : Site 0 0) : ℝ := ‖tangAt q (sqMap g o) (sqMap g o + d)‖ ^ 2
  change (∑ i, (F (step 0 0 i) + F (-step 0 0 i))) / 4 =
    (∑ i, (F (sqMap g (step 0 0 i)) + F (sqMap g (-step 0 0 i)))) / 4
  exact congrArg (fun z : ℝ => z / 4) (unit_sum_square g F).symm

private theorem term_square {sym : Finset SquareCode}
    (hs : sym = Finset.univ ∨ sym = turnCodes) (r : Fin h → Site 0 0 × Site 0 0)
    (o : Site 0 0) {g : SquareCode} (hg : g ∈ sym) (q : Config (Site 0 0) n) :
    polyTermOn sym r (sqMap g o) q = polyTermOn sym r o (fun x => q (sqMap g x)) := by
  let f (k : SquareCode) := ∏ i, inner ℝ
    (tangAt q (sqMap g o) (sqMap g o + sqMap k (r i).1))
    (tangAt q (sqMap g o) (sqMap g o + sqMap k (r i).2))
  have hsum : ∑ k ∈ sym, f (composeCode g k) = ∑ k ∈ sym, f k := by
    calc
      _ = ∑ k ∈ sym.image (composeCode g), f k :=
        (Finset.sum_image (fun x _ y _ hxy => @composeCode_injective g x y hxy)).symm
      _ = _ := by rw [image_composeCode hs hg]
  unfold polyTermOn
  rw [← unitSquare_square]
  simp only [tangAt, sqMap_add, sqMap_comp]
  change (∑ k ∈ sym, f k) / _ - _ = (∑ k ∈ sym, f (composeCode g k)) / _ - _
  rw [hsum]

private noncomputable def affineConfig {e v : Amb n} (f : IsFrame e v) (o : Site 0 0)
    (t : ℝ) (x : Site 0 0) : Sph n :=
  tilt f (t * (coordInt x.1 - coordInt o.1 : ℤ))

private theorem affine_tang {e v : Amb n} (f : IsFrame e v) (o x : Site 0 0) (t : ℝ) :
    tangAt (affineConfig f o t) o x =
      Real.sin (t * (coordInt x.1 - coordInt o.1 : ℤ)) • v := by
  simp [tangAt, affineConfig, tilt, tang, inner_add_right, inner_smul_right, f.norm_e, f.orth]

private theorem coord_displacement (o x : Site 0 0) :
    coordInt (o + x).1 - coordInt o.1 = coordInt x.1 := by
  change coordInt o.1 + coordInt x.1 - coordInt o.1 = coordInt x.1
  omega

private theorem affine_inner {e v : Amb n} (f : IsFrame e v) (o x y : Site 0 0) (t : ℝ) :
    inner ℝ (tangAt (affineConfig f o t) o (o + x)) (tangAt (affineConfig f o t) o (o + y)) =
      Real.sin (t * coordInt x.1) * Real.sin (t * coordInt y.1) := by
  simp only [affine_tang, coord_displacement, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, f.norm_v, one_pow]
  ring

private theorem affine_unitSquare {e v : Amb n} (f : IsFrame e v) (o : Site 0 0) :
    (fun t : ℝ => unitSquare (affineConfig f o t) o) =
      fun t : ℝ => Real.sin (t * 1) * Real.sin (t * 1) / 2 := by
  funext t
  simp only [unitSquare, sub_eq_add_neg, ← real_inner_self_eq_norm_sq, affine_inner,
    Fin.sum_univ_two]
  have h₀ : coordInt (step 0 0 0).1 = 1 := rfl
  have h₁ : coordInt (step 0 0 1).1 = 0 := rfl
  have h₂ : coordInt (-step 0 0 0).1 = -1 := rfl
  have h₃ : coordInt (-step 0 0 1).1 = 0 := rfl
  simp only [h₀, h₁, h₂, h₃, Int.cast_one, Int.cast_zero, Int.cast_neg, mul_one, mul_zero,
    mul_neg, Real.sin_neg, Real.sin_zero]
  ring

private theorem second_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun t => f t * g t) 0 =
      f 0 * iteratedDeriv 2 g 0 + 2 * deriv f 0 * deriv g 0 + iteratedDeriv 2 f 0 * g 0 := by
  change iteratedDeriv 2 (f * g) 0 = _
  rw [iteratedDeriv_mul hf hg]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]

private theorem sine_smooth (a : ℝ) : ContDiffAt ℝ 2 (fun t => Real.sin (t * a)) 0 :=
  (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).contDiffAt

private theorem sin_pair_second (a b : ℝ) :
    iteratedDeriv 2 (fun t => Real.sin (t * a) * Real.sin (t * b)) 0 = 2 * a * b := by
  rw [second_mul (sine_smooth a) (sine_smooth b)]
  simp

private theorem sin_pair_deriv (a b : ℝ) :
    HasDerivAt (fun t => Real.sin (t * a) * Real.sin (t * b)) 0 0 := by
  change HasDerivAt ((fun t => Real.sin (t * a)) * fun t => Real.sin (t * b)) 0 0
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).sin.mul
    (((hasDerivAt_id (0 : ℝ)).mul_const b).sin))

private theorem many_factors_second {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (hI : 1 < I.card) {p : ι → ℝ → ℝ}
    (hs : ∀ i ∈ I, ContDiffAt ℝ 2 (p i) 0)
    (hz : ∀ i ∈ I, p i 0 = 0)
    (hd : ∀ i ∈ I, HasDerivAt (p i) 0 0) :
    iteratedDeriv 2 (fun t => ∏ i ∈ I, p i t) 0 = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let J := I.erase i
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (I.erase i).card
    rw [Finset.card_erase_of_mem hi]
    omega
  have hJI : J ⊆ I := Finset.erase_subset _ _
  let g (t : ℝ) := ∏ j ∈ J, p j t
  have hg : ContDiffAt ℝ 2 g 0 := contDiffAt_prod fun j hj => hs j (hJI hj)
  have hzg : g 0 = 0 := by
    obtain ⟨j, hj⟩ := hJ
    exact Finset.prod_eq_zero hj (hz j (hJI hj))
  have hp : (fun t => ∏ j ∈ I, p j t) = fun t => p i t * g t := by
    funext t
    exact ((mul_comm _ _).trans (Finset.prod_erase_mul I (fun j => p j t) hi)).symm
  rw [hp, second_mul (hs i hi) hg, hz i hi, hzg, (hd i hi).deriv]
  ring

private theorem average_first {sym : Finset SquareCode}
    (hs : sym = Finset.univ ∨ sym = turnCodes) (x y : Site 0 0) :
    (∑ g ∈ sym, 2 * (coordInt (sqMap g x).1 : ℝ) * coordInt (sqMap g y).1) / sym.card =
      dispInner x y := by
  have hcoord (g : SquareCode) (x : Site 0 0) :
      (coordInt (sqMap g x).1 : ℝ) =
        (if g.2.1 then -1 else 1) * (if g.1 then (coordInt x.2 : ℝ) else (coordInt x.1 : ℝ)) := by
    have hneg (z : ZMod 0) : coordInt (-z) = -coordInt z := rfl
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [sqMap, hneg]
  simp only [hcoord]
  rcases hs with rfl | rfl
  · simp [Fintype.sum_prod_type, dispInner]; ring
  · simp [turnCodes, dispInner]; ring

private noncomputable def sinePair (g : SquareCode) (d : Site 0 0 × Site 0 0) (t : ℝ) : ℝ :=
  Real.sin (t * coordInt (sqMap g d.1).1) * Real.sin (t * coordInt (sqMap g d.2).1)

private theorem sinePair_smooth (g : SquareCode) (d : Site 0 0 × Site 0 0) :
    ContDiffAt ℝ 2 (sinePair g d) 0 :=
  (sine_smooth _).mul (sine_smooth _)

private theorem sinePair_zero (g : SquareCode) (d : Site 0 0 × Site 0 0) :
    sinePair g d 0 = 0 := by simp [sinePair]

private theorem average_second {sym : Finset SquareCode}
    (hs : sym = Finset.univ ∨ sym = turnCodes) (r : Fin h → Site 0 0 × Site 0 0) (hh : 1 ≤ h) :
    iteratedDeriv 2 (fun t => (∑ g ∈ sym, ∏ i, sinePair g (r i) t) / sym.card) 0 =
      if h = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0 := by
  let p (g : SquareCode) (t : ℝ) := ∏ i, sinePair g (r i) t
  have hp (g : SquareCode) : ContDiffAt ℝ 2 (p g) 0 :=
    contDiffAt_prod fun i _ => sinePair_smooth g (r i)
  change iteratedDeriv 2 (fun t => (∑ g ∈ sym, p g t) / (sym.card : ℝ)) 0 = _
  rw [iteratedDeriv_div_const]
  have hsum : iteratedDeriv 2 (fun t => ∑ g ∈ sym, p g t) 0 =
      ∑ g ∈ sym, iteratedDeriv 2 (p g) 0 := by
    have heq : (fun t => ∑ g ∈ sym, p g t) = ∑ g ∈ sym, p g := by
      funext t
      rw [Finset.sum_apply]
    rw [heq, iteratedDeriv_sum (fun g _ => hp g)]
  rw [hsum]
  by_cases h1 : h = 1
  · subst h
    simp only [p, Fin.prod_univ_one, Fin.sum_univ_one, sinePair, sin_pair_second]
    exact average_first hs (r 0).1 (r 0).2
  · rw [ite_eq_right h1]
    have hout (g : SquareCode) : iteratedDeriv 2 (p g) 0 = 0 := by
      refine many_factors_second Finset.univ (by simpa using (show 1 < h by omega))
        (fun i _ => sinePair_smooth g (r i)) (fun i _ => sinePair_zero g (r i)) ?_
      exact fun _ _ => sin_pair_deriv _ _
    simp [hout]

private theorem affine_coefficients {sym : Finset SquareCode}
    (hs : sym = Finset.univ ∨ sym = turnCodes) (r : Fin h → Site 0 0 × Site 0 0)
    (hh : 1 ≤ h) (o : Site 0 0) {e v : Amb n} (f : IsFrame e v) :
    polyTermOn sym r o (affineConfig f o 0) = 0 ∧
      iteratedDeriv 2 (fun t => polyTermOn sym r o (affineConfig f o t)) 0 = 0 ∧
      iteratedDeriv 2 (fun t => unitSquare (affineConfig f o t) o) 0 = 1 := by
  let A (t : ℝ) := (∑ g ∈ sym, ∏ i, sinePair g (r i) t) / (sym.card : ℝ)
  let U := fun t : ℝ => Real.sin (t * 1) * Real.sin (t * 1) / 2
  let c : ℝ := if h = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0
  have hU : (fun t => unitSquare (affineConfig f o t) o) = U := affine_unitSquare f o
  have hpoly : (fun t => polyTermOn sym r o (affineConfig f o t)) =
      fun t => A t - c * U t := by
    funext t
    unfold polyTermOn
    rw [show unitSquare (affineConfig f o t) o = U t from congrFun hU t]
    simp only [A, affine_inner, sinePair]
    by_cases hh' : h = 1 <;> simp [c, hh']
  have hU₂ : iteratedDeriv 2 U 0 = 1 := by
    unfold U
    rw [iteratedDeriv_div_const, sin_pair_second]
    norm_num
  rw [hU]
  refine ⟨?_, ?_, hU₂⟩
  · change (fun t => polyTermOn sym r o (affineConfig f o t)) 0 = 0
    rw [hpoly]
    have hprod (g : SquareCode) : ∏ i, sinePair g (r i) 0 = 0 :=
      Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) (sinePair_zero _ _)
    simp [A, U, hprod]
  · rw [hpoly]
    have hA : ContDiffAt ℝ 2 A 0 := by
      apply ContDiffAt.div_const
      let p (g : SquareCode) (t : ℝ) := ∏ i, sinePair g (r i) t
      change ContDiffAt ℝ 2 (fun t => ∑ g ∈ sym, p g t) 0
      exact ContDiffAt.sum (s := sym) (f := p) fun g _ =>
        contDiffAt_prod fun i _ => sinePair_smooth g (r i)
    have hUs : ContDiffAt ℝ 2 U 0 :=
      ((sine_smooth 1).mul (sine_smooth 1)).div_const 2
    change iteratedDeriv 2 (A - fun t => c * U t) 0 = 0
    rw [iteratedDeriv_sub hA (contDiffAt_const.mul hUs), iteratedDeriv_const_mul c hUs,
      average_second hs r hh, hU₂]
    simp [c]

end PolyTerms

open PolyTerms in
theorem PolyTerms.proof : PolyTerms.Stmt := by
  intro n h sym r o hh hs
  refine ⟨term_local sym r o, term_rotate sym r o, term_translate sym r o, ?_, ?_, ?_⟩
  · intro g hg q
    exact term_square hs r o hg q
  · intro e v f
    exact affine_coefficients hs r hh o f
  · intro q
    have hcard : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
    exact ⟨by simp only [polyTermOn, polyTerm, hcard, Nat.cast_ofNat], rfl⟩

end SigmaModel
