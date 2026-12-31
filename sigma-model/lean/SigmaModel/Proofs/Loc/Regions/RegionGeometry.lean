module

public import SigmaModel.Statements.Loc.Regions
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Data.Int.Interval

/-!
# LocRegionGeometry (L2878-L2884)

The enlargement is a union of balls of radius seven times the marking radius,
centred at the basepoints of the bonds in the component.
-/

public section

namespace SigmaModel
namespace LocRegionGeometry

open Bg

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem stepNorm_add_le (v w : Lattice) :
    stepNorm (v + w) ≤ stepNorm v + stepNorm w := by
  have h0 := Int.natAbs_add_le (v 0) (w 0)
  have h1 := Int.natAbs_add_le (v 1) (w 1)
  change ((v + w) 0).natAbs + ((v + w) 1).natAbs ≤
    (v 0).natAbs + (v 1).natAbs + ((w 0).natAbs + (w 1).natAbs)
  change ((v 0 + w 0).natAbs + (v 1 + w 1).natAbs) ≤ _
  omega

private theorem stepNorm_unit (i : Fin 2) : stepNorm (unitStep i) = 1 := by
  fin_cases i <;> simp [stepNorm, unitStep]

private theorem dist_witness (x y : G) :
    ∃ z : Lattice, T.proj z = y - x ∧ stepNorm z = T.graphDist x y := by
  unfold Periods.graphDist
  exact Nat.sInf_mem (s := {m | ∃ z, T.proj z = y - x ∧ stepNorm z = m})
    ⟨_, T.lift (y - x), T.proj_lift _, rfl⟩

private theorem dist_self (x : G) : T.graphDist x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold Periods.graphDist
  exact Nat.sInf_le ⟨0, by simp, rfl⟩

private theorem dist_comm (x y : G) : T.graphDist x y = T.graphDist y x := by
  have reverse (a b : G) : T.graphDist b a ≤ T.graphDist a b := by
    obtain ⟨z, hz, hl⟩ := dist_witness T a b
    change sInf {m | ∃ z, T.proj z = a - b ∧ stepNorm z = m} ≤ T.graphDist a b
    exact Nat.sInf_le ⟨-z, by rw [map_neg, hz, neg_sub],
      by simpa [stepNorm] using hl⟩
  exact le_antisymm (reverse y x) (reverse x y)

private theorem dist_triangle (x y z : G) :
    T.graphDist x z ≤ T.graphDist x y + T.graphDist y z := by
  obtain ⟨u, hu, lu⟩ := dist_witness T x y
  obtain ⟨v, hv, lv⟩ := dist_witness T y z
  calc
    _ ≤ stepNorm (u + v) := by
      unfold Periods.graphDist
      exact Nat.sInf_le ⟨u + v, by
        rw [map_add, hu, hv]
        abel, rfl⟩
    _ ≤ _ := by simpa only [lu, lv] using stepNorm_add_le u v

private theorem dist_tip (e : EdgeOf G) : T.graphDist e.1 (T.tip e) ≤ 1 := by
  unfold Periods.graphDist
  exact Nat.sInf_le ⟨unitStep e.2, by simp [Periods.tip, Periods.step], stepNorm_unit e.2⟩

private theorem signed_norm (u : Fin 2 × Bool) : stepNorm (signedStep u) = 1 := by
  unfold signedStep
  change stepNorm (if u.2 then unitStep u.1 else -unitStep u.1) = 1
  split
  · exact stepNorm_unit _
  · simpa [stepNorm] using stepNorm_unit u.1

private theorem prefix_norm (z : Lattice) (j : ℕ)
    (hj : j ≤ (coordinatePath z).length) : stepNorm (pathOffset z j) ≤ j := by
  induction j with
  | zero => simp [PathGeometry.offset_zero, stepNorm]
  | succ j ih =>
    let k : Fin (coordinatePath z).length := ⟨j, hj⟩
    rw [PathGeometry.offset_succ z k]
    exact (stepNorm_add_le _ _).trans
      (Nat.add_le_add (ih (Nat.le_of_succ_le hj)) (signed_norm _).le)

private theorem adj_signed (x : G) (u : Fin 2 × Bool) :
    T.Adj x (x + T.proj (signedStep u)) := by
  unfold signedStep
  change T.Adj x (x + T.proj (if u.2 then unitStep u.1 else -unitStep u.1))
  split
  · exact ⟨u.1, Or.inl rfl⟩
  · exact ⟨u.1, Or.inr (by simp [Periods.step])⟩

private abbrev inside (P : Finset G) (x y : G) : Prop := x ∈ P ∧ y ∈ P ∧ T.Adj x y

private theorem inside_reverse {P : Finset G} {x y : G}
    (h : Relation.ReflTransGen (inside T P) x y) : Relation.ReflTransGen (inside T P) y x := by
  let hsymm : Std.Symm (inside T P) := ⟨fun _ _ ⟨hx, hy, i, hi⟩ => ⟨hy, hx, i, hi.symm⟩⟩
  exact (@Relation.ReflTransGen.stdSymm _ _ hsymm).symm x y h

private theorem inside_mono {P Q : Finset G} (hPQ : P ⊆ Q) {x y : G}
    (h : Relation.ReflTransGen (inside T P) x y) : Relation.ReflTransGen (inside T Q) x y :=
  Relation.ReflTransGen.mono (r := inside T P) (p := inside T Q)
    (fun _ _ ⟨ha, hb, hab⟩ => ⟨hPQ ha, hPQ hb, hab⟩) x y h

private abbrev markStep (I : Finset (EdgeOf G)) (m : ℕ) (e f : EdgeOf G) : Prop :=
  e ∈ I ∧ f ∈ I ∧ locMarkLink T m e f

private theorem mark_reverse {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (h : Relation.ReflTransGen (markStep T I m) e f) :
    Relation.ReflTransGen (markStep T I m) f e := by
  let hsymm : Std.Symm (markStep T I m) :=
    ⟨fun _ _ ⟨he, hf, x, hx, y, hy, hxy⟩ =>
      ⟨hf, he, y, hy, x, hx, by rwa [dist_comm T]⟩⟩
  exact (@Relation.ReflTransGen.stdSymm _ _ hsymm).symm e f h

private theorem mem_component {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G} :
    f ∈ locMarkComponent T I m e ↔
      f ∈ I ∧ e ∈ I ∧ Relation.ReflTransGen (markStep T I m) e f := by
  classical
  exact Finset.mem_filter

private theorem component_eq {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (he : e ∈ I) (hf : f ∈ I) (hef : Relation.ReflTransGen (markStep T I m) e f) :
    locMarkComponent T I m e = locMarkComponent T I m f := by
  ext g
  rw [mem_component, mem_component]
  exact ⟨fun ⟨hg, _, heg⟩ => ⟨hg, hf, (mark_reverse T hef).trans heg⟩,
    fun ⟨hg, _, hfg⟩ => ⟨hg, he, hef.trans hfg⟩⟩

open Classical in
private noncomputable def endpoints (e : EdgeOf G) : Finset G := {e.1, T.tip e}

private theorem dist_to_endpoint {e : EdgeOf G} {y : G} (hy : y ∈ endpoints T e) :
    T.graphDist e.1 y ≤ 1 := by
  classical
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · simp [dist_self T]
  · exact dist_tip T e

private theorem linked_dist {m : ℕ} {e f : EdgeOf G} (h : locMarkLink T m e f) :
    T.graphDist e.1 f.1 ≤ 5 * m + 2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have h₁ := dist_triangle T e.1 x f.1
  have h₂ := dist_triangle T x y f.1
  have h₃ := dist_to_endpoint T (show x ∈ endpoints T e from hx)
  have h₄ := dist_to_endpoint T (show y ∈ endpoints T f from hy)
  rw [dist_comm T f.1 y] at h₄
  omega

variable [Fintype G]

open Classical in
private noncomputable def ball (x : G) (r : ℕ) : Finset G :=
  Finset.univ.filter fun y => T.graphDist x y ≤ r

private theorem mem_ball {x y : G} {r : ℕ} : y ∈ ball T x r ↔ T.graphDist x y ≤ r := by
  classical
  simp [ball]

private theorem ball_reach {x y : G} {r : ℕ} (hy : y ∈ ball T x r) :
    Relation.ReflTransGen (inside T (ball T x r)) x y := by
  obtain ⟨z, hz, hlen⟩ := dist_witness T x y
  have hlen' : (coordinatePath z).length ≤ r := by
    rw [PathGeometry.length_coordinatePath, ← stepNorm, hlen]
    exact (mem_ball T).mp hy
  let v := fun j => x + T.proj (pathOffset z j)
  have hmem (j : ℕ) (hj : j ≤ (coordinatePath z).length) : v j ∈ ball T x r := by
    apply (mem_ball T).mpr
    have h : T.graphDist x (v j) ≤ stepNorm (pathOffset z j) := by
      unfold Periods.graphDist
      exact Nat.sInf_le ⟨_, by simp [v], rfl⟩
    exact h.trans ((prefix_norm z j hj).trans (hj.trans hlen'))
  have hreach (j : ℕ) (hj : j ≤ (coordinatePath z).length) :
      Relation.ReflTransGen (inside T (ball T x r)) x (v j) := by
    induction j with
    | zero =>
      have hv : v 0 = x := by simp [v, PathGeometry.offset_zero]
      rw [hv]
    | succ j ih =>
      let k : Fin (coordinatePath z).length := ⟨j, hj⟩
      refine (ih (Nat.le_of_succ_le hj)).tail ⟨hmem j (Nat.le_of_succ_le hj), hmem _ hj, ?_⟩
      have hv : v (j + 1) = v j + T.proj (signedStep ((coordinatePath z).get k)) := by
        change x + T.proj (pathOffset z ((k : ℕ) + 1)) = _
        rw [PathGeometry.offset_succ z k, map_add, ← add_assoc]
      rw [hv]
      exact adj_signed T _ _
  have hv : v (coordinatePath z).length = y := by
    simp [v, PathGeometry.offset_end, hz]
  rw [← hv]
  exact hreach _ le_rfl

private theorem ball_card (x : G) (r : ℕ) : (ball T x r).card ≤ (2 * r + 1) ^ 2 := by
  classical
  let J := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let f := fun v : ℤ × ℤ => x + T.proj ![v.1, v.2]
  have hsubset : ball T x r ⊆ (J ×ˢ J).image f := by
    intro y hy
    obtain ⟨z, hz, hlen⟩ := dist_witness T x y
    have hbound : (z 0).natAbs + (z 1).natAbs ≤ r := hlen.trans_le ((mem_ball T).mp hy)
    refine Finset.mem_image.mpr ⟨(z 0, z 1), ?_, ?_⟩
    · simp only [Finset.mem_product, J, Finset.mem_Icc]
      omega
    · have hz' : (![z 0, z 1] : Lattice) = z := by
        funext i
        fin_cases i <;> rfl
      simp [f, hz', hz]
  have hJ : J.card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsubset).trans (Finset.card_image_le.trans
    (by rw [Finset.card_product, hJ, pow_two]))

open Classical in
private noncomputable def region (I : Finset (EdgeOf G)) (m : ℕ) (e : EdgeOf G) : Finset G :=
  Finset.univ.filter fun x =>
    ∃ f ∈ locMarkComponent T I m e, min (T.graphDist x f.1) (T.graphDist x (T.tip f)) ≤ m

private theorem mem_region {I : Finset (EdgeOf G)} {m : ℕ} {e : EdgeOf G} {x : G} :
    x ∈ region T I m e ↔
      ∃ f ∈ locMarkComponent T I m e, ∃ y ∈ endpoints T f, T.graphDist x y ≤ m := by
  classical
  simp [region, endpoints, min_le_iff, or_and_right, exists_or]

open Classical in
private theorem region_image (I : Finset (EdgeOf G)) (m : ℕ) :
    locRegions T I m = I.image (region T I m) := rfl

private theorem endpoints_mem_region {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (hf : f ∈ locMarkComponent T I m e) :
    f.1 ∈ region T I m e ∧ T.tip f ∈ region T I m e := by
  classical
  constructor
  · exact (mem_region T).mpr ⟨f, hf, f.1, by simp [endpoints], by simp [dist_self T]⟩
  · exact (mem_region T).mpr ⟨f, hf, T.tip f, by simp [endpoints], by simp [dist_self T]⟩

private theorem regions_separated {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (he : e ∈ I) (hf : f ∈ I) (hne : region T I m e ≠ region T I m f)
    {x y : G} (hx : x ∈ region T I m e) (hy : y ∈ region T I m f) :
    3 * m < T.graphDist x y := by
  by_contra! hxy
  obtain ⟨p, hp, u, hu, hxu⟩ := (mem_region T).mp hx
  obtain ⟨q, hq, v, hv, hyv⟩ := (mem_region T).mp hy
  rw [dist_comm T x u] at hxu
  have hlink : locMarkLink T m p q :=
    ⟨u, hu, v, hv, by
      have h₁ := dist_triangle T u x v
      have h₂ := dist_triangle T x y v
      omega⟩
  obtain ⟨hpI, _, hep⟩ := (mem_component T).mp hp
  obtain ⟨hqI, _, hfq⟩ := (mem_component T).mp hq
  have hpq : Relation.ReflTransGen (markStep T I m) p q := .single ⟨hpI, hqI, hlink⟩
  have hef := (hep.trans hpq).trans (mark_reverse T hfq)
  exact hne (by simp only [region, component_eq T he hf hef])

open Classical in
private noncomputable def enlargement (I : Finset (EdgeOf G)) (m : ℕ) (e : EdgeOf G) :
    Finset G := (locMarkComponent T I m e).biUnion fun f => ball T f.1 (7 * m)

private theorem ball_subset_enlargement {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (hf : f ∈ locMarkComponent T I m e) : ball T f.1 (7 * m) ⊆ enlargement T I m e := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨f, hf, hx⟩

private theorem region_subset_enlargement {I : Finset (EdgeOf G)} {m : ℕ} {e : EdgeOf G}
    (hm : 1 ≤ m) : region T I m e ⊆ enlargement T I m e := by
  intro x hx
  obtain ⟨f, hf, y, hy, hxy⟩ := (mem_region T).mp hx
  apply ball_subset_enlargement T hf
  apply (mem_ball T).mpr
  rw [dist_comm T x y] at hxy
  have h₁ := dist_triangle T f.1 y x
  have h₂ := dist_to_endpoint T hy
  omega

private theorem reach_base {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (hm : 1 ≤ m) (he : e ∈ I) (hef : Relation.ReflTransGen (markStep T I m) e f) :
    Relation.ReflTransGen (inside T (enlargement T I m e)) e.1 f.1 := by
  induction hef with
  | refl => exact .refl
  | @tail g f heg hgf ih =>
    have hg : g ∈ locMarkComponent T I m e := (mem_component T).mpr ⟨hgf.1, he, heg⟩
    have hball : f.1 ∈ ball T g.1 (7 * m) := (mem_ball T).mpr
      ((linked_dist T hgf.2.2).trans (by omega))
    exact ih.trans (inside_mono T (ball_subset_enlargement T hg) (ball_reach T hball))

private theorem enlargement_connected {I : Finset (EdgeOf G)} {m : ℕ} {e : EdgeOf G}
    (hm : 1 ≤ m) (he : e ∈ I) : T.Connected (enlargement T I m e) := by
  classical
  have reach (x : G) (hx : x ∈ enlargement T I m e) :
      Relation.ReflTransGen (inside T (enlargement T I m e)) e.1 x := by
    obtain ⟨f, hf, hfx⟩ := Finset.mem_biUnion.mp hx
    have hef := (mem_component T).mp hf |>.2.2
    exact (reach_base T hm he hef).trans
      (inside_mono T (ball_subset_enlargement T hf) (ball_reach T hfx))
  intro x hx y hy
  exact Relation.ReflTransGen.mono (r := inside T (enlargement T I m e))
    (fun _ _ ⟨_, hb, hab⟩ => ⟨hb, hab⟩) x y
    ((inside_reverse T (reach x hx)).trans (reach y hy))

private theorem component_subset_marks {I : Finset (EdgeOf G)} {m : ℕ} {e : EdgeOf G} :
    locMarkComponent T I m e ⊆ locMarksIn T I (region T I m e) := by
  classical
  intro f hf
  exact Finset.mem_filter.mpr ⟨((mem_component T).mp hf).1,
    Or.inl (endpoints_mem_region T hf).1⟩

private theorem enlargement_card {I : Finset (EdgeOf G)} {m : ℕ} {e : EdgeOf G}
    (hm : 1 ≤ m) :
    (enlargement T I m e).card ≤ 225 * m ^ 2 * (locMarksIn T I (region T I m e)).card := by
  classical
  let C := locMarkComponent T I m e
  calc
    _ ≤ ∑ f ∈ C, (ball T f.1 (7 * m)).card := Finset.card_biUnion_le
    _ ≤ C.card * (2 * (7 * m) + 1) ^ 2 :=
      Finset.sum_le_card_nsmul _ _ _ (fun f _ => ball_card T f.1 _)
    _ ≤ (locMarksIn T I (region T I m e)).card * (15 * m) ^ 2 := by
      exact Nat.mul_le_mul (Finset.card_le_card (component_subset_marks T))
        (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

end LocRegionGeometry

open LocRegionGeometry in
theorem LocRegionGeometry.proof : LocRegionGeometry.Stmt := by
  classical
  refine ⟨225, by norm_num, ?_⟩
  intro G _ _ T I m hm
  dsimp only
  simp only [region_image]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    have heC : e ∈ locMarkComponent T I m e := (mem_component T).mpr ⟨he, he, .refl⟩
    refine ⟨⟨e, component_subset_marks T heC⟩, enlargement T I m e,
      region_subset_enlargement T hm, enlargement_connected T hm he, ?_⟩
    exact_mod_cast enlargement_card T (I := I) (e := e) hm
  · intro a ha a' ha' hne x hx y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha'
    exact regions_separated T he hf hne hx hy
  · intro e he
    have heC : e ∈ locMarkComponent T I m e := (mem_component T).mpr ⟨he, he, .refl⟩
    exact ⟨region T I m e, Finset.mem_image_of_mem _ he, endpoints_mem_region T heC⟩

end SigmaModel
