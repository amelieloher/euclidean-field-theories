module

public import SigmaModel.Statements.Loc.RegionTree
import SigmaModel.Proofs.Bg.Polymer.Tree.Joining
import SigmaModel.Proofs.Obs.Loads.Walk
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # LocCoverTree (L2914–L2930)

Sample the load walk every `M` steps to bound the support and count the regions it
meets. The weighted site budget then verifies the one-child test for `Bg.TreeJoining`.
-/

public section

noncomputable section

open scoped Classical
open Finset Filter

namespace SigmaModel

variable {G : Type} [AddCommGroup G] (T : Periods G)

private def regionTouch (A : Finset (Finset G)) (P : Finset G) : Finset (Finset G) :=
  A.filter fun R => (R ∩ P).Nonempty

private def markStep (I : Finset (EdgeOf G)) (m : ℕ) (e f : EdgeOf G) : Prop :=
  e ∈ I ∧ f ∈ I ∧ locMarkLink T m e f

private theorem markStep_reverse {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (h : markStep T I m e f) : markStep T I m f e := by
  obtain ⟨he, hf, x, hx, y, hy, hxy⟩ := h
  exact ⟨hf, he, y, hy, x, hx, by rwa [ObsLoads.graphDist_symm T y x]⟩

private theorem markReach_reverse {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (h : Relation.ReflTransGen (markStep T I m) e f) :
    Relation.ReflTransGen (markStep T I m) f e := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (markStep_reverse T hstep)).trans ih

private theorem markComponent_eq {I : Finset (EdgeOf G)} {m : ℕ} {e f : EdgeOf G}
    (he : e ∈ I) (hf : f ∈ I) (h : Relation.ReflTransGen (markStep T I m) e f) :
    locMarkComponent T I m e = locMarkComponent T I m f := by
  ext g
  simp only [locMarkComponent, mem_filter]
  exact ⟨fun ⟨hg, _, heg⟩ => ⟨hg, hf, (markReach_reverse T h).trans heg⟩,
    fun ⟨hg, _, hfg⟩ => ⟨hg, he, h.trans hfg⟩⟩

variable [Fintype G]

private theorem region_nonempty {I : Finset (EdgeOf G)} {m : ℕ} {R : Finset G}
    (hR : R ∈ locRegions T I m) : R.Nonempty := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hR
  refine ⟨e.1, mem_filter.mpr ⟨mem_univ _, e, ?_, ?_⟩⟩
  · exact mem_filter.mpr ⟨he, he, .refl⟩
  · simp [ObsLoads.graphDist_self]

private theorem region_eq_of_close {I : Finset (EdgeOf G)} {m : ℕ} {R S : Finset G}
    (hR : R ∈ locRegions T I m) (hS : S ∈ locRegions T I m)
    {x y : G} (hx : x ∈ R) (hy : y ∈ S) (hxy : T.graphDist x y ≤ 3 * m) : R = S := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hR
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
  obtain ⟨g, hg, hxg⟩ := (mem_filter.mp hx).2
  obtain ⟨k, hk, hyk⟩ := (mem_filter.mp hy).2
  have hends (z : G) (j : EdgeOf G)
      (hz : min (T.graphDist z j.1) (T.graphDist z (T.tip j)) ≤ m) :
      ∃ w ∈ ({j.1, T.tip j} : Finset G), T.graphDist z w ≤ m := by
    rcases min_le_iff.mp hz with h | h
    · exact ⟨j.1, by simp, h⟩
    · exact ⟨T.tip j, by simp, h⟩
  obtain ⟨p, hp, hxp⟩ := hends x g hxg
  obtain ⟨q, hq, hyq⟩ := hends y k hyk
  have hpg : T.graphDist p x ≤ m := by rwa [ObsLoads.graphDist_symm T p x]
  have hpq : T.graphDist p q ≤ 5 * m := by
    have h₁ := ObsLoads.graphDist_triangle T p x q
    have h₂ := ObsLoads.graphDist_triangle T x y q
    omega
  obtain ⟨hgI, _, heg⟩ := mem_filter.mp hg
  obtain ⟨hkI, _, hfk⟩ := mem_filter.mp hk
  have hgk : markStep T I m g k := ⟨hgI, hkI, p, hp, q, hq, hpq⟩
  have hef := heg.trans ((Relation.ReflTransGen.single hgk).trans (markReach_reverse T hfk))
  simp only [markComponent_eq T he hf hef]

omit [Fintype G] in
private theorem load_cover {M : ℕ} (hM : 0 < M) (P : Finset G) :
    ∃ c : ℕ → G, ∀ x ∈ P, ∃ j ∈ range (T.load M P + 1),
      T.graphDist x (c j) ≤ 2 * M := by
  obtain ⟨_, c, hc, hP⟩ := ObsLoads.load_eligible (T := T) hM P
  refine ⟨fun j => c (j * M), fun x hx => ?_⟩
  obtain ⟨i, hi, hd⟩ := hP x hx
  have hdiv : i / M ≤ T.load M P := Nat.div_le_of_le_mul hi
  have hsub : i - i / M * M ≤ M := by
    have hmod := Nat.mod_add_div i M
    rw [Nat.mul_comm M] at hmod
    have := Nat.mod_lt i hM
    omega
  have hwalk := ObsLoads.graphDist_along_le T hc (Nat.div_mul_le_self i M)
  rw [one_mul, ObsLoads.graphDist_symm T] at hwalk
  exact ⟨i / M, mem_range.mpr (by omega),
    (ObsLoads.graphDist_triangle T x (c i) (c (i / M * M))).trans (by omega)⟩

omit [Fintype G] in
private theorem graphDist_ball_bound {D : ℝ} (hD : IsSiteDist T.dist D) (x : G) (r : ℕ)
    (S : Finset G) (hS : ∀ y ∈ S, T.graphDist y x ≤ r) :
    (S.card : ℝ) ≤ D * (1 + (r : ℝ)) ^ 2 := by
  refine hD.growth x r S (Nat.cast_nonneg _) fun y hy => ?_
  obtain ⟨z, hz, hd⟩ := ObsLoads.graphDist_witness T y x
  exact (ObsTorus.dist_le T hz).trans
    ((ObsLoads.euclNorm_le_stepNorm z).trans (by exact_mod_cast hd.trans_le (hS y hy)))

omit [Fintype G] in
private theorem support_card {D : ℝ} (hD : IsSiteDist T.dist D) (hD₀ : 0 ≤ D)
    {M : ℕ} (hM : 0 < M) (P : Finset G) :
    (P.card : ℝ) ≤ 18 * D * (M : ℝ) ^ 2 * T.load M P := by
  obtain ⟨c, hc⟩ := load_cover T hM P
  let J := range (T.load M P + 1)
  let B := fun j => P.filter fun x => T.graphDist x (c j) ≤ 2 * M
  have hsub : P ⊆ J.biUnion B := fun x hx => by
    obtain ⟨j, hj, hdist⟩ := hc x hx
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hx, hdist⟩⟩
  have hball (j : ℕ) : ((B j).card : ℝ) ≤ 9 * D * (M : ℝ) ^ 2 := by
    have h := graphDist_ball_bound T hD (c j) (2 * M) (B j) fun _ hx => (mem_filter.mp hx).2
    push_cast at h
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    calc
      _ ≤ D * (1 + 2 * (M : ℝ)) ^ 2 := h
      _ ≤ D * (3 * (M : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hh : (1 : ℝ) ≤ T.load M P := by
    exact_mod_cast (ObsLoads.load_eligible (T := T) hM P).1
  calc
    (P.card : ℝ) ≤ ((J.biUnion B).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ j ∈ J, ((B j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ J, 9 * D * (M : ℝ) ^ 2 := sum_le_sum fun j _ => hball j
    _ = (9 * D * (M : ℝ) ^ 2) * (T.load M P + 1) := by
      simp [J, mul_comm]
    _ ≤ (9 * D * (M : ℝ) ^ 2) * (2 * T.load M P) := by gcongr; linarith
    _ = _ := by ring

private theorem regionTouch_card {M m : ℕ} (hM : 0 < M) (hm : 4 * M ≤ 3 * m)
    (I : Finset (EdgeOf G)) (P : Finset G) :
    (regionTouch (locRegions T I m) P).card ≤ 2 * T.load M P := by
  obtain ⟨c, hc⟩ := load_cover T hM P
  let J := range (T.load M P + 1)
  let A := locRegions T I m
  let near := fun j => A.filter fun R => ∃ x ∈ R, T.graphDist x (c j) ≤ 2 * M
  have hsub : regionTouch A P ⊆ J.biUnion near := fun R hR => by
    obtain ⟨hRA, x, hx⟩ := mem_filter.mp hR
    obtain ⟨hxR, hxP⟩ := mem_inter.mp hx
    obtain ⟨j, hj, hdist⟩ := hc x hxP
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hRA, x, hxR, hdist⟩⟩
  have hnear (j : ℕ) : (near j).card ≤ 1 := card_le_one.mpr fun R hR S hS => by
    obtain ⟨hRA, x, hx, hd₁⟩ := mem_filter.mp hR
    obtain ⟨hSA, y, hy, hd₂⟩ := mem_filter.mp hS
    rw [ObsLoads.graphDist_symm T y (c j)] at hd₂
    have htriangle := ObsLoads.graphDist_triangle T x (c j) y
    exact region_eq_of_close T hRA hSA hx hy (by omega)
  have hcard := (card_le_card hsub).trans (card_biUnion_le_card_mul J near 1 fun j _ => hnear j)
  have hh := (ObsLoads.load_eligible (T := T) hM P).1
  simpa only [mul_one, J, card_range] using (hcard.trans (by simpa [J] using
    (show T.load M P + 1 ≤ 2 * T.load M P by omega)))

private def labelList (A : Finset (Finset G)) : Finset (LocCoverLabel G) :=
  univ.filter fun l => l.2.2 ⊆ l.2.1 ∧ l.2.1 ⊆ regionTouch A l.1.1

omit [AddCommGroup G] in
private theorem inr_mem_vertices (A : Finset (Finset G)) (l : LocCoverLabel G) :
    Sum.inr l ∈ locTreeVertices A ↔ l ∈ labelList A := by
  simp only [locTreeVertices, labelList, mem_union, mem_image, Sum.inl_ne_inr, and_false,
    exists_false, false_or, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ⟨fun ⟨hA, ht⟩ R hR => ?_, fun h => ⟨?_, ?_⟩⟩
  · exact mem_filter.mpr ⟨hA hR, ht R hR⟩
  · exact fun R hR => (mem_filter.mp (h hR)).1
  · exact fun R hR => (mem_filter.mp (h hR)).2

omit [AddCommGroup G] in
private theorem inl_mem_vertices (A : Finset (Finset G)) (R : Finset G) :
    Sum.inl R ∈ locTreeVertices A ↔ R ∈ A := by
  simp [locTreeVertices]

omit [AddCommGroup G] [Fintype G] in
private theorem weight_sup_bounds {n : ℕ} [Nonempty (Config G n)] (K : WeightFamily ℝ n G)
    (N : Finset G → Finset (EdgeOf G) → ℝ)
    (hN : ∀ P J q, ‖K P J q‖ ≤ N P J) (P : Finset G) (J : Finset (EdgeOf G)) :
    0 ≤ locWeightSup K P J ∧ locWeightSup K P J ≤ N P J := by
  let q : Config G n := Classical.choice inferInstance
  have hb (v : ℝ) (hv : v ∈ Set.range fun q => |K P J q|) : v ≤ N P J := by
    obtain ⟨q', rfl⟩ := hv
    simpa only [Real.norm_eq_abs] using hN P J q'
  have hq : |K P J q| ∈ Set.range fun q => |K P J q| := ⟨q, rfl⟩
  exact ⟨(abs_nonneg _).trans (le_csSup ⟨N P J, hb⟩ hq), csSup_le ⟨_, hq⟩ hb⟩

omit [AddCommGroup G] in
private theorem label_fiber_card (A : Finset (Finset G)) {S : Finset (LocCoverLabel G)}
    (hS : S ⊆ labelList A) (p : Finset G × Finset (EdgeOf G)) :
    (S.filter fun l => l.1 = p).card ≤ 4 ^ (regionTouch A p.1).card := by
  let Q := (regionTouch A p.1).powerset
  have hmap : Set.MapsTo Prod.snd
      (↑(S.filter fun l => l.1 = p) : Set (LocCoverLabel G)) (↑(Q ×ˢ Q)) := by
    intro l hl
    obtain ⟨hlS, hp⟩ := mem_filter.mp hl
    obtain ⟨hV, hU⟩ := (mem_filter.mp (hS hlS)).2
    rw [hp] at hU
    exact mem_product.mpr ⟨mem_powerset.mpr hU, mem_powerset.mpr (hV.trans hU)⟩
  have hinj : Set.InjOn Prod.snd (↑(S.filter fun l => l.1 = p) : Set (LocCoverLabel G)) := by
    intro l hl k hk heq
    exact Prod.ext ((mem_filter.mp hl).2.trans (mem_filter.mp hk).2.symm) heq
  calc
    _ ≤ (Q ×ˢ Q).card := card_le_card_of_injOn Prod.snd hmap hinj
    _ = _ := by simp [Q, card_product, card_powerset, ← mul_pow]

private theorem label_count_exp {c h : ℕ} (hc : c ≤ 2 * h) :
    ((4 ^ c : ℕ) : ℝ) ≤ Real.exp (6 * (h : ℝ)) := by
  have hcc : (c : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (4 : ℝ) ^ c ≤ Real.exp 3 ^ c := pow_le_pow_left₀ (by norm_num) (by
      have h := Real.add_one_le_exp 3
      norm_num at h
      exact h) _
    _ = Real.exp ((c : ℝ) * 3) := (Real.exp_nat_mul 3 c).symm
    _ ≤ _ := Real.exp_monotone (by linarith)

private def labelMass {n M : ℕ} (K : WeightFamily ℝ n G) (l : LocCoverLabel G) : ℝ :=
  Real.exp (5 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2

private theorem label_site_budget {n M m : ℕ} (I : Finset (EdgeOf G))
    (hM : 0 < M) (hm : 4 * M ≤ 3 * m) (K : WeightFamily ℝ n G)
    (N : Finset G → Finset (EdgeOf G) → ℝ)
    (hN : ∀ P J, 0 ≤ locWeightSup K P J ∧ locWeightSup K P J ≤ N P J)
    {ω : ℝ} (hbudget : ∀ x (S : Finset (Finset G × Finset (EdgeOf G))),
      (∀ p ∈ S, x ∈ p.1) → ∑ p ∈ S, Real.exp (64 * T.load M p.1) * N p.1 p.2 ≤ ω)
    (x : G) :
    ∑ l ∈ (labelList (locRegions T I m)).filter (fun l => x ∈ l.1.1),
      labelMass (M := M) T K l ≤ ω := by
  let A := locRegions T I m
  let S := (labelList A).filter fun l => x ∈ l.1.1
  let keys := S.image Prod.fst
  have hkeys (p : Finset G × Finset (EdgeOf G)) (hp : p ∈ keys) : x ∈ p.1 := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hl).2
  have hgroup := sum_fiberwise_of_maps_to (t := keys)
    (g := Prod.fst) (fun l (hl : l ∈ S) => mem_image_of_mem Prod.fst hl)
    (labelMass (M := M) T K)
  change (∑ l ∈ S, _) ≤ _
  rw [← hgroup]
  refine (sum_le_sum fun p _ => ?_).trans (hbudget x keys hkeys)
  let R := S.filter fun l => l.1 = p
  let h := (T.load M p.1 : ℝ)
  let a := locWeightSup K p.1 p.2
  have hcard : (R.card : ℝ) ≤ Real.exp (6 * h) :=
    (by exact_mod_cast label_fiber_card A (filter_subset _ _) p : (R.card : ℝ) ≤
      ((4 ^ (regionTouch A p.1).card : ℕ) : ℝ)).trans
      (label_count_exp (regionTouch_card T hM hm I p.1))
  change (∑ l ∈ R, _) ≤ Real.exp (64 * h) * N p.1 p.2
  calc
    _ = ∑ _l ∈ R, Real.exp (5 * h) * a := by
      refine sum_congr rfl fun l hl => ?_
      simp only [labelMass, (mem_filter.mp hl).2, h, a]
    _ = (R.card : ℝ) * (Real.exp (5 * h) * a) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (6 * h) * (Real.exp (5 * h) * a) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.exp_pos _).le (hN _ _).1)
    _ = Real.exp (11 * h) * a := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
      have hh : 0 ≤ h := Nat.cast_nonneg (T.load M p.1)
      exact mul_le_mul (Real.exp_monotone (by linarith)) (hN _ _).2 (hN _ _).1 (Real.exp_pos _).le

omit [AddCommGroup G] [Fintype G] in
private theorem sum_intersections {L : Type*} (S : Finset L) (Q : Finset G)
    (supp : L → Finset G) (f : L → ℝ) (hf : ∀ l ∈ S, 0 ≤ f l) {ω : ℝ}
    (hsite : ∀ x ∈ Q, ∑ l ∈ S.filter (fun l => x ∈ supp l), f l ≤ ω) :
    ∑ l ∈ S.filter (fun l => (Q ∩ supp l).Nonempty), f l ≤ (Q.card : ℝ) * ω := by
  calc
    _ ≤ ∑ l ∈ S, ∑ x ∈ Q, if x ∈ supp l then f l else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun l hl => ?_
      have hn (x : G) : 0 ≤ if x ∈ supp l then f l else 0 := by split <;> simp [hf l hl]
      split
      · next h =>
        obtain ⟨x, hx⟩ := h
        obtain ⟨hxQ, hxL⟩ := mem_inter.mp hx
        simpa only [ite_eq_left hxL] using (single_le_sum (fun y _ => hn y) hxQ)
      · exact sum_nonneg fun y _ => hn y
    _ = ∑ x ∈ Q, ∑ l ∈ S.filter (fun l => x ∈ supp l), f l := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => (sum_filter _ _).symm
    _ ≤ ∑ _x ∈ Q, ω := sum_le_sum hsite
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem region_activity_bound {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-4 * (k : ℝ)) * Real.exp k ≤ 1 / 4 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp : (4 : ℝ) ≤ Real.exp 3 := by
    have h := Real.add_one_le_exp 3
    norm_num at h
    exact h
  rw [← Real.exp_add]
  refine (Real.exp_monotone (show -4 * (k : ℝ) + k ≤ -3 by linarith)).trans ?_
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hexp

private theorem region_children {M m : ℕ} (I : Finset (EdgeOf G)) (P : Finset G)
    (hM : 0 < M) (hm : 4 * M ≤ 3 * m) :
    ∑ R ∈ regionTouch (locRegions T I m) P, Real.exp (-4 * (R.card : ℝ)) * Real.exp R.card
      ≤ (T.load M P : ℝ) / 2 := by
  let S := regionTouch (locRegions T I m) P
  have hS : (S.card : ℝ) ≤ 2 * (T.load M P : ℝ) := by
    exact_mod_cast regionTouch_card T hM hm I P
  calc
    _ ≤ ∑ _R ∈ S, (1 / 4 : ℝ) := sum_le_sum fun R hR =>
      region_activity_bound (card_pos.mpr (region_nonempty T (mem_filter.mp hR).1))
    _ = (S.card : ℝ) * (1 / 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith

private def treeWeight {n M : ℕ} (K : WeightFamily ℝ n G) : LocTreeVertex G → ℝ
  | .inl R => Real.exp (-4 * (R.card : ℝ))
  | .inr l => Real.exp (4 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2

private def treeCost (M : ℕ) : LocTreeVertex G → ℝ
  | .inl R => R.card
  | .inr l => T.load M l.1.1

private def activeWeight (A : Finset (Finset G)) (w : LocTreeVertex G → ℝ)
    (v : LocTreeVertex G) : ℝ :=
  if v ∈ locTreeVertices A then w v else 0

private theorem region_mass {n M : ℕ} (K : WeightFamily ℝ n G)
    (A : Finset (Finset G)) (R : Finset G) :
    activeWeight A (treeWeight (M := M) T K) (.inl R) * Real.exp (treeCost T M (.inl R)) =
      if R ∈ A then Real.exp (-4 * (R.card : ℝ)) * Real.exp R.card else 0 := by
  by_cases h : R ∈ A <;> simp [activeWeight, treeWeight, treeCost, inl_mem_vertices, h]

private theorem label_mass {n M : ℕ} (K : WeightFamily ℝ n G)
    (A : Finset (Finset G)) (l : LocCoverLabel G) :
    activeWeight A (treeWeight (M := M) T K) (.inr l) * Real.exp (treeCost T M (.inr l)) =
      if l ∈ labelList A then labelMass (M := M) T K l else 0 := by
  by_cases h : l ∈ labelList A
  · simp only [activeWeight, inr_mem_vertices, ite_eq_left h, treeWeight, treeCost, labelMass]
    rw [mul_right_comm, ← Real.exp_add]
    ring_nf
  · simp [activeWeight, inr_mem_vertices, h]

private def coverCompatible (v w : LocTreeVertex G) : Prop := ¬ locTreeOverlap v w

omit [AddCommGroup G] [Fintype G] in
private theorem coverCompatible_symm (v w : LocTreeVertex G) :
    coverCompatible v w ↔ coverCompatible w v := by
  cases v <;> cases w <;> simp [coverCompatible, locTreeOverlap, inter_comm]

private theorem label_children {n M : ℕ} (A : Finset (Finset G))
    (K : WeightFamily ℝ n G) (P : Finset G)
    (hK : ∀ Q J, 0 ≤ locWeightSup K Q J) {ω : ℝ}
    (hsite : ∀ x, ∑ l ∈ (labelList A).filter (fun l => x ∈ l.1.1),
      labelMass (M := M) T K l ≤ ω) :
    ∑ l ∈ (labelList A).filter (fun l => (P ∩ l.1.1).Nonempty),
      labelMass (M := M) T K l ≤ (P.card : ℝ) * ω :=
  sum_intersections (labelList A) P (fun l => l.1.1) (labelMass (M := M) T K)
    (fun l _ => mul_nonneg (Real.exp_pos _).le (hK l.1.1 l.1.2)) (fun x _ => hsite x)

private theorem sum_neighbors {L : Type*} [Fintype L] {S : Finset L} {adj : L → Prop}
    [DecidablePred adj] {f g : L → ℝ}
    (hg : ∀ l, g l = if l ∈ S.filter adj then f l else 0) :
    (∑ l, g l) = ∑ l ∈ S.filter adj, f l := by
  calc
    _ = ∑ l, if l ∈ S.filter adj then f l else 0 := sum_congr rfl fun l _ => hg l
    _ = _ := by
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext l
      simp

private theorem cover_kp {n M m : ℕ} (I : Finset (EdgeOf G))
    (K : WeightFamily ℝ n G) (hM : 0 < M) (hm : 4 * M ≤ 3 * m)
    (hK : ∀ P J, 0 ≤ locWeightSup K P J) {D ω : ℝ}
    (hD : IsSiteDist T.dist D) (hD₀ : 0 ≤ D) (hω : 0 ≤ ω) (hω₁ : ω ≤ 1)
    (hsmall : 18 * D * (M : ℝ) ^ 2 * ω ≤ 1 / 2)
    (hsite : ∀ x, ∑ l ∈ (labelList (locRegions T I m)).filter (fun l => x ∈ l.1.1),
      labelMass (M := M) T K l ≤ ω) :
    Bg.Polymer.KPCondition coverCompatible
      (activeWeight (locRegions T I m) (treeWeight (M := M) T K)) (treeCost T M) := by
  let A := locRegions T I m
  have hlabel (P : Finset G) := label_children (M := M) T A K P hK hsite
  refine ⟨?_, ?_, fun _ => Summable.of_finite, ?_⟩
  · intro v
    unfold activeWeight
    split
    · cases v with
      | inl R => exact (Real.exp_pos _).le
      | inr l => exact mul_nonneg (Real.exp_pos _).le (hK _ _)
    · exact le_rfl
  · intro v
    cases v <;> exact Nat.cast_nonneg _
  · intro v
    rw [tsum_fintype, Fintype.sum_sum_type]
    cases v with
    | inl R =>
      simp only [coverCompatible, locTreeOverlap, not_false_eq_true, ite_true, sum_const_zero,
        zero_add, label_mass]
      have hnonneg : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
      calc
        _ = ∑ l ∈ (labelList A).filter (fun l => (R ∩ l.1.1).Nonempty),
            labelMass (M := M) T K l := by
          apply sum_neighbors
          intro l
          by_cases h : (R ∩ l.1.1).Nonempty <;>
            by_cases hl : l ∈ labelList (locRegions T I m) <;> simp [h, hl, A]
        _ ≤ _ := (hlabel R).trans (by
          simpa [treeCost] using mul_le_mul_of_nonneg_left hω₁ hnonneg)
    | inr l =>
      simp only [coverCompatible, locTreeOverlap, region_mass, label_mass]
      have hR := region_children T I l.1.1 hM hm
      have hL : (l.1.1.card : ℝ) * ω ≤ (T.load M l.1.1 : ℝ) / 2 := by
        calc
          _ ≤ (18 * D * (M : ℝ) ^ 2 * T.load M l.1.1) * ω :=
            mul_le_mul_of_nonneg_right (support_card T hD hD₀ hM l.1.1) hω
          _ = (18 * D * (M : ℝ) ^ 2 * ω) * T.load M l.1.1 := by ring
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_right hsmall
              (Nat.cast_nonneg (α := ℝ) (T.load M l.1.1))
            linarith
      calc
        _ = (∑ R ∈ regionTouch A l.1.1, Real.exp (-4 * (R.card : ℝ)) * Real.exp R.card) +
            ∑ j ∈ (labelList A).filter (fun j => (l.1.1 ∩ j.1.1).Nonempty),
              labelMass (M := M) T K j := by
          unfold regionTouch
          apply congrArg₂ (· + ·)
          · apply sum_neighbors
            intro R
            by_cases h : (R ∩ l.1.1).Nonempty <;>
              by_cases hR : R ∈ locRegions T I m <;> simp [h, hR, A]
          · apply sum_neighbors
            intro j
            by_cases h : (l.1.1 ∩ j.1.1).Nonempty <;>
              by_cases hj : j ∈ labelList (locRegions T I m) <;> simp [h, hj, A]
        _ ≤ (T.load M l.1.1 : ℝ) / 2 + (T.load M l.1.1 : ℝ) / 2 :=
          add_le_add hR ((hlabel l.1.1).trans hL)
        _ = _ := by
          change _ = (T.load M l.1.1 : ℝ)
          ring

omit [AddCommGroup G] in
private theorem cover_sum_bound (A : Finset (Finset G)) (w c : LocTreeVertex G → ℝ)
    (hKP : Bg.Polymer.KPCondition coverCompatible (activeWeight A w) c)
    {R : Finset G} (hR : R ∈ A) :
    locTreeSum A R w ≤ w (.inl R) * Real.exp (c (.inl R)) := by
  let root : LocTreeVertex G := .inl R
  let κ := activeWeight A w
  let graph := SimpleGraph.fromRel (locTreeOverlap (G := G))
  let t (S : Finset (LocTreeVertex G)) :=
    (Bg.Polymer.spanningTreeCount (graph.induce (S : Set (LocTreeVertex G))) : ℝ) *
      ∏ v ∈ S, κ v
  let input (v : LocTreeVertex G) :=
    @ite ℝ (v = root) (Classical.propDecidable _) (κ v * Real.exp (c v)) 0
  have htree := (Bg.TreeJoining.proof coverCompatible κ c coverCompatible_symm hKP
    (fun v => v = root) Summable.of_finite).2
  have htsum : (∑' S : Finset (LocTreeVertex G), if root ∈ S then t S else 0) ≤
      ∑' v : LocTreeVertex G, input v := by
    have hfocus (S : Finset (LocTreeVertex G)) : (∃ p ∈ S, p = root) ↔ root ∈ S := by simp
    simpa only [coverCompatible, not_not, hfocus, graph, t, input] using htree.2
  have ht (S : Finset (LocTreeVertex G)) : 0 ≤ t S := by
    exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun v _ => hKP.nonneg v)
  let lists := (locTreeVertices A).powerset.filter fun S => root ∈ S
  calc
    locTreeSum A R w = ∑ S ∈ lists, if root ∈ S then t S else 0 := by
      unfold locTreeSum
      apply sum_congr rfl
      intro S hS
      obtain ⟨hsub, hroot⟩ := mem_filter.mp hS
      rw [ite_eq_left hroot]
      unfold t
      congr 1
      apply prod_congr rfl
      intro v hv
      simp [κ, activeWeight, mem_powerset.mp hsub hv]
    _ ≤ ∑' S : Finset (LocTreeVertex G), if root ∈ S then t S else 0 :=
      Summable.of_finite.sum_le_tsum lists (fun S _ => by split <;> simp [ht])
    _ ≤ _ := htsum
    _ = _ := by
      unfold input
      rw [tsum_fintype, sum_eq_single root]
      · simp [κ, activeWeight, root, inl_mem_vertices, hR]
      · intro v _ hv
        simp [hv]
      · simp

private theorem scale_threshold {C C_M : ℝ} (hC : 0 < C) (hCM : 0 < C_M) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ (b : ℝ) (M : ℕ) (ω : ℝ),
      b₀ ≤ b → 0 < M → (M : ℝ) ≤ C_M * Real.log b ^ 2 →
      ω ≤ Real.exp (-(Real.log b) ^ 100) →
      4 * M ≤ 3 * ⌈b ^ 2⌉₊ ∧ ω ≤ 1 ∧ C * (M : ℝ) ^ 2 * ω ≤ 1 / 2 := by
  let Λ := 4 + 2 * C
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  have hden : 0 < Λ * C_M ^ 2 := by positivity
  have hlogpow := (Real.isLittleO_pow_exp_atTop (n := 4)).comp_tendsto Real.tendsto_log_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlogpow.bound (inv_pos.mpr hden))
  refine ⟨max B (Real.exp 1), (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (le_max_right ..),
    fun b M ω hb hM hMcap hω => ?_⟩
  have hbe : Real.exp 1 ≤ b := (le_max_right _ _).trans hb
  have hb₁ : 1 ≤ b := (Real.one_lt_exp_iff.mpr (by norm_num)).le.trans hbe
  have hb₀ : 0 < b := zero_lt_one.trans_le hb₁
  have hs : 1 ≤ Real.log b := by
    rw [← Real.log_exp 1]
    exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) hb₀ hbe
  have hpow := hB b ((le_max_left _ _).trans hb)
  simp only [Function.comp_apply, Real.exp_log hb₀, Real.norm_eq_abs, abs_of_pos hb₀,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hs) 4)] at hpow
  have hΛM : Λ * (M : ℝ) ^ 2 ≤ b := calc
    _ ≤ Λ * (C_M * Real.log b ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hMcap 2) hΛ.le
    _ = (Λ * C_M ^ 2) * Real.log b ^ 4 := by ring
    _ ≤ (Λ * C_M ^ 2) * ((Λ * C_M ^ 2)⁻¹ * b) := mul_le_mul_of_nonneg_left hpow hden.le
    _ = b := by rw [← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMb : 4 * (M : ℝ) ≤ b := calc
    _ ≤ 4 * (M : ℝ) ^ 2 := by
      have h := mul_nonneg (sub_nonneg.mpr hM₁) (Nat.cast_nonneg (α := ℝ) M)
      nlinarith
    _ ≤ Λ * (M : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [Λ]; linarith) (sq_nonneg _)
    _ ≤ _ := hΛM
  have hceil : 4 * M ≤ ⌈b ^ 2⌉₊ := by
    have hb₂ : b ≤ b ^ 2 := by nlinarith [mul_nonneg hb₀.le (sub_nonneg.mpr hb₁)]
    exact_mod_cast hMb.trans (hb₂.trans (Nat.le_ceil (b ^ 2)))
  have hωb : ω ≤ b⁻¹ := calc
    _ ≤ Real.exp (-(Real.log b) ^ 100) := hω
    _ ≤ Real.exp (-Real.log b) := by
      apply Real.exp_monotone
      apply neg_le_neg
      simpa only [pow_one] using pow_le_pow_right₀ hs (show 1 ≤ (100 : ℕ) by decide)
    _ = _ := by rw [Real.exp_neg, Real.exp_log hb₀]
  refine ⟨by omega, hωb.trans ?_, ?_⟩
  · simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hb₁
  · calc
      _ ≤ C * (M : ℝ) ^ 2 * b⁻¹ := mul_le_mul_of_nonneg_left hωb (by positivity)
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hb₀]
        have h : (2 * C) * (M : ℝ) ^ 2 ≤ b :=
          (mul_le_mul_of_nonneg_right (by dsimp [Λ]; linarith) (sq_nonneg _)).trans hΛM
        linarith

theorem LocCoverTree.proof : LocCoverTree.Stmt := by
  intro C_M hCM
  obtain ⟨D, hD₀, hD⟩ := TorusSiteDist.proof
  obtain ⟨b₀, hb₀, hscale⟩ := scale_threshold (C := 18 * D) (by positivity) hCM
  refine ⟨4, b₀, by norm_num, hb₀, ?_⟩
  intro G _ _ T n M hn b u ω hb _hu hMcap hω K hK I A R hR
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨N, hN, hbudget⟩ := hK.bound
  have hsup := weight_sup_bounds K N hN
  have hω₀ : 0 ≤ ω := by simpa using hbudget 0 ∅ (by simp)
  obtain ⟨hm, hω₁, hsmall⟩ := hscale b M ω hb hK.scale_pos hMcap hω
  have hsite := label_site_budget T I hK.scale_pos hm K N hsup hbudget
  have hKP := cover_kp T I K hK.scale_pos hm (fun P J => (hsup P J).1)
    (hD G T) hD₀.le hω₀ hω₁ hsmall hsite
  refine (cover_sum_bound A (treeWeight (M := M) T K) (treeCost T M) hKP hR).trans ?_
  exact region_activity_bound (card_pos.mpr (region_nonempty T hR))

end SigmaModel
