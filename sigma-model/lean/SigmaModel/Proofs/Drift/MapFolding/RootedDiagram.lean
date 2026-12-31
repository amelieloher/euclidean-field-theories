module

public import SigmaModel.Proofs.Drift.MapFolding.DiagramLift

/-!
# Reading rooted Wick diagrams from their displacements

L2435–L2438. A covariance in a connected pair determines the displacement
of the second action vertex. The outer edge at label zero fixes the
absolute position. All other outer labels are lifted independently.
-/

public section

namespace SigmaModel.DriftMapFold

/-- Fixed offsets of the covariance and outer edges for one choice of
the action labels, block offsets, and which slots are paired. -/
structure DiagramOffsets (J E G : Type) where
  noise : J → G
  outer : E → G
  crosses : J → Bool
  second : E → Bool

variable {J E G : Type} [AddCommGroup G]

namespace DiagramOffsets

@[expose] def displacements (D : DiagramOffsets J E G) (a t : G) (x : E → G) :
    (J → G) × (E → G) :=
  ⟨fun j => D.noise j + if D.crosses j then t else 0,
    fun i => x i - (a + (if D.second i then t else 0) + D.outer i)⟩

/-- With one vertex the relative displacement is zero. For two vertices
it is read from the specified joining covariance. -/
def shift (D : DiagramOffsets J E G) (join : Option J) (z : J → G) : G :=
  join.elim 0 (fun j => z j - D.noise j)

def readPositions (D : DiagramOffsets J E G) (join : Option J) (i₀ : E)
    (anchor : G) (z : (J → G) × (E → G)) : G × (G × (E → G)) :=
  let t := D.shift join z.1
  let a := anchor - z.2 i₀ - (if D.second i₀ then t else 0) - D.outer i₀
  ⟨a, t, fun i => z.2 i + (a + (if D.second i then t else 0) + D.outer i)⟩

theorem shift_displacements (D : DiagramOffsets J E G) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true)
    (a t : G) (x : E → G) (hone : join = none → t = 0) :
    D.shift join (D.displacements a t x).1 = t := by
  cases join with
  | none => exact (hone rfl).symm
  | some j =>
    simp only [shift, displacements, Option.elim_some, hjoin j rfl, ite_true]
    abel

theorem readPositions_displacements (D : DiagramOffsets J E G) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true)
    (i₀ : E) (a t : G) (x : E → G) (hone : join = none → t = 0) :
    D.readPositions join i₀ (x i₀) (D.displacements a t x) = (a, t, x) := by
  have ht := D.shift_displacements join hjoin a t x hone
  simp only [displacements] at ht
  simp only [readPositions, displacements, ht]
  have h : x i₀ - (x i₀ - (a + (if D.second i₀ then t else 0) + D.outer i₀)) -
      (if D.second i₀ then t else 0) - D.outer i₀ = a := by abel
  rw [h]
  congr
  funext i
  abel

theorem outer_readPositions (D : DiagramOffsets J E G) (join : Option J)
    (i₀ : E) (anchor : G) (z : (J → G) × (E → G)) :
    let v := D.readPositions join i₀ anchor z
    (D.displacements v.1 v.2.1 v.2.2).2 = z.2 := by
  funext i
  simp only [readPositions, displacements]
  abel

theorem anchor_readPositions (D : DiagramOffsets J E G) (join : Option J)
    (i₀ : E) (anchor : G) (z : (J → G) × (E → G)) :
    (D.readPositions join i₀ anchor z).2.2 i₀ = anchor := by
  simp only [readPositions]
  abel

/-- Project the offsets of every edge to a compatible quotient. -/
@[expose] def map {H : Type} [AddCommGroup H] (D : DiagramOffsets J E G) (q : G →+ H) :
    DiagramOffsets J E H :=
  ⟨fun j => q (D.noise j), fun i => q (D.outer i), D.crosses, D.second⟩

@[expose] def projectEdges {H : Type} [AddCommGroup H] (q : G →+ H)
    (z : (J → G) × (E → G)) : (J → H) × (E → H) :=
  (fun j => q (z.1 j), fun i => q (z.2 i))

private theorem map_bool_ite {H : Type} [AddCommGroup H] (q : G →+ H)
    (b : Bool) (x : G) : q (if b then x else 0) = if b then q x else 0 := by
  cases b <;> simp

private theorem map_shift {H : Type} [AddCommGroup H] (D : DiagramOffsets J E G)
    (q : G →+ H) (join : Option J) (z : (J → G) × (E → G)) :
    (D.map q).shift join (projectEdges q z).1 = q (D.shift join z.1) := by
  cases join <;> simp [shift, map, projectEdges, map_sub]

private theorem map_displacements {H : Type} [AddCommGroup H] (D : DiagramOffsets J E G)
    (q : G →+ H) (v : G × (G × (E → G))) :
    (D.map q).displacements (q v.1) (q v.2.1) (fun i => q (v.2.2 i)) =
      projectEdges q (D.displacements v.1 v.2.1 v.2.2) := by
  apply Prod.ext <;> funext i <;>
    simp only [displacements, map, projectEdges, map_add, map_sub, map_bool_ite] <;> rfl

private theorem map_readPositions {H : Type} [AddCommGroup H] (D : DiagramOffsets J E G)
    (q : G →+ H) (join : Option J) (i₀ : E) (a : G) (z : (J → G) × (E → G)) :
    let v := D.readPositions join i₀ a z
    (D.map q).readPositions join i₀ (q a) (projectEdges q z) =
      (q v.1, q v.2.1, fun i => q (v.2.2 i)) := by
  have hs := D.map_shift q join z
  simp only [map, projectEdges] at hs
  simp only [readPositions, map, projectEdges, map_add, map_sub, map_bool_ite, hs]

open Classical in
@[expose] noncomputable def torusDiagramSum {X : Type} [AddCommGroup X] [Fintype X] [Fintype E]
    (D : DiagramOffsets J E Lattice) (P : Periods X) (join : Option J) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) : ℝ :=
  ∑ v : X × (X × (E → X)), ∑' z,
    if (v.2.2 = I ∧ (join = none → v.2.1 = 0)) ∧
        projectEdges P.proj z = (D.map P.proj).displacements v.1 v.2.1 v.2.2
    then f z else 0

open Classical in
noncomputable def planeDiagramSum {X : Type} [AddCommGroup X]
    (D : DiagramOffsets J E Lattice) (P : Periods X) (join : Option J) (i₀ : E) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) : ℝ :=
  ∑' v : Lattice × (Lattice × (E → Lattice)),
    if v.2.2 i₀ = P.lift (I i₀) ∧ (fun i => P.proj (v.2.2 i)) = I ∧
        (join = none → v.2.1 = 0)
    then f (D.displacements v.1 v.2.1 v.2.2) else 0

open Classical in
@[expose] noncomputable def restrictExternal {X : Type} [AddCommGroup X]
    (D : DiagramOffsets J E Lattice) (P : Periods X) (join : Option J) (i₀ : E) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) (z : (J → Lattice) × (E → Lattice)) : ℝ :=
  if (fun i => P.proj ((D.readPositions join i₀ (P.lift (I i₀)) z).2.2 i)) = I
  then f z else 0

open Classical in
/-- The same outer lift condition appears in the two diagram sums.
Only the covariance edges retain a congruence in the finite sum. -/
theorem common_lift_indices {X : Type} [Fintype X] [AddCommGroup X] [Fintype E]
    (P : Periods X) (D : DiagramOffsets J E Lattice) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true)
    (i₀ : E) (I : E → X) (f : (J → Lattice) × (E → Lattice) → ℝ)
    (hf : Summable (fun z => |f z|)) :
    let a := P.lift (I i₀)
    let r z := D.readPositions join i₀ a z
    let δ z j := z.1 j - (D.displacements (r z).1 (r z).2.1 (r z).2.2).1 j
    let F := D.restrictExternal P join i₀ I f
    (D.torusDiagramSum P join I f =
      ∑' z, if ∀ j, P.proj (δ z j) = 0 then F z else 0) ∧
    (D.planeDiagramSum P join i₀ I f =
      ∑' z, if ∀ j, δ z j = 0 then F z else 0) := by
  classical
  intro a r δ F
  let q := P.proj
  let Dq := D.map q
  let R := Dq.readPositions join i₀ (I i₀)
  let pre (v : X × (X × (E → X))) := v.2.2 = I ∧ (join = none → v.2.1 = 0)
  let prep (v : Lattice × (Lattice × (E → Lattice))) :=
    v.2.2 i₀ = a ∧ (fun i => q (v.2.2 i)) = I ∧ (join = none → v.2.1 = 0)
  let dp (v : Lattice × (Lattice × (E → Lattice))) := D.displacements v.1 v.2.1 v.2.2
  let dq (v : X × (X × (E → X))) := Dq.displacements v.1 v.2.1 v.2.2
  have hmap (z : (J → Lattice) × (E → Lattice)) :
      R (projectEdges q z) = (q (r z).1, q (r z).2.1, fun i => q ((r z).2.2 i)) := by
    simpa only [q, a, P.proj_lift] using D.map_readPositions q join i₀ a z
  have hread (z : (J → Lattice) × (E → Lattice)) : dp (r z) = ((dp (r z)).1, z.2) := by
    exact Prod.ext rfl (D.outer_readPositions join i₀ a z)
  have hz (z : (J → Lattice) × (E → Lattice)) :
      join = none → (r z).2.1 = 0 := by
    intro hj
    simp [r, readPositions, shift, hj]
  have hanchor (z : (J → Lattice) × (E → Lattice)) : (r z).2.2 i₀ = a :=
    D.anchor_readPositions join i₀ a z
  have hfinite (v : X × (X × (E → X))) (hv : pre v) : R (dq v) = v := by
    have hx : v.2.2 i₀ = I i₀ := congrFun hv.1 i₀
    change Dq.readPositions join i₀ (I i₀) (dq v) = v
    rw [← hx]
    exact Dq.readPositions_displacements join hjoin i₀ v.1 v.2.1 v.2.2 hv.2
  have hplane (v : Lattice × (Lattice × (E → Lattice))) (hv : prep v) : r (dp v) = v := by
    change D.readPositions join i₀ a (dp v) = v
    rw [← hv.1]
    exact D.readPositions_displacements join hjoin i₀ v.1 v.2.1 v.2.2 hv.2.2
  constructor
  · unfold torusDiagramSum
    refine Eq.trans ?_ ((sum_lift_reindex pre (projectEdges q) dq R f hfinite hf).trans ?_)
    · refine Finset.sum_congr rfl fun v _ => tsum_congr fun z => ?_
      by_cases h : (v.2.2 = I ∧ (join = none → v.2.1 = 0)) ∧
          projectEdges P.proj z = (D.map P.proj).displacements v.1 v.2.1 v.2.2
      · have h' : pre v ∧ projectEdges q z = dq v := h
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : ¬ (pre v ∧ projectEdges q z = dq v) := h
        rw [ite_eq_right h, ite_eq_right h']
    refine tsum_congr fun z => ?_
    have he : projectEdges q z = dq (R (projectEdges q z)) ↔ ∀ j, q (δ z j) = 0 := by
      rw [hmap, show dq (q (r z).1, q (r z).2.1, fun i => q ((r z).2.2 i)) =
          projectEdges q (dp (r z)) from D.map_displacements q (r z), hread]
      simp only [projectEdges, Prod.mk.injEq, and_true, funext_iff, δ, dp, map_sub, sub_eq_zero]
    rw [he, hmap]
    have hzq : join = none → P.proj (r z).2.1 = 0 := fun h => by rw [hz z h, map_zero]
    simp only [pre, F, restrictExternal, q, r, a, iff_true_intro hzq, and_true]
    split_ifs <;> first | rfl | tauto
  · unfold planeDiagramSum
    refine Eq.trans ?_ ((tsum_lift_reindex prep dp r f hplane).trans ?_)
    · refine tsum_congr fun v => ?_
      by_cases h : prep v
      · have h' : v.2.2 i₀ = P.lift (I i₀) ∧ (fun i => P.proj (v.2.2 i)) = I ∧
            (join = none → v.2.1 = 0) := h
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ (v.2.2 i₀ = P.lift (I i₀) ∧ (fun i => P.proj (v.2.2 i)) = I ∧
            (join = none → v.2.1 = 0)) := h
        rw [ite_eq_right h', ite_eq_right h]
    refine tsum_congr fun z => ?_
    have he : z = dp (r z) ↔ ∀ j, δ z j = 0 := by
      rw [hread]
      simp only [Prod.ext_iff, and_true, funext_iff, δ, dp, sub_eq_zero]
    rw [he]
    simp only [prep, F, restrictExternal, q, r, a, hanchor,
      iff_true_intro (hz z), true_and, and_true]
    split_ifs <;> first | rfl | tauto

private theorem norm_sub_le (x y : Lattice) :
    euclNorm (x - y) ≤ euclNorm x + euclNorm y := by
  simpa only [sub_eq_add_neg, ObsTorus.euclNorm_neg] using ObsTorus.euclNorm_add_le x (-y)

/-- Total length before spending decay on diameter and on a winding. -/
@[expose] noncomputable def length [Fintype J] [Fintype E] (D : DiagramOffsets J E Lattice)
    (z : (J → Lattice) × (E → Lattice)) : ℝ :=
  (∑ j, euclNorm (z.1 j)) + (∑ j, euclNorm (D.noise j)) +
    ((∑ i, euclNorm (z.2 i)) + (∑ i, euclNorm (D.outer i)))

theorem shift_norm_le [Fintype J] [Fintype E] (D : DiagramOffsets J E Lattice)
    (join : Option J) (z : (J → Lattice) × (E → Lattice)) :
    euclNorm (D.shift join z.1) ≤ D.length z := by
  have hnonneg (a : Lattice) : 0 ≤ euclNorm a := ObsTorus.euclNorm_nonneg a
  have houter : 0 ≤ (∑ i, euclNorm (z.2 i)) + ∑ i, euclNorm (D.outer i) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => hnonneg _) (Finset.sum_nonneg fun _ _ => hnonneg _)
  have hlength : 0 ≤ D.length z := by
    unfold length
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hnonneg _)
      (Finset.sum_nonneg fun _ _ => hnonneg _)) houter
  cases join with
  | none =>
    simpa [shift, euclNorm] using hlength
  | some j =>
    have hz : euclNorm (z.1 j) ≤ ∑ k, euclNorm (z.1 k) :=
      Finset.single_le_sum (fun _ _ => hnonneg _) (Finset.mem_univ j)
    have hd : euclNorm (D.noise j) ≤ ∑ k, euclNorm (D.noise k) :=
      Finset.single_le_sum (fun _ _ => hnonneg _) (Finset.mem_univ j)
    refine (norm_sub_le _ _).trans ?_
    unfold length
    exact (add_le_add hz hd).trans (le_add_of_nonneg_right houter)

theorem closure_norm_le [Fintype J] [Fintype E] (D : DiagramOffsets J E Lattice)
    (join : Option J) (z : (J → Lattice) × (E → Lattice)) (j : J) :
    euclNorm (z.1 j - (D.noise j + if D.crosses j then D.shift join z.1 else 0)) ≤
      2 * D.length z := by
  have hb : euclNorm (if D.crosses j then D.shift join z.1 else 0) ≤
      euclNorm (D.shift join z.1) := by
    split <;> simp [euclNorm]
  have hz : euclNorm (z.1 j) ≤ ∑ k, euclNorm (z.1 k) :=
    Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (Finset.mem_univ j)
  have hd : euclNorm (D.noise j) ≤ ∑ k, euclNorm (D.noise k) :=
    Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (Finset.mem_univ j)
  calc
    _ ≤ euclNorm (z.1 j) + (euclNorm (D.noise j) + euclNorm (D.shift join z.1)) :=
      (norm_sub_le _ _).trans
        (add_le_add_right ((ObsTorus.euclNorm_add_le _ _).trans (add_le_add_right hb _)) _)
    _ ≤ 2 * D.length z := by
      have hs := D.shift_norm_le join z
      have haux : 0 ≤ (∑ i, euclNorm (z.2 i)) + ∑ i, euclNorm (D.outer i) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
          (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
      unfold length at hs ⊢
      linarith

theorem outer_from_root_norm_le [Fintype J] [Fintype E] (D : DiagramOffsets J E Lattice)
    (join : Option J) (i₀ : E) (a : Lattice) (z : (J → Lattice) × (E → Lattice)) (i : E) :
    let r := D.readPositions join i₀ a z
    euclNorm (r.2.2 i - r.1) ≤ 2 * D.length z := by
  intro r
  let t := D.shift join z.1
  let u := if D.second i then t else 0
  have he : r.2.2 i - r.1 = z.2 i + (u + D.outer i) := by
    change z.2 i + (r.1 + u + D.outer i) - r.1 = _
    abel
  have hu : euclNorm u ≤ euclNorm t := by
    dsimp only [u]
    split <;> simp [euclNorm]
  have hs : euclNorm t ≤ D.length z := D.shift_norm_le join z
  have hsum (f : E → Lattice) : euclNorm (f i) ≤ ∑ j, euclNorm (f j) :=
    Finset.single_le_sum (fun _ _ => ObsTorus.euclNorm_nonneg _) (Finset.mem_univ i)
  have hn : 0 ≤ (∑ j, euclNorm (z.1 j)) + ∑ j, euclNorm (D.noise j) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
      (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
  rw [he]
  calc
    _ ≤ euclNorm (z.2 i) + (euclNorm u + euclNorm (D.outer i)) :=
      (ObsTorus.euclNorm_add_le _ _).trans
        (add_le_add_right (ObsTorus.euclNorm_add_le _ _) _)
    _ ≤ 2 * D.length z := by
      have hb := hu.trans hs
      unfold length at hb ⊢
      linarith only [hb, hsum z.2, hsum D.outer, hn]

open Classical in
theorem outer_diameter_le {X : Type} [AddCommGroup X] [Fintype J] [Fintype E]
    (D : DiagramOffsets J E Lattice) (P : Periods X) (join : Option J) (i₀ : E)
    (I : E → X) (f : (J → Lattice) × (E → Lattice) → ℝ)
    (z : (J → Lattice) × (E → Lattice)) (h : D.restrictExternal P join i₀ I f z ≠ 0) :
    (⨆ i, ⨆ j, P.dist (I i) (I j)) ≤ 4 * D.length z := by
  classical
  let r := D.readPositions join i₀ (P.lift (I i₀)) z
  have he : (fun i => P.proj (r.2.2 i)) = I := by
    by_contra hf
    exact h (ite_eq_right hf)
  let : Nonempty E := ⟨i₀⟩
  refine ciSup_le fun i => ciSup_le fun j => ?_
  rw [← he]
  refine (ObsTorus.dist_sub_le P _ _).trans ?_
  have hab : r.2.2 i - r.2.2 j = (r.2.2 i - r.1) - (r.2.2 j - r.1) := by abel
  rw [hab]
  refine (norm_sub_le _ _).trans ?_
  have hi := D.outer_from_root_norm_le join i₀ (P.lift (I i₀)) z i
  have hj := D.outer_from_root_norm_le join i₀ (P.lift (I i₀)) z j
  change euclNorm (r.2.2 i - r.1) ≤ _ at hi
  change euclNorm (r.2.2 j - r.1) ≤ _ at hj
  linarith only [hi, hj]

open Classical in
/-- A rooted diagram with a summable exponential majorant has a uniform
winding error, with decay reserved for its outer diameter. -/
theorem fold_winding_bound (s : ℕ) [NeZero s] [Fintype J] [Fintype E]
    (D : DiagramOffsets J E Lattice) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true) (i₀ : E) (I : E → Site s s)
    (f g : (J → Lattice) × (E → Lattice) → ℝ) {c diam : ℝ}
    (hc : 0 ≤ c) (hg : Summable g) (hg₀ : ∀ z, 0 ≤ g z)
    (hb : ∀ z, |f z| ≤ g z * Real.exp (-(2 * c) * (4 * D.length z)))
    (hd : ∀ z, D.restrictExternal (Periods.square s s) join i₀ I f z ≠ 0 →
      diam ≤ 4 * D.length z) :
    let P := Periods.square s s
    Real.exp (c * diam) *
      |D.torusDiagramSum P join I f - D.planeDiagramSum P join i₀ I f| ≤
        Real.exp (-c * s) * ∑' z, g z := by
  classical
  intro P
  let a := P.lift (I i₀)
  have hℓ (z : (J → Lattice) × (E → Lattice)) : 0 ≤ 4 * D.length z := by
    have hn (x : Lattice) : 0 ≤ euclNorm x := ObsTorus.euclNorm_nonneg x
    unfold length
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (add_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ => hn _) (Finset.sum_nonneg fun _ _ => hn _))
      (add_nonneg (Finset.sum_nonneg fun _ _ => hn _) (Finset.sum_nonneg fun _ _ => hn _)))
  have hf : Summable (fun z => |f z|) := hg.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    (hb z).trans (calc
      _ ≤ g z * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hℓ z))) (hg₀ z)
      _ = g z := mul_one _)
  let r z := D.readPositions join i₀ a z
  let δ z j := z.1 j - (D.displacements (r z).1 (r z).2.1 (r z).2.2).1 j
  let F := D.restrictExternal P join i₀ I f
  let ℓ z := max (4 * D.length z) diam
  have hFb (z : (J → Lattice) × (E → Lattice)) :
      |F z| ≤ g z * Real.exp (-(2 * c) * ℓ z) := by
    by_cases hz : F z = 0
    · rw [hz, abs_zero]
      exact mul_nonneg (hg₀ z) (Real.exp_pos _).le
    change |F z| ≤ g z * Real.exp (-(2 * c) * max (4 * D.length z) diam)
    rw [max_eq_left (hd z hz)]
    have he : F z = f z := by
      unfold F restrictExternal at hz ⊢
      split
      · rfl
      · rename_i h
        exact (hz (ite_eq_right h)).elim
    rw [he]
    exact hb z
  have hδ (z : (J → Lattice) × (E → Lattice)) (j : J) :
      euclNorm (δ z j) ≤ ℓ z := (D.closure_norm_le join z j).trans
        ((show 2 * D.length z ≤ 4 * D.length z by linarith only [hℓ z]).trans (le_max_left _ _))
  obtain ⟨hfinite, hbulk⟩ := D.common_lift_indices P join hjoin i₀ I f hf
  rw [hfinite, hbulk]
  exact cycle_closure_sum_bound s δ hc hg hg₀
    (fun z => (hℓ z).trans (le_max_left _ _)) (fun _ => le_max_right _ _) hδ hFb

open Classical in
/-- A diagram without a covariance edge, or with exactly its joining edge,
has identical finite and folded bulk sums. -/
theorem fold_tree {X : Type} [Fintype X] [AddCommGroup X] [Fintype E]
    (P : Periods X) (D : DiagramOffsets J E Lattice) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true)
    (htree : ∀ j, join = some j) (i₀ : E) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) (hf : Summable (fun z => |f z|)) :
    D.torusDiagramSum P join I f = D.planeDiagramSum P join i₀ I f := by
  classical
  obtain ⟨hT, hP⟩ := D.common_lift_indices P join hjoin i₀ I f hf
  rw [hT, hP]
  refine tsum_congr fun z => ?_
  let r := D.readPositions join i₀ (P.lift (I i₀)) z
  let δ (j : J) := z.1 j - (D.displacements r.1 r.2.1 r.2.2).1 j
  have hδ (j : J) : δ j = 0 := by
    simp only [δ, displacements, r, readPositions, hjoin j (htree j), ite_true, shift,
      htree j, Option.elim_some]
    abel
  have hq (j : J) : P.proj (δ j) = 0 := by rw [hδ, map_zero]
  rw [ite_eq_left (show ∀ j, P.proj (δ j) = 0 from hq), ite_eq_left (show ∀ j, δ j = 0 from hδ)]

open Filter in
open scoped Topology in
open Classical in
/-- At fixed outer sites, as the side grows, the lifted congruences of
one diagram converge to the plane closure and outer position equations. -/
theorem tendsto_torusDiagramSum [Fintype E] [Finite J]
    (D : DiagramOffsets J E Lattice) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true)
    (i₀ : E) (I : E → Lattice)
    (f : (J → Lattice) × (E → Lattice) → ℝ) (hf : Summable (fun z => |f z|)) :
    let r z := D.readPositions join i₀ (I i₀) z
    let δ z j := z.1 j - (D.displacements (r z).1 (r z).2.1 (r z).2.2).1 j
    Tendsto (fun s : ℕ =>
      let P := Periods.square (s + 3) (s + 3)
      D.torusDiagramSum P join (fun i => P.proj (I i)) f) atTop
      (𝓝 (∑' z, if (∀ j, δ z j = 0) ∧ (r z).2.2 = I then f z else 0)) := by
  classical
  intro r δ
  let offset (z : (J → Lattice) × (E → Lattice)) : J ⊕ E → Lattice :=
    Sum.elim (δ z) (fun i => (r z).2.2 i - I i)
  have hplane (z : (J → Lattice) × (E → Lattice)) :
      (∀ k, offset z k = 0) ↔ (∀ j, δ z j = 0) ∧ (r z).2.2 = I := by
    simp only [offset, Sum.forall, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
    exact and_congr_right fun _ => ⟨funext, congrFun⟩
  have hl : (∑' z, if ∀ k, offset z k = 0 then f z else 0) =
      ∑' z, if (∀ j, δ z j = 0) ∧ (r z).2.2 = I then f z else 0 := by
    refine tsum_congr fun z => ?_
    simp only [hplane]
  rw [← hl]
  refine (tendsto_cycle_closure offset hf).congr' ?_
  filter_upwards with s
  let P := Periods.square (s + 3) (s + 3)
  let I' (i : E) := P.proj (I i)
  let R z := D.readPositions join i₀ (P.lift (I' i₀)) z
  change (∑' z, if ∀ k, P.proj (offset z k) = 0 then f z else 0) =
    D.torusDiagramSum P join I' f
  rw [(D.common_lift_indices P join hjoin i₀ I' f hf).1]
  refine tsum_congr fun z => ?_
  have hmap (i : E) : P.proj ((R z).2.2 i) = P.proj ((r z).2.2 i) := by
    simp only [R, r, readPositions, map_add, map_sub, I', P.proj_lift]
  have hcond : (∀ k, P.proj (offset z k) = 0) ↔
      (∀ j, P.proj (δ z j) = 0) ∧ (fun i => P.proj ((R z).2.2 i)) = I' := by
    simp only [offset, Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, sub_eq_zero,
      funext_iff, hmap, I']
  change (if ∀ k, P.proj (offset z k) = 0 then f z else 0) =
    if ∀ j, P.proj (δ z j) = 0 then D.restrictExternal P join i₀ I' f z else 0
  simp only [restrictExternal, hcond]
  split_ifs <;> first | rfl | tauto

open Classical in
/-- The plane diagram evaluated at a fixed tuple of outer sites. -/
@[expose] noncomputable def planePointSum (D : DiagramOffsets J E Lattice) (join : Option J)
    (i₀ : E) (I : E → Lattice) (f : (J → Lattice) × (E → Lattice) → ℝ) : ℝ :=
  ∑' z, let r := D.readPositions join i₀ (I i₀) z
    if (∀ j, z.1 j = (D.displacements r.1 r.2.1 r.2.2).1 j) ∧ r.2.2 = I then f z else 0

open Classical in
/-- The bulk common-index formula is the one-lift fold of the point diagram. -/
theorem fold_planePointSum {X : Type} [Fintype X] [AddCommGroup X] [Fintype E]
    (P : Periods X) (D : DiagramOffsets J E Lattice) (join : Option J)
    (hjoin : ∀ j, join = some j → D.crosses j = true)
    (i₀ : E) (I : E → X) (f : (J → Lattice) × (E → Lattice) → ℝ)
    (hf : Summable (fun z => |f z|)) :
    D.planeDiagramSum P join i₀ I f =
      ∑' x : {x : E → Lattice // x i₀ = P.lift (I i₀) ∧ (fun i => P.proj (x i)) = I},
        D.planePointSum join i₀ x.val f := by
  classical
  let a := P.lift (I i₀)
  let r z := D.readPositions join i₀ a z
  let U := (J → Lattice) × (E → Lattice)
  let p (z : U) := (r z).2.2
  let S : Set (E → Lattice) := {x | x i₀ = a ∧ (fun i => P.proj (x i)) = I}
  let cl (z : U) := ∀ j, z.1 j = (D.displacements (r z).1 (r z).2.1 (r z).2.2).1 j
  let F (z : U) := if cl z ∧ p z ∈ S then f z else 0
  have hs : Summable F := hf.of_norm_bounded fun z => by
    dsimp only [F]
    split <;> simp [Real.norm_eq_abs]
  have hs₁ : (∑' z, F z) = D.planeDiagramSum P join i₀ I f := by
    rw [(D.common_lift_indices P join hjoin i₀ I f hf).2]
    refine tsum_congr fun z => ?_
    have ha : p z i₀ = a := D.anchor_readPositions join i₀ a z
    simp only [F, cl, p, S, Set.mem_ofPred_eq, ha, true_and, restrictExternal, r, a, sub_eq_zero]
    split_ifs <;> first | rfl | tauto
  change _ = ∑' x : S, D.planePointSum join i₀ x.val f
  rw [← hs₁, ← (hs.hasSum.tsum_fiberwise p).tsum_eq,
    tsum_subtype S (fun x => D.planePointSum join i₀ x f)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    have ha : x i₀ = a := hx.1
    unfold planePointSum
    simp only [ha]
    rw [tsum_subtype]
    refine tsum_congr fun z => ?_
    by_cases hz : p z = x
    · have hz' : z ∈ p ⁻¹' ({x} : Set (E → Lattice)) := hz
      rw [Set.indicator_of_mem hz']
      have hS : p z ∈ S := hz.symm ▸ hx
      by_cases hcl : cl z
      · rw [show F z = f z from ite_eq_left ⟨hcl, hS⟩]
        exact (ite_eq_left (show cl z ∧ p z = x from ⟨hcl, hz⟩)).symm
      · have hf' : F z = 0 := ite_eq_right fun H => hcl H.1
        rw [hf']
        exact (ite_eq_right (show ¬ (cl z ∧ p z = x) from fun H => hcl H.1)).symm
    · rw [Set.indicator_of_notMem (show z ∉ p ⁻¹' ({x} : Set (E → Lattice)) from hz)]
      exact (ite_eq_right (show ¬ (cl z ∧ p z = x) from fun H => hz H.2)).symm
  · rw [Set.indicator_of_notMem hx]
    calc
      _ = ∑' _ : p ⁻¹' ({x} : Set (E → Lattice)), (0 : ℝ) := by
        refine tsum_congr fun z => ite_eq_right fun H => hx ?_
        have he : p z.val = x := z.property
        exact he ▸ H.2
      _ = 0 := tsum_zero

end DiagramOffsets

end SigmaModel.DriftMapFold

