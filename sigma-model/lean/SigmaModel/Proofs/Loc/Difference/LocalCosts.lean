module

public import SigmaModel.Proofs.Loc.Difference.ComponentFootprint
public import SigmaModel.Proofs.Loc.Difference.RatioBounds

/-!
# LocRegionDifference, one-site locality of the logarithmic ratios (L2939–L2967)

Expand both switched products on the common list. A nonzero difference
selects a component with a changed readout and hence a connected footprint.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators
open scoped Classical
private theorem mem_partChoices {A V : Type}
    {π : Finset (Finset A) × Finset (Finset A)} {D : Finset A → Finset V}
    {f : ↥(switchParts π) → V}
    (h : f ∈ Fintype.piFinset (fun p : ↥(switchParts π) => D p.val.2))
    (p : ↥(switchParts π)) : f p ∈ D p.val.2 :=
  Fintype.mem_piFinset.mp h p

private theorem first_region_sum_le {A : Type} [Fintype A] {S : Finset A} {a : A}
    {π : Finset (Finset A) × Finset (Finset A)} (hπ : π ∈ locSwitchComponents S a)
    (f : A → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ r ∈ π.1.biUnion id, f r) ≤ ∑ p : ↥(switchParts π), ∑ r ∈ p.val.2, f r := by
  obtain ⟨_, _, h₁, _, _⟩ := (Finset.mem_filter.mp hπ).2
  have hp := (Finset.mem_filter.mp h₁).2.2.1
  rw [Finset.sum_biUnion hp, switch_parts_sum π (fun p => ∑ r ∈ p.2, f r)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _)


variable {G : Type} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
@[expose] noncomputable def regionTreeChoices (A : Finset (Finset G)) (U : Finset (Finset G)) :
    Finset (Finset (LocTreeVertex G)) :=
  (locTreeVertices A).powerset.filter (fun D => locTreeRegions D = U)

omit [AddCommGroup G] in
private theorem regionTreeChoices_mem {A U : Finset (Finset G)} {D : Finset (LocTreeVertex G)} :
    D ∈ regionTreeChoices A U ↔ D ⊆ locTreeVertices A ∧ locTreeRegions D = U := by
  simp [regionTreeChoices]
noncomputable local instance (priority := high) costRegionDecidableEq (H : Type) [AddCommGroup H] :
    DecidableEq (Finset H) := Classical.decEq _

private theorem abs_product_difference {P : Type} [Fintype P] (f g w : P → ℝ)
    (hf : ∀ p, |f p| ≤ w p) (hg : ∀ p, |g p| ≤ w p) :
    |(∏ p, f p) - (∏ p, g p)| ≤ 2 * ∏ p, w p := by
  calc
    _ ≤ |∏ p, f p| + |∏ p, g p| := abs_sub _ _
    _ = (∏ p, |f p|) + (∏ p, |g p|) := by simp only [Finset.abs_prod]
    _ ≤ (∏ p, w p) + (∏ p, w p) := add_le_add
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ => hf p))
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ => hg p))
    _ = _ := (two_mul _).symm

omit [Fintype G] in
private theorem tree_weight_identity {n M : ℕ} (T : Periods G)
    (K : WeightFamily ℝ n G) (A₀ : ℝ) (D : Finset (LocTreeVertex G)) :
    treeBaseWeight K D =
      treeDampedWeight T M K A₀ D *
        Real.exp (-4 * treeLabelLoad T M D + A₀ * treeRegionSize D) := by
  rw [treeDampedWeight, mul_assoc, ← Real.exp_add]
  rw [show (4 * (treeLabelLoad T M D : ℝ) - A₀ * treeRegionSize D) +
    (-4 * treeLabelLoad T M D + A₀ * treeRegionSize D) = 0 by ring, Real.exp_zero, mul_one]

omit [Fintype G] in
private theorem product_weight_identity {P : Type} [Fintype P] {n M : ℕ}
    (T : Periods G) (K : WeightFamily ℝ n G) (A₀ : ℝ) (D : P → Finset (LocTreeVertex G)) :
    (∏ p, treeBaseWeight K (D p)) =
      (∏ p, treeDampedWeight T M K A₀ (D p)) *
        Real.exp (-4 * (∑ p, (treeLabelLoad T M (D p) : ℝ)) +
          A₀ * ∑ p, (treeRegionSize (D p) : ℝ)) := by
  calc
    _ = ∏ p, treeDampedWeight T M K A₀ (D p) *
        Real.exp (-4 * treeLabelLoad T M (D p) + A₀ * treeRegionSize (D p)) :=
      Finset.prod_congr rfl fun p _ => tree_weight_identity T K A₀ (D p)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]

omit [AddCommGroup G] [Fintype G] in
private theorem tree_count_pos_of_weight {n : ℕ} (K : WeightFamily ℝ n G)
    {D : Finset (LocTreeVertex G)} (h : treeBaseWeight K D ≠ 0) :
    0 < Bg.Polymer.spanningTreeCount
      ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce
        (D : Set (LocTreeVertex G))) := by
  apply Nat.pos_of_ne_zero
  intro he
  exact h (by simp [treeBaseWeight, he])

private theorem exp_weight_product (z x y w : ℝ) :
    Real.exp z * (2 * (w * Real.exp (x + y))) = (2 * Real.exp (z + x + y)) * w := by
  rw [add_assoc z x y, Real.exp_add z (x + y)]
  ring

private noncomputable def termEnergy (T : Periods G) (M : ℕ) (A₀ B : ℝ)
    (π : Finset (Finset (Finset G)) × Finset (Finset (Finset G)))
    (f : ↥(switchParts π) → Finset (LocTreeVertex G)) : ℝ :=
  Real.exp (2 * B * (∑ r ∈ π.1.biUnion id, (r.card : ℝ)) -
    4 * (∑ p, (treeLabelLoad T M (f p) : ℝ)) + A₀ * ∑ p, (treeRegionSize (f p) : ℝ))


private structure ActiveSwitch (A S : Finset (Finset G)) (a : Finset G)
    (F : Bool → Finset (LocTreeVertex G) → ℝ) where
  parts : Finset (Finset (Finset G)) × Finset (Finset (Finset G))
  mem_parts : parts ∈ locSwitchComponents S a
  terms : ↥(switchParts parts) → Finset (LocTreeVertex G)
  admissible : ∀ p, terms p ⊆ locTreeVertices A ∧ locTreeRegions (terms p) = p.val.2
  changes : (∏ p, F p.val.1 (terms p)) ≠ (∏ p, F (!p.val.1) (terms p))

omit [Fintype G] in
private theorem abs_weighted_product_difference {P : Type} [Fintype P] {n M : ℕ}
    (T : Periods G) (K : WeightFamily ℝ n G) (A₀ Z : ℝ)
    (D : P → Finset (LocTreeVertex G)) (f g : P → ℝ)
    (hf : ∀ p, |f p| ≤ treeBaseWeight K (D p))
    (hg : ∀ p, |g p| ≤ treeBaseWeight K (D p)) :
    Real.exp Z * |(∏ p, f p) - (∏ p, g p)| ≤
      (2 * Real.exp (Z - 4 * (∑ p, (treeLabelLoad T M (D p) : ℝ)) +
        A₀ * ∑ p, (treeRegionSize (D p) : ℝ))) * ∏ p, treeDampedWeight T M K A₀ (D p) := by
  have h := abs_product_difference f g (fun p => treeBaseWeight K (D p)) hf hg
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos Z).le).trans_eq ?_
  rw [product_weight_identity (M := M) T K A₀ D]
  rw [show Z - 4 * (∑ p, (treeLabelLoad T M (D p) : ℝ)) =
    Z + (-4) * (∑ p, (treeLabelLoad T M (D p) : ℝ)) by ring]
  exact exp_weight_product Z (-4 * (∑ p, (treeLabelLoad T M (D p) : ℝ)))
    (A₀ * ∑ p, (treeRegionSize (D p) : ℝ)) (∏ p, treeDampedWeight T M K A₀ (D p))

private theorem exists_changed_switch_term (switch : LocSwitching.Stmt)
    (T : Periods G) {n M : ℕ} (A : Finset (Finset G))
    (K : WeightFamily ℝ n G) {u ω : ℝ} (hK : K.IsRegular T M u 64 ω)
    (A₀ B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ a ∈ A, locTreeSum A a (fun v => match v with
      | .inl R => Real.exp (-A₀ * R.card)
      | .inr l => Real.exp (4 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2) ≤ 1 / 4)
    (F : Bool → Finset (LocTreeVertex G) → ℝ) (Z : Bool → Finset (Finset G) → ℝ)
    (S : Finset (Finset G)) (a : Finset G) (ha : a ∈ S)
    (hF : ∀ j D, D ⊆ locTreeVertices A → |F j D| ≤ treeBaseWeight K D)
    (hZ : ∀ j U, 0 < Z j U)
    (hexpansion : ∀ j U, U ⊆ S →
      Z j U = locPartitionSum (fun R => ∑ D ∈ regionTreeChoices A R, F j D) U)
    (hZbound : ∀ j U, U ⊆ S → ∀ r ∈ U,
      |Real.log (Z j U / Z j (U.erase r))| ≤ B * r.card) :
    let d := |Real.log (Z true S / Z true (S.erase a)) -
      Real.log (Z false S / Z false (S.erase a))|
    d ≠ 0 → ∃ W : ActiveSwitch A S a F, d ≤ 2 * termEnergy T M A₀ B W.parts W.terms := by
  intro d hd
  let D := regionTreeChoices A
  let w := treeDampedWeight T M K A₀
  let g (U : Finset (Finset G)) := Real.exp (2 * B * ∑ r ∈ U, (r.card : ℝ))
  let E := termEnergy T M A₀ B
  have hsub {U f} (h : f ∈ D U) : f ⊆ locTreeVertices A :=
    (regionTreeChoices_mem.mp h).1
  have hcoeff := switching_log_bound switch (Z false) (Z true)
    (fun U => ∑ v ∈ D U, F false v) (fun U => ∑ v ∈ D U, F true v) S a ha B hB
    (hZ false) (hZ true) (hexpansion false) (hexpansion true) (hZbound false) (hZbound true)
  have hrow' (x : Finset G) :
      (∑ U : Finset (Finset G), if x ∈ U then ∑ v ∈ D U, w v else 0) ≤ 1 := by
    let dec := @Finset.decidableMem (Finset G) (@Finset.decidableEq G (Classical.decEq G))
    calc
      _ = ∑ U : Finset (Finset G),
          @ite ℝ (x ∈ U) (dec x U) (∑ v ∈ D U, w v) 0 := by
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases h : x ∈ U
        · simp only [ite_eq_left h]
        · simp only [ite_eq_right h]
      _ ≤ _ := tree_grouped_row T K A₀ A hrow x
  obtain ⟨b, hb, hsum, hmax⟩ := switching_max_weight S a D F w g E
    (treeDampedWeight_nonneg hK) (fun _ => (Real.exp_pos _).le) hrow' (by
      intro π _ f hf _
      exact abs_weighted_product_difference T K A₀ (2 * B * ∑ r ∈ π.1.biUnion id, (r.card : ℝ))
        f (fun p => F p.val.1 (f p)) (fun p => F (!p.val.1) (f p))
        (fun p => hF _ _ (hsub (mem_partChoices (π := π) (D := D) hf p)))
        (fun p => hF _ _ (hsub (mem_partChoices (π := π) (D := D) hf p))))
  have hbound : d ≤ 2 * b := hcoeff.trans hsum
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, mul_zero] at hbound
    exact hd (le_antisymm hbound (abs_nonneg _))
  obtain ⟨π, hπ, f, hf, hchanged, hE⟩ := hmax hb0
  have hterm (p : ↥(switchParts π)) := regionTreeChoices_mem.mp
    (mem_partChoices (π := π) (D := D) hf p)
  exact ⟨⟨π, hπ, f, hterm, hchanged⟩, hbound.trans_eq (congrArg (2 * ·) hE)⟩

theorem local_log_footprint (switch : LocSwitching.Stmt)
    (T : Periods G) {n m M : ℕ} (hM : 1 ≤ M)
    (I : Finset (EdgeOf G)) (A : Finset (Finset G)) {C : ℝ} (hC : 0 ≤ C)
    (R : MarkedEnlargements T I A m C) (K : WeightFamily ℝ n G) {u ω : ℝ}
    (hK : K.IsRegular T M u 64 ω) (A₀ B : ℝ) (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B)
    (hrow : ∀ a ∈ A, locTreeSum A a (fun v => match v with
      | .inl R => Real.exp (-A₀ * R.card)
      | .inr l => Real.exp (4 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2) ≤ 1 / 4)
    (F : Bool → Finset (LocTreeVertex G) → ℝ) (Z : Bool → Finset (Finset G) → ℝ)
    (x : G) (S : Finset (Finset G)) (a : Finset G) (ha : a ∈ S)
    (hlocal : ∀ D ⊆ locTreeVertices A, x ∉ locTreeReadout T A D → F true D = F false D)
    (hF : ∀ j D, D ⊆ locTreeVertices A → |F j D| ≤ treeBaseWeight K D)
    (hZ : ∀ j U, 0 < Z j U)
    (hexpansion : ∀ j U, U ⊆ S →
      Z j U = locPartitionSum (fun R => ∑ D ∈ regionTreeChoices A R, F j D) U)
    (hZbound : ∀ j U, U ⊆ S → ∀ r ∈ U,
      |Real.log (Z j U / Z j (U.erase r))| ≤ B * r.card) :
    let d := |Real.log (Z true S / Z true (S.erase a)) -
      Real.log (Z false S / Z false (S.erase a))|
    d ≠ 0 → ∃ (Q : Finset G) (h : ℕ),
      T.Connected Q ∧ a ⊆ Q ∧ x ∈ Q ∧ (∃ e ∈ I, e.1 ∈ a ∧ T.tip e ∈ a) ∧
      (Q.card : ℝ) ≤ 50 * (M : ℝ) ^ 2 * h + C * (m : ℝ) ^ 2 * (locMarksIn T I Q).card ∧
      d ≤ 2 * Real.exp (-4 * h + (4 * B + 2 * A₀) * C * (m : ℝ) ^ 2 * (locMarksIn T I Q).card) := by
  intro d hd
  obtain ⟨⟨π, hπ, f, hadm, hchanged⟩, hbound⟩ := exists_changed_switch_term
    switch T A K hK A₀ B hB hrow F Z S a ha hF hZ hexpansion hZbound hd
  let f' (p : SwitchPart (Finset G)) : Finset (LocTreeVertex G) :=
    if hp : p ∈ switchParts π then f ⟨p, hp⟩ else ∅
  have hf' (p : ↥(switchParts π)) : f' p = f p := by
    dsimp only [f']
    rw [dite_eq_left p.property]
  have hsub' (p : ↥(switchParts π)) : f' p ⊆ locTreeVertices A := by
    rw [hf']
    exact (hadm p).1
  have hreg' (p : ↥(switchParts π)) : locTreeRegions (f' p) = p.val.2 := by
    rw [hf']
    exact (hadm p).2
  have hprod := abs_product_difference
    (fun p : ↥(switchParts π) => F p.val.1 (f p))
    (fun p : ↥(switchParts π) => F (!p.val.1) (f p)) (fun p => treeBaseWeight K (f p))
    (fun p => hF _ _ ((hadm p).1))
    (fun p => hF _ _ ((hadm p).1))
  have hcount (p : ↥(switchParts π)) : 0 < Bg.Polymer.spanningTreeCount
      ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce
        (f' p : Set (LocTreeVertex G))) := by
    rw [hf']
    apply tree_count_pos_of_weight K
    intro hp
    have he : (∏ p, treeBaseWeight K (f p)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) hp
    rw [he, mul_zero] at hprod
    exact (ne_of_gt (abs_pos.mpr (sub_ne_zero.mpr hchanged))) (le_antisymm hprod (abs_nonneg _))
  obtain ⟨Q, hQ, haQ, he, hread, hsize, hh⟩ := switching_term_footprint
    T I A hM hC R S a hπ f' (fun p hp => hreg' ⟨p, hp⟩)
    (fun p hp => hsub' ⟨p, hp⟩) (fun p hp => hcount ⟨p, hp⟩)
  have hxQ : x ∈ Q := by
    by_contra hx
    apply hchanged
    refine Finset.prod_congr rfl fun p _ => ?_
    have hnot : x ∉ locTreeReadout T A (f' p) := fun h => hx (hread p p.property h)
    have hsame := hlocal (f' p) (hsub' p) hnot
    rw [hf'] at hsame
    cases hp : p.val.1 <;> simp [hsame]
  let h : ℕ := ∑ p : ↥(switchParts π), treeLabelLoad T M (f p)
  have hregions : (∑ r ∈ π.1.biUnion id, (r.card : ℝ)) ≤
      ∑ p : ↥(switchParts π), (treeRegionSize (f' p) : ℝ) := by
    have hsize' (p : ↥(switchParts π)) :
        (treeRegionSize (f' p) : ℝ) = ∑ r ∈ p.val.2, (r.card : ℝ) := by
      rw [treeRegionSize_eq, hreg' p, Nat.cast_sum]
    simp_rw [hsize']
    exact first_region_sum_le hπ (fun r => (r.card : ℝ)) (fun _ => by positivity)
  have hregBound := hregions.trans hh
  refine ⟨Q, h, hQ, haQ, hxQ, he, ?_, ?_⟩
  · simpa only [h, Nat.cast_sum, hf'] using hsize
  · refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    change 2 * B * (∑ r ∈ π.1.biUnion id, (r.card : ℝ)) -
        4 * (∑ p, (treeLabelLoad T M (f p) : ℝ)) + A₀ * (∑ p, (treeRegionSize (f p) : ℝ)) ≤ _
    rw [show (h : ℝ) = ∑ p, (treeLabelLoad T M (f p) : ℝ) from Nat.cast_sum ..]
    simp_rw [hf'] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hregBound (by positivity : 0 ≤ 2 * B),
      mul_le_mul_of_nonneg_left hh hA₀]

end SigmaModel.LocRegionDifference
