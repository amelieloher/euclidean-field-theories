module

public import Phi44.Proofs.Foundations.GPPS.Limit.BlockShift
public import Phi44.Proofs.Foundations.GPPS.Limit.BareMixing

/-! # Translation and mixing of atoms with block observations -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

@[expose] public def orientedObserved (E : Finset (Site × Fin 4)) (n m : Current (Option Site))
    (S : Finset Site) (T : Site → Set BlockMatrix) : Set (TangledPair Site) :=
  observedAtom (E.image positiveBond) n m S T

private def translateTest (a : Site) (T : Site → Set BlockMatrix) (x : Site) : Set BlockMatrix :=
  pullBlock a ⁻¹' T (x - a)

private theorem measurable_translateTest (a : Site) (S : Finset Site) (T : Site → Set BlockMatrix)
    (hT : ∀ x ∈ S, MeasurableSet (T x)) :
    ∀ x ∈ translateSites S a, MeasurableSet (translateTest a T x) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  change MeasurableSet (pullBlock a ⁻¹' T (y + a - a))
  rw [add_sub_cancel_right]
  exact (measurable_pullBlock a) (hT y hy)

private theorem oriented_observed_preimage (a : Site)
    (E : Finset (Site × Fin 4)) (n m : Current (Option Site))
    (S : Finset Site) (T : Site → Set BlockMatrix) :
    shiftTangled a ⁻¹' orientedObserved E n m S T =
      orientedObserved (shiftBonds a E) (translatedAssignment a n) (translatedAssignment a m)
        (translateSites S a) (translateTest a T) := by
  classical
  ext q
  have H := Set.ext_iff.mp (oriented_atom_preimage a E n m) q
  refine and_congr H ?_
  change (∀ x ∈ S, pullBlock a (q.2 (x + a)) ∈ T x) ↔
    ∀ x ∈ translateSites S a, q.2 x ∈ translateTest a T x
  constructor
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change pullBlock a (q.2 (y + a)) ∈ T (y + a - a)
    rw [add_sub_cancel_right]
    exact h y hy
  · intro h x hx
    have H := h _ (mem_translateSites.mpr hx)
    change pullBlock a (q.2 (x + a)) ∈ T (x + a - a) at H
    simpa only [add_sub_cancel_right] using H

private theorem incident_shift_subset (a : Site) {E : Finset (Site × Fin 4)} {S : Finset Site}
    (hS : ∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond) :
    ∀ x ∈ translateSites S a, latticeIncident x ⊆ (shiftBonds a E).image positiveBond := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  change latticeIncident (y + a) ⊆ _
  rw [← latticeIncident_shift]
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hS y hy hf)
  exact Finset.mem_image.mpr ⟨orientedTranslation a p, Finset.mem_map.mpr ⟨p, hp, rfl⟩,
    positiveBond_shift a p⟩

private theorem assigned_product_shift {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (a : Site) (n m : Current (Option Site))
    (S : Finset Site) (T : Site → Set BlockMatrix) :
    (∏ x ∈ translateSites S a, assignedBlockMass ρ x (translatedAssignment a n)
      (translatedAssignment a m) (translateTest a T x)) =
      ∏ x ∈ S, assignedBlockMass ρ x n m (T x) := by
  rw [translateSites, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro x _
  change assignedBlockMass ρ (x + a) (translatedAssignment a n) (translatedAssignment a m)
    (pullBlock a ⁻¹' T (x + a - a)) = _
  rw [add_sub_cancel_right, assignedBlockMass_shift hρ]

public theorem observed_atoms_shift_invariant
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (E : Finset (Site × Fin 4))
    {n m : Current (Option Site)}
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond)
    (hm' : ∀ e, m e ≠ 0 → e ∈ E.image positiveBond)
    (S : Finset Site) (hS : ∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond)
    (T : Site → Set BlockMatrix) (hT : ∀ x ∈ S, MeasurableSet (T x)) (a : Site) :
    P (shiftTangled a ⁻¹' orientedObserved E n m S T) = P (orientedObserved E n m S T) := by
  rw [oriented_observed_preimage]
  unfold orientedObserved
  rw [observed_atom_factor hρ hP _ _ _ _ (incident_shift_subset a hS) _ (measurable_translateTest a S T hT),
    observed_atom_factor hρ hP _ _ _ _ hS _ hT, assigned_product_shift hρ]
  congr 1
  rw [← oriented_atom_preimage]
  exact bare_atoms_shift_invariant he hm hext hfkg hGG hf hg lam hγ hρ hP E hn hm' a

private theorem eventually_disjoint_translateSites (S T : Finset Site) :
    ∀ᶠ a : Site in cofinite, Disjoint S (translateSites T a) := by
  classical
  let bad := S.biUnion fun x => T.image fun y => x - y
  filter_upwards [bad.eventually_cofinite_notMem] with a ha
  apply Finset.disjoint_left.mpr
  intro x hx ht
  obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp ht
  change y + a = x at hxy
  exact ha (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy,
    by rw [← hxy, add_sub_cancel_left]⟩⟩)

private theorem oriented_observed_union {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n₁ n₂ m₁ m₂ : Current (Option Site)}
    (hn₁ : ∀ e, n₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hn₂ : ∀ e, n₂ e ≠ 0 → e ∈ F.image positiveBond)
    (hm₁ : ∀ e, m₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hm₂ : ∀ e, m₂ e ≠ 0 → e ∈ F.image positiveBond)
    {S U : Finset Site} (hsu : Disjoint S U) (T V : Site → Set BlockMatrix) :
    orientedObserved E n₁ m₁ S T ∩ orientedObserved F n₂ m₂ U V =
      orientedObserved (E ∪ F) (n₁ + n₂) (m₁ + m₂) (S ∪ U) (fun x => if x ∈ S then T x else V x) := by
  classical
  ext q
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _)
  rw [and_and_and_comm]
  refine and_congr (Set.ext_iff.mp (oriented_atom_union hd hn₁ hn₂ hm₁ hm₂) q) ?_
  simp only [Finset.mem_union, or_imp, forall_and]
  exact and_congr (forall₂_congr fun x hx => by rw [ite_eq_left hx])
    (forall₂_congr fun x hx => by rw [ite_eq_right (Finset.disjoint_right.mp hsu hx)])

private theorem bare_assignment_restricts {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n m : Current (Option Site)} (hm : ∀ e, m e ≠ 0 → e ∈ F.image positiveBond) :
    ∀ e ∈ E.image positiveBond, (n + m) e = n e := by
  intro e he
  have hz : m e = 0 := by
    by_contra h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (hm _ h)
    exact Finset.disjoint_left.mp hd hx (positiveBond_injective hy' ▸ hy)
  simp [hz]

public theorem observed_atoms_mixing
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (E F : Finset (Site × Fin 4))
    {n₁ n₂ m₁ m₂ : Current (Option Site)}
    (hn₁ : ∀ e, n₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hn₂ : ∀ e, n₂ e ≠ 0 → e ∈ F.image positiveBond)
    (hm₁ : ∀ e, m₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hm₂ : ∀ e, m₂ e ≠ 0 → e ∈ F.image positiveBond)
    (S U : Finset Site) (hS : ∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond)
    (hU : ∀ x ∈ U, latticeIncident x ⊆ F.image positiveBond)
    (T V : Site → Set BlockMatrix) (hT : ∀ x ∈ S, MeasurableSet (T x))
    (hV : ∀ x ∈ U, MeasurableSet (V x)) :
    Tendsto (fun a : Site => P (orientedObserved E n₁ m₁ S T ∩ shiftTangled a ⁻¹' orientedObserved F n₂ m₂ U V))
      cofinite (𝓝 (P (orientedObserved E n₁ m₁ S T) * P (orientedObserved F n₂ m₂ U V))) := by
  classical
  let C := ∏ x ∈ S, assignedBlockMass ρ x n₁ m₁ (T x)
  let D := ∏ x ∈ U, assignedBlockMass ρ x n₂ m₂ (V x)
  have hc : C ≤ 1 := (Finset.prod_le_prod fun x _ => assignedBlockMass_le_one hρ x n₁ m₁ (T x)).trans_eq (by simp)
  have hd : D ≤ 1 := (Finset.prod_le_prod fun x _ => assignedBlockMass_le_one hρ x n₂ m₂ (V x)).trans_eq (by simp)
  have hCD : C * D ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hd)
  have H := (ENNReal.Tendsto.mul_const (bare_atoms_mixing he hm hext hfkg hGG hf hg lam
    hγ hρ hP E F hn₁ hn₂ hm₁ hm₂) (Or.inr hCD))
  have HL : P (orientedObserved E n₁ m₁ S T) = P (orientedAtom E n₁ m₁) * C :=
    observed_atom_factor hρ hP _ _ _ _ hS _ hT
  have HR : P (orientedObserved F n₂ m₂ U V) = P (orientedAtom F n₂ m₂) * D :=
    observed_atom_factor hρ hP _ _ _ _ hU _ hV
  rw [HL, HR, mul_mul_mul_comm]
  apply H.congr'
  filter_upwards [eventually_disjoint_shiftBonds E F, eventually_disjoint_translateSites S U] with a ha hs
  let F' := shiftBonds a F
  let n' := translatedAssignment a n₂
  let m' := translatedAssignment a m₂
  let U' := translateSites U a
  let V' := translateTest a V
  have hn := shifted_assignment_supported a hn₂
  have hm' := shifted_assignment_supported a hm₂
  have hU' := incident_shift_subset a hU
  have Hinc (x : Site) (hx : x ∈ S ∪ U') :
      latticeIncident x ⊆ (E ∪ F').image positiveBond := by
    rw [Finset.image_union]
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hS x hx).trans Finset.subset_union_left
    · exact (hU' x hx).trans Finset.subset_union_right
  have Hmeas (x : Site) (hx : x ∈ S ∪ U') :
      MeasurableSet (if x ∈ S then T x else V' x) := by
    by_cases h : x ∈ S
    · rw [ite_eq_left h]; exact hT x h
    · rw [ite_eq_right h]
      exact measurable_translateTest a U V hV x ((Finset.mem_union.mp hx).resolve_left h)
  have hprod :
      (∏ x ∈ S ∪ U', assignedBlockMass ρ x (n₁ + n') (m₁ + m') (if x ∈ S then T x else V' x)) = C * D := by
    rw [Finset.prod_union hs]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact Finset.prod_congr rfl fun x hx => by
        rw [ite_eq_left hx]
        exact assignedBlockMass_congr ρ x (fun e he' => bare_assignment_restricts (n := n₁) ha hn e (hS x hx he'))
          (fun e he' => bare_assignment_restricts (n := m₁) ha hm' e (hS x hx he')) (T x)
    · dsimp only [D]
      rw [← assigned_product_shift hρ a n₂ m₂ U V]
      exact Finset.prod_congr rfl fun x hx => by
        rw [ite_eq_right (Finset.disjoint_right.mp hs hx), add_comm n₁, add_comm m₁]
        exact assignedBlockMass_congr ρ x
          (fun e he' => bare_assignment_restricts (n := n') ha.symm hn₁ e (hU' x hx he'))
          (fun e he' => bare_assignment_restricts (n := m') ha.symm hm₁ e (hU' x hx he')) (V' x)
  have hbare : shiftTangled a ⁻¹' orientedAtom F n₂ m₂ = orientedAtom F' n' m' :=
    oriented_atom_preimage a F n₂ m₂
  change P (orientedAtom E n₁ m₁ ∩ shiftTangled a ⁻¹' orientedAtom F n₂ m₂) * (C * D) = _
  rw [hbare, oriented_atom_union ha hn₁ hn hm₁ hm', oriented_observed_preimage,
    oriented_observed_union ha hn₁ hn hm₁ hm' hs]
  unfold orientedObserved
  rw [observed_atom_factor hρ hP _ _ _ _ Hinc _ Hmeas, hprod]
  rfl

end Phi44.Proofs.GPPSLimit
