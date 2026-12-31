module

public import Phi44.Proofs.Foundations.GPPS.Limit.FiniteJoint
public import Phi44.Proofs.Foundations.GPPS.Limit.CylinderAtoms

/-! # Exact assignments for the bare current pair -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- The assignments to both bare currents on a finite edge set. -/
@[expose] public def bareAtom (F : Finset (Edge (Option Site)))
    (n m : Current (Option Site)) : Set BarePair :=
  {z | (∀ e ∈ F, z.1 e = n e) ∧ (∀ e ∈ F, z.2 e = m e)}

public theorem measurable_bareAtom (F : Finset (Edge (Option Site)))
    (n m : Current (Option Site)) : MeasurableSet (bareAtom F n m) := by
  have h : bareAtom F n m = (⋂ e ∈ F, {z : BarePair | z.1 e = n e}) ∩
      (⋂ e ∈ F, {z : BarePair | z.2 e = m e}) := by
    ext z
    simp [bareAtom]
  rw [h]
  have hf (e : Edge (Option Site)) : Measurable (fun z : BarePair => z.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have hs (e : Edge (Option Site)) : Measurable (fun z : BarePair => z.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  exact (F.measurableSet_biInter fun e _ => hf e (measurableSet_singleton (n e))).inter
    (F.measurableSet_biInter fun e _ => hs e (measurableSet_singleton (m e)))

private theorem selectCurrent_eq_iff (F : Finset (Edge (Option Site))) (n k : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ F) :
    selectCurrent F k = n ↔ ∀ e ∈ F, k e = n e := by
  have hfilter (e : Edge (Option Site)) : selectCurrent F k e = if e ∈ F then k e else 0 := by
    unfold selectCurrent
    rw [Finsupp.filter_apply]
    split_ifs <;> rfl
  constructor
  · intro h e he
    have hc := congrArg (fun t : Current (Option Site) => t e) h
    rw [hfilter, ite_eq_left he] at hc
    exact hc
  · intro h
    apply Finsupp.ext
    intro e
    rw [hfilter]
    by_cases he : e ∈ F
    · rw [ite_eq_left he, h e he]
    · rw [ite_eq_right he]
      exact (not_not.mp (mt (hn e) he)).symm

/-- On bare exact assignments the finite mixed law is the product of the
two normalized current masses. -/
public theorem mixed_law_bare_atom {g lam : ℝ} {ρ : TanglingFamily}
    (he : GPPSCurrentExpansion.Stmt) (hg : 0 < g) (hρ : IsTanglingLimit g lam ρ)
    (r : ℕ) (F : Finset (Edge (Option Site))) (n m : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ F) (hm : ∀ e, m e ≠ 0 → e ∈ F) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    mixedLaw g lam ρ r {q | q.1 ∈ bareAtom F n m} =
      ((∑' u : {u : Current (Option Site) // selectCurrent F u = n}, currentWeight g lam U true K 0 u.val) /
        currentMass g lam U true K 0) *
      ((∑' v : {v : Current (Option Site) // selectCurrent F v = m}, currentWeight g lam U false K 0 v.val) /
        currentMass g lam U false K 0) := by
  intro U K
  let wp := currentWeight g lam U true K 0
  let wf := currentWeight g lam U false K 0
  let Zp := currentMass g lam U true K 0
  let Zf := currentMass g lam U false K 0
  let E : Set (TangledPair Site) := {q | q.1 ∈ bareAtom F n m}
  have hE : MeasurableSet E := measurable_fst (measurable_bareAtom F n m)
  have heq (u v : Current (Option Site)) (τ : LocalTanglings (box r) u v 0 0) :
      labelTanglings (box r) u v 0 0 τ ∈ E ↔ selectCurrent F u = n ∧ selectCurrent F v = m :=
    (selectCurrent_eq_iff F n u hn).and (selectCurrent_eq_iff F m v hm) |>.symm
  obtain ⟨hp0, hpT, hf0, hfT, _⟩ := mixed_law_is_probability he hg lam hρ r
  change mixedLaw g lam ρ r E =
    ((∑' u : {u : Current (Option Site) // selectCurrent F u = n}, wp u.val) / Zp) *
    ((∑' v : {v : Current (Option Site) // selectCurrent F v = m}, wf v.val) / Zf)
  rw [mixed_law_apply_atoms r hE]
  have hτ (u v : Current (Option Site)) :
      (∑' τ : LocalTanglings (box r) u v 0 0,
        if labelTanglings (box r) u v 0 0 τ ∈ E then
          wp u * wf v * tanglingWeight ρ (box r) u v 0 0 τ else 0) =
        (if selectCurrent F u = n then wp u else 0) * (if selectCurrent F v = m then wf v else 0) := by
    simp only [heq]
    by_cases hu : selectCurrent F u = n
    · by_cases hv : selectCurrent F v = m
      · simp only [hu, hv, and_self, ite_true, ENNReal.tsum_mul_left]
        by_cases hup : wp u = 0
        · simp [hup]
        by_cases hvf : wf v = 0
        · simp [hvf]
        rw [sum_tanglingWeight hρ hup hvf, mul_one]
      · simp [hv]
    · simp [hu]
  have hts :
      (∑' u : Current (Option Site), ∑' v : Current (Option Site),
        ∑' τ : LocalTanglings (box r) u v 0 0, if labelTanglings (box r) u v 0 0 τ ∈ E then
          wp u * wf v * tanglingWeight ρ (box r) u v 0 0 τ else 0) =
        (∑' u : {u : Current (Option Site) // selectCurrent F u = n}, wp u.val) *
        (∑' v : {v : Current (Option Site) // selectCurrent F v = m}, wf v.val) := by
    simp_rw [hτ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    let S (k : Current (Option Site)) : Set (Current (Option Site)) := {i | selectCurrent F i = k}
    have hs (k : Current (Option Site)) (w : Current (Option Site) → ℝ≥0∞) :
        (∑' u : S k, w u.val) = ∑' u, if selectCurrent F u = k then w u else 0 := by
      rw [tsum_subtype]
      apply tsum_congr fun j => ?_
      rw [Set.indicator_apply]
      by_cases hj : selectCurrent F j = k
      · rw [ite_eq_left (show j ∈ S k from hj), ite_eq_left hj]
      · rw [ite_eq_right (show j ∉ S k from hj), ite_eq_right hj]
    exact congrArg₂ (· * ·) (hs n wp).symm (hs m wf).symm
  rw [hts]
  change (Zp * Zf)⁻¹ *
    ((∑' u : {u : Current (Option Site) // selectCurrent F u = n}, wp u.val) *
      (∑' v : {v : Current (Option Site) // selectCurrent F v = m}, wf v.val)) = _
  rw [ENNReal.mul_inv (Or.inl hp0.ne') (Or.inr hf0.ne')]
  simp only [div_eq_mul_inv]
  change (Zp⁻¹ * Zf⁻¹) *
    ((∑' u : {u : Current (Option Site) // selectCurrent F u = n}, wp u.val) *
      (∑' v : {v : Current (Option Site) // selectCurrent F v = m}, wf v.val)) = _
  ac_rfl

/-- Convergence of mixed bare-current atoms indexed by finitely many
ordinary nondiagonal edges. -/
public theorem mixed_law_bare_atom_tendsto
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {V : Finset Site} {ι : Type*} (D : Finset ι) (u v : ι → V)
    (hne : ∀ i ∈ D, u i ≠ v i)
    (hinj : Set.InjOn (fun i => s(some (u i).val, some (v i).val)) D)
    (n m : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ D.image (fun i => s(some (u i).val, some (v i).val)))
    (hm' : ∀ e, m e ≠ 0 → e ∈ D.image (fun i => s(some (u i).val, some (v i).val))) :
    let F := D.image (fun i => s(some (u i).val, some (v i).val))
    ∃ b : ℝ≥0∞, b ≤ 1 ∧ Tendsto (fun r => mixedLaw g lam ρ r {q | q.1 ∈ bareAtom F n m}) atTop (𝓝 b) := by
  intro F
  let A (r : ℕ) (c : Bool) (k : Current (Option Site)) :=
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    ((∑' j : {j : Current (Option Site) // selectCurrent F j = k}, currentWeight g lam U c K 0 j.val) /
      currentMass g lam U c K 0)
  have hfin (r : ℕ) (c : Bool) (k : Current (Option Site)) : A r c k ≠ ⊤ := by
    obtain ⟨_, _, h0, htop, _, _⟩ := (he g hg lam).2.2.1 Site (box r) c
      (latticeCoupling (box r) (plusBoundary r)) 0
    apply ENNReal.div_ne_top _ h0.ne'
    refine ne_top_of_le_ne_top htop.ne ?_
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (currentWeight g lam (box r) c (latticeCoupling (box r) (plusBoundary r)) 0)
  obtain ⟨p, hp⟩ := exact_atoms_converge he hm hext hfkg hfree hg lam D u v hne hinj n hn true
  obtain ⟨f, hf⟩ := exact_atoms_converge he hm hext hfkg hfree hg lam D u v hne hinj m hm' false
  let E : Set (TangledPair Site) := {q | q.1 ∈ bareAtom F n m}
  have ht : Tendsto (fun r => mixedLaw g lam ρ r E) atTop
      (𝓝 (ENNReal.ofReal p * ENNReal.ofReal f)) := by
    have hp' : Tendsto (fun r => A r true n) atTop (𝓝 (ENNReal.ofReal p)) :=
      (ENNReal.continuous_ofReal.tendsto p |>.comp hp).congr fun r => ENNReal.ofReal_toReal (hfin r true n)
    have hf' : Tendsto (fun r => A r false m) atTop (𝓝 (ENNReal.ofReal f)) :=
      (ENNReal.continuous_ofReal.tendsto f |>.comp hf).congr fun r => ENNReal.ofReal_toReal (hfin r false m)
    exact (ENNReal.Tendsto.mul hp' (Or.inr ENNReal.ofReal_ne_top) hf' (Or.inr ENNReal.ofReal_ne_top)).congr
      fun r => (mixed_law_bare_atom he hg hρ r F n m hn hm').symm
  refine ⟨_, le_of_tendsto' ht fun r => ?_, ht⟩
  let : IsProbabilityMeasure (mixedLaw g lam ρ r) := (mixed_law_is_probability he hg lam hρ r).2.2.2.2
  exact prob_le_one

/-- The version of bare atom convergence for a finite set given without
any choice of orientation of its edges. -/
public theorem mixed_law_ordinary_bare_atom_tendsto
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (F : Finset (Edge (Option Site)))
    (hF : ∀ e ∈ F, ∃ x y : Site, x ≠ y ∧ e = s(some x, some y))
    (n m : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ F) (hm' : ∀ e, m e ≠ 0 → e ∈ F) :
    ∃ b : ℝ≥0∞, b ≤ 1 ∧ Tendsto (fun r => mixedLaw g lam ρ r {q | q.1 ∈ bareAtom F n m}) atTop (𝓝 b) := by
  classical
  choose x y hxy hbond using fun e : F => hF e.val e.property
  let V := (Finset.univ.image x) ∪ (Finset.univ.image y)
  let u (e : F) : V := ⟨x e, Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ e))⟩
  let v (e : F) : V := ⟨y e, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ e))⟩
  let bond (e : F) := s(some (u e).val, some (v e).val)
  have heq (e : F) : bond e = e.val := (hbond e).symm
  have hI : Finset.univ.image bond = F := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, heq, Subtype.exists, exists_prop]
    exact ⟨fun ⟨f, hf, he⟩ => he ▸ hf, fun hf => ⟨e, hf, rfl⟩⟩
  have hne (e : F) : u e ≠ v e := fun h => hxy e (congrArg Subtype.val h)
  have hi : Set.InjOn bond (↑(Finset.univ : Finset F)) := fun e _ f _ hef =>
    Subtype.ext ((heq e).symm.trans (hef.trans (heq f)))
  have ht := mixed_law_bare_atom_tendsto he hm hext hfkg hfree hg lam hρ Finset.univ u v
    (fun e _ => hne e) hi n m (fun e he' => hI.symm ▸ hn e he') (fun e he' => hI.symm ▸ hm' e he')
  dsimp only at ht
  change ∃ b : ℝ≥0∞, b ≤ 1 ∧ Tendsto
    (fun r => mixedLaw g lam ρ r {q | q.1 ∈ bareAtom (Finset.univ.image bond) n m}) atTop (𝓝 b) at ht
  rwa [hI] at ht

end Phi44.Proofs.GPPSLimit
