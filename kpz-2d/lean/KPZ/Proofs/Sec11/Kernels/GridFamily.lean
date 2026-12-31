module

public import KPZ.Proofs.Sec11.Kernels.GridCut
public import KPZ.Proofs.Sec11.Kernels.LocalCompare

/-! Simultaneous lattice cuts on a finite family of observation times. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

@[expose] public noncomputable def orderedPairs (J : Finset ℝ) : Finset (ℝ × ℝ) :=
  (J ×ˢ J).filter fun z => z.1 < z.2

public theorem mem_orderedPairs {J : Finset ℝ} {a b : ℝ} :
    (a, b) ∈ orderedPairs J ↔ a ∈ J ∧ b ∈ J ∧ a < b := by
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_product]
  tauto

public theorem card_orderedPairs (J : Finset ℝ) :
    (orderedPairs J).card ≤ J.card ^ 2 := by
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, pow_two])

private noncomputable def orderedTriples (J : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (J ×ˢ (J ×ˢ J)).filter fun z => z.1 < z.2.1 ∧ z.2.1 < z.2.2

private theorem mem_orderedTriples {J : Finset ℝ} {a u b : ℝ} :
    (a, u, b) ∈ orderedTriples J ↔ (a ∈ J ∧ u ∈ J ∧ b ∈ J) ∧ a < u ∧ u < b := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]

@[expose] public def OnGrid (T M : ℝ) (x y : Plane) : Prop :=
  ∃ m ∈ testGrid T M, gridEndpoints T m = (x, y)

public theorem onGrid_mix {T M : ℝ} {x x' y y' : Plane}
    (h : OnGrid T M x y) (h' : OnGrid T M x' y') : OnGrid T M x y' := by
  obtain ⟨m, hm, hx⟩ := h
  obtain ⟨m', hm', hy⟩ := h'
  let n : Fin 4 → ℤ := Fin.append (fun i : Fin 2 => m (i.castAdd 2))
    (fun i : Fin 2 => m' (i.natAdd 2))
  refine ⟨n, ?_, ?_⟩
  · unfold testGrid grid at hm hm' ⊢
    apply Fintype.mem_piFinset.2
    intro i
    refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
    · rw [show n (j.castAdd 2) = m (j.castAdd 2) from Fin.append_left _ _ j]
      exact Fintype.mem_piFinset.1 hm _
    · rw [show n (j.natAdd 2) = m' (j.natAdd 2) from Fin.append_right _ _ j]
      exact Fintype.mem_piFinset.1 hm' _
  · apply Prod.ext
    · rw [← congrArg Prod.fst hx]
      apply WithLp.ofLp_injective
      funext i
      exact congrArg (fun z : ℤ => T⁻¹ * (z : ℝ)) (Fin.append_left _ _ i)
    · rw [← congrArg Prod.snd hy]
      apply WithLp.ofLp_injective
      funext i
      exact congrArg (fun z : ℤ => T⁻¹ * (z : ℝ)) (Fin.append_right _ _ i)

public noncomputable def badGridFamily (W : KernelScale Cw) (η : Mollifier)
    (J : Finset ℝ) (M e : ℝ) : Set W.Ω :=
  ⋃ v ∈ orderedTriples J, badCutGrid W η M v.1 v.2.1 v.2.2 (e / 2)

public theorem badGridFamily_tendsto (hCw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) (J : Finset ℝ) {M e : ℝ}
    (hM : 1 ≤ M) (he : 0 < e) :
    Tendsto (fun n => (S n).P (badGridFamily (S n) η J M e)) atTop (𝓝 0) := by
  have hh (v : ℝ × ℝ × ℝ) (hv : v ∈ orderedTriples J) :
      Tendsto (fun n => (S n).P (badCutGrid (S n) η M v.1 v.2.1 v.2.2 (e / 2))) atTop (𝓝 0) :=
    badCutGrid_tendsto hCw hg hS hM (mem_orderedTriples.1 hv).2.1 (mem_orderedTriples.1 hv).2.2 (half_pos he)
  have ht (A : Finset (ℝ × ℝ × ℝ)) (hA : A ⊆ orderedTriples J) :
      Tendsto (fun n => ∑ v ∈ A, (S n).P (badCutGrid (S n) η M v.1 v.2.1 v.2.2 (e / 2)))
        atTop (𝓝 0) := by
    classical
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert v A hv ih =>
      have huv := hh v (hA (Finset.mem_insert_self _ _))
      have huA := ih (fun z hz => hA (Finset.mem_insert_of_mem hz))
      simpa only [Finset.sum_insert hv, add_zero] using huv.add huA
  exact tendsto_const_nhds.squeeze (ht _ (by rfl)) (fun _ => zero_le) fun _ =>
    measure_biUnion_finset_le _ _

public theorem eventually_grid_family_good (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) (J : Finset ℝ) {M e B α : ℝ}
    (hM : 1 ≤ M) (he : 0 < e) (hB : 0 ≤ B) (hα : α ≤ 1) :
    ∀ᶠ n in atTop, ∀ ω : (S n).Ω, ω ∉ badGridFamily (S n) η J M e →
      (∀ a b : ℝ, a ∈ J → b ∈ J → a < b →
        weightedGain α (fun x y => (S n).gain η a b x y ω) ≤ ENNReal.ofReal B) →
      ∀ a u b : ℝ, a ∈ J → u ∈ J → b ∈ J → a < u → u < b →
      ∀ x y : Plane, ‖x‖ < M → ‖y‖ < M → OnGrid (S n).T M x y →
        |(S n).landscape η a b x y ω - cutMaximum (S n) η a u b x y ω| ≤ e := by
  have hh (v : ℝ × ℝ × ℝ) (hv : v ∈ orderedTriples J) := grid_cut_good hg hS hM
    (mem_orderedTriples.1 hv).2.1 (mem_orderedTriples.1 hv).2.2 he hB hα
  filter_upwards [(Filter.eventually_all_finset (orderedTriples J)).2 hh] with n hn
  intro ω hbad hB' a u b ha hu hb hau hub x y hx hy hxy
  obtain ⟨m, hm, heq⟩ := hxy
  have hv : (a, u, b) ∈ orderedTriples J := mem_orderedTriples.2 ⟨⟨ha, hu, hb⟩, hau, hub⟩
  have hnot : ω ∉ badCutGrid (S n) η M a u b (e / 2) := fun h =>
    hbad (mem_iUnion.2 ⟨(a, u, b), mem_iUnion.2 ⟨hv, h⟩⟩)
  have h := hn (a, u, b) hv ω hnot (hB' a u ha hu hau) (hB' u b hu hb hub) m hm
  dsimp only at h
  rw [heq] at h
  simpa only [cutMaximum] using h hx hy

public theorem eventually_admissible_family {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    (J : Finset ℝ) :
    ∀ᶠ n in atTop, ∀ a b : ℝ, a ∈ J → b ∈ J → a < b → (S n).T * a + 2 ≤ (S n).T * b := by
  have hh (v : ℝ × ℝ) (hv : v ∈ orderedPairs J) :=
    eventually_admissible S hS (mem_orderedPairs.1 hv).2.2
  filter_upwards [(Filter.eventually_all_finset (orderedPairs J)).2 hh] with n hn a b ha hb hab
  exact hn (a, b) (mem_orderedPairs.2 ⟨ha, hb, hab⟩)

end KPZ.KernelEstimates
