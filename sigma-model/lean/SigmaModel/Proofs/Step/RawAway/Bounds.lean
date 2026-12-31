module

public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Restriction and subtraction of anchored jet budgets on the away keys
(L1885–L1893, L2008–L2010, L2092–L2114). -/

public section

namespace SigmaModel.TermFamily

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s A B : ℝ} {F H : TermFamily 𝕜 n G}

/-- Restricting to the complement of the gather ball spends no additional budget. -/
theorem normLe_away (h : F.NormLe T r M u s A) :
    (F.away T M).NormLe T r M u s A := by
  classical
  obtain ⟨N, hN, hb⟩ := h
  refine ⟨fun o P E => if P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o) then 0
    else N o P E, ?_, ?_⟩
  · intro o P E
    by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · have he : F.away T M o P E = fun _ => 0 := by
        funext V
        simp [TermFamily.away, hin]
      simpa only [he, ite_eq_left hin] using
        (Tools.jetLe_zero (𝕜 := 𝕜) (n := n) (T := T) (r := r) (u := u) (o := o) (E := E))
    · have he : F.away T M o P E = F o P E := by
        funext V
        simp [TermFamily.away, hin]
      simpa only [he, ite_eq_right hin] using hN o P E
  · intro o S
    refine le_trans (le_of_eq ?_) (hb o (S.filter fun p =>
      ¬ (p.1 ⊆ T.ball M o ∧ p.2 ⊆ T.bondsIn (T.ball M o))))
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 ⊆ T.ball M o ∧ p.2 ⊆ T.bondsIn (T.ball M o) <;> simp [hp]

/-- A geometric restriction preserves locality and smoothness on the tested graph. -/
theorem IsLocal.away (h : F.IsLocal T r u) : (F.away T M).IsLocal T r u := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o P E hn
    by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · exact (hn (by funext V; simp [TermFamily.away, hin])).elim
    · apply h.supp o P E
      intro he
      apply hn
      funext V
      simp [TermFamily.away, hin, he]
  · intro o P E q q' hq
    by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · simp [TermFamily.away, hin]
    · simpa [TermFamily.away, hin] using h.isLocal o P E hq
  · intro o P E g q
    by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · simp [TermFamily.away, hin]
    · simpa [TermFamily.away, hin] using h.invariant o P E g q
  · intro o P E q hq m Z
    by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · simpa [TermFamily.away, hin] using
        (contDiffAt_const : ContDiffAt ℝ r (fun _ : Fin m → ℝ => (0 : 𝕜)) 0)
    · simpa [TermFamily.away, hin] using h.smooth o P E q hq m Z

/-- The derivative order can be decreased in an anchored norm estimate. -/
theorem NormLe.of_order {r' : ℕ} (h : F.NormLe T r M u s A) (hr : r' ≤ r)
    (hu : 0 ≤ u) : F.NormLe T r' M u s A := by
  obtain ⟨N, hN, hb⟩ := h
  exact ⟨N, fun o P E => Tools.jetLe_mono_order (hN o P E) hr hu, hb⟩

/-- Subtraction of smooth families adds their anchored majorants. -/
theorem NormLe.sub_of_smooth (hf : F.NormLe T r M u s A) (hh : H.NormLe T r M u s B)
    (sf : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F o P E (rotateSpins Z z q)) 0)
    (sh : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => H o P E (rotateSpins Z z q)) 0) :
    (F - H).NormLe T r M u s (A + B) := by
  obtain ⟨N, hN, hb⟩ := hf
  obtain ⟨Q, hQ, hc⟩ := hh
  refine ⟨fun o P E => N o P E + Q o P E, ?_, ?_⟩
  · intro o P E
    obtain ⟨a, ha, hja⟩ := hN o P E
    obtain ⟨b, hd, hjb⟩ := hQ o P E
    refine ⟨fun j => a j + b j, by rw [Finset.sum_add_distrib]; exact add_le_add ha hd, ?_⟩
    intro j hj q hq Z hZ
    have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
    change ‖iteratedFDeriv ℝ j ((fun z => F o P E (rotateSpins Z z q)) -
      fun z => H o P E (rotateSpins Z z q)) 0 _‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((sf o P E q hq j Z).of_le hj')
      ((sh o P E q hq j Z).of_le hj')]
    exact (norm_sub_le _ _).trans (add_le_add (hja j hj q hq Z hZ) (hjb j hj q hq Z hZ))
  · intro o S
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hb o S) (hc o S)

end SigmaModel.TermFamily

namespace SigmaModel

variable {G : Type} [AddCommGroup G] (T : Periods G)

open Classical in
/-- Every bond with both endpoints in a plane set projects to a bond in its image. -/
theorem Periods.image_bondsIn_subset (P : Finset Lattice) :
    (Periods.plane.bondsIn P).image T.projEdge ⊆ T.bondsIn (P.image T.proj) := by
  classical
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hf ⊢
  constructor
  · exact Finset.mem_image_of_mem T.proj hf.1
  · have ht : T.tip (T.projEdge f) = T.proj (Periods.plane.tip f) := by
      simp [Periods.tip, Periods.step, Periods.projEdge, Periods.plane]
    rw [ht]
    exact Finset.mem_image_of_mem T.proj hf.2

/-- On every key outside the torus ball, all lifts are outside the plane ball.
Restricting the folded family there is therefore the same as folding the plane tail
and then restricting. This equality is pointwise, including outside the jet domain. -/
theorem TermFamily.away_foldTerms {𝕜 : Type} [RCLike 𝕜] {n M : ℕ}
    (F : TermFamily 𝕜 n Lattice) :
    (T.foldTerms F).away T M =
      (T.foldTerms (F.away Periods.plane M)).away T M := by
  classical
  funext Y P E V
  unfold TermFamily.away
  by_cases hin : P ⊆ T.ball M Y ∧ E ⊆ T.bondsIn (T.ball M Y)
  · simp [hin]
  · simp only [ite_eq_right hin, Periods.foldTerms]
    apply tsum_congr
    intro p
    symm
    rw [ite_eq_right]
    intro h
    apply hin
    have hb : (Periods.plane.ball M (T.lift Y)).image T.proj = T.ball M Y := by
      simp [Periods.ball, Periods.plane]
    constructor
    · rw [← p.property.1, ← hb]
      exact Finset.image_subset_image h.1
    · rw [← p.property.2, ← hb]
      exact (Finset.image_subset_image h.2).trans (T.image_bondsIn_subset _)

end SigmaModel

