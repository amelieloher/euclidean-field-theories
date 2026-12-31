module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Exp.Invariant.Rotation
public import SigmaModel.Proofs.Exp.Invariant.MeasurableFields

/-! # Geometry of mask changes (L2097–L2106, L2133–L2137). -/

public section

namespace SigmaModel
open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

/-- A family of changes with the geometric and measurability properties required by a cover. -/
structure ChangeFamily.IsSupported (T : Periods G) (u : ℝ)
    (F : ChangeFamily 𝕜 n G) : Prop where
  measurable : ∀ Y P, Measurable (F Y P)
  depends : ∀ Y P, DependsOn (F Y P) (P : Set G)
  invariant : ∀ Y P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, F Y P (rotConfig g V) = F Y P V
  connected : ∀ Y P V, F Y P V ≠ 0 → T.Connected P
  short_zero : ∀ Y P V, T.Short u (T.bondsIn P) V → F Y P V = 0

namespace ChangeBoundsProof

theorem sites_subset_of_bondsIn (T : Periods G) {P : Finset G} {E : Finset (EdgeOf G)}
    (h : E ⊆ T.bondsIn P) : T.sites E ⊆ P := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (show e.1 ∈ P ∧ T.tip e ∈ P by simpa [Periods.bondsIn] using h he).1
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (show e.1 ∈ P ∧ T.tip e ∈ P by simpa [Periods.bondsIn] using h he).2

theorem bondsIn_of_sites_subset (T : Periods G) {P : Finset G} {E : Finset (EdgeOf G)}
    (h : T.sites E ⊆ P) : E ⊆ T.bondsIn P := by
  intro e he
  simpa [Periods.bondsIn] using
    (show e.1 ∈ P ∧ T.tip e ∈ P from
      ⟨h (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)),
        h (Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip he))⟩)

theorem short_eq_of_agree (T : Periods G) (u : ℝ) {P : Finset G} {E : Finset (EdgeOf G)}
    (hE : T.sites E ⊆ P) {q v : Config G n} (h : ∀ x ∈ P, q x = v x) :
    T.short (𝕜 := 𝕜) u E q = T.short u E v := by
  have hd (e : EdgeOf G) (he : e ∈ E) : T.diff q e = T.diff v e := by
    have h₀ := hE (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
    have h₁ := hE (Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip he))
    simp only [Periods.diff, h e.1 h₀, h (T.tip e) h₁]
  have ht : T.Short u E q ↔ T.Short u E v := by
    constructor <;> intro hq e he
    · rw [← hd e he]; exact hq e he
    · rw [hd e he]; exact hq e he
  simp only [Periods.short, ht]

theorem short_rot (T : Periods G) (u : ℝ) (E : Finset (EdgeOf G))
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config G n) :
    T.short (𝕜 := 𝕜) u E (rotConfig g q) = T.short u E q := by
  have h : T.Short u E (rotConfig g q) ↔ T.Short u E q := by
    simp only [Periods.Short, ExpInvariant.diff_rot, g.norm_map]
  unfold Periods.short
  by_cases ht : T.Short u E q
  · rw [ite_eq_left (h.mpr ht), ite_eq_left ht]
  · rw [ite_eq_right (fun hs => ht (h.mp hs)), ite_eq_right ht]

theorem short_measurable (T : Periods G) (u : ℝ) (E : Finset (EdgeOf G)) :
    Measurable (T.short (𝕜 := 𝕜) (n := n) u E) := by
  unfold Periods.short
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [show {q : Config G n | T.Short u E q} =
    ⋂ e : E, {q | ‖T.diff q e‖ ≤ u} by ext q; simp [Periods.Short]]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le (ExpInvariant.measurable_diff T measurable_id e.1).norm measurable_const

/-- Folding preserves support, short-test vanishing, invariance and measurability. -/
theorem foldChanges_supported (T : Periods G) {u : ℝ} {F : ChangeFamily 𝕜 n Lattice}
    (hF : F.IsSupported Periods.plane u) : (T.foldChanges F).IsSupported T u := by
  classical
  constructor
  · intro Y P
    unfold Periods.foldChanges
    apply Measurable.tsum
    intro Q
    exact (hF.measurable _ _).comp (Measurable.of_eval fun x => measurable_pi_apply (T.proj x))
  · intro Y P q v h
    apply tsum_congr
    intro Q
    apply hF.depends
    intro x hx
    apply h
    change T.proj x ∈ P
    rw [← Q.property]
    exact Finset.mem_image_of_mem _ hx
  · intro Y P g q
    exact tsum_congr fun Q => hF.invariant _ _ g (fun x => q (T.proj x))
  · intro Y P q h
    by_contra hc
    apply h
    unfold Periods.foldChanges
    refine (tsum_congr (g := fun _ => (0 : 𝕜)) ?_).trans tsum_zero
    intro Q
    by_contra hz
    apply hc
    rw [← Q.property]
    exact T.connected_image (hF.connected _ _ _ hz)
  · intro Y P q h
    unfold Periods.foldChanges
    refine (tsum_congr (g := fun _ => (0 : 𝕜)) ?_).trans tsum_zero
    intro Q
    apply hF.short_zero
    intro e he
    rw [T.diff_pullback]
    apply h
    have hb : e.1 ∈ Q.val ∧ Periods.plane.tip e ∈ Q.val := by
      simpa [Periods.bondsIn] using he
    have htip : T.proj (Periods.plane.tip e) = T.tip (T.projEdge e) := by
      simp [Periods.tip, Periods.step, Periods.plane, Periods.projEdge]
    have h0 := Finset.mem_image_of_mem T.proj hb.1
    have h1 := Finset.mem_image_of_mem T.proj hb.2
    rw [Q.property] at h0 h1
    rw [htip] at h1
    have hbase : (T.projEdge e).1 ∈ P := h0
    simpa [Periods.bondsIn] using And.intro hbase h1

/-- The changes from enlarging a mask to the enclosing ball have the cover support properties. -/
theorem gatherChange_supported (T : Periods G) (M : ℕ) (u : ℝ) (F : TermFamily 𝕜 n G)
    (hM : ∀ Y Q E, Measurable (F Y Q E))
    (hD : ∀ Y Q E, DependsOn (F Y Q E) (Q : Set G))
    (hI : ∀ Y Q E (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, F Y Q E (rotConfig g q) = F Y Q E q) :
    (F.gatherChange T M u).IsSupported T u := by
  classical
  constructor
  · intro Y P
    unfold TermFamily.gatherChange
    split
    · exact Finset.measurable_sum _ fun Q _ => Finset.measurable_sum _ fun E _ =>
        ((short_measurable T u _).sub (short_measurable T u _)).mul (hM Y Q E)
    · exact measurable_const
  · intro Y P q v h
    unfold TermFamily.gatherChange
    split
    · rename_i hp
      subst P
      apply Finset.sum_congr rfl
      intro Q hQ
      apply Finset.sum_congr rfl
      intro E hE
      have hsub := Finset.mem_powerset.mp hE
      rw [short_eq_of_agree T u (sites_subset_of_bondsIn T (Finset.Subset.refl _)) h,
        short_eq_of_agree T u (sites_subset_of_bondsIn T hsub) h,
        hD Y Q E (fun x hx => h x (Finset.mem_powerset.mp hQ hx))]
    · rfl
  · intro Y P g q
    simp only [TermFamily.gatherChange, short_rot, hI]
  · intro Y P q h
    unfold TermFamily.gatherChange at h
    split at h
    · rename_i hp
      rw [hp]
      exact Tools.projected_ball_connected T (T.lift Y) M
    · exact (h rfl).elim
  · intro Y P q h
    unfold TermFamily.gatherChange
    split
    · rename_i hp
      subst P
      apply Finset.sum_eq_zero
      intro Q _
      apply Finset.sum_eq_zero
      intro E hE
      have hE' : T.Short u E q := fun e he => h e (Finset.mem_powerset.mp hE he)
      simp [Periods.short, h, hE']
    · rfl

end ChangeBoundsProof
end SigmaModel
