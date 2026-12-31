module

public import SigmaModel.Proofs.Ends.SquareReplacement.Rule
public import SigmaModel.Proofs.Ends.SquareReplacement.Geometry

/-! Matching and symmetry of square replacement rules (P2:L1769). -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Bg.HaarAverage

namespace SigmaModel.CompactSquareReplacement
noncomputable section

private def relabel {X X' : Type} (e : X ≃ X') : (X → G) ≃ₜ (X' → G) :=
  Homeomorph.piCongrLeft (Y := fun _ : X' => G) e

private theorem relabel_apply {X X' : Type} (e : X ≃ X') (O : X → G) (x : X') :
    relabel e O x = O (e.symm x) := by
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ : X' => G) e O z

private theorem relabel_measure {X X' : Type} [Fintype X] [Fintype X'] (e : X ≃ X') :
    MeasurePreserving (relabel e)
      (Measure.pi fun _ : X => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G))
      (Measure.pi fun _ : X' => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
  measurePreserving_piCongrLeft (α := fun _ : X' => G)
    (fun _ => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) e

variable {R R' : ℕ} [NeZero R] [NeZero R']

omit [NeZero R] [NeZero R'] in
private theorem turn_relabel {y : Site R R} {y' : Site R' R'} {r : ℕ}
    (e : (ball y r : Type) ≃ (ball y' r : Type)) (O : ball y r → G)
    {x : Site R R} {x' : Site R' R'} {q : Config (Site R R) 3} {q' : Config (Site R' R') 3}
    (h : x ∈ ball y r ↔ x' ∈ ball y' r) (he : ∀ hx, (e ⟨x, hx⟩).val = x')
    (hq : q x = q' x') : turn y r O q x = turn y' r (relabel e O) q' x' := by
  by_cases hx : x ∈ ball y r
  · rw [turn_in _ _ hx, turn_in _ _ (h.mp hx), hq]
    have hs : (⟨x', h.mp hx⟩ : ball y' r) = e ⟨x, hx⟩ := Subtype.ext (he hx).symm
    rw [relabel_apply, hs, e.symm_apply_apply]
  · rw [turn_out _ _ hx, turn_out _ _ (mt h.mpr hx), hq]

section Matching

variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {S : ℕ} {m : Match A A' S}
    {y : neighbourhood A S} {r : ℕ}

private def restriction
    (h : (ball y.val r ⊆ neighbourhood A S) ∧
      (ball (m.equiv y).val r ⊆ neighbourhood A' S) ∧
      ∀ x : neighbourhood A S,
        x.val ∈ ball y.val r ↔ (m.equiv x).val ∈ ball (m.equiv y).val r) :
    (ball y.val r : Type) ≃ (ball (m.equiv y).val r : Type) where
  toFun x := ⟨(m.equiv ⟨x, h.1 x.property⟩).val, (h.2.2 _).mp x.property⟩
  invFun x := by
    let z := m.equiv.symm ⟨x.val, h.2.1 x.property⟩
    exact ⟨z.val, (h.2.2 z).mpr (by simp [z])⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

theorem rule_matches (P : RulePatchMap id noObs id noObs m)
    {D : ℕ} (hD : 2 * D ≤ S) (hR : 2 * D < R) (hr : r ≤ D)
    (hy : y.val ∈ neighbourhood A (S - 2 * D))
    (w : Config (Site R R ⊕ Site R R) 3 → ℝ) (w' : Config (Site R' R' ⊕ Site R' R') 3 → ℝ)
    (hw : ∀ z z', (∀ x : neighbourhood A S, z (.inl x.val) = z' (.inl (m.equiv x).val) ∧
        z (.inr x.val) = z' (.inr (m.equiv x).val)) → w z = w' z') :
    P.rulesAgree (rule y.val r D w) (rule (m.equiv y).val r D w') false := by
  have hpatch := match_ball_data m y hy (k := D) (by omega) hR
  have hmove := match_ball_data m y hy (k := r) (by omega) (by omega)
  let e := restriction hmove
  have hf (x : neighbourhood A S) : (P.fine x).val = (m.equiv x).val := P.fine_block x
  have ht (O : ball y.val r → G) (q : Config (Site R R) 3) (q' : Config (Site R' R') 3)
      (hq : ∀ x : neighbourhood A S, q x.val = q' (m.equiv x).val)
      (x : neighbourhood A S) :
      turn y.val r O q x.val =
        turn (m.equiv y).val r (relabel e O) q' (m.equiv x).val :=
    turn_relabel e O (hmove.2.2 x) (fun _ => rfl) (hq x)
  refine ⟨hpatch.1, hpatch.2.1, hpatch.2.2, hmove.2.2, relabel e,
    relabel_measure e, fun _ => rfl, ?_⟩
  intro s s' hs
  have hq (x : neighbourhood A S) : s.1 x.val = s'.1 (m.equiv x).val :=
    (hs.1 x).trans (congrArg s'.1 (hf x))
  refine ⟨rfl, fun (O : ball y.val r → G) => ⟨?_, ?_, ?_, by intro h; cases h⟩⟩
  · exact hw _ _ fun x => ⟨hq x, ht O s.1 s'.1 hq x⟩
  · refine ⟨fun x => ?_, fun x => x.val.elim⟩
    change turn y.val r O s.1 x.val = turn (m.equiv y).val r (relabel e O) s'.1 (P.fine x).val
    rw [hf]
    exact ht O s.1 s'.1 hq x
  · refine ⟨fun x => ?_, fun x => x.val.elim⟩
    change (turn y.val r O).symm s.1 x.val =
      (turn (m.equiv y).val r (relabel e O)).symm s'.1 (P.fine x).val
    rw [hf, turn_symm, turn_symm]
    have hinv : (fun z => (relabel e O z)⁻¹) = relabel e (fun z => (O z)⁻¹) := by
      funext z
      simp only [relabel_apply]
    rw [hinv]
    exact ht (fun z => (O z)⁻¹) s.1 s'.1 hq x

end Matching

theorem rule_carried {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ)
    (y : Site R R) (r D : ℕ) (w w' : Config (Site R R ⊕ Site R R) 3 → ℝ)
    (hw : ∀ z, w' (z ∘ Sum.map σ.symm σ.symm) = w z) :
    RuleCarried σ σ (Equiv.refl Empty) false (rule y r D w) (rule (σ y) r D w') := by
  have hmem (x : Site R R) : x ∈ ball y r ↔ σ x ∈ ball (σ y) r := by
    rw [symmetry_ball hσ]
    exact (Finset.mem_map' σ.toEmbedding).symm
  let e : (ball y r : Type) ≃ (ball (σ y) r : Type) := σ.subtypeEquiv hmem
  have ht (q : Config (Site R R) 3) (O : ball y r → G) :
      turn (σ y) r (relabel e O) (q ∘ σ.symm) = turn y r O q ∘ σ.symm := by
    funext z
    obtain ⟨x, rfl⟩ := σ.surjective z
    have hs : q x = (q ∘ σ.symm) (σ x) := by simp
    have he := turn_relabel e O (hmem x) (fun _ => rfl) hs
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using he.symm
  refine ⟨symmetry_ball hσ y D, symmetry_ball hσ y r, relabel e, relabel_measure e,
    fun _ => rfl, ?_⟩
  intro s
  refine ⟨rfl, fun (O : ball y r → G) => ⟨?_, Prod.ext (ht s.1 O) rfl, by intro h; cases h⟩⟩
  change w' (joinState (s.1 ∘ σ.symm, turn (σ y) r (relabel e O) (s.1 ∘ σ.symm))) =
    w (joinState (s.1, turn y r O s.1))
  rw [ht]
  have he (q q' : Config (Site R R) 3) :
      joinState (q ∘ σ.symm, q' ∘ σ.symm) = joinState (q, q') ∘ Sum.map σ.symm σ.symm := by
    funext x
    cases x <;> rfl
  rw [he]
  exact hw _

end
end SigmaModel.CompactSquareReplacement
