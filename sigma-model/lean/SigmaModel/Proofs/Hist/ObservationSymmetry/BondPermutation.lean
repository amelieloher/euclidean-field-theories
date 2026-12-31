module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Proofs.Moves.PenaltyJets.Bonds
public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# Isometries of the square torus act on bonds, charts and cutoff energies

General lemmas, used for `HistoryObservationSymmetry.Stmt` (P2:L1864, L2993). A permutation
of the torus which preserves the graph distance permutes its bonds, reversing some of them.
Chords, bond distances, the chart, the weighted energies and the incoming cutoffs of
P2:L1095–1103 are carried along.
-/

public section

namespace SigmaModel.HistoryObservationSymmetry

open Compact CompactPenaltyRegularity

/-- A distance preserving permutation of the torus permutes its bonds. -/
theorem exists_bondPerm {R : ℕ} [NeZero R] (hR : 3 ≤ R) (f : Site R R ≃ Site R R)
    (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y) :
    ∃ β : Bond R ≃ Bond R, ∀ e, Joins (β e) (f e.1) (f e.tip) := by
  have h (e : Bond R) : ∃ e' : Bond R, Joins e' (f e.1) (f e.tip) :=
    exists_joins (by rw [hf]; exact siteDist_tip hR e)
  choose β hβ using h
  have inj : Function.Injective β := by
    intro e e' he
    have h1 := hβ e
    have h2 := hβ e'
    rw [← he] at h2
    refine joins_unique hR (x := e.1) (y := e.tip) (Or.inl ⟨rfl, rfl⟩) ?_
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨f.injective (c.symm.trans a), f.injective (d.symm.trans b)⟩
    · exact Or.inr ⟨f.injective (d.symm.trans b), f.injective (c.symm.trans a)⟩
    · exact Or.inr ⟨f.injective (c.symm.trans a), f.injective (d.symm.trans b)⟩
    · exact Or.inl ⟨f.injective (d.symm.trans b), f.injective (c.symm.trans a)⟩
  exact ⟨Equiv.ofBijective β (Finite.injective_iff_bijective.mp inj), hβ⟩

section Joins

variable {R : ℕ} {e e' : Bond R} {f : Site R R ≃ Site R R}

/-- A symmetric function of the two ends of a bond is carried by the bond permutation. -/
theorem symm_ends {α : Type*} (h : Joins e' (f e.1) (f e.tip))
    (F : Site R R → Site R R → α) (hF : ∀ x y, F x y = F y x) :
    F e'.1 e'.tip = F (f e.1) (f e.tip) := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, hF]

theorem mem_ends (h : Joins e' (f e.1) (f e.tip)) (x : Site R R) :
    (f x = e'.1 ∨ f x = e'.tip) ↔ (x = e.1 ∨ x = e.tip) := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b, f.apply_eq_iff_eq, f.apply_eq_iff_eq]
  · rw [a, b, f.apply_eq_iff_eq, f.apply_eq_iff_eq, or_comm]

theorem bondDistance_perm (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (h : Joins e' (f e.1) (f e.tip)) (x : Site R R) :
    bondDistance (f x) e' = bondDistance x e := by
  have := symm_ends h (fun a b => min (siteDist (f x) a) (siteDist (f x) b))
    (fun _ _ => min_comm _ _)
  simpa only [bondDistance, hf] using this

theorem chord_perm {n : ℕ} (h : Joins e' (f e.1) (f e.tip))
    (q : Config (Site R R) n) : chord (q ∘ f.symm) e' = chord q e := by
  have := symm_ends h (fun a b => ‖((q ∘ f.symm) a : Amb n) - (q ∘ f.symm) b‖)
    (fun _ _ => norm_sub_rev _ _)
  simpa only [chord, Function.comp_apply, Equiv.symm_apply_apply] using this

end Joins

section Energies

variable {R n : ℕ} [NeZero R] {f : Site R R ≃ Site R R} {β : Bond R ≃ Bond R}

omit [NeZero R] in
theorem chart_perm (hβ : ∀ e, Joins (β e) (f e.1) (f e.tip)) (τ : ℝ)
    (q : Config (Site R R) n) : q ∘ f.symm ∈ chart τ ↔ q ∈ chart τ := by
  change (∀ e, chord (q ∘ f.symm) e < τ) ↔ ∀ e, chord q e < τ
  rw [← β.forall_congr_right]
  simp only [chord_perm (hβ _)]

theorem weightedEnergy_perm (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (hβ : ∀ e, Joins (β e) (f e.1) (f e.tip)) (rate : ℝ) (q : Config (Site R R) n)
    (x : Site R R) :
    weightedEnergy rate (q ∘ f.symm) (f x) = weightedEnergy rate q x := by
  unfold weightedEnergy
  rw [← Equiv.sum_comp β]
  simp only [bondDistance_perm hf (hβ _), chord_perm (hβ _)]

theorem ecut_perm (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (hβ : ∀ e, Joins (β e) (f e.1) (f e.tip)) (rate : ℝ) (q : Config (Site R R) n) :
    Ecut rate (q ∘ f.symm) = Ecut rate q := by
  unfold Ecut
  rw [← f.iSup_comp]
  simp only [weightedEnergy_perm hf hβ]

/-- The incoming cutoffs are equivariant. -/
theorem cutoff_perm (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (hβ : ∀ e, Joins (β e) (f e.1) (f e.tip)) (t : Tests) (q : Config (Site R R) n)
    (x : Site R R) : t.χ (q ∘ f.symm) (f x) = t.χ q x := by
  unfold Tests.χ Tests.Ezero
  rw [← Equiv.sum_comp β]
  simp only [bondDistance_perm hf (hβ _), chord_perm (hβ _)]

end Energies

/-- A map which preserves the maximum distance preserves the coordinate squares. -/
theorem mem_ball_perm {R : ℕ} [NeZero R] {f : Site R R ≃ Site R R}
    (hf : ∀ x y, siteMaxDist (f x) (f y) = siteMaxDist x y) (x z : Site R R) (r : ℕ) :
    f z ∈ ball (f x) r ↔ z ∈ ball x r := by
  rw [CompactPass.mem_ball_iff, CompactPass.mem_ball_iff, hf]

end SigmaModel.HistoryObservationSymmetry
