module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry
public import SigmaModel.Proofs.Join.Cutoff.BoxShells

/-!
# Symmetries of the torus acting on bonds, squares and energies (P2:L1864, L2993)

Common facts for HistoryInitialSymmetry and HistoryTerminalSymmetry: a symmetry of the
whole torus permutes the bonds, and the chords, the local and total energies, the cutoffs
and the coordinate squares are carried along.
-/

public section

namespace SigmaModel.HistEndSymmetry

open Compact

variable {R n : ℕ}

/-- The permutation `β` of the bonds is induced by the permutation `σ` of the sites. -/
@[expose] def Induces (σ : Site R R ≃ Site R R) (β : Bond R ≃ Bond R) : Prop :=
  ∀ e : Bond R, ((β e).1 = σ e.1 ∧ (β e).tip = σ e.tip) ∨
    ((β e).1 = σ e.tip ∧ (β e).tip = σ e.1)

theorem induces_translation {σ : Site R R ≃ Site R R} {a : Site R R} (h : ∀ x, σ x = x + a) :
    Induces σ (σ.prodCongr (Equiv.refl (Fin 2))) := by
  intro e
  refine Or.inl ⟨rfl, ?_⟩
  change σ e.1 + step R R e.2 = σ (e.1 + step R R e.2)
  rw [h, h, add_right_comm]

private theorem exists_induces_reflection {σ : Site R R ≃ Site R R}
    (h : ∀ x, σ x = (-x.1, x.2)) : ∃ β : Bond R ≃ Bond R, Induces σ β := by
  have h0 : ∀ x : Site R R, σ (x + step R R 0) + step R R 0 = σ x := by
    intro x
    rw [h, h]
    ext <;> simp [step]
  have h1 : ∀ x : Site R R, σ x + step R R 1 = σ (x + step R R 1) := by
    intro x
    rw [h, h]
    ext <;> simp [step]
  have hσ : ∀ x : Site R R, σ (σ x) = x := by
    intro x
    rw [h, h]
    simp
  let f : Bond R → Bond R := fun e =>
    if e.2 = 0 then (σ (e.1 + step R R 0), 0) else (σ e.1, e.2)
  have hf : Function.Involutive f := by
    rintro ⟨x, i⟩
    by_cases hi : i = 0
    · subst hi
      have : σ (x + step R R 0) + step R R 0 = σ x := h0 x
      simp [f, this, hσ]
    · simp [f, hi, hσ]
  refine ⟨hf.toPerm f, fun e => ?_⟩
  obtain ⟨x, i⟩ := e
  fin_cases i
  · exact Or.inr ⟨rfl, h0 x⟩
  · exact Or.inl ⟨rfl, h1 x⟩

private theorem exists_induces_swap {σ : Site R R ≃ Site R R} (h : ∀ x, σ x = (x.2, x.1)) :
    ∃ β : Bond R ≃ Bond R, Induces σ β := by
  refine ⟨σ.prodCongr (Equiv.swap 0 1), fun e => Or.inl ⟨rfl, ?_⟩⟩
  obtain ⟨x, i⟩ := e
  change σ x + step R R (Equiv.swap 0 1 i) = σ (x + step R R i)
  rw [h, h]
  fin_cases i <;> ext <;> simp [step]

theorem exists_induces {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ) :
    ∃ β : Bond R ≃ Bond R, Induces σ β := by
  rcases hσ with ⟨a, h⟩ | h | h
  · exact ⟨_, induces_translation h⟩
  · exact exists_induces_reflection h
  · exact exists_induces_swap h

variable {σ : Site R R ≃ Site R R} {β : Bond R ≃ Bond R}

theorem chord_act (hβ : Induces σ β) (q : Config (Site R R) n) (e : Bond R) :
    chord (q ∘ σ.symm) (β e) = chord q e := by
  rcases hβ e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [chord, h1, h2]
  · simp [chord, h1, h2, norm_sub_rev]

theorem pair_act (hβ : Induces σ β) (e : Bond R) :
    ({(β e).1, (β e).tip} : Finset (Site R R)) =
      ({e.1, e.tip} : Finset (Site R R)).map σ.toEmbedding := by
  rw [Finset.map_insert, Finset.map_singleton]
  rcases hβ e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2, Finset.pair_comm]; rfl

theorem bondDistance_act (hσ : TorusSymmetry σ) (hβ : Induces σ β) (x : Site R R)
    (e : Bond R) : bondDistance (σ x) (β e) = bondDistance x e := by
  unfold bondDistance
  rcases hβ e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, MovesMixture.torusSymmetry_siteDist hσ, MovesMixture.torusSymmetry_siteDist hσ]
  · rw [h1, h2, MovesMixture.torusSymmetry_siteDist hσ, MovesMixture.torusSymmetry_siteDist hσ,
      min_comm]

theorem mem_chart_act (hβ : Induces σ β) (τ : ℝ) (q : Config (Site R R) n) :
    q ∘ σ.symm ∈ chart τ ↔ q ∈ chart τ := by
  change (∀ e, chord (q ∘ σ.symm) e < τ) ↔ ∀ e, chord q e < τ
  rw [← β.forall_congr_right]
  simp only [chord_act hβ]

variable [NeZero R]

theorem sum_chord_act (hβ : Induces σ β) (f : ℝ → ℝ) (q : Config (Site R R) n) :
    ∑ e : Bond R, f (chord (q ∘ σ.symm) e) = ∑ e : Bond R, f (chord q e) := by
  rw [← Equiv.sum_comp β]
  simp only [chord_act hβ]

private theorem torusEnergy_eq_sum_chord (b : ℝ) (q : Config (Site R R) n) :
    torusEnergy b q = ∑ e : Bond R, b / 2 * chord q e ^ 2 := by
  have hm : ∀ i : Fin 2, bondsMeeting (Finset.univ : Finset (Site R R)) i = Finset.univ :=
    fun i => Finset.union_eq_left.mpr (Finset.subset_univ _)
  unfold torusEnergy energyOn
  simp only [hm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem torusEnergy_act (hσ : TorusSymmetry σ) (b : ℝ) (q : Config (Site R R) n) :
    torusEnergy b (q ∘ σ.symm) = torusEnergy b q := by
  obtain ⟨β, hβ⟩ := exists_induces hσ
  rw [torusEnergy_eq_sum_chord, torusEnergy_eq_sum_chord]
  exact sum_chord_act hβ (fun c => b / 2 * c ^ 2) q

theorem V_act (hσ : TorusSymmetry σ) (t : Tests) (q : Config (Site R R) n) :
    t.V (q ∘ σ.symm) = t.V q := by
  obtain ⟨β, hβ⟩ := exists_induces hσ
  unfold Tests.V
  rw [sum_chord_act hβ (fun c => t.B t.δ c)]

theorem Ecut_act (hσ : TorusSymmetry σ) (rate : ℝ) (q : Config (Site R R) n) :
    Ecut rate (q ∘ σ.symm) = Ecut rate q := by
  obtain ⟨β, hβ⟩ := exists_induces hσ
  have h : ∀ x, weightedEnergy rate (q ∘ σ.symm) (σ x) = weightedEnergy rate q x := by
    intro x
    unfold weightedEnergy
    rw [← Equiv.sum_comp β]
    simp only [chord_act hβ, bondDistance_act hσ hβ]
  unfold Ecut
  rw [← σ.iSup_comp]
  simp only [h]

theorem cutoff_act (hσ : TorusSymmetry σ) (t : Tests) (q : Config (Site R R) n)
    (x : Site R R) : t.χ (q ∘ σ.symm) (σ x) = t.χ q x := by
  obtain ⟨β, hβ⟩ := exists_induces hσ
  have h : t.Ezero (q ∘ σ.symm) (σ x) = t.Ezero q x := by
    unfold Tests.Ezero
    rw [← Equiv.sum_comp β]
    simp only [chord_act hβ, bondDistance_act hσ hβ]
  unfold Tests.χ
  rw [h]

omit [NeZero R] in
theorem ball_act (hσ : TorusSymmetry σ) (x : Site R R) (r : ℕ) :
    ball (σ x) r = (ball x r).map σ.toEmbedding := by
  ext y
  obtain ⟨y, rfl⟩ := σ.surjective y
  change σ y ∈ ball (σ x) r ↔ σ.toEmbedding y ∈ (ball x r).map σ.toEmbedding
  rw [Finset.mem_map', JoinCutoff.mem_ball_iff, JoinCutoff.mem_ball_iff,
    JoinCutoff.radius_eq_maxDist, JoinCutoff.radius_eq_maxDist,
    MovesMixture.torusSymmetry_siteMaxDist hσ]

end SigmaModel.HistEndSymmetry
