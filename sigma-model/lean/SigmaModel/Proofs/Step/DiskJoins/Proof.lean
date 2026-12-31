module

public import SigmaModel.Statements.Step.DiskMajorants
public import SigmaModel.Statements.Step.RestoreParts
public import SigmaModel.Proofs.Step.DiskJoins.FiniteMajorant
public import SigmaModel.Proofs.Step.DiskJoins.ValueBounds

/-! RestoredJoinMajorants (L2133–L2137, L7023–L7033). -/

public section

namespace SigmaModel

open Classical Finset

namespace RestoredJoinMajorants

private theorem finite_change_keys {G : Type} [AddCommGroup G] (T : Periods G)
    (P : Finset G) : {l : Restoration.ChangeKey T | l.1 ⊆ P}.Finite := by
  classical
  have h : Set.Finite (↑P.powerset : Set (Finset G)) := P.powerset.finite_toSet
  have hi : Function.Injective (Subtype.val : Restoration.ChangeKey T → Finset G) :=
    Subtype.val_injective
  simpa only [Set.preimage, Finset.mem_coe, Finset.mem_powerset] using h.preimage hi.injOn

private theorem majorized_of_site {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (M : ℕ) (U : Set ℂ)
    (K : ℂ → WeightFamily ℂ n G) (D : ℂ → Finset G → Config G n → ℂ) (A B : ℝ)
    (hk : ∀ z ∈ U, ∀ P J V, ‖K z P J V‖ ≤ B)
    (hd : ∀ z ∈ U, ∃ d : Finset G → ℝ, (∀ P V, ‖D z P V‖ ≤ d P) ∧
      SiteLe T M 0 id d A) :
    ∀ P J V, DiskMajorized U fun E z =>
      joinCoverSummand (K z) (fun l : Restoration.ChangeKey T => l.1)
        (fun l => D z l.1) P J E V := by
  intro P J V
  apply diskMajorized_joinCover U _ (finite_change_keys T) K (fun z l => D z l.1)
    P J V A B
  · intro z hz l
    obtain ⟨d, hval, hsite⟩ := hd z hz
    exact (hval l.1 V).trans (hsite.apply_le le_rfl
      (fun Q => (norm_nonneg (D z Q V)).trans (hval Q V)) l.1 l.2.1)
  · exact fun z hz Q H => hk z hz Q H V

private theorem uniform_cover_values (h : ExpLogDisk.Stmt)
    {n : ℕ} {Cl : StepClass} (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ _ _ _ _ X₀ _ X =>
      ∀ P J V, ‖X.coverOut P J V‖ ≤ X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p) := by
  refine Uniformly.mono (by omega) (h n Cl 0 hn hCl le_rfl) ?_
  intro m K X₀ hK hX H 𝕜 _ G G' _ _ D X r δ κ w hO P J V
  rw [← hO.data]
  exact (H 𝕜 G G' X r δ κ hO.data hO.regular).2.2.2.1.norm_le_site le_rfl P J V

end RestoredJoinMajorants

open RestoredJoinMajorants in
/-- Both final cover joins have common absolute majorants on a smaller disk. -/
theorem RestoredJoinMajorants.proof_of (hE : ExpLogDisk.Stmt) (hC : ChangeSiteBounds.Stmt) :
    RestoredJoinMajorants.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have H := (uniform_cover_values hE hn hCl).and hn₂ (hC n Cl 0 hn hCl le_rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) ?_
  · refine Uniformly.mono hn₂ H ?_
    intro m K X₀ hK hX h G G' _ _ T' D X r δ κ w U hU hT hO e v hf a ha _
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU a ha
    let A := K * X₀.eps ^ (1 / 4 : ℝ) * X₀.big ^ m
    let B := X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p)
    have hp : ∀ z ∈ U, (X₀.onPlane (D z)).IsOver X₀ (D z) r K δ κ w true := by
      intro z hz
      obtain ⟨_, hD, _, _, hw, _⟩ := hO z hz
      exact StepData.isOver_plane hD hw
    refine ⟨ε, hε, hsub, ?_, ?_⟩
    · refine majorized_of_site T' X₀.M' _ (fun z => (X z).coverOut)
        (fun z => (X₀.restoration (D z) hf).changeOn T' (X z).smoothOut) A B ?_ ?_
      · exact fun z hz => (h ℂ G G' (D z) (X z) r δ κ w (hO z (hsub hz))).1
      · intro z hz
        have hs := (h ℂ G G' (D z) (X z) r δ κ w (hO z (hsub hz))).2 e v hf
        simpa only [hT z] using hs
    · refine majorized_of_site Periods.plane X₀.M' _ (fun z => (X₀.onPlane (D z)).coverOut)
        (fun z => (X₀.restoration (D z) hf).changeOn Periods.plane
          (X₀.onPlane (D z)).smoothOut) A B ?_ ?_
      · exact fun z hz =>
          (h ℂ Lattice Lattice (D z) (X₀.onPlane (D z)) r δ κ w (hp z (hsub hz))).1
      · exact fun z hz =>
          (h ℂ Lattice Lattice (D z) (X₀.onPlane (D z)) r δ κ w (hp z (hsub hz))).2 e v hf
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hK' _ h e v hf
    obtain ⟨d, hd, hs⟩ := h e v hf
    exact ⟨d, hd, fun y Y hY => (hs y Y hY).trans
      (hX.error_le hm (zero_le_one.trans hK) hK' (Real.rpow_nonneg hX.eps_pos.le _))⟩

end SigmaModel
