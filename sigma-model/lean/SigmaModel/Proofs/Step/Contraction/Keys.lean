module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Tools.Place.Stencil

/-! The finite source-key fibres of the transfer, L1799–L1804. -/

@[expose] public section

namespace SigmaModel.Contraction

open Classical

abbrev Key (G : Type) := Finset G × Finset (EdgeOf G)

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G')

/-- The support condition for a nonzero input term. -/
abbrev ValidKey (T : Periods G) (x : G) (k : Key G) : Prop :=
  x ∈ T.sites k.2 ∧ T.sites k.2 ⊆ k.1 ∧ T.Connected k.1

/-- Input keys within a finite output region. -/
noncomputable def sourceKeys (x : G) (P : Finset G') : Finset (Key G) :=
  ((X.sites P).powerset ×ˢ (X.edges P).powerset).filter (ValidKey X.T x)

noncomputable def regionKeys (x : G) (P : Finset G') : Finset (Key G) :=
  (sourceKeys X x P).filter fun k => X.regionOf x k.1 = P

noncomputable def moveKey (x : G) (k : Key G) : Config G' n → 𝕜 :=
  X.moved x k.1 k.2 (X.F x k.1 k.2) Set.univ

theorem moveKey_zero {x : G} {k : Key G} {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (h : ¬ ValidKey X.T x k) :
    moveKey X x k = 0 := by
  have hz : X.F x k.1 k.2 = 0 := by
    by_contra hn
    exact h (hF.supp _ _ _ hn)
  funext V
  simp [moveKey, StepOn.moved, hz]

theorem keys_mem {x : G} {P : Finset G'} {k : Key G} :
    k ∈ sourceKeys X x P ↔ k.1 ⊆ X.sites P ∧ k.2 ⊆ X.edges P ∧ ValidKey X.T x k := by
  simp only [sourceKeys, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  tauto

theorem regionKeys_mem {x : G} {P : Finset G'} {k : Key G} :
    k ∈ regionKeys X x P ↔ k.1 ⊆ X.sites P ∧ k.2 ⊆ X.edges P ∧
      ValidKey X.T x k ∧ X.regionOf x k.1 = P := by
  rw [regionKeys, Finset.mem_filter, keys_mem]
  tauto

theorem key_term {r : ℕ} {δ : ℝ} {N : G → Finset G → Finset (EdgeOf G) → ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hN : ∀ x Q E, X.T.JetLe r X.u x E (X.F x Q E) (N x Q E))
    {x : G} {k : Key G} (hk : ValidKey X.T x k) :
    X.T.IsTermAt r X.u x k.1 k.2 (X.F x k.1 k.2) (N x k.1 k.2) :=
  ⟨hk, hF.isLocal x k.1 k.2, hF.invariant x k.1 k.2, hF.smooth x k.1 k.2, hN x k.1 k.2⟩

/-- Regroup the finite sum of moved terms into one finite key fibre. -/
theorem singles_fibre {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n)
    (_he : ∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u')
    (hS : X.smoothSingles Y P E V = if E = X.T'.bondsIn P then
      ∑ x ∈ X.sites {Y}, ∑ Q ∈ (X.sites P).powerset.filter fun Q => X.regionOf x Q = P,
        ∑ E' ∈ (X.edges P).powerset, X.moved x Q E' (X.F x Q E') Set.univ V else 0) :
    X.smoothSingles Y P E V = if E = X.T'.bondsIn P then
      ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x P, moveKey X x k V else 0 := by
  rw [hS]
  split
  · apply Finset.sum_congr rfl
    intro x hx
    change (∑ Q ∈ (X.sites P).powerset.filter (fun Q => X.regionOf x Q = P),
      ∑ E' ∈ (X.edges P).powerset, moveKey X x (Q, E') V) = _
    rw [← Finset.sum_product _ _ (fun k => moveKey X x k V)]
    symm
    apply Finset.sum_subset (s₁ := regionKeys X x P) (s₂ :=
      ((X.sites P).powerset.filter fun Q => X.regionOf x Q = P) ×ˢ (X.edges P).powerset)
    · intro k hk
      have hh := regionKeys_mem X |>.mp hk
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hh.1, hh.2.2.2⟩,
          Finset.mem_powerset.mpr hh.2.1⟩
    · intro k hk hnot
      change moveKey X x k V = 0
      apply congrFun (moveKey_zero X hF ?_) V
      intro hv
      apply hnot
      obtain ⟨hQ, hE⟩ := Finset.mem_product.mp hk
      exact (regionKeys_mem X).mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1,
        Finset.mem_powerset.mp hE, hv, (Finset.mem_filter.mp hQ).2⟩
  · rfl

end SigmaModel.Contraction
