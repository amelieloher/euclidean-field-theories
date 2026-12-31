module

public import SigmaModel.Proofs.Step.LowExpansion.NormalRead

/-! Transpose row readout for the mixed and defect energies (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "Q" => StepOn.quad (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
  (StepState.q (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z)) V

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (o : Lattice)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => StepGrid.blockPlace X₀.g o

include D h ho in
theorem endpoint_adjM (f : RowOf Lattice)
    (hf : PlaceWithin (X).T ((X).M/40 : ℝ) centre
      ((X).g.coarsePlace ((X).T'.lift f.2.1,f.2.2)))
    (v : RowOf Lattice ⊕ Lattice → Amb n)
    (w : ((Fin 2 × (X).edges B) ⊕ B) → Amb n)
    (hread : ∀ r : (Fin 2 × (X).edges B) ⊕ B,
      PlaceWithin (X).T ((X).M/20 : ℝ) centre
        (affinePlace X (Sum.map (Prod.map id Subtype.val) Subtype.val r)) →
      v (Sum.map (Prod.map id Subtype.val) Subtype.val r) = w r) :
    act (kerT (I).ops.isoM) v f =
      ∑ r, (X).ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val r) f • w r := by
  let F := (Finset.univ : Finset (Fin 2)) ×ˢ (X).edges B
  let S := F.disjSum B
  have D' := sample_readout Z D h o ho (st).q
  have hnear (r : RowOf Lattice ⊕ Lattice) (hr : (X).ker.isoM r f ≠ 0) :
      PlaceWithin (X).T ((X).M/20 : ℝ) centre (affinePlace X r) :=
    (hf.trans (isoM_within_explicit X D'.coarse hr).symm).mono
      (by linarith [cutRange_le X])
  have hm (r : RowOf Lattice ⊕ Lattice) (hr : (X).ker.isoM r f ≠ 0) : r ∈ S := by
    have hh := row_of_close X _ o D'.lawful D'.coarse D'.region D'.far
      (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
          (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
      ((hnear r hr).mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))
    exact (Finset.mem_filter.mp hh).1
  have hk : (I).ops.isoM = (X).ker.isoM := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  rw [hk]
  unfold act kerT
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_disjSum,Fintype.sum_sum_type,Finset.sum_product,Fintype.sum_prod_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_attach ((X).edges B)]
      apply Finset.sum_congr rfl
      intro e _
      change (X).ker.isoM (.inl (i,e)) f • v (.inl (i,e)) =
        (X).ker.isoM (.inl (i,e)) f • w (.inl (i,e))
      by_cases hz : (X).ker.isoM (.inl (i,e)) f = 0
      · simp [hz]
      · rw [← hread (.inl (i,e)) (hnear _ hz)]
        rfl
    · rw [← Finset.sum_attach B]
      apply Finset.sum_congr rfl
      intro a _
      change (X).ker.isoM (.inr a) f • v (.inr a) =
        (X).ker.isoM (.inr a) f • w (.inr a)
      by_cases hz : (X).ker.isoM (.inr a) f = 0
      · simp [hz]
      · rw [← hread (.inr a) (hnear _ hz)]
        rfl
  · intro r hr
    have hz : (X).ker.isoM r f = 0 := by
      by_contra hn
      exact hr (hm r hn)
    simp [hz]

end SigmaModel.LowExpansionAux
