module

public import SigmaModel.Proofs.Step.LowExpansion.CrossRead
public import SigmaModel.Proofs.Step.LowExpansion.CornerGeometry

/-! The full defect term from the adjoints of the two short coupling kernels (L2040–L2048). -/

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
local notation "centre" => X₀.g.blockPlace o

include D h ho in
theorem endpoint_plaquette_mem (a : Lattice)
    (ha : PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).g.plaquettePlace a)) :
    a ∈ (X).T'.plaquettesIn B := by
  have D' := sample_readout Z D h o ho (st).q
  have hm (z : Lattice) (hz : z = a ∨ z = a+(X).T'.step 0 ∨
      z = a+(X).T'.step 1 ∨ z = a+(X).T'.step 0+(X).T'.step 1) : z ∈ B := by
    have hc : PlaceWithin (X).T (5 * ((X).g.side : ℝ)) ((X).g.plaquettePlace a)
        ((X).g.blockPlace z) := corner_within X D'.lawful D'.coarse a z hz
    apply D'.region
    exact mem_wide_of_centres D'.lawful D'.coarse
      ((ha.trans hc).mono (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side]))
  simp only [Periods.plaquettesIn,Finset.mem_filter]
  exact ⟨hm a (Or.inl rfl),hm _ (Or.inr (Or.inl rfl)),
    hm _ (Or.inr (Or.inr (Or.inl rfl))),hm _ (Or.inr (Or.inr (Or.inr rfl)))⟩

include D h ho in
theorem normal_row_mem (r : RowOf Lattice ⊕ Lattice)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre (ExpRegion.nPos X r)) :
    r ∈ (((Finset.univ : Finset (Fin 2)) ×ˢ (X).T'.bondsIn B).disjSum
      ((X).T'.plaquettesIn B)) := by
  have D' := sample_readout Z D h o ho (st).q
  cases r with
  | inl r =>
    have hr' : PlaceWithin (X).T ((X).M/20 : ℝ) centre
        ((X).g.coarsePlace ((X).T'.lift r.2.1,r.2.2)) := hr
    simp only [Finset.inl_mem_disjSum,Finset.mem_product,Finset.mem_univ,true_and]
    exact coarse_edge_of_close X _ o D'.lawful D'.coarse D'.region
      (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
      (hr'.mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))
  | inr a =>
    have hr' : PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).g.plaquettePlace a) := hr
    simp only [Finset.inr_mem_disjSum]
    exact endpoint_plaquette_mem Z D h o ho a hr'

include D h ho in
theorem endpoint_adj_normal (f : RowOf Lattice)
    (hf : PlaceWithin (X).T ((X).M/40 : ℝ) centre
      ((X).g.coarsePlace ((X).T'.lift f.2.1,f.2.2))) :
    pathApply (kerT (I).ops.isoN) (pathApply (I).ops.isoN (FormalInput.pathDual I
        (readLegs X₀ Y V (B := B) Z)))
      f X₀.eps =
      ∑ r : (Fin 2 × (X).T'.bondsIn B) ⊕ (X).T'.plaquettesIn B,
        (X).ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val r) f • (Q).Nζ r := by
  let F := (Finset.univ : Finset (Fin 2)) ×ˢ (X).T'.bondsIn B
  let P := (X).T'.plaquettesIn B
  let S := F.disjSum P
  have D' := sample_readout Z D h o ho (st).q
  have hnear (r : RowOf Lattice ⊕ Lattice) (hr : (X).ker.isoN r f ≠ 0) :
      PlaceWithin (X).T ((X).M/20 : ℝ) centre (ExpRegion.nPos X r) :=
    (hf.trans (isoN_within_explicit X D'.coarse hr).symm).mono
      (by linarith [cutRange_le X])
  have hm (r : RowOf Lattice ⊕ Lattice) (hr : (X).ker.isoN r f ≠ 0) : r ∈ S :=
    normal_row_mem Z D h o ho r (hnear r hr)
  have hk : (I).ops.isoN = (X).ker.isoN := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  change (∑' r, kerT (I).ops.isoN f r •
    pathApply (I).ops.isoN (FormalInput.pathDual I (readLegs X₀ Y V (B := B) Z))
      r X₀.eps) = _
  rw [show kerT (I).ops.isoN = kerT (X).ker.isoN from congrArg kerT hk]
  unfold kerT
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_disjSum,Fintype.sum_sum_type,Finset.sum_product,Fintype.sum_prod_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_attach ((X).T'.bondsIn B)]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hz : (X).ker.isoN (.inl (i,e)) f = 0
      · simp [hz]
      · rw [← endpoint_normal_row Z D h o ho (.inl (i,e)) (hnear _ hz)]
        rfl
    · rw [← Finset.sum_attach P]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hz : (X).ker.isoN (.inr a) f = 0
      · simp [hz]
      · rw [← endpoint_normal_row Z D h o ho (.inr a) (hnear _ hz)]
        rfl
  · intro r hr
    have hz : (X).ker.isoN r f = 0 := by
      by_contra hn
      exact hr (hm r hn)
    simp [hz]

include D h ho in
theorem endpoint_defect (f : (X).T'.bondsIn B)
    (hf : PlaceWithin (X).T ((X).M/40 : ℝ) centre
      ((X).g.coarsePlace ((X).T'.lift f.1.1,f.1.2))) :
    (Q).Z f = ∑ i : Fin 2, FormalInput.pathDefect I (readLegs X₀ Y V (B := B) Z) (i,f) X₀.eps := by
  unfold EnergyData.Z
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hf' := hf.mono (show ((X).M:ℝ)/40 ≤ (X).M/16 by
    linarith [Nat.cast_nonneg (α := ℝ) (X).M])
  rw [FormalInput.pathDefect,endpoint_dual_row Z D h o ho (i,f) hf',
    endpoint_adj_carry Z D h o ho (i,f) hf,endpoint_adj_normal Z D h o ho (i,f) hf]
  change _ = (1/2:ℝ) * _
  ring_nf
  rfl

end SigmaModel.LowExpansionAux
