module

public import SigmaModel.Proofs.Exp.Region.Read

/-!
# Finite energy stencils for RegionFree (L1501)

The truncated kernels read only nearby rows, bonds, and plaquettes. The
regional finite sums are equal once their nonzero terms have been retained.
-/

public section

namespace SigmaModel.ExpRegion

open ExpMarginals Bg.Polymer
open scoped Matrix

/-- Compare a sum over a finite set with its restriction, when the omitted terms vanish. -/
theorem sum_subtype_eq {I E : Type*} [AddCommMonoid E] (B S : Finset I) (h : S ⊆ B)
    (f : B → E) (g : S → E)
    (hz : ∀ x : B, x.val ∉ S → f x = 0)
    (he : ∀ x : S, f ⟨x.val,h x.property⟩ = g x) :
    ∑ x, f x = ∑ x, g x := by
  classical
  let F (x : I) := if hx : x ∈ B then f ⟨x,hx⟩ else 0
  rw [show (∑ x, f x) = ∑ x ∈ B, F x by
    rw [← Finset.sum_coe_sort B F]
    exact Finset.sum_congr rfl fun x _ => by simp [F]]
  rw [← Finset.sum_subset h (fun x hx hxs => by simpa [F,hx] using hz ⟨x,hx⟩ hxs)]
  rw [← Finset.sum_coe_sort S F]
  exact Finset.sum_congr rfl fun x _ => by simpa [F,h x.property] using he x

namespace ReadContext

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem fine_energy_row (clip : Bool) (A : G' → Option Lattice) {a : Lattice}
    (ha : Core X C a) {e : EdgeOf G} (he : Close X.T a (X.T.bondPlace e) (X.M / 8 : ℝ))
    (i : Fin 2) (hb : e ∈ X.edges B) (hs : e ∈ X.edges S) :
    (X.energyIn B clip q V (X.chosen A q)).X (i,⟨e,hb⟩) =
      (X.energyIn S clip q' V (X.chosen A q')).X (i,⟨e,hs⟩) := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hr : e ∈ X.edges U := h.edge_read ha (he.mono (by linarith))
  have hroot (f : EdgeOf G) (hf : X.ker.root e f ≠ 0) : f ∈ X.edges U :=
    h.edge_read ha ((he.trans (root_close X hf)).mono (by linarith [cut_le X,range_le X]))
  by_cases hi : i = 0
  · simp only [EnergyData.X,hi,ite_eq_left,StepOn.energyIn]
    rw [h.diff_eq hr]
  · simp only [EnergyData.X,hi,StepOn.energyIn]
    apply sum_subtype_eq _ _ (edges_mono X h.region)
    · intro f hf
      have hz : X.ker.root e f = 0 := by
        by_contra hn
        exact hf (edges_mono X h.read_subset (hroot f hn))
      simp [hz]
    · intro f
      by_cases hz : X.ker.root e f = 0
      · simp [hz]
      · rw [h.diff_eq (hroot f hz)]

theorem coarse_energy_row (clip : Bool) (A : G' → Option Lattice) {a : Lattice}
    (ha : Core X C a) {e : EdgeOf G'}
    (he : Close X.T a (coarsePos X e) (X.M / 8 : ℝ))
    (i : Fin 2) (hb : e ∈ X.T'.bondsIn B) (hs : e ∈ X.T'.bondsIn S) :
    (X.energyIn B clip q V (X.chosen A q)).X' (i,⟨e,hb⟩) =
      (X.energyIn S clip q' V (X.chosen A q')).X' (i,⟨e,hs⟩) := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hroot (f : EdgeOf G') (hf : X.ker.root' e f ≠ 0) : f ∈ X.T'.bondsIn U :=
    h.coarse_edge_read ha ((he.trans (root'_close X h.coarse hf)).mono
      (by linarith [cut_le X,range_le X]))
  by_cases hi : i = 0
  · simp [EnergyData.X',hi,StepOn.energyIn]
  · simp only [EnergyData.X',hi,StepOn.energyIn]
    apply sum_subtype_eq _ _ (coarse_edges_mono X h.region)
    · intro f hf
      have hz : X.ker.root' e f = 0 := by
        by_contra hn
        exact hf (coarse_edges_mono X h.read_subset (hroot f hn))
      simp [hz]
    · intro f
      rfl

theorem zeta_eq (clip : Bool) (A : G' → Option Lattice) {a : Lattice}
    (ha : Core X C a) {e : EdgeOf G'} (he : Close X.T a (coarsePos X e) (X.M / 8 : ℝ))
    (i : Fin 2) (hb : e ∈ X.T'.bondsIn B) (hs : e ∈ X.T'.bondsIn S) :
    (X.energyIn B clip q V (X.chosen A q)).ζ (i,⟨e,hb⟩) =
      (X.energyIn S clip q' V (X.chosen A q')).ζ (i,⟨e,hs⟩) := by
  classical
  by_cases hi : i = 0
  · simp [EnergyData.ζ,hi,EnergyData.Long,StepOn.energyIn]
    rfl
  · simp only [EnergyData.ζ,hi]
    rw [h.coarse_energy_row clip A ha he i hb hs]
    rfl

theorem zw_eq (clip : Bool) (A : G' → Option Lattice) {a : Lattice}
    (ha : Core X C a) {r : RowOf G ⊕ G'} (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ))
    (rB : (Fin 2 × X.edges B) ⊕ B) (rS : (Fin 2 × X.edges S) ⊕ S)
    (hB : Sum.map (Prod.map id Subtype.val) Subtype.val rB = r)
    (hS : Sum.map (Prod.map id Subtype.val) Subtype.val rS = r) :
    (X.energyIn B clip q V (X.chosen A q)).zw rB =
      (X.energyIn S clip q' V (X.chosen A q')).zw rS := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hread (f : RowOf G') (hf : X.ker.isoM r f ≠ 0) :
      Close X.T a (coarsePos X f.2) (X.M / 8 : ℝ) :=
    (hr.trans (isoM_close X h.coarse hf)).mono (by linarith [cut_le X,range_le X])
  unfold EnergyData.zw
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ f : X.T'.bondsIn B, X.ker.isoM _ (i,f.val) •
    (X.energyIn B clip q V (X.chosen A q)).ζ (i,f)) =
    ∑ f : X.T'.bondsIn S, X.ker.isoM _ (i,f.val) •
    (X.energyIn S clip q' V (X.chosen A q')).ζ (i,f)
  rw [hB,hS]
  apply sum_subtype_eq _ _ (coarse_edges_mono X h.region)
  · intro f hf
    have hz : X.ker.isoM r (i,f) = 0 := by
      by_contra hn
      exact hf (coarse_edges_mono X h.read_subset
        (h.coarse_edge_read ha ((hread (i,f) hn).mono (by linarith))))
    simp [hz]
  · intro f
    by_cases hz : X.ker.isoM r (i,f) = 0
    · simp [hz]
    · rw [h.zeta_eq clip A ha (hread (i,f) hz)]

end ReadContext
end SigmaModel.ExpRegion

