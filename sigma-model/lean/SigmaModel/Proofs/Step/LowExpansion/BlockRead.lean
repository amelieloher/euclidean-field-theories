module

public import SigmaModel.Proofs.Step.LowExpansion.EnergyRead

/-! The normalized block mean in the quadratic branch (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean ObsFold
open scoped Matrix

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

theorem block_mean_shift {g : StepGrid} (hg : g.IsLawful)
    (a : Lattice) (F : Lattice → Amb n) :
    (∑' x, g.avg a x • F x) = g.mean (fun k => F (k+g.mat *ᵥ a)) := by
  rw [← (Equiv.addRight (g.mat *ᵥ a)).tsum_eq]
  simp only [Equiv.coe_addRight,StepGrid.avg,add_sub_cancel_right]
  rw [tsum_eq_sum (s := g.block)]
  · rfl
  · intro k hk
    have hidx : g.index k ≠ 0 := fun he => hk ((ObsFold.mem_block hg k).mpr he)
    simp [StepGrid.weight,StepGrid.rawWeight,hidx]

include D h in
theorem endpoint_block_mean (a : Lattice)
    (ha : wide (X).g (X).T' (X).M 1 {a} ⊆ Periods.plane.ball X₀.M' Y) :
    FormalInput.pathBlockMean I (readLegs X₀ Y V (B := B) Z) a X₀.eps =
      (X).g.mean (fun k => ((st).q ((X).T.siteOf (X).g (X).T' a k) : Amb n)) := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hk : (I).ops.avg = (X).g.avg := by rw [short_ops_eq]; exact D.avg
  unfold FormalInput.pathBlockMean pathApply
  rw [hk]
  change (∑' b : Lattice, X₀.g.avg a b •
    FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z) b X₀.eps) = _
  rw [block_mean_shift hA.lawful a
    (fun b => FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z) b X₀.eps)]
  unfold StepGrid.mean
  apply Finset.sum_congr rfl
  intro k hk
  have hpar : (I).parent (k+X₀.g.mat *ᵥ a) = a := by
    change X₀.g.index (k+X₀.g.mat *ᵥ a) = a
    rw [hA.lawful.index_add,(ObsFold.mem_block hA.lawful k).mp hk,zero_add]
  have hW : wide (X).g (X).T' (X).M 1 {(I).parent (k+X₀.g.mat *ᵥ a)} ⊆
      Periods.plane.ball X₀.M' Y := by rw [hpar]; exact ha
  have hread := sample_context_sample Z D h (k+X₀.g.mat *ᵥ a) hW
  congr 1
  change (endpointFine (X₀ := X₀) (B := B) Z h (k+X₀.g.mat *ᵥ a) : Amb n) =
    ((st).q ((X).T.siteOf (X).g (X).T' a k) : Amb n)
  rw [← hread]
  congr 2
  change k+X₀.g.mat *ᵥ a = X₀.g.mat *ᵥ a+k
  exact add_comm _ _

include D h in
theorem endpoint_obs (a : Lattice) (ha : a ∈ B)
    (hW : wide (X).g (X).T' (X).M 1 {a} ⊆ Periods.plane.ball X₀.M' Y) :
    ((X).quad B (st).q V).obs ⟨a,ha⟩ =
      pathOut (readLegs X₀ Y V (B := B) Z) a X₀.eps - FormalInput.pathBlockDir I
          (readLegs X₀ Y V (B := B) Z) a X₀.eps := by
  have ham := hW (IntegralBase.wide_place_subset (X).g (X).T' (X).M
    (show (0:ℝ) ≤ 1 by norm_num) {a} (Finset.mem_singleton_self _))
  have hout := congrArg Subtype.val (endpointOut_agree (X₀ := X₀) (B := B) Z h D.eps D.chord a ham)
  unfold StepOn.quad StepOn.energyIn StepOn.chosen
  change (V a : Amb n) - _ = _
  rw [← hout]
  unfold FormalInput.pathBlockDir
  rw [endpoint_block_mean Z D h a hW]
  simp only [sub_sub_cancel,real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  rfl

end SigmaModel.LowExpansionAux
