module

public import SigmaModel.Proofs.Drift.MapRegularity.PlaneCorrectionLimit
public import SigmaModel.Proofs.Drift.MapRegularity.ActionFamilyEstimates

/-!
# Square joined-vertex limits, L2302 and L2343.

A joined diagram has the product of two action coefficients.
-/

public section

open Classical Filter Finset
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapRegularity

theorem square_joined_family_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {d m k r : ℕ} (T : DriftTensor d Lattice (m+1))
    {h h' a B M : ℝ} (hh : 0 < h) (hh' : 0 ≤ h') (ha : 0 < a) (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hscale : a*(m+1) ≤ h'*(ordinaryGrid φ L).side)
    (hT : IsDriftTensor h T) (p q : ℝ) (I : Fin (r+1) → Lattice) (w : Fin (r+1) → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (C : ∀ s : ℕ, Matrix (Site (L*(s+3)) (L*(s+3))) (Site (L*(s+3)) (L*(s+3))) ℝ)
    (Pr : ∀ s : ℕ, Matrix (Site (L*(s+3)) (L*(s+3))) (Site (s+3) (s+3)) ℝ) :
    let g := ordinaryGrid φ L
    let P (s : ℕ) := Periods.square (L*(s+3)) (L*(s+3))
    let Q (s : ℕ) := Periods.square (s+3) (s+3)
    let site (s : ℕ) := ObsEnergy.blockSiteEquiv hg.lawful (ObsFold.square_coarse φ L (s+3))
    let S := actionJoinedShape (J := g.block) (d := d) (k := k) (r := r+1) (Nat.succ_pos m)
    let K (s : ℕ) (j : ActionJoined g.block d (m+1) k (r+1)) :=
      actionJoinedKernel (Nat.succ_pos m) j (fun k => g.weight k.val)
        (site s) (Q s).dist a (fun _ => driftFoldTensor (P s) T) p q
        (fun _ => Pr s) (fun _ => C s) w
    (∀ s, driftTensorNorm (P s).dist h' (driftFoldTensor (P s) T) ≤ ENNReal.ofReal B) →
    (∀ s x y k l, |C s (site s (x,k)) (site s (y,l))| ≤ M * Real.exp (-a * (Q s).dist x y)) →
    (∀ s x y k, |Pr s (site s (x,k)) y| ≤ M * Real.exp (-a * (Q s).dist x y)) →
    (∀ x y : Lattice, ∀ k l : g.block, ∃ V, Tendsto (fun s =>
      C s (site s ((Q s).proj x,k)) (site s ((Q s).proj y,l))) atTop (𝓝 V)) →
    (∀ x y : Lattice, ∀ k : g.block, ∃ V, Tendsto (fun s =>
      Pr s (site s ((Q s).proj x,k)) ((Q s).proj y)) atTop (𝓝 V)) →
    ∃ V, Tendsto (fun s => ∑ j, (S j).sumValue ((Q s).proj ∘ I) (K s j) 0) atTop (𝓝 V) := by
  intro g P Q site S K hbT hbC hbPr hlC hlPr
  let W (j : ActionJoined g.block d (m+1) k (r+1)) :=
    actionJoinedBudget (Nat.succ_pos m) j 0 a B p q M
  have H (s : ℕ) := joined_family_kernel_bounds (k := k) (n := 0)
    hg.lawful (P s) (Q s) (ObsFold.square_coarse φ L (s+3)) (Nat.succ_pos m)
    (driftFoldTensor (P s) T) (driftFoldTensor (P s) T) ha hh' hB zero_le_one hM
    (by exact_mod_cast hscale) (hbT s) (hbT s)
    (by simp [driftTensorNorm]) (fun _ => Pr s) (fun _ => C s) 0 (by norm_num) p q w hw
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun j hj x y k => by
      have h : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa only [h, iteratedDeriv_zero, pow_zero, mul_one] using hbPr s x y k)
    (fun j hj x y k l => by
      have h : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa only [h, iteratedDeriv_zero, pow_zero, mul_one] using hbC s x y k l)
  have hB' (j) (e) : 0 ≤ W j e := (H 0).1 j e
  have hbound (s : ℕ) (j : ActionJoined g.block d (m+1) k (r+1)) (e) (x) :
      |K s j e 0 x| ≤ W j e * Real.exp (-a * (Q s).dist (x ((S j).source e))
        (x ((S j).target e))) := by
    have he : (fun t I w => affineLine (driftFoldTensor (P s) T I w)
        (driftFoldTensor (P s) T I w) t) = fun _ => driftFoldTensor (P s) T := by
      funext t I w
      unfold affineLine
      ring
    have hs := (H s).2.2 j e x 0 le_rfl
    rw [he] at hs
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hs
  have hlim (j : ActionJoined g.block d (m+1) k (r+1)) :=
    wick_factor_limits j.2.2.2.2 ((actionVertex j.1).joinLayout (actionVertex j.2.1))
      (positionRoots (actionVertex j.1) (actionVertex j.2.1)
        (actionRoot (Nat.succ_pos m) j.1) (actionRoot (Nat.succ_pos m) j.2.1))
      (positionGroup (actionVertex j.1) (actionVertex j.2.1))
      (fun s => s+3) growing_coarse_square (fun s => Site (L*(s+3)) (L*(s+3)))
      (fun s => site s) (fun s _ z => actionVertexCoeff (fun k : g.block => g.weight k.val)
        (site s) (driftFoldTensor (P s) T) p q j.1 (z ∘ Sum.inl) *
        actionVertexCoeff (fun k : g.block => g.weight k.val)
          (site s) (driftFoldTensor (P s) T) p q j.2.1 (z ∘ Sum.inr))
      (fun s _ => Pr s) (fun s _ => C s) 0 a w
      (fun z => by
        obtain ⟨v₁,hv₁⟩ := action_vertex_coeff_limit hg hh hT p q j.1 (z ∘ Sum.inl)
        obtain ⟨v₂,hv₂⟩ := action_vertex_coeff_limit hg hh hT p q j.2.1 (z ∘ Sum.inr)
        exact ⟨v₁*v₂,hv₁.mul hv₂⟩) hlPr hlC
  exact family_shape_limit S (fun s => s+3) growing_coarse_square I
    (fun s j e x => K s j e 0 x) a ha W hB' hbound hlim

end SigmaModel.DriftMapRegularity
