module

public import SigmaModel.Proofs.Exp.BondTerms.PlaneOther
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
# Cancellation of the linear part of U (L1407–L1411)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsFold ObsTorus
open scoped Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (k : Lattice) :
    0 ≤ g.weight k := by
  unfold StepGrid.weight StepGrid.rawWeight
  apply div_nonneg _ hg.mass_pos.le
  split_ifs
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

theorem weight_mass {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∑ k ∈ g.block, g.weight k = 1 := by
  unfold StepGrid.weight
  rw [← Finset.sum_div, div_self hg.mass_pos.ne']

omit [CompleteSpace E] in
theorem action_avg {g : StepGrid} (hg : g.IsLawful) (q : Lattice → E) (Y : Lattice) :
    action g.avg q Y = ∑ k ∈ g.block, g.weight k • q (g.mat *ᵥ Y + k) := by
  let e := Equiv.addLeft (g.mat *ᵥ Y)
  unfold action
  rw [← e.tsum_eq (fun x => g.avg Y x • q x)]
  have he (k : Lattice) : g.avg Y (e k) = g.weight k := by
    simp [StepGrid.avg, e]
  simp only [he]
  rw [tsum_eq_sum (s := g.block)]
  · rfl
  · intro k hk
    have hn : g.index k ≠ 0 := fun hh => hk ((ObsFold.mem_block hg k).mpr hh)
    simp [StepGrid.weight, StepGrid.rawWeight, hn]

omit [CompleteSpace E] in
theorem action_avg_le {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {q : Lattice → E} {d : ℝ} (hq : ∀ x, ‖q x‖ ≤ d) (Y : Lattice) :
    ‖action g.avg q Y‖ ≤ d := by
  rw [action_avg hg.lawful q Y]
  calc
    _ ≤ ∑ k ∈ g.block, ‖g.weight k • q (g.mat *ᵥ Y + k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ g.block, g.weight k * d := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hg k)]
      exact mul_le_mul_of_nonneg_left (hq _) (weight_nonneg hg k)
    _ = _ := by rw [← Finset.sum_mul, weight_mass hg, one_mul]

@[expose] noncomputable def planeU (O : StepOps Lattice Lattice) (c₀ : ℝ)
    (q v : Lattice → E) (r : RowOf Lattice) : E :=
  action (kerT O.isoM) (Sum.elim (planeD c₀ O.root q) (fun Y => v Y - action O.avg q Y)) r -
    planeD c₀ O.root' v r

private theorem action_sub_field {I J : Type} {A : I → J → ℝ} {b d e : ℝ}
    (hA : RowLe A b) {f g : J → E} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : ∀ j, ‖f j‖ ≤ d) (hg : ∀ j, ‖g j‖ ≤ e) (i : I) :
    action A (fun j => f j - g j) i = action A f i - action A g i := by
  simp only [action, smul_sub]
  exact (action_summable hA hd hf i).of_norm.tsum_sub (action_summable hA he hg i).of_norm

private theorem planeU_fine_eq {O : StepOps Lattice Lattice} {c₀ d : ℝ}
    (hex : O.IsExact unitStep unitStep c₀) (hRa : AbsBound O.root) (hQ : AbsBound O.avg)
    (hM₁ : AbsBound (fun r h => O.isoM (Sum.inl h) r))
    (hM₂ : AbsBound (fun r Y => O.isoM (Sum.inr Y) r)) (hd : 0 ≤ d)
    {q : Lattice → E} (hq : ∀ x, ‖q x‖ ≤ d) (r : RowOf Lattice) :
    action (fun r h => O.isoM (Sum.inl h) r) (planeD c₀ O.root q) r =
      action (fun r Y => O.isoM (Sum.inr Y) r) (action O.avg q) r := by
  rw [show planeD c₀ O.root q = action (rowKer unitStep c₀ O.root) q from
      funext (planeD_eq hRa c₀ hd hq),
    action_comp hM₁ (row_abs c₀ hRa) hd hq, action_comp hM₂ hQ hd hq]
  have he := funext fun r => funext (hex.isoM_fine r)
  exact congrArg (fun A => action A q r) he

private theorem planeU_coarse_eq {O : StepOps Lattice Lattice} {c₀ d : ℝ}
    (hex : O.IsExact unitStep unitStep c₀) (hR : AbsBound O.root')
    (hd : 0 ≤ d) {v : Lattice → E} (hv : ∀ x, ‖v x‖ ≤ d) (r : RowOf Lattice) :
    action (fun r Y => O.isoM (Sum.inr Y) r) v r = planeD c₀ O.root' v r := by
  rw [planeD_eq hR c₀ hd hv]
  have he : (fun r Y => O.isoM (Sum.inr Y) r) = rowKer unitStep c₀ O.root' :=
    funext fun r => funext fun Y => hex.isoM_coarse Y r
  rw [he]

theorem planeU_zero {g : StepGrid} {A : ℕ → ℝ} {O : StepOps Lattice Lattice}
    {c c₀ b d : ℝ} (hg : g.IsRegular A) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hO : O.IsBounded g c b) (hex : O.IsExact unitStep unitStep c₀) (havg : O.avg = g.avg)
    {q v : Lattice → E} (hq : ∀ x, ‖q x‖ ≤ d) (hv : ∀ x, ‖v x‖ ≤ d)
    (r : RowOf Lattice) : planeU O c₀ q v r = 0 := by
  let M₁ (r : RowOf Lattice) (h : RowOf Lattice) := O.isoM (Sum.inl h) r
  let M₂ (r : RowOf Lattice) (Y : Lattice) := O.isoM (Sum.inr Y) r
  have hR := rowLe_of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.root
  have hRa := AbsBound.of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.root
  have hR'a := AbsBound.of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.root'
  have hQ : AbsBound O.avg := havg ▸ avg_abs_lawful hg.lawful
  have hM₁ := (AbsBound.of_weighted hc
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hO.isoM_fine).transpose
  have hM₂ := (AbsBound.of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.isoM_coarse).transpose
  have hM₁' : AbsBound M₁ := hM₁
  have hM₂' : AbsBound M₂ := hM₂
  have he₁ : action M₁ (planeD c₀ O.root q) r = action M₂ (action O.avg q) r :=
    planeU_fine_eq hex hRa hQ hM₁' hM₂' hd hq r
  have he₂ : action M₂ v r = planeD c₀ O.root' v r :=
    planeU_coarse_eq hex hR'a hd hv r
  have hmq (Y : Lattice) : ‖action O.avg q Y‖ ≤ d := by rw [havg]; exact action_avg_le hg hq Y
  let D := 2 * (1 + √c₀ + b) * d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD' : 2 * d ≤ D := by dsimp [D]; nlinarith [mul_nonneg hd (Real.sqrt_nonneg c₀)]
  have hF (h : RowOf Lattice ⊕ Lattice) :
      ‖Sum.elim (planeD c₀ O.root q) (fun Y => v Y - action O.avg q Y) h‖ ≤ D := by
    cases h with
    | inl h => exact planeD_le hR hb hd hq h
    | inr Y => exact (norm_sub_le _ _).trans ((by linarith [hv Y, hmq Y] : _ ≤ 2 * d).trans hD')
  obtain ⟨m₁, _, _, _, hm₁⟩ := hM₁'
  obtain ⟨m₂, _, _, _, hm₂⟩ := hM₂'
  have h₁ : RowLe M₁ m₁ := by simpa only [RowLe, zero_mul, Real.exp_zero, one_mul] using hm₁.1
  have h₂ : RowLe M₂ m₂ := by simpa only [RowLe, zero_mul, Real.exp_zero, one_mul] using hm₂.1
  have hsum := action_sum (A := kerT O.isoM)
    (Sum.elim (planeD c₀ O.root q) (fun Y => v Y - action O.avg q Y)) h₁ h₂ hD hF r
  unfold planeU
  rw [hsum]
  change action M₁ (planeD c₀ O.root q) r +
    action M₂ (fun Y => v Y - action O.avg q Y) r - planeD c₀ O.root' v r = 0
  rw [action_sub_field (A := M₂) h₂ hd hd hv hmq, he₁, he₂]
  abel

theorem planeU_le {g : StepGrid} {A : ℕ → ℝ} {O : StepOps Lattice Lattice}
    {R t c c₀ b d s : ℝ}
    (h : OtherCutBounds O (O.cut g s) R t) (hg : g.IsRegular A)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hO : O.IsBounded g c b)
    (hex : O.IsExact unitStep unitStep c₀) (havg : O.avg = g.avg)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hd : 0 ≤ d)
    {q v : Lattice → E} (hq : ∀ x, ‖q x‖ ≤ d) (hv : ∀ x, ‖v x‖ ≤ d)
    (r : RowOf Lattice) :
    ‖planeU (O.cut g s) c₀ q v r‖ ≤
      (R * (2 * R + 2 * (1 + √c₀ + R)) + 2 * R) * t * d := by
  let D := 2 * (1 + √c₀ + R) * d
  let e := 2 * R * t * d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hD' : 2 * d ≤ D := by dsimp [D]; nlinarith [mul_nonneg hd (Real.sqrt_nonneg c₀)]
  let F := Sum.elim (planeD c₀ O.root q) (fun Y => v Y - action O.avg q Y)
  let F' := Sum.elim (planeD c₀ (O.cut g s).root q) (fun Y => v Y - action O.avg q Y)
  have hF₁ := planeD_approx (c₀ := c₀) h.root hR ht hd hq
  have hF₂ (Y : Lattice) : ‖v Y - action O.avg q Y‖ ≤ D := by
    have hmq : ‖action O.avg q Y‖ ≤ d := by rw [havg]; exact action_avg_le hg hq Y
    exact (norm_sub_le _ _).trans ((by linarith [hv Y] : _ ≤ 2 * d).trans hD')
  have hF : FieldApprox F F' D e := by
    constructor
    · intro h; cases h with
      | inl h => exact hF₁.full h
      | inr Y => exact hF₂ Y
    · intro h; cases h with
      | inl h => exact hF₁.cut h
      | inr Y => exact hF₂ Y
    · intro h; cases h with
      | inl h => exact hF₁.error h
      | inr Y => simpa [F, F'] using he
  have hM := hF.apply h.Mt hD he
  have hv' := planeD_approx (c₀ := c₀) h.root' hR ht hd hv
  have hzero := planeU_zero hg hc hb hd hO hex havg hq hv r
  have heq : action (kerT O.isoM) F r = planeD c₀ O.root' v r := sub_eq_zero.mp hzero
  change ‖action (kerT (O.cut g s).isoM) F' r - planeD c₀ (O.cut g s).root' v r‖ ≤ _
  have heq' : action (kerT (O.cut g s).isoM) F' r - planeD c₀ (O.cut g s).root' v r =
      (action (kerT (O.cut g s).isoM) F' r - action (kerT O.isoM) F r) -
        (planeD c₀ (O.cut g s).root' v r - planeD c₀ O.root' v r) := by rw [heq]; abel
  rw [heq']
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ R * e + R * t * D + e := add_le_add (hM.error r) (hv'.error r)
    _ = _ := by dsimp [D, e]; ring

end SigmaModel.BondTerms
