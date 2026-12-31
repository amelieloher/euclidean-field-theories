module

public import SigmaModel.Proofs.Lift.Range.Geometry
public import SigmaModel.Proofs.Lift.Range.LocalPotential
public import SigmaModel.Proofs.Lift.UncutEquivariance.ActionTrace
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-! Locality of the action and observation costs for LiftUncutRange (L4005, L4016). -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange

open LiftUncut

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}
variable (h : AuxGeometry D) (Y : Coarse D)

local notation "T" => auxFinePeriod D
local notation "U" => auxCoarsePeriod D
local notation "ν" => blockRadius D Y
local notation "R" => baseRadius D

include h in
private theorem action_change {F : FormClass} (hf : IsForm F D.form)
    (q q' : Config (Fine D) n) (x : Fine D) (u : Sph n)
    (hq : Set.EqOn q q' {y | |ν (D.chart.parent x) - ν (D.chart.parent y)| ≤ R}) :
    D.chart.action (Function.update q x u) - D.chart.action q =
      D.chart.action (Function.update q' x u) - D.chart.action q' := by
  classical
  let P := spinActionPatch (1 + Real.log D.strength) 0
  let F₀ (a : Fine D) (v : Config (Fine D) n) :=
    SpinSmoothing.ambientMainPatch D.rules D.level (1 + Real.log D.strength)
      D.strength D.form (fun k => (v (a + (T).proj k.val) : Amb n)) +
      D.remainder (fun k => (v (a + (T).proj k.val) : Amb n))
  let S (a : Fine D) : Set (Fine D) := Set.range fun k : P => a + (T).proj k.val
  have htrace (v : Config (Fine D) n) : D.chart.action v = ∑ a, F₀ a v := by
    change spinActionFold T D.localAction v = _
    unfold spinActionFold LiftStepData.localAction
    apply Finset.sum_congr rfl
    intro a _
    change spinActionMain D.rules D.level (1 + Real.log D.strength) D.strength D.form
      ((T).lift a) (v ∘ (T).proj) + _ = _
    rw [← main_patch_at T D.rules D.level (by linarith [h.log] :
      3 ≤ 1 + Real.log D.strength) D.strength hf ((T).lift a) v]
    simp only [F₀, map_add, (T).proj_lift, spinActionTranslate]
  simp only [htrace]
  apply sum_update_eq F₀ S
  · intro a v w he
    have he' : (fun k : P => (v (a + (T).proj k.val) : Amb n)) =
        fun k : P => (w (a + (T).proj k.val) : Amb n) :=
      funext fun k => congrArg Subtype.val (he _ ⟨k, rfl⟩)
    exact congrArg (fun v : P → Amb n =>
      SpinSmoothing.ambientMainPatch D.rules D.level (1 + Real.log D.strength)
        D.strength D.form v + D.remainder v) he'
  · intro a hx y hy
    obtain ⟨k, hk⟩ := hx
    obtain ⟨j, hj⟩ := hy
    apply hq
    rw [← hk, ← hj]
    exact h.patch_radius_diff Y a k j

private noncomputable def auxBlockCost (D : LiftStepData n L)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) (Z : Coarse D) : ℝ :=
  -Real.log (D.grid.blockKernel D.strength
    (fun k => (q ((auxFinePeriod D).siteOf D.grid (auxCoarsePeriod D) Z k) : Amb n)) (V Z))

private theorem auxBlockCost_eq (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (q' : Config (Fine D) n) (V' : Config (Coarse D) n) (Z : Coarse D)
    (hV : V Z = V' Z)
    (hq : ∀ k ∈ D.grid.block, q ((T).siteOf D.grid U Z k) = q' ((T).siteOf D.grid U Z k)) :
    auxBlockCost D q V Z = auxBlockCost D q' V' Z := by
  unfold auxBlockCost
  rw [hV, LocDerivative.blockKernel_congr D.grid D.strength _ (fun k hk => by rw [hq k hk])]

private theorem cost_sum {A : ℕ → ℝ} (hn : 0 < n) (hg : D.grid.IsRegular A)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) :
    D.chart.cost q V = ∑ Z, auxBlockCost D q V Z := by
  change -Real.log ((liftAux L D.strength).locTransition _ _ 0 q V) = _
  unfold TorusChain.locTransition auxBlockCost
  rw [Real.log_prod (fun j _ => (LocDerivative.blockKernel_pos hn hg D.strength _ _).ne'),
    Finset.sum_neg_distrib]

include h in
private theorem cost_input_change_eq {A : ℕ → ℝ} (hn : 0 < n)
    (hg : D.grid.IsRegular A) (q q' : Config (Fine D) n) (V V' : Config (Coarse D) n)
    (x : Fine D) (u : Sph n)
    (hq : Set.EqOn q q' {y | |ν (D.chart.parent x) - ν (D.chart.parent y)| ≤ R})
    (hV : Set.EqOn V V' {Z | |ν (D.chart.parent x) - ν Z| ≤ R}) :
    D.chart.cost (Function.update q x u) V - D.chart.cost q V =
      D.chart.cost (Function.update q' x u) V' - D.chart.cost q' V' := by
  rw [cost_sum hn hg, cost_sum hn hg, cost_sum hn hg, cost_sum hn hg,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases hZ : Z = D.chart.parent x
  · have hV₀ : V Z = V' Z := hV (by simp [hZ, AuxGeometry.radius_nonneg])
    have hq₀ (m : Lattice) (hm : m ∈ D.grid.block) :
        q ((T).siteOf D.grid U Z m) = q' ((T).siteOf D.grid U Z m) := by
      apply hq
      change |ν (D.chart.parent x) - ν ((T).blockOf D.grid U
        ((T).siteOf D.grid U Z m))| ≤ R
      rw [LiftFlatScore.blockOf_siteOf h.lawful T U h.coarse Z hm, hZ]
      simp [AuxGeometry.radius_nonneg]
    have hq₁ (m : Lattice) (hm : m ∈ D.grid.block) :
        Function.update q x u ((T).siteOf D.grid U Z m) =
          Function.update q' x u ((T).siteOf D.grid U Z m) := by
      by_cases he : (T).siteOf D.grid U Z m = x
      · simp [he]
      · rw [Function.update_of_ne he, Function.update_of_ne he]
        exact hq₀ m hm
    exact congrArg₂ (· - ·)
      (auxBlockCost_eq _ V _ V' Z hV₀ hq₁)
      (auxBlockCost_eq q V q' V' Z hV₀ hq₀)
  · have he (p : Config (Fine D) n) (v : Config (Coarse D) n) :
        auxBlockCost D (Function.update p x u) v Z =
          auxBlockCost D p v Z := by
      apply auxBlockCost_eq _ v p v Z rfl
      intro m hm
      apply Function.update_of_ne
      intro hx
      have hh := LiftFlatScore.blockOf_siteOf h.lawful T U h.coarse Z hm
      rw [hx] at hh
      exact hZ hh.symm
    rw [he q V, he q' V', sub_self, sub_self]

include h in
private theorem cost_output_change_eq {A : ℕ → ℝ} (hn : 0 < n)
    (hg : D.grid.IsRegular A) (q q' : Config (Fine D) n) (V V' : Config (Coarse D) n)
    (Z : Coarse D) (u : Sph n)
    (hq : Set.EqOn q q' {y | |ν Z - ν (D.chart.parent y)| ≤ R})
    (hV : Set.EqOn V V' {W | |ν Z - ν W| ≤ R}) :
    D.chart.cost q (Function.update V Z u) - D.chart.cost q V =
      D.chart.cost q' (Function.update V' Z u) - D.chart.cost q' V' := by
  rw [cost_sum hn hg, cost_sum hn hg, cost_sum hn hg, cost_sum hn hg,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro W _
  by_cases hW : W = Z
  · subst W
    have hV₀ : V Z = V' Z := hV (by simp [AuxGeometry.radius_nonneg])
    have hq₀ (m : Lattice) (hm : m ∈ D.grid.block) :
        q ((T).siteOf D.grid U Z m) = q' ((T).siteOf D.grid U Z m) := by
      apply hq
      change |ν Z - ν ((T).blockOf D.grid U ((T).siteOf D.grid U Z m))| ≤ R
      rw [LiftFlatScore.blockOf_siteOf h.lawful T U h.coarse Z hm]
      simp [AuxGeometry.radius_nonneg]
    exact congrArg₂ (· - ·)
      (auxBlockCost_eq q (Function.update V Z u)
        q' (Function.update V' Z u) Z (by simp) hq₀)
      (auxBlockCost_eq q V q' V' Z hV₀ hq₀)
  · have he (p : Config (Fine D) n) (v : Config (Coarse D) n) :
        auxBlockCost D p (Function.update v Z u) W =
          auxBlockCost D p v W :=
      auxBlockCost_eq p _ p v W
        (Function.update_of_ne hW _ _) (fun _ _ => rfl)
    rw [he q V, he q' V', sub_self, sub_self]

include h in
theorem joint_local {F : FormClass} {A : ℕ → ℝ} (hn : 0 < n)
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form) :
    JointLocal D.chart ν R := by
  refine ⟨AuxGeometry.radius_nonneg, ?_, ?_⟩
  · intro x u q q' V V' hq hV
    have ha := action_change h Y hf q q' x u hq
    have hc := cost_input_change_eq h Y hn hg q q' V V' x u hq hV
    dsimp only [jointAction]
    linarith
  · intro Z u q q' V V' hq hV
    have hc := cost_output_change_eq h Y hn hg q q' V V' Z u hq hV
    dsimp only [jointAction]
    linarith

end SigmaModel.LiftRange



