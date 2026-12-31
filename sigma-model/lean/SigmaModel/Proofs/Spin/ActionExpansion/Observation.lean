module

public import SigmaModel.Defs.Loc.History
import SigmaModel.Proofs.Bg.Sphere.Polar.Caps
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# The mean branch for SpinActionExpansion

On the mean branch the observation cost in L3297–L3300 differs from a squared
distance by a normalizing constant, as used at L3322–L3325 and L3477.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

/-- The one-spin observation normalizer. -/
def observationMass {n : ℕ} (b : ℝ) (e : Sph n) : ℝ :=
  ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n

private theorem observationMass_eq {n : ℕ} (b : ℝ) (e q : Sph n) :
    observationMass b e = observationMass b q := by
  obtain ⟨U, hU⟩ := Bg.SpherePolar.exists_spinRotation e q
  have h := Bg.SpherePolar.spinRotation_measurePreserving U
  have hi := h.integral_comp (Bg.SpherePolar.spinRotation U).measurableEmbedding
    (fun v : Sph n => Real.exp (-b * ‖(v : Amb n) - q‖ ^ 2 / 2))
  simp only [← Subtype.dist_eq, ← dist_eq_norm_sub] at hi ⊢
  simpa only [observationMass, ← Subtype.dist_eq, ← dist_eq_norm_sub, ← hU,
    Bg.SpherePolar.spinRotation_dist] using hi

private theorem observationMass_pos {n : ℕ} (hn : 0 < n) (b : ℝ) (e : Sph n) :
    0 < observationMass b e := by
  let _ := isProbabilityMeasure_sphUnif hn
  let f := fun v : Sph n => Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2)
  have hf : Continuous f := by fun_prop
  have hi := hf.integrable_of_hasCompactSupport (μ := sphUnif n)
    (HasCompactSupport.of_compactSpace f)
  unfold observationMass
  change 0 < ∫ v, f v ∂sphUnif n
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi]
  have he : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  change 0 < (sphUnif n) (Function.support f)
  rw [he]
  simp

/-- On the mean branch the genuine observation cost is the mean-direction
discrepancy times the strength, plus the fixed spherical normalizer. -/
theorem block_mean_cost {n : ℕ} (hn : 0 < n) (g : StepGrid) (b : ℝ) (e V : Sph n)
    (q : Lattice → Amb n) (hs : selector ‖g.mean q‖ = 1) (hm : g.mean q ≠ 0) :
    -Real.log (g.blockKernel b q V) =
      b * (1 - inner ℝ (V : Amb n) (‖g.mean q‖⁻¹ • g.mean q)) +
        Real.log (observationMass b e) := by
  let a : Amb n := ‖g.mean q‖⁻¹ • g.mean q
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, hm]
  let av : Sph n := ⟨a, by rwa [Metric.mem_sphere, dist_zero_right]⟩
  have he : g.blockKernel b q V = Real.exp (-b * ‖(V : Amb n) - a‖ ^ 2 / 2) /
      observationMass b av := by
    simp only [StepGrid.blockKernel, hs, sub_self, one_mul, zero_mul, add_zero]
    rfl
  rw [he, Real.log_div (Real.exp_pos _).ne' (observationMass_pos hn b av).ne', Real.log_exp]
  rw [observationMass_eq b av e, norm_sub_sq_real, ha]
  have hV : ‖(V : Amb n)‖ = 1 := by simp
  rw [hV]
  change -(-b * (1 ^ 2 - 2 * inner ℝ (V : Amb n) a + 1 ^ 2) / 2 -
      Real.log (observationMass b e)) = b * (1 - inner ℝ (V : Amb n) a) +
        Real.log (observationMass b e)
  ring

private theorem block_mean_positive {n : ℕ} (hn : 0 < n) (g : StepGrid) (b : ℝ) (V : Sph n)
    (q : Lattice → Amb n) (hs : selector ‖g.mean q‖ = 1) (hm : g.mean q ≠ 0) :
    0 < g.blockKernel b q V := by
  let a : Amb n := ‖g.mean q‖⁻¹ • g.mean q
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, hm]
  let av : Sph n := ⟨a, by rwa [Metric.mem_sphere, dist_zero_right]⟩
  have he : g.blockKernel b q V = Real.exp (-b * ‖(V : Amb n) - a‖ ^ 2 / 2) /
      observationMass b av := by
    simp only [StepGrid.blockKernel, hs, sub_self, one_mul, zero_mul, add_zero]
    rfl
  rw [he]
  exact div_pos (Real.exp_pos _) (observationMass_pos hn b av)

/-- The mean of one block, using the same fine sites as the observation transition. -/
@[expose] def blockMean {n : ℕ} (X : TorusChain) (g : StepGrid) (q : Config (X.Grp 0) n)
    (Y : X.Grp 1) : Amb n :=
  g.mean (fun k => (q ((X.per 0).siteOf g (X.per 1) Y k) : Amb n))

/-- The averaged joint observation cost on the mean branch, modulo its value
at a reference input. -/
theorem observation_cost_difference {n : ℕ} (hn : 0 < n) (X : TorusChain) (g : StepGrid)
    (b : ℝ) (e : Sph n) (q q₀ : Config (X.Grp 0) n) (V : Config (X.Grp 1) n)
    (hsel : ∀ Y, selector ‖blockMean X g q Y‖ = 1 ∧ blockMean X g q Y ≠ 0)
    (hsel₀ : ∀ Y, selector ‖blockMean X g q₀ Y‖ = 1 ∧ blockMean X g q₀ Y ≠ 0) :
    -Real.log (X.locTransition (fun _ => g) (fun _ => b) 0 q V) -
        (-Real.log (X.locTransition (fun _ => g) (fun _ => b) 0 q₀ V)) =
      b * ((∑ Y, (1 - inner ℝ (V Y : Amb n)
        (‖blockMean X g q Y‖⁻¹ • blockMean X g q Y))) -
        (∑ Y, (1 - inner ℝ (V Y : Amb n)
          (‖blockMean X g q₀ Y‖⁻¹ • blockMean X g q₀ Y)))) := by
  have hq (p : Config (X.Grp 0) n)
      (hp : ∀ Y, selector ‖blockMean X g p Y‖ = 1 ∧ blockMean X g p Y ≠ 0) :
      -Real.log (X.locTransition (fun _ => g) (fun _ => b) 0 p V) =
        b * (∑ Y, (1 - inner ℝ (V Y : Amb n)
          (‖blockMean X g p Y‖⁻¹ • blockMean X g p Y))) +
          (Fintype.card (X.Grp 1) : ℝ) * Real.log (observationMass b e) := by
    unfold TorusChain.locTransition
    rw [Real.log_prod (fun Y _ => (block_mean_positive hn g b (V Y) _
      (hp Y).1 (hp Y).2).ne'), ← Finset.sum_neg_distrib]
    have he (Y : X.Grp 1) := block_mean_cost hn g b e (V Y)
      (fun k => (p ((X.per 0).siteOf g (X.per 1) Y k) : Amb n)) (hp Y).1 (hp Y).2
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, blockMean]
  rw [hq q hsel, hq q₀ hsel₀]
  ring

theorem weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (x : Lattice) :
    0 ≤ g.weight x := by
  apply div_nonneg _ hg.mass_pos.le
  unfold StepGrid.rawWeight
  split_ifs
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

theorem weight_sum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∑ x ∈ g.block, g.weight x = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div]
  exact div_self hg.mass_pos.ne'

theorem selector_eq_one_of_chart {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {n : ℕ} (e : Sph n) (q : Lattice → Amb n)
    (hq : ∀ x ∈ g.block, 3 / 4 ≤ inner ℝ (e : Amb n) (q x)) :
    selector ‖g.mean q‖ = 1 ∧ g.mean q ≠ 0 := by
  have hs : 3 / 4 ≤ inner ℝ (e : Amb n) (g.mean q) := by
    simp only [StepGrid.mean, inner_sum, real_inner_smul_right]
    calc
      _ = ∑ x ∈ g.block, g.weight x * (3 / 4) := by
        rw [← Finset.sum_mul, weight_sum hg, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hq x hx) (weight_nonneg hg x)
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hm : 3 / 4 ≤ ‖g.mean q‖ := hs.trans (by simpa only [he, one_mul] using
    (real_inner_le_norm (e : Amb n) (g.mean q)))
  refine ⟨?_, norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hm)⟩
  exact (Bg.SelectorFlatDeriv.proof.2.2.2.1 _ hm)

private theorem folded_average_entries {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} (hg : g.IsLawful) (Y : H) (x : G) :
    foldKernel U.lift T.proj g.avg Y x =
      open Classical in
      ∑ k ∈ g.block, if x = T.siteOf g U Y k then g.weight k else 0 := by
  classical
  let I : Set Lattice := {z | T.proj z = x}
  let shift := Equiv.addLeft (g.mat.mulVec (U.lift Y))
  change (∑' z : I, g.avg (U.lift Y) z) = _
  rw [tsum_subtype, ← shift.tsum_eq (I.indicator (g.avg (U.lift Y)))]
  have h (k : Lattice) : I.indicator (g.avg (U.lift Y)) (shift k) =
      if x = T.siteOf g U Y k then g.weight k else 0 := by
    have hval : g.avg (U.lift Y) (shift k) = g.weight k := by simp [shift, StepGrid.avg]
    by_cases hk : x = T.siteOf g U Y k
    · have hz : shift k ∈ I := hk.symm
      simp [Set.indicator_of_mem hz, hval, hk]
    · have hz : shift k ∉ I := fun hi => hk hi.symm
      simp [Set.indicator_of_notMem hz, hk]
  simp only [h]
  apply tsum_eq_sum
  intro k hk
  have hi : g.index k ≠ 0 := fun h => hk ((ObsFold.mem_block hg k).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hi]

theorem folded_average_apply {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    (T : Periods G) (U : Periods H) {g : StepGrid} (hg : g.IsLawful) (Y : H)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : G → E) :
    (∑ x, foldKernel U.lift T.proj g.avg Y x • u x) =
      ∑ k ∈ g.block, g.weight k • u (T.siteOf g U Y k) := by
  classical
  simp only [folded_average_entries T U hg, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp

end

end SigmaModel.SpinActionExpansion
