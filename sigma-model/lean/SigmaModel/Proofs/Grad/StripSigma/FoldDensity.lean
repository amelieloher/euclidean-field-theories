module

public import SigmaModel.Statements.Grad.WeightParts
import SigmaModel.Proofs.Pred.Distance.PeriodizationErrors
import Mathlib.Tactic.Ring

/-!
# Winding error for the covariance density of `GradStripSigma` (P2:L3276–3281)

Periodization of a row tested on the covariance diagonal is exact apart from the
diagonal image errors. The signed entrywise product uses `CutPeriodizationErrors`.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Pred SigmaModel.Pred.Distance
open SigmaModel.Grad

noncomputable section

/-- Fine-site summand of the covariance correction, before forming block averages. -/
@[expose] def density {X : Type*} [Fintype X] (W C : Matrix X X ℝ) (x : X) : ℝ :=
  (∑ y, W x y * (C y y - C x x)) / 2 - ∑ y, W x y * C x y

theorem sigma_sum_density (g : Grid) (W C : Matrix g.X g.X ℝ) (Y : g.Y) :
    sigma g W C Y = (g.L : ℝ)⁻¹ ^ 2 * ∑ x ∈ g.block Y, density W C x := by
  unfold sigma
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [density, rowMass, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, mul_left_comm (W x _) 2, ← Finset.mul_sum]
  ring

/-- The plane density uses individually absolutely convergent pairings. -/
@[expose] def planeDensity (W C : Lattice → Lattice → ℝ) (x : Lattice) : ℝ :=
  (∑' y, W x y * (C y y - C x x)) / 2 - ∑' y, W x y * C x y

private theorem weightedRowSummable {X : Type*} {w f : X → ℝ} {M : ℝ}
    (hw : Summable (fun y => |w y|)) (hf : ∀ y, |f y| ≤ M) :
    Summable (fun y => |w y * f y|) := by
  refine (hw.mul_right M).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)

private theorem pairing_fold {R : ℕ} [NeZero R] (W : Lattice → Lattice → ℝ)
    (hp : ∀ x y z, W (x+R • z) (y+R • z) = W x y)
    (x : Lattice) (hW : Summable (fun y => |W x y|)) (f : Site R R → ℝ) :
    let T := Periods.square R R
    (∑ y, planeFold R W (T.proj x) y * f y) = ∑' y, W x y * f (T.proj y) := by
  dsimp only
  classical
  let T := Periods.square R R
  let M := ∑ y, |f y|
  have hM (y : Site R R) : |f y| ≤ M :=
    Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (Finset.mem_univ y)
  have h := (weightedRowSummable hW (fun y => hM (T.proj y))).of_abs.hasSum
    |>.tsum_fiberwise T.proj
  rw [← h.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [planeFold_at W hp, ← tsum_mul_right]
  exact tsum_congr fun z => by rw [z.property]

private theorem pairing_diagonal_error {R : ℕ} [NeZero R]
    (W C : Lattice → Lattice → ℝ) (hp : ∀ x y z, W (x+R • z) (y+R • z) = W x y)
    (x : Lattice) {E M : ℝ}
    (hW : Summable (fun y => |W x y|)) (hM : (∑' y, |W x y|) ≤ M)
    (hC : ∀ y, |C y y| ≤ E)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ y, let p := (Periods.square R R).proj y
      |planeFold R C p p - C y y| ≤ δ) :
    let T := Periods.square R R
    let C₀ := planeFold R C
    |(∑ y, planeFold R W (T.proj x) y * (C₀ y y - C₀ (T.proj x) (T.proj x))) -
      ∑' y, W x y * (C y y - C x x)| ≤ M * (2 * δ) := by
  dsimp only
  let T := Periods.square R R
  let f (y : Site R R) := planeFold R C y y - planeFold R C (T.proj x) (T.proj x)
  let b (y : Lattice) := C y y - C x x
  change |(∑ y, planeFold R W (T.proj x) y * f y) - ∑' y, W x y * b y| ≤ _
  rw [pairing_fold W hp x hW f]
  have hb (y : Lattice) : |b y| ≤ 2*E := (abs_sub _ _).trans (by linarith [hC y, hC x])
  have hf (y : Lattice) : |f (T.proj y) - b y| ≤ 2 * δ := by
    have he : f (T.proj y) - b y =
        (planeFold R C (T.proj y) (T.proj y) - C y y) -
          (planeFold R C (T.proj x) (T.proj x) - C x x) := by dsimp [f,b]; ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith [hd y, hd x])
  have hf' (y : Lattice) : |f (T.proj y)| ≤ 2 * δ + 2 * E := by
    have h := abs_add_le (f (T.proj y) - b y) (b y)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hf y) (hb y))
  rw [← (weightedRowSummable hW hf').of_abs.tsum_sub (weightedRowSummable hW hb).of_abs]
  simp_rw [← mul_sub]
  have hn := weightedRowSummable hW hf
  calc
    _ ≤ ∑' y, |W x y * (f (T.proj y) - b y)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun y => W x y * (f (T.proj y) - b y))
        (by simpa only [Real.norm_eq_abs] using hn)
    _ ≤ ∑' y, |W x y| * (2*δ) :=
      hn.tsum_le_tsum (fun y => by rw [abs_mul]; gcongr; exact hf y) (hW.mul_right _)
    _ ≤ M * (2*δ) := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right hM (by positivity)

/-- The fine-site sigma summand agrees with its plane value up to an exponential
in the period, uniformly under joint entrywise decay bounds. -/
theorem density_periodization {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 2 ≤ L)
    {B : ℝ} (hB : 0 < B) :
    ∃ H r : ℝ, 0 < H ∧ 0 < r ∧ ∀ (g : Grid), g.Legal → g.L = L →
      ∀ W C : Lattice → Lattice → ℝ, PlanePeriodic g W → PlanePeriodic g C →
      (∀ x y, |W x y| ≤ B * Real.exp (-t * stepNorm (x-y))) →
      (∀ x y, |C x y| ≤ B * Real.exp (-t * stepNorm (x-y) / L)) →
      ∀ x, |density (planeFold g.fine W) (planeFold g.fine C)
        ((Periods.square g.fine g.fine).proj x) - planeDensity W C x| ≤
          H * Real.exp (-r * g.fine / L) := by
  obtain ⟨r, hr, h⟩ := CutPeriodizationErrors.proof t ht
  obtain ⟨H, hH, h⟩ := h L hL B hB
  let M := B * ∑' z : Lattice, Real.exp (-t * stepNorm z)
  have hM : 0 ≤ M := mul_nonneg hB.le (tsum_nonneg fun _ => Real.exp_nonneg _)
  refine ⟨(M+1)*H, r, by positivity, hr, ?_⟩
  intro g hg hgL W C hpW hpC hW hC x
  let δ := H * Real.exp (-r * g.fine / L)
  have hδ : 0 ≤ δ := by positivity
  obtain ⟨he, hsum⟩ := exp_steps_translate ht x
  have hw := (he.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) (hW x)
  have hm : (∑' y, |W x y|) ≤ M := by
    refine (hw.tsum_le_tsum (hW x) (he.mul_left B)).trans_eq ?_
    rw [tsum_mul_left, hsum]
  have hd := pairing_diagonal_error W C hpW x hw hm (fun y => by
    simpa [stepNorm] using hC y y) hδ (fun y => (h g hg hgL W C hpW hpC hW hC y).1)
  have hc := (h g hg hgL W C hpW hpC hW hC x).2.2
  dsimp only [density, planeDensity] at ⊢
  rw [show ∀ a b c d : ℝ, a/2-b-(c/2-d) = (a-c)/2-(b-d) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_assoc]
  change _ ≤ (M+1)*δ
  dsimp only at hd hc
  calc
    _ ≤ (M * (2*δ)) / 2 + δ := add_le_add (by gcongr) hc
    _ = _ := by ring

end

end SigmaModel.GradStripSigma
