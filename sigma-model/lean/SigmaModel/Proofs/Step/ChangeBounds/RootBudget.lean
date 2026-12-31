module

public import SigmaModel.Proofs.Step.ChangeBounds.RootBounds
public import SigmaModel.Proofs.Step.ChangeBounds.RootLoad
public import SigmaModel.Proofs.Step.ChangeBounds.Values
public import SigmaModel.Proofs.Count.TransferCover.AnchorWeight
public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph

/-! Absolute loaded bounds for the transferred kinetic coefficients, L2073–L2079. -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem weight_nonneg (e : EdgeOf Lattice) (Y : Lattice) :
    0 ≤ coarseEndWeight Periods.plane e Y := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

/-- Two root rows and the finite weight assigning a bond to an anchor. -/
theorem root_row_product {q : EdgeOf Lattice → EdgeOf Lattice → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ e f, 0 ≤ q e f)
    (hr : ∀ e (S : Finset (EdgeOf Lattice)), ∑ f ∈ S, q e f ≤ B)
    (Y : Lattice) (S : Finset (EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)) :
    ∑ l ∈ S, coarseEndWeight Periods.plane l.1 Y * q l.1 l.2.1 * q l.1 l.2.2 ≤ 4 * B ^ 2 := by
  let A := S.image Prod.fst
  let F := S.image (fun l => l.2.1)
  let H := S.image (fun l => l.2.2)
  have hsub : S ⊆ A ×ˢ (F ×ˢ H) := fun l hl =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hl,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩⟩
  have hA := (coarseEndWeight_row_bound Periods.plane Y).1.sum_le_tsum A
    (fun e _ => weight_nonneg e Y)
  have hA' := hA.trans (coarseEndWeight_row_bound Periods.plane Y).2
  calc
    _ ≤ ∑ l ∈ A ×ˢ (F ×ˢ H), coarseEndWeight Periods.plane l.1 Y *
        q l.1 l.2.1 * q l.1 l.2.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ =>
        mul_nonneg (mul_nonneg (weight_nonneg _ _) (hq _ _)) (hq _ _))
    _ = ∑ e ∈ A, coarseEndWeight Periods.plane e Y *
        (∑ f ∈ F, q e f) * (∑ h ∈ H, q e h) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ e ∈ A, coarseEndWeight Periods.plane e Y * B ^ 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hr e F) (hr e H) (Finset.sum_nonneg fun f _ => hq _ _) hB)
        (weight_nonneg _ _)
    _ = (∑ e ∈ A, coarseEndWeight Periods.plane e Y) * B ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA' (sq_nonneg _)

private theorem root_majorant (R : Restoration 𝕜 n) {t C c : ℝ}
    (ht : 0 ≤ t) (hR : 0 < R.geom.rStar) (hu : 0 ≤ R.u)
    (hc : 2 / R.geom.rStar + t * C / R.M ≤ c) (Y : Lattice)
    (hload : ∀ l, coarseEndWeight Periods.plane l.1 Y ≠ 0 →
      (Periods.plane.load R.M (energyKey R Y l) : ℝ) ≤
        C * (1 + (euclNorm (l.1.1-l.2.1.1) + euclNorm (l.1.1-l.2.2.1)) / R.M))
    (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) (V : Config Lattice n) :
    let q := fun e f => Real.exp (c * euclNorm (e.1-f.1)) * edgeAbs R e f
    Real.exp (t * Periods.plane.load R.M (energyKey R Y l)) * ‖rootChange R Y l V‖ ≤
      Real.exp (2 / R.geom.rStar + t * C) * R.u *
        (coarseEndWeight Periods.plane l.1 Y * q l.1 l.2.1 * q l.1 l.2.2) := by
  dsimp only
  by_cases he : coarseEndWeight Periods.plane l.1 Y = 0
  · have hz := rootChange_bound R hR hu Y l V
    rw [he, zero_mul, zero_mul, zero_mul] at hz
    simp [he, norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))]
  · have ha := hload l he
    let d := euclNorm (l.1.1-l.2.1.1)
    let d' := euclNorm (l.1.1-l.2.2.1)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hd' : 0 ≤ d' := Real.sqrt_nonneg _
    have hprice : t * Periods.plane.load R.M (energyKey R Y l) +
        2 / R.geom.rStar * (d + 1) ≤
        2 / R.geom.rStar + t * C + c * d + c * d' := by
      have h1 := mul_le_mul_of_nonneg_left ha ht
      change t * _ ≤ t * (C * (1 + (d+d') / R.M)) at h1
      have h2 := mul_le_mul_of_nonneg_right hc hd
      have hc' : t * C / R.M ≤ c := by linarith [show 0 ≤ 2/R.geom.rStar by positivity]
      have h3 := mul_le_mul_of_nonneg_right hc' hd'
      ring_nf at h1 h2 h3 ⊢
      linarith
    calc
      _ ≤ Real.exp (t * Periods.plane.load R.M (energyKey R Y l)) *
          (coarseEndWeight Periods.plane l.1 Y * edgeAbs R l.1 l.2.1 *
            edgeAbs R l.1 l.2.2 * (R.u * Real.exp (2 / R.geom.rStar * (d + 1)))) :=
        mul_le_mul_of_nonneg_left (rootChange_bound R hR hu Y l V) (Real.exp_nonneg _)
      _ = (R.u * (coarseEndWeight Periods.plane l.1 Y * edgeAbs R l.1 l.2.1 *
          edgeAbs R l.1 l.2.2)) *
          Real.exp (t * Periods.plane.load R.M (energyKey R Y l) +
          2 / R.geom.rStar * (d + 1)) := by rw [Real.exp_add]; ring
      _ ≤ _ * Real.exp (2 / R.geom.rStar + t * C + c * d + c * d') :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hprice)
          (mul_nonneg hu (mul_nonneg (mul_nonneg (weight_nonneg _ _) (edgeAbs_nonneg R _ _))
            (edgeAbs_nonneg R _ _)))
      _ = _ := by simp only [Real.exp_add, d, d']; ring

/-- The clipped single-bond terms, housed at the ball key, cost order u. -/
private theorem surrogate_change_le (R : Restoration 𝕜 n) (Y : Lattice) (V : Config Lattice n)
    (hc : 0 ≤ R.geom.c₀) (hd : 0 ≤ R.geom.dStar) (hu : 0 ≤ R.u) (hu' : R.u ≤ 1) :
    ‖∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
      (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
        Periods.plane.short R.u (R.star Y) V *
          (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))‖ ≤
      4 * (R.geom.c₀ + 2 * R.geom.dStar) * R.u := by
  have hp : 0 ≤ (R.geom.c₀ + 2 * R.geom.dStar) * R.u := by positivity
  have hterm (e : EdgeOf Lattice) (he : e ∈ R.star Y) :
      ‖surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
        Periods.plane.short R.u (R.star Y) V *
          (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2)‖ ≤
        (R.geom.c₀ + 2 * R.geom.dStar) * R.u := by
    by_cases hS : Periods.plane.Short R.u (R.star Y) V
    · simp [Periods.short, hS, surrogate, hS e he, hp]
    · simp only [Periods.short, ite_eq_right hS, zero_mul, sub_zero, Real.norm_eq_abs]
      have h0 := norm_nonneg (Periods.plane.diff V e)
      have h2 := EnergyLowerAt.chord_le_two Periods.plane V e
      unfold surrogate
      split
      · rename_i h
        rw [abs_of_nonneg (by positivity)]
        have hsq := pow_le_pow_left₀ h0 h 2
        nlinarith [mul_nonneg hc (show 0 ≤ R.u - R.u ^ 2 by nlinarith),
          mul_nonneg hc (show 0 ≤ R.u ^ 2 - ‖Periods.plane.diff V e‖ ^ 2 by linarith),
          mul_nonneg hd hu]
      · rw [abs_of_nonneg (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hd hu)
          (show 0 ≤ 2 - ‖Periods.plane.diff V e‖ by linarith), mul_nonneg hc hu]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
        ((R.geom.c₀ + 2 * R.geom.dStar) * R.u) := by
      apply Finset.sum_le_sum
      intro e he
      rw [norm_mul, Real.norm_of_nonneg (weight_nonneg e Y)]
      exact mul_le_mul_of_nonneg_left (hterm e he) (weight_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have hb := (coarseEndWeight_row_bound Periods.plane Y).1.sum_le_tsum (R.star Y)
        (fun e _ => weight_nonneg e Y)
      have h := mul_le_mul_of_nonneg_right
        (hb.trans (coarseEndWeight_row_bound Periods.plane Y).2) hp
      convert h using 1; ring

/-- The plane kinetic mask changes have an absolute anchor budget of order u. -/
noncomputable def kineticChanges (R : Restoration 𝕜 n) {t C c B : ℝ}
    (ht : 0 ≤ t) (hR : 0 < R.geom.rStar) (hu : 0 ≤ R.u) (hu' : R.u ≤ 1)
    (hgap : 2 / R.geom.rStar + t * C / R.M ≤ c)
    (hB : 0 ≤ B) (hc : 0 ≤ R.geom.c₀) (hd : 0 ≤ R.geom.dStar)
    (hload : ∀ Y l, coarseEndWeight Periods.plane l.1 Y ≠ 0 →
      (Periods.plane.load R.M (energyKey R Y l) : ℝ) ≤
        C * (1 + (euclNorm (l.1.1-l.2.1.1) + euclNorm (l.1.1-l.2.2.1)) / R.M))
    (hrow : ∀ e (S : Finset (EdgeOf Lattice)),
      ∑ f ∈ S, Real.exp (c * euclNorm (e.1-f.1)) * edgeAbs R e f ≤ B) :
    Changes R.energyChange Periods.plane R.M t
      (Real.exp (2 * t) * (4 * (R.geom.c₀ + 2 * R.geom.dStar) * R.u) +
        Real.exp (2 / R.geom.rStar + t * C) * R.u * (4 * B^2)) := by
  let I := EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice
  let q (e f : EdgeOf Lattice) := Real.exp (c * euclNorm (e.1-f.1)) * edgeAbs R e f
  let w (P : Finset Lattice) := Real.exp (t * Periods.plane.load R.M P)
  let J := Real.exp (2 / R.geom.rStar + t * C) * R.u
  let A := 4 * (R.geom.c₀ + 2 * R.geom.dStar) * R.u
  let a (Y : Lattice) (l : I) := J *
    (coarseEndWeight Periods.plane l.1 Y * q l.1 l.2.1 * q l.1 l.2.2) /
      w (energyKey R Y l)
  have hq (e f : EdgeOf Lattice) : 0 ≤ q e f :=
    mul_nonneg (Real.exp_nonneg _) (edgeAbs_nonneg R _ _)
  have ha (Y : Lattice) (l : I) : 0 ≤ a Y l := by
    dsimp [a, J, w]
    exact div_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (weight_nonneg _ _) (hq _ _)) (hq _ _))) (Real.exp_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw (P : Finset Lattice) : 1 ≤ w P := Real.one_le_exp (by positivity)
  have hb (Y : Lattice) (S : Finset I) :
      ∑ l ∈ S, w (energyKey R Y l) * a Y l ≤ J * (4 * B^2) := by
    have hcancel (l : I) : w (energyKey R Y l) * a Y l =
        J * (coarseEndWeight Periods.plane l.1 Y * q l.1 l.2.1 * q l.1 l.2.2) := by
      dsimp only [a]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (hw _)))]
    simp only [hcancel, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (root_row_product hB hq hrow Y S) (by dsimp [J]; positivity)
  have hgroup (Y : Lattice) := group_budget (energyKey R Y) (a Y) w (J * (4 * B^2))
    (ha Y) hw (hb Y)
  let b (Y : Lattice) (P : Finset Lattice) :=
    (if P = Periods.plane.ball R.M Y then A else 0) +
      ∑' l : {l : I // energyKey R Y l = P}, a Y l.1
  refine ⟨b, fun Y P => add_nonneg (by split <;> positivity) (tsum_nonneg fun l => ha _ _), ?_, ?_⟩
  · intro Y P V
    have hroot (l : I) : ‖rootChange R Y l V‖ ≤ a Y l := by
      apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one (hw _))).mpr
      rw [mul_comm]
      exact root_majorant R ht hR hu hgap Y (hload Y) l V
    have hs := (hgroup Y).1.of_nonneg_of_le (fun _ => norm_nonneg _) hroot
    have he : (∑' l : I, if energyKey R Y l = P then rootChange R Y l V else 0) =
        ∑' l : {l : I // energyKey R Y l = P}, rootChange R Y l.1 V := by
      calc
        _ = ∑' l : I, Set.indicator {l | energyKey R Y l = P} (fun l => rootChange R Y l V) l := by
          apply tsum_congr
          intro l
          by_cases hl : energyKey R Y l = P <;> simp [Set.indicator, hl]
        _ = _ := (tsum_subtype (s := {l : I | energyKey R Y l = P})
          (fun l => rootChange R Y l V)).symm
    let z := ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
      (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
        Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))
    change ‖(( (if P = Periods.plane.ball R.M Y then z else 0) +
        (∑' l : I, if energyKey R Y l = P then rootChange R Y l V else 0) : ℝ) : 𝕜)‖ ≤ _
    rw [RCLike.norm_ofReal, ← Real.norm_eq_abs, he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : P = Periods.plane.ball R.M Y
      · simpa only [ite_eq_left h] using surrogate_change_le R Y V hc hd hu hu'
      · simp [h]
    · exact (norm_tsum_le_tsum_norm (hs.subtype _)).trans
        ((hs.subtype _).tsum_le_tsum (fun l => hroot l.1) ((hgroup Y).1.subtype _))
  · intro Y S
    change ∑ P ∈ S, w P * b Y P ≤ _
    simp only [b, mul_add, Finset.sum_add_distrib]
    apply add_le_add _ ((hgroup Y).2 S)
    by_cases h : Periods.plane.ball R.M Y ∈ S
    · rw [Finset.sum_eq_single (Periods.plane.ball R.M Y)]
      · simp only [ite_true]
        calc
          _ ≤ Real.exp (2*t) * A := by
            apply mul_le_mul_of_nonneg_right _ hA
            apply Real.exp_le_exp.mpr
            exact (mul_le_mul_of_nonneg_left
              (by exact_mod_cast Tools.ball_load_le_two Periods.plane R.M Y) ht).trans_eq
              (mul_comm _ _)
          _ = _ := by dsimp [A]; ring
      · intro P _ hne
        simp [hne]
      · exact fun hn => (hn h).elim
    · rw [Finset.sum_eq_zero (fun P hp => by
        have hn : P ≠ Periods.plane.ball R.M Y := fun he => h (he ▸ hp)
        simp [hn])]
      positivity

end SigmaModel.ChangeBudget


