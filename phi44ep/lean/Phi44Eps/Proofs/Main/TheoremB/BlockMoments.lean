module

public import Phi44Eps.Statements.S8.BlockSpin
public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S8.BlockSpin.Cover
import Phi44Eps.Proofs.S8.BlockSpin.Cumulant
import Phi44Eps.Proofs.S5.Infrared.Subcritical
import Phi44Eps.Proofs.S5.Infrared.BoxSum
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.Sources.Symmetric
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.Foundations.Pressure.Cubes

/-! Geometry of the block and its second and fourth moments (lines 2705–2714). -/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.TheoremB

open Present BlockSpin

variable {ε R : ℝ} {μ : Measure Field}

theorem siteSup_le_norm (x : Site) : siteSupNorm x ≤ siteNorm x := by
  rw [siteSupNorm, pi_norm_le_iff_of_nonneg (show 0 ≤ siteNorm x from norm_nonneg _)]
  intro i
  simpa only [Int.norm_eq_abs] using Infrared.abs_coord_le_siteNorm x i

theorem siteNorm_le_sup (x : Site) : siteNorm x ≤ 3 * siteSupNorm x := by
  refine (KernelBounds.siteNorm_le_sum x).trans ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ ‖x‖ fun i _ => ?_).trans_eq (by simp [siteSupNorm])
  simpa [Int.norm_eq_abs] using norm_le_pi_norm x i

theorem block_card_upper (hR : 1 ≤ R) : (#(supBall (R / 2)) : ℝ) ≤ 64 * R ^ 3 := by
  have h1 : (#(supBall (R / 2)) : ℝ) ≤ (2 * (⌈R / 2⌉₊ : ℝ) + 1) ^ 3 := by
    have h := card_le_card (filter_subset (fun x => siteSupNorm x ≤ R / 2) (box ⌈R / 2⌉₊))
    rw [Pressure.card_box] at h
    exact_mod_cast h
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ R / 2 by linarith)
  calc _ ≤ (2 * (⌈R / 2⌉₊ : ℝ) + 1) ^ 3 := h1
    _ ≤ (4 * R) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by ring

theorem inner_card_lower (hR : 4 ≤ R) : (R / 4) ^ 3 ≤ (#(supBall (R / 4)) : ℝ) := by
  let n := ⌊R / 4⌋₊
  have hn : (n : ℝ) ≤ R / 4 := Nat.floor_le (by linarith)
  have hn' := Nat.lt_floor_add_one (R / 4)
  have hsub : box n ⊆ supBall (R / 4) := by
    intro x hx
    rw [mem_supBall, siteSupNorm, pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R / 4)]
    intro i
    have hi := (Infrared.mem_box_iff.1 hx) i
    rw [Int.norm_eq_abs]
    have hi' : ((|x i| : ℤ) : ℝ) ≤ n := by exact_mod_cast hi
    rw [← Int.cast_abs]
    exact hi'.trans hn
  have hc : ((box n).card : ℝ) ≤ (supBall (R / 4)).card := by exact_mod_cast card_le_card hsub
  rw [Pressure.card_box, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hc
  refine (pow_le_pow_left₀ (by linarith) ?_ 3).trans hc
  change R / 4 < (n : ℝ) + 1 at hn'
  linarith

/-- The block variance is the sum of its pair correlations. -/
theorem block_variance_eq (hμ : HasExpMoments μ) :
    ∫ φ, blockSpin ε R φ ^ 2 ∂μ = (R ^ (-((3 + alphaExp ε) / 2))) ^ 2 * ∑ x ∈ supBall (R / 2), ∑ y ∈ supBall (R / 2), pairMoment μ x y := by
  have h := Infrared.integral_linear_sq hμ (supBall (R / 2)) (fun _ => R ^ (-((3 + alphaExp ε) / 2))) id
  simp only [id_eq] at h
  simp only [blockSpin, mul_sum] at h ⊢
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  exact sum_congr rfl fun y _ => by ring

/-- Equality of the negative fourth cumulant and the combination in Theorem B. -/
theorem blockQuartic_moments (hneg : μ.map (fun φ => -φ) = μ) :
    blockQuartic ε R μ = 3 * (∫ φ, blockSpin ε R φ ^ 2 ∂μ) ^ 2 - ∫ φ, blockSpin ε R φ ^ 4 ∂μ := by
  have hm : Measurable (blockSpin ε R) := by unfold blockSpin; fun_prop
  have hflip : (∫ φ, blockSpin ε R φ ∂μ) = 0 := by
    have h := integral_map (μ := μ) (by fun_prop : Measurable (fun φ : Field => -φ)).aemeasurable hm.aestronglyMeasurable
    rw [hneg] at h
    have he (φ : Field) : blockSpin ε R (-φ) = -blockSpin ε R φ := by simp [blockSpin, sum_neg_distrib]
    simp only [he, integral_neg] at h
    linarith
  let ν := μ.map (fun φ => fun _ : Unit => blockSpin ε R φ)
  have hm' : Measurable (fun φ => fun _ : Unit => blockSpin ε R φ) := Measurable.of_eval fun _ => hm
  have hmap (S : Finset (Fin 4)) : (∫ φ, ∏ _i ∈ S, φ () ∂ν) = ∫ φ, ∏ _i ∈ S, blockSpin ε R φ ∂μ :=
    integral_map hm'.aemeasurable (by fun_prop : Measurable (fun φ : Unit → ℝ => ∏ _i ∈ S, φ ())).aestronglyMeasurable
  have hmean : ∀ i : Fin 4, ∫ φ, φ ((fun _ : Fin 4 => ()) i) ∂ν = 0 := by
    intro i
    simpa only [prod_singleton, hflip] using hmap {i}
  have hc := TwoCurrents.signedCumulant_four ν (fun _ : Fin 4 => ()) hmean
  have h2 : (∫ φ, φ () * φ () ∂ν) = ∫ φ, blockSpin ε R φ ^ 2 ∂μ := by
    rw [integral_map hm'.aemeasurable (by fun_prop : Measurable (fun φ : Unit → ℝ => φ () * φ ())).aestronglyMeasurable]
    simp only [pow_two]
  rw [h2] at hc
  have h4 : (∫ φ, ∏ _i : Fin 4, φ () ∂ν) = ∫ φ, blockSpin ε R φ ^ 4 ∂μ := by rw [hmap (Finset.univ : Finset (Fin 4))]; simp
  rw [h4] at hc
  have he : signedCumulant ν (fun _ : Fin 4 => ()) = blockQuartic ε R μ := by
    rw [signedCumulant, blockQuartic, jointCumulant, jointCumulant]
    simp only [Fintype.card_fin, show 4 / 2 - 1 = 1 by decide, pow_one, neg_one_mul, hmap]
  rw [he] at hc
  linarith

private def spreadBlock {ι : Type} (i₀ : ι) : Pin i₀ × Site ≃ (ι → Site) where
  toFun p := fun i => p.1.1 i + p.2
  invFun y := (⟨fun i => y i - y i₀, sub_self _⟩, y i₀)
  left_inv p := by
    obtain ⟨⟨x, hx⟩, a⟩ := p
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · change x i + a - (x i₀ + a) = x i
      rw [hx, zero_add, add_sub_cancel_right]
    · change x i₀ + a = a
      rw [hx, zero_add]
  right_inv y := funext fun i => sub_add_cancel _ _

/-- The sum over all sites in the block as a sum over shapes and translations. -/
theorem pairing_univ_general {ι : Type} [Fintype ι] [DecidableEq ι] {w : (ι → Site) → ℝ}
    (hs : Shift w) (i₀ : ι) (Q : Finset Site) : pairing w Q univ i₀ = ∑ c : ι → Q, ENNReal.ofReal (w fun i => c i) := by
  set F : (ι → Site) → ℝ≥0∞ := fun y => ENNReal.ofReal (w y) * ∏ i, if y i ∈ Q then 1 else 0 with hF
  have h1 : pairing w Q univ i₀ = ∑' y, F y := by
    rw [← (spreadBlock i₀).tsum_eq, ENNReal.tsum_prod', pairing]
    refine tsum_congr fun x => ?_
    rw [cover, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    change _ = ENNReal.ofReal (w fun i => x.1 i + a) * _
    rw [hs]
    rfl
  have hinj : Function.Injective fun (c : ι → Q) i => (c i : Site) := fun c c' h => funext fun i => Subtype.ext (congrFun h i)
  have hsupp : Function.support F ⊆ Set.range fun (c : ι → Q) i => (c i : Site) := fun y hy => by
    have h2 : ∀ i, y i ∈ Q := by
      by_contra hn
      obtain ⟨i, hi⟩ := not_forall.1 hn
      have h0 : ∏ i, (if y i ∈ Q then (1 : ℝ≥0∞) else 0) = 0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
      exact hy (by simp only [hF, h0, mul_zero])
    exact ⟨fun i => ⟨y i, h2 i⟩, rfl⟩
  rw [h1, ← hinj.tsum_eq hsupp, tsum_fintype]
  exact sum_congr rfl fun c _ => by simp [hF]

/-- Every translation of a small shape to an inner site stays in the block. -/
theorem cover_lower {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → Site}
    (h : ∀ i, siteNorm (z i) ≤ R / 4) : ((supBall (R / 4)).card : ℝ≥0∞) ≤ cover (supBall (R / 2)) univ z := by
  calc _ = ∑ a ∈ supBall (R / 4), (1 : ℝ≥0∞) := by simp
    _ = ∑ a ∈ supBall (R / 4), ∏ i, (if z i + a ∈ supBall (R / 2) then (1 : ℝ≥0∞) else 0) := by
      refine sum_congr rfl fun a ha => ?_
      have h' (i : ι) : z i + a ∈ supBall (R / 2) := by
        rw [mem_supBall] at ha ⊢
        change ‖z i + a‖ ≤ R / 2
        have h1 : ‖z i‖ ≤ R / 4 := (siteSup_le_norm (z i)).trans (h i)
        have h2 : ‖a‖ ≤ R / 4 := ha
        exact (norm_add_le (z i) a).trans (by linarith)
      simp only [h', ite_true, prod_const_one]
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- A Markov bound on bad shapes and the count of allowed translations. -/
theorem pairing_lower {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) {w : (ι → Site) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hmass : ∑' z : Pin i₀, ENNReal.ofReal (w z.1) = ENNReal.ofReal M)
    (hbad : ∑' z : Pin i₀, (if ∀ i, siteNorm (z.1 i) ≤ R / 4 then 0 else ENNReal.ofReal (w z.1)) ≤ ENNReal.ofReal (M / 2)) :
    ENNReal.ofReal (M / 2) * #(supBall (R / 4)) ≤ pairing w (supBall (R / 2)) univ i₀ := by
  let good := fun z : Pin i₀ => if ∀ i, siteNorm (z.1 i) ≤ R / 4 then ENNReal.ofReal (w z.1) else 0
  let bad := fun z : Pin i₀ => if ∀ i, siteNorm (z.1 i) ≤ R / 4 then 0 else ENNReal.ofReal (w z.1)
  have hsplit : (∑' z, good z) + (∑' z, bad z) = ENNReal.ofReal M := by
    rw [← ENNReal.tsum_add, ← hmass]
    exact tsum_congr fun z => by by_cases h : ∀ i, siteNorm (z.1 i) ≤ R / 4 <;> simp [good, bad, h]
  have hgood : ENNReal.ofReal (M / 2) ≤ ∑' z, good z := by
    have h : ENNReal.ofReal (M / 2) + ENNReal.ofReal (M / 2) ≤ (∑' z, good z) + ENNReal.ofReal (M / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← hsplit]
      exact add_le_add_right hbad _
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h
  calc _ ≤ (∑' z, good z) * #(supBall (R / 4)) := mul_le_mul' hgood le_rfl
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun z => ?_
      by_cases h : ∀ i, siteNorm (z.1 i) ≤ R / 4
      · simp only [good, ite_eq_left h]
        exact mul_le_mul' le_rfl (cover_lower h)
      · simp [good, h]

end Phi44Eps.Proofs.TheoremB
