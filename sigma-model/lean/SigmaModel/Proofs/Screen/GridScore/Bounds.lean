module

public import SigmaModel.Proofs.Screen.GridScore.Energy
public import SigmaModel.Proofs.Screen.GridScore.Retained
public import SigmaModel.Proofs.Screen.GridScore.Geometry
public import SigmaModel.Proofs.Screen.HoleLabel.Scales
public import SigmaModel.Proofs.Cluster.Geometry.Speed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Combining the retained-level estimates for ScreenGridProjectedScore, L6102–L6113.
The top radius is L^(J + k/2); all lower levels use the strip card bound.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenGridScore

open Bg FormCalc ScreenHoleLabelEnergy

variable {n t w : ℕ}

theorem slow_card (S : ℕ) (hS : 0 < S) (ht : S ∣ t) (hw : S ∣ w)
    (a o : Site t w) {h ε : ℝ} (hh : 1 ≤ h) (hε : 0 < ε) :
    let X := square a (10 * S)
    let E := screenGrid o S X
    (screenSlowSites X (screenSpeed h ε (1 / 100) E)).card ≤ 40200 * S := by
  intro X E
  have hd := grid_strip_card hS ht hw a o 100
    (screenSlowSites X (screenSpeed h ε (1 / 100) E))
    (fun x hx => (Finset.mem_filter.mp hx).1)
  refine (hd ?_).trans_eq (by ring)
  intro x hx
  have hs := (Finset.mem_filter.mp hx).2
  change screenSpeed h ε (1 / 100) E x < 1 at hs
  unfold screenSpeed at hs
  split at hs
  next hE =>
    have he : {d : ℕ | ∃ z ∈ E, d = siteDist x z}.Nonempty := by
      obtain ⟨z, hz⟩ := hE
      exact ⟨_, z, hz, rfl⟩
    obtain ⟨z, hz, hz'⟩ := Nat.sInf_mem he
    rw [hz', min_lt_iff] at hs
    refine ⟨z, (Finset.mem_filter.mp hz).2, ?_⟩
    have hdist : (siteDist x z : ℝ) ≤ 100 := by
      rcases hs with hl | hl <;> linarith
    exact_mod_cast hdist
  next => linarith

theorem square_card_le (a : Site t w) (S : ℕ) : (square a S).card ≤ S ^ 2 := by
  unfold square
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_product, pow_two]

theorem retained_card {L j S : ℕ} (hS : 0 < S) (ht : S ∣ t) (hw : S ∣ w)
    (a o : Site t w) (D : Finset (Site t w)) (hDX : D ⊆ square a (10 * S))
    (hL : 2 ≤ L)
    (hnear : ∀ x ∈ D, ∃ y ∈ screenGrid o S (square a (10 * S)),
      (siteDist x y : ℝ) ≤ (4 * L : ℝ) / (1 / 100) * (L ^ j : ℕ)) :
    (D.card : ℝ) ≤ (200 * (800 * (L : ℝ) + 1)) * S * (L : ℝ) ^ j := by
  have h := grid_strip_card hS ht hw a o (400 * L * L ^ j) D hDX fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    refine ⟨y, (Finset.mem_filter.mp hy).2, ?_⟩
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast at hxy ⊢
    norm_num at hxy ⊢
    nlinarith only [hxy]
  have h' : (D.card : ℝ) ≤ 200 * (S : ℝ) * (2 * (400 * (L : ℝ) * (L : ℝ) ^ j) + 1) := by
    exact_mod_cast h
  have hp : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  refine h'.trans ?_
  nlinarith [mul_nonneg (show 0 ≤ (S : ℝ) by positivity) (sub_nonneg.mpr hp)]

theorem slow_energy (hn : 3 ≤ n) {β : ℝ} (hβ : 1 ≤ β)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsmall : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (β : ℝ)
      (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
      (s : ι → ℝ), IsScoreData β c g K P (fun _ => 0) s →
      (∀ x, ∑ y, c x y ≤ 4 ∧ ‖g x‖ ≤ 4) →
      (∀ x y, c x y ≠ 0 → |s x - s y| ≤ 1 / 100) →
      (∀ x ∈ P, s x < 1 ∧ ∀ y ∈ P, s y = s x) →
      ∀ a ∈ planes n, let D := Finset.univ.filter fun x => s x < 1
      let ν := scoreLaw β c g K
      let V := screenRotation ν β s D (planeGen a.1 a.2)
      (∑ x, (s x * (1 + s x)) ^ 2 * labelCost (fun y => s y / √β) V x) ≤
        Cs * β * D.card * (ν Set.univ).toReal)
    (X : Finset (Site t w)) (s : Site t w → ℝ) (hs : ∀ x, 0 < s x)
    (hlip : ∀ x y, siteDist x y ≤ 1 → |s x - s y| ≤ 1 / 100)
    (A : Fin n × Fin n) (hA : A ∈ planes n) (η : Config (Site t w) n) :
    let ν := screenWeightedLaw β X η (fun _ => 1)
    let V := screenRotation ν β (fun x : X => s x)
      (source X (screenSlowSites X s)) (planeGen A.1 A.2)
    screenLabelEnergy β (fun x : X => s x) V Finset.univ ≤
      Cs * β * (screenSlowSites X s).card := by
  classical
  intro ν V
  obtain ⟨d, hd⟩ := weightedLaw_scoreLaw (β := β) (by omega : 0 < n) X η
    (fun _ => 1) (fun _ => 0) continuous_const (by simp)
  have hdata := box_score_data (by linarith : 0 < β) X ∅ η s hs
    (fun _ => 0) contDiff_const (fun _ _ _ => rfl) (fun _ _ => rfl) d
  have h := hsmall X β _ _ _ _ _ hdata
    (fun x => ⟨Tools.bondCount_row_le_four Subtype.val Subtype.val_injective x,
      Tools.exteriorField_norm_le_four X η x⟩)
    (fun x y hxy => hlip x y (bond_dist hxy)) (by simp) A hA
  let U := source X (screenSlowSites X s)
  have hU : U = Finset.univ.filter (fun x : X => s x < 1) := by
    ext x
    simp [U, source_mem, screenSlowSites, x.property]
  let N := scoreLaw β (bondCount (Subtype.val : X → Site t w)) (exteriorField X η)
    (fun _ => d + 0)
  have hn' : (N Set.univ).toReal = 1 := by
    unfold N
    rw [← hd, weighted_one]
    let := isProbabilityMeasure_condLaw (by omega : 0 < n) β X η
    simp
  have h' : ∑ x : X, (s x * (1 + s x)) ^ 2 *
      labelCost (fun y : X => s y / √β) (screenRotation N β (fun x : X => s x)
        U (planeGen A.1 A.2)) x ≤ Cs * β * U.card := by
    rw [hU]
    simpa only [N, hn', mul_one] using h
  have hcard : U.card ≤ (screenSlowSites X s).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun x hx => (source_mem X _ x).mp hx)
      Subtype.val_injective.injOn
  have he : screenLabelEnergy β (fun x : X => s x) V Finset.univ =
      screenLabelEnergy β (fun x : X => s x)
        (screenRotation N β (fun x : X => s x) U (planeGen A.1 A.2)) Finset.univ :=
    congrArg (fun μ => screenLabelEnergy β (fun x : X => s x)
      (screenRotation μ β (fun x : X => s x) U (planeGen A.1 A.2)) Finset.univ) hd
  rw [he]
  refine (Finset.sum_le_sum (fun x _ => ?_)).trans
    (h'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)))
  apply mul_le_mul_of_nonneg_right _ (label_nonneg _ _ _)
  exact pow_le_pow_left₀ (hs x).le (by nlinarith [hs x]) 2

theorem log_mono_entry {L J p : ℕ} (hL : 2 ≤ L) (hJp : J ≤ p) (i : ℕ) :
    screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) ≤ screenLog (L ^ p : ℕ) ((L : ℝ) ^ i) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  unfold screenLog
  apply add_le_add_right
  apply max_le_max_left
  apply Real.log_le_log (by positivity)
  push_cast
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hL' hJp) (by positivity)

end SigmaModel.ScreenGridScore
