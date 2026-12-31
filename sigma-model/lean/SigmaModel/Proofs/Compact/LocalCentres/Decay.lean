module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Loc.Far.Anchored

/-!
# Exponential jets under retraction (P2:L1080)

The exponential weight is divided between the input labels and the fibre
sums. The resulting bounds are uniform in both periods.
-/

public section

open SigmaModel.Compact
open Set

namespace SigmaModel.CompactLocalCentres

theorem siteDist_triangle {R : ℕ} (x y z : Site R R) :
    siteDist x z ≤ siteDist x y + siteDist y z := by
  simpa only [SquareTorus.graphDist_eq] using
    ObsLoads.graphDist_triangle (Periods.square R R) x y z

theorem siteDist_le_diameter {R m : ℕ} (I : Fin m → Site R R)
    (i j : Fin m) : siteDist (I i) (I j) ≤ diameter I := by
  unfold diameter
  exact (le_ciSup (f := fun j => siteDist (I i) (I j))
    (Finite.bddAbove_range _) j).trans
    (le_ciSup (f := fun i => ⨆ j, siteDist (I i) (I j)) (Finite.bddAbove_range _) i)

theorem diameter_cons_le_twice_sum {R m : ℕ} (o : Site R R)
    (I : Fin m → Site R R) :
    diameter (Fin.cons o I) ≤ 2 * ∑ j, siteDist o (I j) := by
  have h (i : Fin (m + 1)) :
      siteDist o ((Fin.cons o I : Fin (m + 1) → Site R R) i) ≤ ∑ j, siteDist o (I j) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [siteDist]
    · simpa using Finset.single_le_sum (f := fun j => siteDist o (I j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold diameter
  refine ciSup_le fun i => ciSup_le fun j => ?_
  refine (siteDist_triangle _ o _).trans ?_
  rw [SquareTorus.siteDist_comm ((Fin.cons o I : Fin (m + 1) → Site R R) i) o, two_mul]
  exact add_le_add (h i) (h j)

theorem sum_dist_le_card_diameter {R m : ℕ} (o : Site R R)
    (I : Fin m → Site R R) :
    ∑ j, siteDist o (I j) ≤ m * diameter (Fin.cons o I) := by
  calc
    _ ≤ ∑ _j : Fin m, diameter (Fin.cons o I) := by
      apply Finset.sum_le_sum
      intro j _
      exact siteDist_le_diameter (Fin.cons o I) 0 j.succ
    _ = _ := by simp

theorem exp_siteDist_sum {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ R : ℕ, ∀ [NeZero R], ∀ o : Site R R,
      ∑ y, Real.exp (-a * siteDist o y) ≤ B := by
  obtain ⟨C, hC, h⟩ := LocFar.exponentialSum
  refine ⟨1 + C * Real.exp a * (1 / a) ^ 4, ?_, ?_⟩
  · linarith [show 0 ≤ C * Real.exp a * (1 / a) ^ 4 by positivity]
  intro R _ o
  have hbound := h (Periods.square R R) (m := 1) (a := a) (by norm_num) ha o
  simp only [SquareTorus.graphDist_eq, div_one] at hbound
  linarith

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- A retraction need only contract distances to the central sites to preserve
diameter-weighted jets at a smaller exponential rate. -/
theorem jet_pullback_decay {ρ : ℝ} (hρ : 0 < ρ) {r : ℕ} (hr : 0 < r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (R R' n : ℕ) [NeZero R] [NeZero R']
      (o : Site R R) (o' : Site R' R') (f : Site R' R' → Site R R),
      (∀ y, siteDist o (f y) ≤ siteDist o' y) →
      ∀ (U : Config (Site R' R') n → Amb n)
        (D : Set (Config (Site R' R') n)), IsOpen D →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D) →
      ∀ (q : Config (Site R R) n), q ∘ f ∈ D →
      ∀ (C : ℝ), 0 ≤ C →
      (∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (J : Fin m → Site R' R')
        (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
        ‖jet U (q ∘ f) J v‖ ≤ C * Real.exp (-ρ * diameter (Fin.cons o' J))) →
      ∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (I : Fin m → Site R R)
        (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
        ‖jet (fun q : Config (Site R R) n => U (q ∘ f)) q I v‖ ≤
          C * B ^ r * Real.exp (-(ρ / (4 * r)) * diameter (Fin.cons o I)) := by
  let a : ℝ := ρ / (2 * r)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨B, hB, hsum⟩ := exp_siteDist_sum ha
  refine ⟨B, hB, ?_⟩
  intro R R' n _ _ o o' f hf U D hD hU q hq C hC hjet m hm hmr I v hv
  let W (y : Site R' R') := Real.exp (-(2 * a) * siteDist o' y)
  have hprod (J : Fin m → Site R' R') (_ : ∀ j, f (J j) = I j) :
      ‖jet U (q ∘ f) J v‖ ≤ C * ∏ j, W (J j) := by
    refine (hjet m hm hmr J v hv).trans (mul_le_mul_of_nonneg_left ?_ hC)
    simp only [W, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    have hs := sum_dist_le_card_diameter o' J
    have hs' : ∑ j, (siteDist o' (J j) : ℝ) ≤ (r : ℝ) * diameter (Fin.cons o' J) := by
      exact_mod_cast hs.trans (Nat.mul_le_mul_right _ hmr)
    have hmul := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2 * a by positivity)
    have har : 2 * a * r = ρ := by dsimp [a]; field_simp
    rw [← mul_assoc (2 * a) (r : ℝ), har] at hmul
    linarith
  refine (jet_pullback_product f U D hD hU q hq I v C W hprod).trans ?_
  have hrow (j : Fin m) :
      ∑ y ∈ Finset.univ.filter (fun y => f y = I j), W y ≤
        B * Real.exp (-a * siteDist o (I j)) := by
    calc
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y => f y = I j),
          Real.exp (-a * siteDist o (I j)) * Real.exp (-a * siteDist o' y) := by
        apply Finset.sum_le_sum
        intro y hy
        dsimp [W]
        rw [← Real.exp_add, Real.exp_le_exp]
        have hle := hf y
        rw [(Finset.mem_filter.mp hy).2] at hle
        have : (siteDist o (I j) : ℝ) ≤ siteDist o' y := by exact_mod_cast hle
        nlinarith
      _ ≤ ∑ y, Real.exp (-a * siteDist o (I j)) * Real.exp (-a * siteDist o' y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hsum R' o') (by positivity)
  calc
    _ ≤ C * ∏ j, B * Real.exp (-a * siteDist o (I j)) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
          (fun j _ => hrow j)) hC
    _ = C * B ^ m * Real.exp (-a * ∑ j, (siteDist o (I j) : ℝ)) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      simp [mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hmr) hC
      · rw [Real.exp_le_exp]
        have hd : (diameter (Fin.cons o I) : ℝ) ≤ 2 * ∑ j, (siteDist o (I j) : ℝ) := by
          exact_mod_cast diameter_cons_le_twice_sum o I
        have he : ρ / (4 * r) = a / 2 := by dsimp [a]; ring
        rw [he]
        nlinarith
      · positivity
      · positivity

end SigmaModel.CompactLocalCentres

