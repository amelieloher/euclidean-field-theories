module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Jets
public import SigmaModel.Proofs.Ends.ObservedReplacement.Rule
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSitewise

/-!
# Uniform bounds of the rule of `CompactObservedReplacement` (P2:L1710, L1722)

The bounds of the maps and of the density depend on the bump, the block length `L`, the bounds of
the weight and the largest radius of the square, not on the grid.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservedReplacement

noncomputable section

variable {g : Grid} {φ : ℝ → ℝ}

/-- Jets of the maps of the rule and of their inverses, uniformly in the grid and the mark. -/
theorem exists_jet_stateMap (K m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ), (∀ Y : g.Y, Nonempty (BlockParam g φ Y K)) →
      ∀ (a : g.X → G) (b : g.Y → G),
      smoothBound (fun r x => (stateMap (jointRot φ a b) r x : E)) m C ∧
      smoothBound (fun r x => (stateMap (jointRot φ a b).symm r x : E)) m C := by
  obtain ⟨C1, h1, k1⟩ := exists_jet_fine m
  obtain ⟨C2, h2, k2⟩ := exists_jet_map K m
  obtain ⟨C3, h3, k3⟩ := exists_jet_inv K m
  refine ⟨C1 + C2 + C3, by positivity, fun g φ hP a b => ⟨?_, ?_⟩⟩
  · refine smoothBound_pi (by positivity) fun z => ?_
    rcases z with x | Y
    · exact smoothBound_of_le (k1 (g.X ⊕ g.Y) (.inl x) (a x)) (by linarith)
    · exact smoothBound_of_le (k2 g φ Y (hP Y) a b) (by linarith)
  · refine smoothBound_pi (by positivity) fun z => ?_
    rcases z with x | Y
    · exact smoothBound_of_le (k1 (g.X ⊕ g.Y) (.inl x) (a x)⁻¹) (by linarith)
    · exact smoothBound_of_le (k3 g φ Y (hP Y) a b) (by linarith)

/-- Jets of the density, uniformly in the grid and the mark. -/
theorem exists_jet_failFn (Bw : ℕ → ℝ) (K N m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ), (∀ Y : g.Y, Nonempty (BlockParam g φ Y K)) →
      ∀ (y : g.X) (r : ℕ), (obsSet g y r).card ≤ N →
      ∀ (w : Config (g.X ⊕ g.X) 3 → ℝ), (∀ k, smoothBound w k (Bw k)) →
      ∀ mark : Mark g y r,
      smoothBound (fun q => failFn φ w (splitState q, mark)) m C := by
  obtain ⟨C, hC, h⟩ := exists_jet_weight K m
  let W : ℝ := max (Bw m) 1
  let M : ℝ := max C 1
  have hW : 0 ≤ W := zero_le_one.trans (le_max_right _ _)
  have hM : 1 ≤ M := le_max_right _ _
  have hM2 : 1 ≤ 2 ^ m * M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hM
  have hM0 : 0 ≤ 2 ^ m * M := zero_le_one.trans hM2
  refine ⟨2 ^ m * W * (2 ^ m * M) ^ N, mul_nonneg (mul_nonneg (by positivity) hW)
    (pow_nonneg hM0 _), fun g φ hP y r hN w hw mark => ?_⟩
  have h1 : smoothBound (fun q : Config (g.X ⊕ g.Y) 3 =>
      w (joinState ((splitState q).1, fineRot (extA mark) (splitState q).1))) m W :=
    smoothBound_of_le (smoothBound_rot (hw m) (extA mark)) (le_max_left _ _)
  have h2 := smoothBound_prod (Finset.univ : Finset (obsSet g y r))
    (f := fun (Y : obsSet g y r) (q : Config (g.X ⊕ g.Y) 3) =>
      phi (g.mean φ (splitState q).1 Y.val)
        (g.mean φ (fineRot (extA mark) (splitState q).1) Y.val) (mark.2 Y))
    (m := m) hM fun Y _ => smoothBound_of_le (h g φ Y.val (hP _) (extA mark) (mark.2 Y))
      (le_max_left _ _)
  have h3 := smoothBound_mul h1 h2 hW (pow_nonneg hM0 _)
  refine smoothBound_of_le h3 (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hW))
  refine pow_le_pow_right₀ hM2 ?_
  rw [Finset.card_univ, Fintype.card_coe]
  exact hN

/-- The density is bounded. -/
theorem failFn_le {y : g.X} {r N : ℕ} (hN : (obsSet g y r).card ≤ N)
    {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (z : (Config g.X 3 × Config g.Y 3) × Mark g y r) : failFn φ w z ≤ bumpMass⁻¹ ^ N := by
  have h1 : (1 : ℝ) ≤ bumpMass⁻¹ := (one_le_inv₀ bumpMass_pos).mpr bumpMass_le_one
  have h2 : ∏ Y : obsSet g y r,
      obsWeightAt φ z.1.1 (fineRot (extA z.2) z.1.1) Y.val (z.2.2 Y) ≤ bumpMass⁻¹ ^ N := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ => bumpMass⁻¹)
      (fun _ _ => phi_nonneg _ _ _) fun _ _ => phi_le _ _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    exact pow_le_pow_right₀ h1 hN
  refine le_trans (mul_le_of_le_one_left ?_ (hw _).2) h2
  exact Finset.prod_nonneg fun _ _ => phi_nonneg _ _ _

/-- The bounds of the rules of all squares on all grids with blocks of length `L`. -/
theorem exists_rule_bounds (Bw : ℕ → ℝ) (kf L : ℕ) (hL : 10 ≤ L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid), g.Legal → g.L = L → ∀ (φ : ℝ → ℝ), IsBump φ →
      ∀ (y : g.X) (r : ℕ), r ≤ kf → ∀ (D : ℕ) (w : Config (g.X ⊕ g.X) 3 → ℝ),
      SquareWeight w y r D Bw →
      (rule φ y r D w).SmoothMaps B ∧ (rule φ y r D w).WeightBounds 1 B := by
  let K : ℕ := (L + 1) ^ 2
  let N : ℕ := (2 * kf + 1) ^ 2
  obtain ⟨Cm, -, hm⟩ := exists_jet_stateMap K 10
  obtain ⟨Cf, -, hf⟩ := exists_jet_failFn Bw K N 9
  let B : ℝ := max (max 1 Cm) (max (bumpMass⁻¹ ^ N) Cf)
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBm : Cm ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hBN : bumpMass⁻¹ ^ N ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBf : Cf ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨B, hB1, fun g hg hgL φ hφ y r hr D w hw => ?_⟩
  have hP : ∀ Y : g.Y, Nonempty (BlockParam g φ Y K) := fun Y =>
    nonempty_blockParam hg (by omega) hφ Y (by rw [hgL])
  have hN : (obsSet g y r).card ≤ N :=
    obsSet_card.trans (Nat.pow_le_pow_left (by omega) 2)
  have hinv : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
  refine ⟨⟨fun mark => ?_, fun m => ?_⟩, ?_, fun s mark => ?_, fun mark => ?_, fun k => ?_⟩
  · have h := hm g φ hP (extA (g := g) (y := y) (r := r) mark) (extB mark)
    refine ⟨smoothBound_of_le h.1 hBm, smoothBound_of_le h.2 hBm, fun q => ?_⟩
    have h1 : areaJac (stateMap ((rule φ y r D w).map mark)) q = 1 :=
      areaJac_jointRot _ _ q
    have h2 : areaJac (stateMap ((rule φ y r D w).map mark).symm) q = 1 :=
      areaJac_jointRot_symm _ _ q
    rw [h1, h2]
    exact ⟨hinv, hB1, hinv, hB1⟩
  · obtain ⟨C, -, h⟩ := exists_jet_stateMap K m
    exact ⟨C, fun mark => h g φ hP (extA (g := g) (y := y) (r := r) mark) (extB mark)⟩
  · have h : (rule φ y r D w).pass ∘ splitState = fun _ => (1 : ℝ) := rfl
    rw [h, Real.one_rpow, mul_one]
    exact smoothBound_const 1 B 9 (by rw [abs_one]; exact hB1)
  · exact (failFn_le hN hw.1 (s, mark)).trans hBN
  · rw [Real.one_rpow, mul_one]
    exact smoothBound_of_le (hf g φ hP y r hN w hw.2.2.2 mark) hBf
  · obtain ⟨C, -, h⟩ := exists_jet_failFn Bw K N k
    exact ⟨C, fun mark => h g φ hP y r hN w hw.2.2.2 mark⟩

end

end SigmaModel.CompactObservedReplacement
