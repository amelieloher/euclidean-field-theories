module

public import SigmaModel.Proofs.Obs.Energy.MeanError
public import SigmaModel.Proofs.Obs.Grid.SampledPaths
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# Mean error for EnergyLowerAt (L1284–L1288, L6861–L6865)

Coordinate paths between two weighted sites give a short part of order `ℓ u` and a
long part weighted by the probability of visiting its base site.
-/

public section

namespace SigmaModel.EnergyLowerAt

private theorem line_telescopes {V : Type*} [AddCommGroup V]
    (f : ℤ → V) (a b : ℤ) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have he : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih]
    abel

private theorem line_chord {V : Type*} [SeminormedAddCommGroup V]
    (f : ℤ → V) (a b : ℤ) :
    ‖f b - f a‖ ≤ ∑ t ∈ Finset.Ico (min a b) (max a b), ‖f (t + 1) - f t‖ := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, ← line_telescopes f a b hab]
    exact norm_sum_le _ _
  · rw [min_eq_right hba, max_eq_left hba, norm_sub_rev, ← line_telescopes f b a hba]
    exact norm_sum_le _ _

open Classical in
private noncomputable def pathEdges (x y : Lattice) : Finset (EdgeOf Lattice) :=
  ((Finset.Ico (min (x 0) (y 0)) (max (x 0) (y 0))).image
    (fun t => (![t, x 1], (0 : Fin 2)))) ∪
  ((Finset.Ico (min (x 1) (y 1)) (max (x 1) (y 1))).image
    (fun t => (![y 0, t], (1 : Fin 2))))

private theorem pathEdges_mem {x y : Lattice} {e : EdgeOf Lattice}
    (he : e ∈ pathEdges x y) :
    OnCoordPath 0 x y e.1 ∧ OnCoordPath 0 x y (e.1 + unitStep e.2) := by
  classical
  simp only [pathEdges, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at he
  rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · constructor <;> left <;>
      norm_num [unitStep, Set.uIcc, Fin.isValue, Pi.single_apply] <;> omega
  · constructor <;> right <;>
      norm_num [unitStep, Set.uIcc, Fin.isValue, Pi.single_apply] <;> omega

private theorem path_disjoint (x y : Lattice) :
    Disjoint
      ((Finset.Ico (min (x 0) (y 0)) (max (x 0) (y 0))).image
        (fun t => (![t, x 1], (0 : Fin 2))))
      ((Finset.Ico (min (x 1) (y 1)) (max (x 1) (y 1))).image
        (fun t => (![y 0, t], (1 : Fin 2)))) := by
  classical
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b, _, eq⟩ := Finset.mem_image.mp hf
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd eq)

private theorem path_chord {V : Type*} [SeminormedAddCommGroup V]
    (s : Lattice → V) (x y : Lattice) :
    ‖s y - s x‖ ≤ ∑ e ∈ pathEdges x y, ‖s (e.1 + unitStep e.2) - s e.1‖ := by
  classical
  unfold pathEdges
  rw [Finset.sum_union (path_disjoint x y), Finset.sum_image, Finset.sum_image]
  · have h₀ := line_chord (fun t => s ![t, x 1]) (x 0) (y 0)
    have h₁ := line_chord (fun t => s ![y 0, t]) (x 1) (y 1)
    have hx : (![x 0, x 1] : Lattice) = x := by ext i; fin_cases i <;> rfl
    have hy : (![y 0, y 1] : Lattice) = y := by ext i; fin_cases i <;> rfl
    rw [hx] at h₀
    rw [hy] at h₁
    have he₀ (t : ℤ) : (![t, x 1] : Lattice) + unitStep 0 = ![t + 1, x 1] := by
      ext i
      fin_cases i <;> simp [unitStep]
    have he₁ (t : ℤ) : (![y 0, t] : Lattice) + unitStep 1 = ![y 0, t + 1] := by
      ext i
      fin_cases i <;> simp [unitStep]
    simp only [he₀, he₁]
    calc
      ‖s y - s x‖ = ‖(s y - s ![y 0, x 1]) + (s ![y 0, x 1] - s x)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · intro a _ b _ h
    exact congrFun (congrArg Prod.fst h) 1
  · intro a _ b _ h
    exact congrFun (congrArg Prod.fst h) 0

private theorem path_card {g : StepGrid} (hg : g.IsLawful) {x y : Lattice}
    (hx : x ∈ g.block) (hy : y ∈ g.block) : (pathEdges x y).card ≤ 8 * g.side := by
  classical
  have hc (i : Fin 2) :
      (Finset.Ico (min (x i) (y i)) (max (x i) (y i))).card ≤ 4 * g.side := by
    rw [Int.card_Ico]
    have h₁ := abs_le.mp (ObsGrid.site_coord_abs_le hg hx i)
    have h₂ := abs_le.mp (ObsGrid.site_coord_abs_le hg hy i)
    omega
  calc
    _ ≤ (Finset.Ico (min (x 0) (y 0)) (max (x 0) (y 0))).card +
        (Finset.Ico (min (x 1) (y 1)) (max (x 1) (y 1))).card := by
      unfold pathEdges
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ ≤ _ := by have h₀ := hc 0; have h₁ := hc 1; omega

/-- The chord of an edge above the fine threshold, and zero on short edges. -/
@[expose] noncomputable def longChord {n : ℕ} (s : Lattice → Sph n) (u : ℝ)
    (e : EdgeOf Lattice) : ℝ :=
  if u < ‖(s (e.1 + unitStep e.2) : Amb n) - s e.1‖ then
    ‖(s (e.1 + unitStep e.2) : Amb n) - s e.1‖ else 0

private theorem longChord_nonneg {n : ℕ} (s : Lattice → Sph n) (u : ℝ)
    (e : EdgeOf Lattice) : 0 ≤ longChord s u e := by
  unfold longChord
  split <;> positivity

private theorem path_square {n : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (s : Lattice → Sph n) {u : ℝ} (hu : 0 ≤ u) {x y : Lattice}
    (hx : x ∈ g.block) (hy : y ∈ g.block) :
    ‖(s y : Amb n) - s x‖ ^ 2 ≤ 128 * (g.side : ℝ) ^ 2 * u ^ 2 +
      4 * ∑ e ∈ pathEdges x y, longChord s u e := by
  let b := ∑ e ∈ pathEdges x y, longChord s u e
  let a : ℝ := 8 * g.side * u
  have hb : 0 ≤ b := Finset.sum_nonneg fun e _ => longChord_nonneg s u e
  have ha : 0 ≤ a := by positivity
  have hd : ‖(s y : Amb n) - s x‖ ≤ a + b := by
    refine (path_chord (fun k => (s k : Amb n)) x y).trans ?_
    calc
      _ ≤ ∑ e ∈ pathEdges x y, (u + longChord s u e) := by
        apply Finset.sum_le_sum
        intro e _
        unfold longChord
        split <;> linarith
      _ ≤ a + b := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((pathEdges x y).card : ℝ) ≤ 8 * g.side := by
          exact_mod_cast path_card hg hx hy
        exact add_le_add (mul_le_mul_of_nonneg_right hcard hu) le_rfl
  have hd' : ‖(s y : Amb n) - s x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num)
  have hm : ‖(s y : Amb n) - s x‖ ≤ a + min 2 b := by
    by_cases h : b ≤ 2
    · rwa [min_eq_right h]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  have hmin : 0 ≤ min 2 b := le_min (by norm_num) hb
  have hmin' : min 2 b ^ 2 ≤ 2 * b := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (2 : ℝ) b) hmin
    have h' := mul_le_mul_of_nonneg_left (min_le_right (2 : ℝ) b) (by norm_num : 0 ≤ (2 : ℝ))
    nlinarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have h := sq_nonneg (a - min 2 b)
  dsimp [a, b] at *
  nlinarith only [hs, h, hmin']

open Classical in
/-- Edges with both endpoints in the sampled block. -/
@[expose] noncomputable def internalEdges (g : StepGrid) : Finset (EdgeOf Lattice) :=
  (g.block ×ˢ Finset.univ).filter fun e => e.1 + unitStep e.2 ∈ g.block

open Classical in
private theorem path_long_le {n : ℕ} {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (s : Lattice → Sph n) (u : ℝ)
    (hpath : ∀ x y z, g.weight x ≠ 0 → g.weight y ≠ 0 →
      OnCoordPath 0 x y z → z ∈ g.block)
    (C : ℝ) (hC : ∀ z, ∑ x ∈ g.block, ∑ y ∈ g.block, g.weight x * g.weight y *
      (if OnCoordPath 0 x y z then 1 else 0) ≤ C / g.side) :
    ∑ x ∈ g.block, ∑ y ∈ g.block, g.weight x * g.weight y *
      (∑ e ∈ pathEdges x y, longChord s u e) ≤
      C / g.side * ∑ e ∈ internalEdges g, longChord s u e := by
  have hterm (x y : Lattice) :
      g.weight x * g.weight y * (∑ e ∈ pathEdges x y, longChord s u e) ≤
      ∑ e ∈ internalEdges g, g.weight x * g.weight y *
        (if OnCoordPath 0 x y e.1 then 1 else 0) * longChord s u e := by
    by_cases hx : g.weight x = 0
    · simp [hx]
    by_cases hy : g.weight y = 0
    · simp [hy]
    have hsub : pathEdges x y ⊆ internalEdges g := by
      intro e he
      have h := pathEdges_mem he
      simp only [internalEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true]
      exact ⟨hpath x y _ hx hy h.1, hpath x y _ hx hy h.2⟩
    rw [Finset.mul_sum]
    calc
      _ = ∑ e ∈ pathEdges x y, g.weight x * g.weight y *
          (if OnCoordPath 0 x y e.1 then 1 else 0) * longChord s u e := by
        apply Finset.sum_congr rfl
        intro e he
        simp [(pathEdges_mem he).1]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        have hx' := ObsEnergy.grid_weight_nonneg hg x
        have hy' := ObsEnergy.grid_weight_nonneg hg y
        split
        · simpa only [mul_one] using
            mul_nonneg (mul_nonneg hx' hy') (longChord_nonneg s u e)
        · simp
  calc
    _ ≤ ∑ x ∈ g.block, ∑ y ∈ g.block, ∑ e ∈ internalEdges g,
        g.weight x * g.weight y *
        (if OnCoordPath 0 x y e.1 then 1 else 0) * longChord s u e :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = ∑ e ∈ internalEdges g, (∑ x ∈ g.block, ∑ y ∈ g.block,
        g.weight x * g.weight y * (if OnCoordPath 0 x y e.1 then 1 else 0)) *
        longChord s u e := by
      simp only [Finset.sum_mul]
      calc
        _ = ∑ x ∈ g.block, ∑ e ∈ internalEdges g, ∑ y ∈ g.block,
            (g.weight x * g.weight y * (if OnCoordPath 0 x y e.1 then 1 else 0)) *
              longChord s u e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
        (hC e.1) (longChord_nonneg s u e)

open Classical in
/-- The weighted mean error has an inverse-side coefficient on the long fine chords. -/
theorem sampled_mean_bound (A : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : StepGrid) (s : Lattice → Sph n)
      (mhat : Amb n) (u : ℝ), g.IsRegular A → 0 ≤ u →
      g.IsDirection (fun k => (s k : Amb n)) mhat →
      ‖g.mean (fun k => (s k : Amb n)) - mhat‖ ≤
        256 * (g.side : ℝ) ^ 2 * u ^ 2 +
          C / g.side * ∑ e ∈ internalEdges g, longChord s u e := by
  obtain ⟨C, hC, h⟩ := SampledPaths.proof A
  refine ⟨8 * C, by positivity, ?_⟩
  intro n g s mhat u hg hu hdir
  obtain ⟨herr, heq⟩ := MeanError.proof n g A s mhat hg hdir
  obtain ⟨hp, hm⟩ := h g hg 0
  have hlong := path_long_le hg s u hp C hm
  have hmass : ∑ x ∈ g.block, g.weight x = 1 := by
    rw [Finset.sum_subtype g.block (fun _ => Iff.rfl)]
    exact ObsEnergy.grid_weight_sum hg
  rw [heq] at herr
  refine herr.trans ?_
  have hsq : ∑ x ∈ g.block, ∑ y ∈ g.block,
      g.weight x * g.weight y * ‖(s x : Amb n) - s y‖ ^ 2 ≤
      128 * (g.side : ℝ) ^ 2 * u ^ 2 + 4 * C / g.side *
        ∑ e ∈ internalEdges g, longChord s u e := by
    calc
      _ ≤ ∑ x ∈ g.block, ∑ y ∈ g.block, g.weight x * g.weight y *
          (128 * (g.side : ℝ) ^ 2 * u ^ 2 +
            4 * ∑ e ∈ pathEdges x y, longChord s u e) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (path_square hg.lawful s hu hx hy)
          (mul_nonneg (ObsEnergy.grid_weight_nonneg hg _) (ObsEnergy.grid_weight_nonneg hg _))
      _ = 128 * (g.side : ℝ) ^ 2 * u ^ 2 +
          4 * ∑ x ∈ g.block, ∑ y ∈ g.block, g.weight x * g.weight y *
            (∑ e ∈ pathEdges x y, longChord s u e) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [← Finset.sum_mul, ← Finset.mul_sum, hmass, mul_one, one_mul]
        · simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hlong (by norm_num : 0 ≤ (4 : ℝ))
        rw [show 4 * C / (g.side : ℝ) = 4 * (C / g.side) by ring]
        exact add_le_add le_rfl (by simpa only [mul_assoc] using hh)
  rw [show 8 * C / (g.side : ℝ) = 2 * (4 * C / g.side) by ring, mul_assoc]
  linarith only [hsq]

end SigmaModel.EnergyLowerAt

