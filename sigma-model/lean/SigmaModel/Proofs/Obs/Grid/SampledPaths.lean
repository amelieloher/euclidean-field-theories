module

public import SigmaModel.Statements.Obs.Grid
import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# SampledPaths (L1284–L1285, L6861–L6865)

Both legs lie in the physical coordinate square containing the support. Each leg can
visit a site only if one of the two samples lies on the corresponding coordinate line.
-/

public section

namespace SigmaModel

private theorem sampled_inside {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x : Lattice) (hx : g.weight x ≠ 0) (i : Fin 2) :
    |(x i : ℝ) - g.centre 0 i| ≤ 0.21 * g.side := by
  have hc (j : Fin 2) : |g.coord x j| ≤ 0.14 := by
    by_contra! hj
    apply hx
    unfold StepGrid.weight StepGrid.rawWeight
    split
    · fin_cases j
      · change 0.14 < |g.coord x 0| at hj
        rw [hg.bump.support _ hj, zero_mul, zero_div]
      · change 0.14 < |g.coord x 1| at hj
        rw [hg.bump.support _ hj, mul_zero, zero_div]
    · exact zero_div _
  convert ObsGrid.physical_bound hg.lawful x (by norm_num) hc i using 1
  ring

private theorem small_box_in_block {g : StepGrid} (hg : g.IsLawful) (z : Lattice)
    (hz : ∀ i, |(z i : ℝ) - g.centre 0 i| ≤ 0.21 * g.side) : z ∈ g.block := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨ha, hb⟩ := (ObsGrid.coeff_le hg)
  let u : ℝ := (z 0 : ℝ) - g.centre 0 0
  let v : ℝ := (z 1 : ℝ) - g.centre 0 1
  have h₀ : |u| ≤ 0.21 * g.side := hz 0
  have h₁ : |v| ≤ 0.21 * g.side := hz 1
  obtain ⟨c₀, c₁⟩ := ObsGrid.coord_formulas g z
  change g.coord z 0 = ((g.re : ℝ) * u + g.im * v) / (g.side : ℝ) ^ 2 at c₀
  change g.coord z 1 = (-(g.im : ℝ) * u + g.re * v) / (g.side : ℝ) ^ 2 at c₁
  have hbnd (a b : ℝ) (ha : |a| ≤ g.side) (hb : |b| ≤ g.side) :
      |(a * u + b * v) / (g.side : ℝ) ^ 2| < 1 / 2 := by
    have hp : |a| * |u| ≤ (g.side : ℝ) * (0.21 * g.side) :=
      mul_le_mul ha h₀ (abs_nonneg _) hs.le
    have hq : |b| * |v| ≤ (g.side : ℝ) * (0.21 * g.side) :=
      mul_le_mul hb h₁ (abs_nonneg _) hs.le
    rw [abs_div, abs_of_nonneg (sq_nonneg (g.side : ℝ)), div_lt_iff₀ (by positivity)]
    have ht := abs_add_le (a * u) (b * v)
    rw [abs_mul, abs_mul] at ht
    nlinarith [sq_pos_of_pos hs]
  apply (ObsGrid.mem_block_iff_index hg z).mpr
  apply ObsGrid.index_zero_of_coord hg
  intro i
  fin_cases i
  · exact c₀ ▸ hbnd _ _ ha hb
  · exact c₁ ▸ hbnd _ _ (by simpa only [abs_neg] using hb) ha

private theorem between_bound {a x y z R : ℝ} (hx : |x - a| ≤ R) (hy : |y - a| ≤ R)
    (hz : z ∈ Set.uIcc x y) : |z - a| ≤ R := by
  obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp hy
  have hlo : a - R ≤ min x y := le_min (by linarith) (by linarith)
  have hhi : max x y ≤ a + R := max_le (by linarith) (by linarith)
  have hz₀ := hlo.trans hz.1
  have hz₁ := hz.2.trans hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sampled_path_inside {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (i : Fin 2) (x y z : Lattice) (hx : g.weight x ≠ 0) (hy : g.weight y ≠ 0)
    (hz : OnCoordPath i x y z) : z ∈ g.block := by
  have hc (j : Fin 2) (h : z j ∈ Set.uIcc (x j) (y j)) :
      |(z j : ℝ) - g.centre 0 j| ≤ 0.21 * g.side := by
    apply between_bound (sampled_inside hg x hx j) (sampled_inside hg y hy j)
    have h₀ : ((min (x j) (y j) : ℤ) : ℝ) ≤ z j := by exact_mod_cast h.1
    have h₁ : (z j : ℝ) ≤ (max (x j) (y j) : ℤ) := by exact_mod_cast h.2
    simpa only [Set.uIcc, Set.mem_Icc, Int.cast_min, Int.cast_max] using And.intro h₀ h₁
  apply small_box_in_block hg.lawful z
  intro j
  have hj : j = i ∨ j = 1 - i := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hz with ⟨he, hz⟩ | ⟨he, hz⟩ <;> rcases hj with rfl | rfl
  · exact hc _ hz
  · rw [he]; exact sampled_inside hg x hx _
  · rw [he]; exact sampled_inside hg y hy _
  · exact hc _ hz

private theorem fibre_card {g : StepGrid} (hg : g.IsLawful) (i : Fin 2) (q : ℤ) :
    (g.block.filter fun x => x i = q).card ≤ 5 * g.side := by
  classical
  let t := Finset.Icc (-(2 * (g.side : ℤ))) (2 * (g.side : ℤ))
  have h : (g.block.filter fun x => x i = q).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun x : Lattice => x (1 - i))
    · intro x hx
      have h := abs_le.mp (ObsGrid.site_coord_abs_le hg (Finset.mem_filter.mp hx).1 (1 - i))
      simpa only [t, Finset.mem_coe, Finset.mem_Icc] using h
    · intro x hx y hy he
      have hxy := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      funext j
      have hj : j = i ∨ j = 1 - i := by fin_cases i <;> fin_cases j <;> decide
      exact hj.elim (fun hj => hj ▸ hxy) (fun hj => hj ▸ he)
  have ht : t.card = 4 * g.side + 1 := by
    rw [Int.card_Icc]
    omega
  have := hg.side_pos
  omega

private theorem weight_nonneg {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x : Lattice) : 0 ≤ g.weight x := by
  apply div_nonneg _ hg.mass_pos.le
  unfold StepGrid.rawWeight
  split
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

private theorem weight_sum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∑ x ∈ g.block, g.weight x = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div, div_self hg.mass_pos.ne']

private theorem marginal_le {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (i : Fin 2) (q : ℤ) : ∑ x ∈ g.block, (if x i = q then g.weight x else 0) ≤
      5 * max (A 0) 1 / g.side := by
  let s := g.block.filter fun x => x i = q
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  have hc : (s.card : ℝ) ≤ 5 * g.side := by exact_mod_cast fibre_card hg.lawful i q
  rw [← Finset.sum_filter]
  change ∑ x ∈ s, g.weight x ≤ _
  calc
    _ ≤ ∑ _ ∈ s, max (A 0) 1 / (g.side : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      exact (hg.weight_le x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    _ = (s.card : ℝ) * (max (A 0) 1 / (g.side : ℝ) ^ 2) := by simp
    _ ≤ (5 * g.side) * (max (A 0) 1 / (g.side : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans
        (le_max_right _ _)) (sq_nonneg _))
    _ = _ := by field_simp

open Classical in
private theorem path_mass_le {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (i : Fin 2) (z : Lattice) :
    ∑ x ∈ g.block, ∑ y ∈ g.block, g.weight x * g.weight y *
        (if OnCoordPath i x y z then (1 : ℝ) else 0) ≤ 10 * max (A 0) 1 / g.side := by
  let a := fun x => if x (1 - i) = z (1 - i) then g.weight x else 0
  let b := fun y => if y i = z i then g.weight y else 0
  have h (x y : Lattice) : g.weight x * g.weight y *
      (if OnCoordPath i x y z then (1 : ℝ) else 0) ≤
        a x * g.weight y + g.weight x * b y := by
    have hx := weight_nonneg hg x
    have hy := weight_nonneg hg y
    by_cases hz : OnCoordPath i x y z
    · rw [ite_eq_left hz, mul_one]
      rcases hz with ⟨he, _⟩ | ⟨he, _⟩
      · simp only [a, ite_eq_left he.symm]
        apply le_add_of_nonneg_right
        exact mul_nonneg hx (by unfold b; split <;> positivity)
      · simp only [b, ite_eq_left he.symm]
        apply le_add_of_nonneg_left
        exact mul_nonneg (by unfold a; split <;> positivity) hy
    · rw [ite_eq_right hz, mul_zero]
      unfold a b
      split <;> split <;> positivity
  calc
    _ ≤ ∑ x ∈ g.block, ∑ y ∈ g.block, (a x * g.weight y + g.weight x * b y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
    _ = (∑ x ∈ g.block, a x) + ∑ y ∈ g.block, b y := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, weight_sum hg,
        mul_one, one_mul]
    _ ≤ _ := by
      have ha := marginal_le hg (1 - i) (z (1 - i))
      have hb := marginal_le hg i (z i)
      change (∑ x ∈ g.block, a x) ≤ _ at ha
      change (∑ y ∈ g.block, b y) ≤ _ at hb
      rw [show (10 : ℝ) = 5 + 5 by norm_num, add_mul, add_div]
      exact add_le_add ha hb

theorem SampledPaths.proof : SampledPaths.Stmt := by
  intro A
  have hA : 1 ≤ max (A 0) 1 := le_max_right _ _
  exact ⟨10 * max (A 0) 1, by positivity, fun g hg i =>
    ⟨sampled_path_inside hg i, path_mass_le hg i⟩⟩

end SigmaModel

