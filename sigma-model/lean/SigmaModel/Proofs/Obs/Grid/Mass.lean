module

public import SigmaModel.Defs.Obs.Grid
import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# Uniform raw mass for GridInstances (L763, L6654)

A square of integer sites near the centre fits inside the region where both bump
factors have a strictly positive minimum.
-/

public section

namespace SigmaModel

namespace GridInstances

private theorem bump_min {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ m : ℝ, 0 < m ∧ ∀ a, |a| ≤ 0.1 → m ≤ φ a := by
  obtain ⟨a, ha, hmin⟩ := (isCompact_Icc (a := (-0.1 : ℝ)) (b := 0.1)).exists_isMinOn
    ⟨0, by norm_num⟩ hφ.smooth.continuous.continuousOn
  refine ⟨φ a, hφ.pos a (abs_le.mpr ha), fun x hx => ?_⟩
  exact hmin (abs_le.mp hx)

private theorem central_coord {g : StepGrid} (hg : g.IsLawful) (x : Lattice)
    (hx : ∀ i, |(x i : ℝ) - g.centre 0 i| ≤ (g.side : ℝ) / 20) :
    ∀ i, |g.coord x i| ≤ 0.1 := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨ha, hb⟩ := (ObsGrid.coeff_le hg)
  obtain ⟨h₀, h₁⟩ := ObsGrid.coord_formulas g x
  let u : ℝ := (x 0 : ℝ) - g.centre 0 0
  let v : ℝ := (x 1 : ℝ) - g.centre 0 1
  have H (a b : ℝ) (h₀ : |a| ≤ g.side) (h₁ : |b| ≤ g.side) :
      |(a * u + b * v) / (g.side : ℝ) ^ 2| ≤ 0.1 := by
    have hp := mul_le_mul h₀ (hx 0) (abs_nonneg u) hs.le
    have hq := mul_le_mul h₁ (hx 1) (abs_nonneg v) hs.le
    change |a| * |u| ≤ _ at hp
    change |b| * |v| ≤ _ at hq
    rw [abs_div, abs_of_nonneg (sq_nonneg (g.side : ℝ)), div_le_iff₀ (by positivity)]
    have ht := abs_add_le (a * u) (b * v)
    rw [abs_mul, abs_mul] at ht
    linarith
  intro i
  fin_cases i
  · exact h₀ ▸ H _ _ ha hb
  · exact h₁ ▸ H _ _ (by rwa [abs_neg]) ha

private theorem central_raw {g : StepGrid} (hg : g.IsLawful) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ a, |a| ≤ 0.1 → m ≤ g.bump a) (x : Lattice)
    (hx : ∀ i, |(x i : ℝ) - g.centre 0 i| ≤ (g.side : ℝ) / 20) :
    x ∈ g.block ∧ m ^ 2 ≤ g.rawWeight x := by
  have hcoord := central_coord hg x hx
  have hi := ObsGrid.index_zero_of_coord hg x (fun i => (hcoord i).trans_lt (by norm_num))
  refine ⟨(ObsGrid.mem_block_iff_index hg x).mpr hi, ?_⟩
  rw [StepGrid.rawWeight, ite_eq_left hi, pow_two]
  exact mul_le_mul (hmin _ (hcoord 0)) (hmin _ (hcoord 1)) hm.le
    (hm.le.trans (hmin _ (hcoord 0)))

private noncomputable def centralSite (g : StepGrid) (p : ℕ × ℕ) : Lattice :=
  fun i => ⌊g.centre 0 i⌋ + ((if i = 0 then p.1 else p.2 : ℕ) : ℤ)

private theorem centralSite_mem {g : StepGrid} (hside : 80 ≤ g.side)
    (p : ℕ × ℕ) (hp₀ : p.1 < g.side / 40) (hp₁ : p.2 < g.side / 40) (i : Fin 2) :
    |(centralSite g p i : ℝ) - g.centre 0 i| ≤ (g.side : ℝ) / 20 := by
  let k := if i = 0 then p.1 else p.2
  have hk : k < g.side / 40 := by dsimp only [k]; split <;> assumption
  have hk' : 40 * k ≤ g.side := by omega
  have hl : (80 : ℝ) ≤ g.side := by exact_mod_cast hside
  have hu : 40 * (k : ℝ) ≤ g.side := by exact_mod_cast hk'
  have ho := Int.floor_le (g.centre 0 i)
  have ht := Int.lt_floor_add_one (g.centre 0 i)
  have hp : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  change |(((⌊g.centre 0 i⌋ : ℤ) + k : ℤ) : ℝ) - g.centre 0 i| ≤ _
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem centralSite_injective (g : StepGrid) : Function.Injective (centralSite g) := by
  intro p q h
  apply Prod.ext
  · have h₀ := congrFun h 0
    simp only [centralSite, ↓reduceIte] at h₀
    omega
  · have h₁ := congrFun h 1
    simp only [centralSite, Fin.reduceEq, ↓reduceIte] at h₁
    omega

private theorem raw_nonneg {g : StepGrid} (hφ : IsBump g.bump) (x : Lattice) :
    0 ≤ g.rawWeight x := by
  unfold StepGrid.rawWeight
  split
  · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
  · exact le_rfl

private theorem central_sum {g : StepGrid} (hg : g.IsLawful) (hφ : IsBump g.bump)
    (hside : 80 ≤ g.side) {m : ℝ} (hm : 0 < m) (hmin : ∀ a, |a| ≤ 0.1 → m ≤ g.bump a) :
    m ^ 2 / 6400 * (g.side : ℝ) ^ 2 ≤ ∑ x ∈ g.block, g.rawWeight x := by
  classical
  let s := Finset.range (g.side / 40)
  let t := (s ×ˢ s).image (centralSite g)
  have ht (x : Lattice) (hx : x ∈ t) : x ∈ g.block ∧ m ^ 2 ≤ g.rawWeight x := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_product.mp hp
    exact central_raw hg hm hmin _ (centralSite_mem hside p
      (Finset.mem_range.mp h.1) (Finset.mem_range.mp h.2))
  have hcard : t.card = (g.side / 40) ^ 2 := by
    rw [Finset.card_image_of_injective _ (centralSite_injective g), Finset.card_product,
      Finset.card_range, pow_two]
  have hsize : g.side ≤ 80 * (g.side / 40) := by omega
  have hsize' : (g.side : ℝ) / 80 ≤ ((g.side / 40 : ℕ) : ℝ) := by
    have hc : (g.side : ℝ) ≤ 80 * ((g.side / 40 : ℕ) : ℝ) := by exact_mod_cast hsize
    linarith
  have hsq : ((g.side : ℝ) / 80) ^ 2 ≤ ((g.side / 40 : ℕ) : ℝ) ^ 2 := by
    gcongr
  calc
    _ = ((g.side : ℝ) / 80) ^ 2 * m ^ 2 := by ring
    _ ≤ ((g.side / 40 : ℕ) : ℝ) ^ 2 * m ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ∑ _ ∈ t, m ^ 2 := by simp [hcard]
    _ ≤ ∑ x ∈ t, g.rawWeight x := Finset.sum_le_sum fun x hx => (ht x hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (ht x hx).1)
      (fun x _ _ => raw_nonneg hφ x)

theorem uniform_mass {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : StepGrid, g.IsLawful → g.bump = φ → 80 ≤ g.side →
      c * (g.side : ℝ) ^ 2 ≤ ∑ x ∈ g.block, g.rawWeight x := by
  obtain ⟨m, hm, hmin⟩ := bump_min hφ
  refine ⟨m ^ 2 / 6400, by positivity, fun g hg he hl => ?_⟩
  exact central_sum hg (he.symm ▸ hφ) hl hm (he.symm ▸ hmin)

end GridInstances

end SigmaModel

