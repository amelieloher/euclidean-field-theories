module

public import SigmaModel.Defs.Count.Tower
public import SigmaModel.Statements.Obs.Assembly

/-!
# l.count.common/scalar and /edges (L6767, L6773–L6821)

The three grids coincide at each positive level. The kernels and their differences are those of
`exists_regularTower` (Section 4), used once for the shifted towers.
-/

@[expose] public section

namespace SigmaModel

/-- l.count.common/scalar and /edges (L6767, L6773–L6821).
One class and one choice of roots and maps, with the differences at each positive level. -/
def CountCommonKernels.Stmt : Prop :=
  ∀ (n : ℕ) (φ : ℝ → ℝ), IsBump φ →
    ∃ (𝒞 : StepClass) (L₀ : ℕ), 𝒞.IsValid ∧
      ∀ L ≥ L₀, Even L →
        ∃ (T : CountGridKind → CountTower) (a C ρ : ℝ), 0 < a ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
          (∀ g, (T g).IsRegular g φ n L 𝒞) ∧
          ∀ g h i, 0 < i → (T g).DiffLe (T h) (ordinaryGrid φ L) i a (C * ρ ^ i)

theorem edgeCoef_distLe_mono {β β' : EdgeCoef} {a a' t t' : ℝ} (ha : a' ≤ a) (ht : t ≤ t')
    (h : β.DistLe β' a t) : β.DistLe β' a' t' := fun S =>
  (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha (euclNorm_nonneg z)))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
    ((h S).trans ht)

theorem formDistLe_mono {κ κ' : Lattice → ℝ} {a a' t t' : ℝ} (ha : a' ≤ a) (ht : t ≤ t')
    (h : FormDistLe κ κ' a t) : FormDistLe κ κ' a' t' := fun S =>
  (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha (euclNorm_nonneg z))) (abs_nonneg _)).trans ((h S).trans ht)

theorem stepOps_distLe_mono {O U : StepOps Lattice Lattice} {g : StepGrid} {a a' t t' : ℝ}
    (ha : a' ≤ a) (ht : t ≤ t') (h : O.DistLe U g a t) : O.DistLe U g a' t' where
  cov := kernelLe_mono (fun _ _ => euclNorm_nonneg _) ha ht ht h.cov
  pred := kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) ha ht ht
    h.pred
  isoM := kernelLe_mono (fun x _ => by
    rcases x with x | x
    · exact Real.sqrt_nonneg _
    · exact euclNorm_nonneg _) ha ht ht h.isoM
  isoN := kernelLe_mono (fun _ _ => euclNorm_nonneg _) ha ht ht h.isoN

/-- `inclinedGrid` and its mirror image are regular. -/
theorem countGrid_regular {φ : ℝ → ℝ} {A : ℕ → ℝ} {L : ℕ}
    (h : (ordinaryGrid φ L).IsRegular A) (h' : (inclinedGrid φ L).IsRegular A)
    (g : CountGridKind) (i : ℕ) : (g.grid φ L i).IsRegular A := by
  cases i with
  | succ i => exact h
  | zero => cases g; exacts [h, h', h'.swapGrid]

theorem countCommonKernels (h0 : GridInstances.Stmt) (h1 : LaplaceForm.Stmt) (h2 : FreeStep.Stmt)
    (h3 : Covariance.Stmt) (h4 : Isometry.Stmt) (h5 : FreeDifferenceContract.Stmt)
    (h6 : InverseFormDifference.Stmt) (h7 : CovarianceDifference.Stmt) :
    CountCommonKernels.Stmt := by
  intro n φ hφ
  obtain ⟨A, L₁, hA⟩ := h0 φ hφ
  obtain ⟨F, c₀, c, B, ℓ₀, root, step, hc₀, hc₁, hc, hB, hex, hdiff⟩ :=
    exists_regularTower h1 h2 h3 h4 h5 h6 h7 A
  obtain ⟨L₂, hL₂⟩ := exists_nat_ge (2 * √(A 0))
  let 𝒞 : StepClass := ⟨A, F.narrow, c₀, c, B, c₀ / 32, 2 * √2 / c⟩
  have hval : 𝒞.IsValid := ⟨by simp only [𝒞]; linarith, by simp only [𝒞]; linarith, hc₁, hc, hB,
    by simp only [𝒞]; field_simp; exact le_rfl⟩
  refine ⟨𝒞, max 1 (max L₁ (max ℓ₀ L₂)), hval, fun L hL hev => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hL
  obtain ⟨hL1, hLA, hLℓ, hL2⟩ := hL
  obtain ⟨hreg, hrefl, hinc⟩ := hA L hLA
  have hg := countGrid_regular hreg (hinc hev)
  have hside : ∀ (g : CountGridKind) i, ℓ₀ ≤ (g.grid φ L i).side := by
    intro g i
    cases i with
    | succ i => exact hLℓ
    | zero => cases g <;> simp [CountGridKind.grid, ordinaryGrid, inclinedGrid,
        reflectedInclinedGrid, StepGrid.swapGrid] <;> omega
  choose κ C hT using fun g : CountGridKind => hex (g.grid φ L) fun i => ⟨hg g i, hside g i⟩
  let T : CountGridKind → CountTower := fun g =>
    ⟨⟨n, c₀, g.sym, g.grid φ L, fun i => step (i = 0) (g.grid φ L i) (κ g i) (C g i)⟩, κ g,
      levelRoot c₀ root (κ g)⟩
  have hcov : ∀ g i, ((T g).formal.ops i).cov = C g i := fun g i => ((hT g).regular i).step.1
  have hTreg : ∀ g, (T g).IsRegular g φ n L 𝒞 := fun g => ⟨rfl, rfl, rfl, {
    c₀_eq := rfl
    base := (hT g).start
    tower := by
      have : (fun i => ((T g).formal.ops i).cov) = C g := funext (hcov g)
      rw [this]; exact (hT g).tower
    root := by simp [T, levelRoot, 𝒞]
    adapted := fun i => {
      valid := hval
      regular := by rw [hcov]; exact (hT g).regular i
      symm := by
        cases g with
        | ordinary =>
          have e := (hT .ordinary).reflective (fun j => by cases j <;> exact hrefl)
          refine .inr ⟨rfl, by cases i <;> exact hrefl, (e i).1, (e i).2.1, (e (i + 1)).2.1,
            (e i).2.2⟩
        | plus => exact .inl rfl
        | minus => exact .inl rfl } }⟩
  obtain ⟨Bℓ, hBℓ, hd⟩ := hdiff L hLℓ
  have hF := F.narrow.rate_pos
  refine ⟨T, min F.narrow.rate (min c Bℓ⁻¹), 2 * Bℓ, 1 / 2, by positivity, by positivity,
    by norm_num, by norm_num, hTreg, fun g h i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hshift : ∀ g : CountGridKind, IsFreeTower (fun _ => ordinaryGrid φ L)
      (fun j => κ g (j + 1)) fun j => C g (j + 1) := fun g =>
    ⟨fun j => (hT g).tower.cov (j + 1), fun j => (hT g).tower.next (j + 1)⟩
  have hA0 : A 0 ≤ (1 / 2 : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    have h1 : 2 * √(A 0) ≤ L := hL₂.trans (by exact_mod_cast hL2)
    rcases le_or_gt (A 0) 0 with hn | hp
    · exact hn.trans (by positivity)
    · have := Real.sq_sqrt hp.le
      nlinarith [Real.sqrt_nonneg (A 0)]
  obtain ⟨d1, d2, d3⟩ := hd (fun _ => ordinaryGrid φ L) (fun j => κ g (j + 1))
    (fun j => κ h (j + 1)) (fun j => C g (j + 1)) (fun j => C h (j + 1)) (1 / 2) (by norm_num)
    (by norm_num) hA0 (fun _ => ⟨hreg, rfl⟩) (fun j => ⟨(hT g).form _, (hT h).form _⟩) (hshift g)
    (hshift h) i
  have e : Bℓ * (1 / 2 : ℝ) ^ i ≤ 2 * Bℓ * (1 / 2) ^ (i + 1) := by rw [pow_succ]; linarith
  refine ⟨formDistLe_mono (min_le_left _ _) e d1, ?_, ?_⟩
  · have ha := (min_le_right F.narrow.rate (min c Bℓ⁻¹)).trans (min_le_left c Bℓ⁻¹)
    have := edgeCoef_distLe_mono ha e d2
    simpa [T, levelRoot] using this
  · have ha := (min_le_right F.narrow.rate (min c Bℓ⁻¹)).trans (min_le_right c Bℓ⁻¹)
    have := stepOps_distLe_mono ha e d3
    simpa [T, CountGridKind.grid] using this

end SigmaModel
