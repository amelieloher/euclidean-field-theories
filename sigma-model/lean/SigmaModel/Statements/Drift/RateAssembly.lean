module

public import SigmaModel.Statements.Drift.FormalJets
public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Statements.Drift.Coefficients

/-!
# l.drift.coefficients, L2447–2627

The rate for the formal tower follows by comparing the two microscopic slopes
with the telescoped scale sums and the consecutive map contraction.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- l.drift.coefficients, L2447–2455 and L2612–2627, for the actual formal tower.
The rate and its constant are fixed before the particular tower and its coefficient box.
DriftFinite provides the integrated expansion. -/
def DriftRate.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass, ∃ L₀ : ℕ, 8 ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L → ∃ C ρ : ℝ,
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (ε : ℕ → EdgeCoef) (σ : ℕ → ℕ → ℝ) (K : ℝ),
        𝒯.n = d + 1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
        𝒯.IsRegular 𝒞 κ C₀ ε → (∀ i, CoefBound (𝒯.poly i) σ K) →
        (∀ i, |𝒯.α i| + |𝒯.ζ i| ≤ K) → HasDriftRate (d + 1) L 𝒯.α 𝒯.ζ C ρ

/-- Assemble the identified geometric rate from the scale sums and the
two microscopic logarithms. -/
private theorem assembleDriftCoefficientRate
    (hSlopes : DriftMicroscopicSlopes.Stmt) (hLimit : DriftCoefficients.Stmt)
    {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (α ζ : ℕ → ℝ) (C ρ E : ℝ) (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hE : 0 ≤ E)
    (hDecay : ∀ i, |α (i + 1) - α i| + |ζ (i + 1) - ζ i| ≤ C * ρ ^ i)
    (A B : ℕ → ℝ)
    (hMicro : ∀ (s : ℕ) [NeZero s] [NeZero (2 * s)], 3 ≤ s →
      A s = 4 * driftMicroA (n - 1) s - driftMicroA (n - 1) (2 * s) ∧
      B s = 4 * driftMicroB (n - 1) s - driftMicroB (n - 1) (2 * s))
    (hSums : ∀ k : ℕ,
      let d₀ := (3 : ℝ) * ((n - 1 : ℕ) : ℝ) / 2
      let s := 3 * L ^ k
      |d₀ * (∑ i ∈ Finset.range k, α i) - A s| +
        |d₀ * (∑ i ∈ Finset.range k, ζ i) - driftSecondCoefficient d₀ (A s) (B s)| ≤ E) :
    HasDriftRate n L α ζ (C / (1 - ρ)) ρ := by
  let d := n - 1
  let d₀ := (3 : ℝ) * d / 2
  let a₀ := ((d : ℝ) - 1) / (2 * Real.pi)
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  have hcast : (d : ℝ) = (n : ℝ) - 1 := by
    simp [d, Nat.cast_sub (show 1 ≤ n by omega)]
  have hg : a₀ * Real.log L = stiffGamma n L := by
    unfold a₀ stiffGamma
    rw [hcast]
    ring
  have hg' : (a₀ / (2 * Real.pi)) * Real.log L = stiffGamma n L / (2 * Real.pi) := by
    rw [← hg]
    ring
  obtain ⟨K, hK, slopes⟩ := hSlopes d hd
  let E₀ := (E + K + |d₀ * a₀ * Real.log 3| + |d₀ * (a₀ / (2 * Real.pi)) * Real.log 3|) / d₀
  apply hLimit n L hn hL α ζ C ρ E₀ hC hρ hρ' (by dsimp [E₀]; positivity) hDecay
  intro k
  let s := 3 * L ^ k
  have hL₀ : 0 < L := by omega
  have hs : 3 ≤ s := by
    have hx : 0 < L ^ k := Nat.pow_pos hL₀
    dsimp [s]
    omega
  let _ : NeZero s := ⟨by omega⟩
  let _ : NeZero (2 * s) := ⟨by omega⟩
  have hLr : (L : ℝ) ≠ 0 := by positivity
  have hlog : Real.log s = Real.log 3 + k * Real.log L := by
    unfold s
    push_cast
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hLr), Real.log_pow]
  have hMicroₛ := hMicro s hs
  have hSlope := slopes s hs
  dsimp only at hSlope
  change
    |(4 * driftMicroA d s - driftMicroA d (2 * s)) + d₀ * a₀ * Real.log s| +
      |driftSecondCoefficient d₀ (4 * driftMicroA d s - driftMicroA d (2 * s))
        (4 * driftMicroB d s - driftMicroB d (2 * s)) +
          d₀ * (a₀ / (2 * Real.pi)) * Real.log s| ≤ K at hSlope
  rw [← hMicroₛ.1, ← hMicroₛ.2, hlog] at hSlope
  have h₁ :
      d₀ * ((∑ i ∈ Finset.range k, α i) + k * stiffGamma n L) =
        (d₀ * (∑ i ∈ Finset.range k, α i) - A s) +
        (A s + d₀ * a₀ * (Real.log 3 + k * Real.log L)) - d₀ * a₀ * Real.log 3 := by
    rw [← hg]
    ring
  have h₂ :
      d₀ * ((∑ i ∈ Finset.range k, ζ i) + k * (stiffGamma n L / (2 * Real.pi))) =
        (d₀ * (∑ i ∈ Finset.range k, ζ i) - driftSecondCoefficient d₀ (A s) (B s)) +
        (driftSecondCoefficient d₀ (A s) (B s) +
          d₀ * (a₀ / (2 * Real.pi)) * (Real.log 3 + k * Real.log L)) -
        d₀ * (a₀ / (2 * Real.pi)) * Real.log 3 := by
    rw [← hg']
    ring
  have splitAbs (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
    calc
      |x + y - z| ≤ |x + y| + |z| := by
        simpa [sub_eq_add_neg] using abs_add_le (x + y) (-z)
      _ ≤ _ := add_le_add_left (abs_add_le x y) |z|
  have hα := splitAbs (d₀ * (∑ i ∈ Finset.range k, α i) - A s)
    (A s + d₀ * a₀ * (Real.log 3 + k * Real.log L)) (d₀ * a₀ * Real.log 3)
  have hζ := splitAbs
    (d₀ * (∑ i ∈ Finset.range k, ζ i) - driftSecondCoefficient d₀ (A s) (B s))
    (driftSecondCoefficient d₀ (A s) (B s) +
      d₀ * (a₀ / (2 * Real.pi)) * (Real.log 3 + k * Real.log L))
    (d₀ * (a₀ / (2 * Real.pi)) * Real.log 3)
  rw [← h₁] at hα
  rw [← h₂] at hζ
  rw [abs_mul, abs_of_pos hd₀] at hα hζ
  apply (le_div_iff₀ hd₀).mpr
  have sumBound := hSums k
  change |d₀ * (∑ i ∈ Finset.range k, α i) - A s| +
    |d₀ * (∑ i ∈ Finset.range k, ζ i) - driftSecondCoefficient d₀ (A s) (B s)| ≤ E
    at sumBound
  linarith

private theorem torusEnergy_smul {n s : ℕ} [NeZero s] (b : ℝ) (q : Config (Site s s) n) :
    torusEnergy b q = b * torusEnergy 1 q := by
  simp only [torusEnergy, energyOn, bondEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- l.drift.coefficients, L2458–2627. The level-zero identity and uniqueness of the expansion
identify the microscopic terms in the finite-period recursion. -/
theorem assembleDriftRate
    (hMap : DriftFormalMap.Stmt) (hCon : DriftMapContraction.Stmt) (hFin : DriftFinite.Stmt)
    (hTor : DriftTorusIntegrals.Stmt) (hBds : DriftPartitionCoeffBounds.Stmt)
    (hRec : DriftPeriodRecursion.Stmt) (hSum : DriftScaleSums.Stmt)
    (hDen : DriftMicroscopicDensity.Stmt) (hExp : DriftExpansion.Stmt)
    (hZero : DriftLevelZero.Stmt) (hSlopes : DriftMicroscopicSlopes.Stmt)
    (hLimit : DriftCoefficients.Stmt) : DriftRate.Stmt := by
  intro d hd φ hφ 𝒞
  obtain ⟨h₁, hh₁, map⟩ := hMap d hd φ hφ 𝒞
  obtain ⟨h₂, hh₂, con⟩ := hCon d hd φ hφ 𝒞.F
  obtain ⟨h₃, hh₃, fin⟩ := hFin d hd φ hφ 𝒞.F
  let h := min h₁ (min h₂ h₃)
  have hh : 0 < h := lt_min hh₁ (lt_min hh₂ hh₃)
  obtain ⟨L₁, map⟩ := map h hh (min_le_left _ _)
  obtain ⟨L₂, con⟩ := con h hh ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨L₃, hL₃₀, fin⟩ := fin h hh ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨max L₃ (max L₁ L₂), hL₃₀.trans (le_max_left _ _), fun L _ hL hdy => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hL3, hL1, hL2⟩ := hL
  have hL8 : 8 ≤ L := hL₃₀.trans hL3
  obtain ⟨C, ρ, hC, hρ, hρ1, con⟩ := con L hL2 hdy
  refine ⟨C / (1 - ρ), ρ, fun 𝒯 κ C₀ ε σ K hn hg hsym hT hcoef hαζ => ?_⟩
  obtain ⟨T, M, hloc, _, traj⟩ := map L hL1 hdy 𝒯 κ C₀ ε σ K hn hg hsym hT hcoef
  have hform : ∀ i, IsForm 𝒞.F (κ i) := fun i => (hT.adapted i).regular.form
  have htower : IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ := hg ▸ hT.tower
  have decay := con κ C₀ 𝒯.poly T M 𝒯.α 𝒯.ζ hT.base 𝒯.poly_zero hform htower traj hloc
  have hσ : ∀ p ∈ polyOrders, 0 < σ p.1 p.2 := fun p hp => (hcoef 0 p hp).1
  have hK : 0 ≤ K := by
    have := ((hcoef 0) (1, 1) (by simp [polyOrders])).2 ∅
    simpa using this
  -- the partition functions, with the constant cutoff at level zero
  let U := fun (i s : ℕ) (_ : NeZero s) =>
    driftFormalEnergy (n := d + 1) (Periods.square s s) Finset.univ (κ i) (𝒯.poly i)
  have hχ : ∀ (i s : ℕ) (hs : NeZero s), ∃ χ, 3 ≤ s → IsDriftCutoff (U i s hs) χ ∧
      (i = 0 → χ = fun _ => 1) := by
    intro i s hs
    by_cases h3 : 3 ≤ s
    · by_cases hi : i = 0
      · subst hi
        refine ⟨fun _ => 1, fun _ => ⟨?_, fun _ => rfl⟩⟩
        have := (hZero (d + 1) s (by omega) h3).2
        simpa only [U, hT.base, 𝒯.poly_zero] using this
      · obtain ⟨χ, h⟩ := (hTor (d + 1) (by omega) 𝒞.F (κ i) (hform i) (𝒯.poly i) σ K (hcoef i)
          s h3).1
        exact ⟨χ, fun _ => ⟨h, fun h0 => absurd h0 hi⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h h3⟩
  choose χ hχ using hχ
  let Z : ℕ → ℕ → ℝ → ℝ := fun i s t =>
    if h : 3 ≤ s then
      have hs : NeZero s := ⟨by omega⟩
      Real.log (driftPartition (U i s hs) (χ i s hs) t) else 0
  obtain ⟨B, hB, q, bds⟩ := hBds (d + 1) (by omega) 𝒞.F σ K hσ hK
  have hZ : ∀ i s (hs : NeZero s) (h : 3 ≤ s),
      Z i s = fun t => Real.log (driftPartition (U i s hs) (χ i s hs) t) := by
    intro i s hs h
    funext t
    simp only [Z, h, dite_eq_left]
  have hab : ∀ i s, ∃ c a b : ℝ, 3 ≤ s → DriftExpansion (Z i s) (d * ((s : ℝ) ^ 2 - 1) / 2) c a b ∧
      |a| + |b| ≤ B * (s : ℝ) ^ q := by
    intro i s
    by_cases h3 : 3 ≤ s
    · have hs : NeZero s := ⟨by omega⟩
      obtain ⟨c, a, b, h1, h2⟩ := bds (κ i) (𝒯.poly i) (hform i) (hcoef i) s h3 (χ i s hs)
        (hχ i s hs h3).1
      refine ⟨c, a, b, fun _ => ⟨?_, h2⟩⟩
      rw [hZ i s hs h3]
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h1
    · exact ⟨0, 0, 0, fun h => absurd h h3⟩
  choose c a b hab using hab
  -- one step
  let Bfin := max (max K 1) C
  have hKB : K ≤ Bfin := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨E, r, hE, hr, fin⟩ := fin L hL3 hdy σ Bfin (max K 1)
    ((zero_lt_one.trans_le (le_max_right K 1)).trans_le (le_max_left _ _)) (by positivity)
  have hcoef' : ∀ i, CoefBound (𝒯.poly i) σ Bfin := fun i p hp =>
    ⟨(hcoef i p hp).1, fun S => ((hcoef i p hp).2 S).trans hKB⟩
  have one : ∀ i, ∃ ℓ f₁ f₂ : ℝ, ∀ s : ℕ, 3 ≤ s →
      ∃ cₛ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ E * Real.exp (-r * s) ∧
        DriftExpansion
          (fun t => Z i (L * s) t - Z (i + 1) s (t / driftCoupling (𝒯.α i) (𝒯.ζ i) t))
          ((s : ℝ) ^ 2 * ℓ) cₛ ((s : ℝ) ^ 2 * f₁ + e₁) ((s : ℝ) ^ 2 * f₂ + e₂) := by
    intro i
    obtain ⟨j1, k0, -, -, -, pm, mt, _, axis⟩ := traj i
    have hsize := (decay i).1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _ : C ≤ Bfin))
    obtain ⟨ℓ, f₁, f₂, h⟩ := fin (κ i) (κ (i + 1)) (𝒯.poly i) (𝒯.poly (i + 1)) (T i)
      (T (i + 1)) (M i) (𝒯.α i) (𝒯.ζ i) (hform i) (hform (i + 1)) axis k0 hsize
      (hcoef' i) (hcoef' (i + 1)) ((hαζ i).trans (le_max_left _ _))
      (hloc i) (hloc (i + 1)) j1 (traj (i + 1)).1 pm mt
    refine ⟨ℓ, f₁, f₂, fun s h3 => ?_⟩
    have hs : NeZero s := ⟨by omega⟩
    have hLs : 3 ≤ L * s := h3.trans (Nat.le_mul_of_pos_left s (by omega))
    have hs' : NeZero (L * s) := ⟨by omega⟩
    obtain ⟨cₛ, e₁, e₂, h1, h2⟩ := h s h3 (χ i (L * s) hs') (χ (i + 1) s hs)
      (hχ i (L * s) hs' hLs).1 (hχ (i + 1) s hs h3).1
    refine ⟨cₛ, e₁, e₂, h1, ?_⟩
    rw [hZ i (L * s) hs' hLs, hZ (i + 1) s hs h3]
    exact h2
  have recu := hRec d L 𝒯.α 𝒯.ζ Z a b E r (by omega) (by omega) hE.le hr
    (fun i s h3 => ⟨c i s, (hab i s h3).1⟩) one
  -- the sums
  have hαD : ∀ i, |𝒯.α i| ≤ K := fun i =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hαζ i)
  obtain ⟨C', hC', sums⟩ := hSum d L K (5 * E) r ((4 + 2 ^ q) * B) q (by omega) (by omega) hK
    (by positivity) hr (by positivity)
  have growth : ∀ i s, 3 ≤ s →
      |driftTwoPeriods (a i) s| + |driftTwoPeriods (b i) s| ≤ (4 + 2 ^ q) * B * (s : ℝ) ^ q := by
    intro i s h3
    have g1 := (hab i s h3).2
    have g2 := (hab i (2 * s) (by omega)).2
    have t1 : ∀ x y : ℝ, |4 * x - y| ≤ 4 * |x| + |y| := fun x y => by
      calc |4 * x - y| ≤ |4 * x| + |y| := abs_sub _ _
        _ = _ := by rw [abs_mul]; norm_num
    have e : ((2 * s : ℕ) : ℝ) ^ q = 2 ^ q * (s : ℝ) ^ q := by push_cast; rw [mul_pow]
    rw [e] at g2
    unfold driftTwoPeriods
    have := t1 (a i s) (a i (2 * s))
    have := t1 (b i s) (b i (2 * s))
    linarith
  have sums := sums 𝒯.α 𝒯.ζ (fun i => driftTwoPeriods (a i)) (fun i => driftTwoPeriods (b i))
    hαD growth recu 3 le_rfl
  -- level zero
  have zero : ∀ (s : ℕ) [NeZero s], 3 ≤ s → a 0 s = driftMicroA d s ∧ b 0 s = driftMicroB d s := by
    intro s hs h3
    obtain ⟨-, -, -, c', h1⟩ := hDen d s (by omega) h3
    have h2 := (hab 0 s h3).1
    have e : Z 0 s = fun t => Real.log (partitionFn t⁻¹ s s (d + 1)) := by
      rw [hZ 0 s hs h3]
      funext t
      congr 1
      rw [(hχ 0 s hs h3).2 rfl]
      unfold driftPartition driftPartitionWeight partitionFn
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      have := (hZero (d + 1) s (by omega) h3).1 q t
      simp only [U, hT.base, 𝒯.poly_zero, this, one_mul]
      rw [torusEnergy_smul t⁻¹ q]
      congr 1; ring
    rw [e] at h2
    exact (hExp.1 _ _ _ _ _ _ _ _ _ h2 h1).2.2
  refine assembleDriftCoefficientRate hSlopes hLimit (n := d + 1) (by omega) (by omega)
    𝒯.α 𝒯.ζ C ρ (C' * (3 : ℕ) ^ (2 * q)) hC.le hρ hρ1 (by positivity) (fun i => (decay i).2.2)
    (driftTwoPeriods (a 0)) (driftTwoPeriods (b 0)) ?_ ?_
  · intro s _ _ h3
    obtain ⟨z1, z2⟩ := zero s h3
    obtain ⟨z3, z4⟩ := zero (2 * s) (by omega)
    simp only [driftTwoPeriods, z1, z2, z3, z4, Nat.add_sub_cancel, and_self]
  · intro k
    have := sums k
    simpa only [Nat.add_sub_cancel] using this

end SigmaModel
