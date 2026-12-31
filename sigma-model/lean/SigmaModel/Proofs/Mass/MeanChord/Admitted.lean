module

public import SigmaModel.Statements.Mass.Local
public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Select an admitted history for L6257–L6262, retaining the period and the
shorter tower's side sequence for the mean comparison. -/

public section

namespace SigmaModel.MassMeanChord

/-- The full-period case can be handled directly, with its own margin.
-/
theorem select_period (hperiod : MassLocalPeriod.Stmt)
    {n L mStar : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hdy : IsDyadic L)
    {H a C₀ : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ mStar) (ha : 0 < a) (hC : 0 ≤ C₀)
    (h : ℕ) (hh : 1 ≤ h) {Pper : ℝ} (hP : 0 < Pper) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ),
      MassGridData n L H β B j → B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R →
      let i := j + h + 2
      i ≤ gridTop n L H β ∧ B j / 2 ≤ B i ∧
      ((h + 2 : ℕ) : ℝ) ≤ (B i) ^ (2 / 3 : ℝ) ∧
      4 * (10 * L ^ h * L ^ j + 2) ≤ R ∧
      ∃ P : ℕ, 3 ≤ P ∧
      (P = R ∨ ((∃ pr : ℝ, IsPressure n β pr ∧ MassPressureWindow n β pr C₀ R) ∧
        IsDyadic P ∧ (R : ℝ) / Real.sqrt 2 ≤ P ∧ (P : ℝ) ≤ Real.sqrt 2 * R)) ∧
      ∀ k ≤ i, LocMargin L (gridTop n L H β) k P P (B k) Pper := by
  obtain ⟨B₀, hB₀, hp⟩ := hperiod n L hn hL hdy H hH mStar hm a C₀ ha hC h hh Pper hP
  obtain ⟨B₁, hB₁, hf⟩ := LocFullPeriodMargin.proof n L hn hL H hH mStar hm Pper hP
  refine ⟨max B₀ (2 * B₁), hB₀.trans (le_max_left _ _), fun β B j R hg hb hR => ?_⟩
  obtain ⟨hi, hbhalf, h23, hl, P, hP3, hPR, hmar⟩ :=
    hp β B j R hg ((le_max_left _ _).trans hb) hR
  refine ⟨hi, hbhalf, h23, hl, ?_⟩
  obtain ⟨hR3, _, hside⟩ := hR
  rcases hside with hw | hwin
  · refine ⟨R, hR3, Or.inl rfl, fun k hk => ⟨_, hf β hg.1 k (hk.trans hi) _
      (hg.2.2 k (hk.trans hi)) ?_ R R hw hw⟩⟩
    have h1 := SpinPredictionBounds.remaining_anti hn hL (hg.2.2 k (hk.trans hi))
      (hg.2.2 _ hi) hk
    have h2 := (le_max_right _ _).trans hb
    linarith
  · exact ⟨P, hP3, hPR.imp id fun h => ⟨hwin, h⟩, hmar⟩

/-- Reading the tower at an earlier terminal level gives the same sides. -/
theorem tower_short {L r i j : ℕ} (hj : j ≤ i) :
    ∀ k ≤ j, towerSide L (towerSide L r i j) j k = towerSide L r i k := by
  intro k hk
  unfold towerSide
  rw [← mul_assoc, ← pow_add, show j - k + (i - j) = i - k by omega]

/-- From the side estimates on the prefix extension, build an ordinary tower of the
desired length, and keep all its scalar side bounds. -/
theorem tower_admission {n L i J R d : ℕ} [NeZero L]
    {s : StepScales n} {A : ℝ}
    (hR : 0 < R) (hi : i ≤ J) (hJ : J ≤ d) (hd : L ^ d ∣ R)
    (hl : ∀ k ≤ J, A * s.M k ≤ (R : ℝ) / (L : ℝ) ^ k) :
    ∃ r : ℕ, 0 < r ∧ R = towerSide L r i 0 ∧
      ∀ k ≤ i, A * s.M k ≤ (L : ℝ) ^ (i - k) * r := by
  obtain ⟨r, hr⟩ := (pow_dvd_pow L (hi.trans hJ)).trans hd
  have hL : 0 < L := NeZero.pos L
  refine ⟨r, by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hr; omega, ?_, ?_⟩
  · simpa [towerSide] using hr
  · intro k hk
    have h := hl k (hk.trans hi)
    rw [hr, Nat.cast_mul, Nat.cast_pow] at h
    have he : (L : ℝ) ^ i * r / (L : ℝ) ^ k = (L : ℝ) ^ (i - k) * r := by
      apply (div_eq_iff (by positivity : (L : ℝ) ^ k ≠ 0)).2
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
    simpa only [he] using h

/-- The side bounds of an ordinary tower imply admission of its shorter tower. -/
theorem tower_short_admitted {n L r J j : ℕ} [NeZero L] [NeZero r]
    {s : StepScales n} {A : ℝ} (φ : ℝ → ℝ) (hj : j ≤ J) (hJN : J ≤ s.N)
    (hside : ∀ i ≤ J, A * s.M i ≤ (L : ℝ) ^ (J - i) * r) :
    (rectChain (towerSide L (towerSide L r J j) j)
      (towerSide L (towerSide L r J j) j)).IsAdmitted
      (fun _ => ordinaryGrid φ L) s A j := by
  apply rectChain_isAdmitted φ L _ _ j s A (hj.trans hJN)
  intro i hi
  have hle : A * s.M i ≤ (towerSide L r J i : ℝ) := by
    simpa [towerSide] using hside i (hi.trans hj)
  rw [← tower_short hj i hi] at hle
  simpa [towerSide] using And.intro hle hle

/-- A setup can use any sequence satisfying the same remaining-stiffness identities. -/
theorem setup_remaining {n : ℕ} {φ : ℝ → ℝ} {K : StepRules} {s : StepScales n}
    {Ag : ℕ → ℝ} {F : FormClass} {cg cs Cst A : ℝ} {σ : ℕ → ℕ → ℝ} {β M₀ : ℝ}
    {b B B' : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ}
    {Cfree : ℕ → Lattice → Lattice → ℝ} {O : ℕ → StepOps Lattice Lattice}
    {ε : ℕ → EdgeCoef} (hn : 3 ≤ n)
    (hs : RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B' Y κ Cfree O ε)
    (hB : ∀ i ≤ s.N, IsRemaining n β ((s.L : ℝ) ^ i) (B i)) :
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ Cfree O ε := by
  refine { hs with strength := fun i hi => ?_ }
  have he := isRemaining_unique hn (hs.strength i hi).2.1 (hB i hi)
  simpa only [he] using hs.strength i hi

end SigmaModel.MassMeanChord
