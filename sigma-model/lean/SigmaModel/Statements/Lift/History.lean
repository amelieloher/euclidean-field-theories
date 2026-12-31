module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Statements.Loc.Chords
public import SigmaModel.Statements.Loc.Prefix
public import SigmaModel.Statements.Bg.Laws.MaximalCoupling
public import SigmaModel.Statements.Bg.Sphere.ShortestRotation

/-!
# Forward integration and resampling

x.s1011.hist, L3807–L3813; l.lift.resample, L3816–L3845. Reverse kernels and marginal
identities use the existing Loc statements. The corrected statement supplies the side bounds for the chord
estimates on the extended history.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel

/-- x.s1011.hist, L3807–L3813. `LocHistoryKernels` and `LocHistoryMarginals` give
probability kernels and the microscopic marginal. Fubini gives the explicit forward
conditioner. A real test in L¹ gives integrability on almost every fibre. -/
def LiftHistory.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain),
      X.IsCompatible g J → (∀ i < J, (g i).IsRegular A ∧ 0 < b i) →
      let μ := X.locHistoryLaw (n := n) g b β J
      let μ₀ := X.locMarginal (n := n) g b β 0
      (∀ q : Config (X.Grp 0) n, IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q)) ∧
      ∀ (f : X.LocHistory J n → ℝ), Integrable f μ →
        (∀ᵐ q ∂μ₀, Integrable (fun V => f (Fin.cases q V)) (X.liftFutureLaw g b q)) ∧
        Integrable (X.liftHat g b f) μ₀ ∧
        ∀ S : Set (Config (X.Grp 0) n), MeasurableSet S →
          (∫ q in S, X.liftHat g b f q ∂μ₀) = ∫ h in (fun h => h 0) ⁻¹' S, f h ∂μ

/-- The common rectangle data from the Section 8 prefix. The margin is at m₀ and
the history extends to J. The prefix is available at every admitted length (L3809). -/
def LiftRegularHistory {n L : ℕ} (K : StepRules) (H P D C_L M₀ β Pper : ℝ)
    (s : StepScales n) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)] (J m₀ : ℕ) : Prop :=
  let X := rectChain t w
  LocChordScales s L P D H M₀ β b B ∧
    X.IsAdmitted K.grid s C_L J ∧ 3 ≤ t 0 ∧ 3 ≤ w 0 ∧ m₀ < J ∧
    (∃ j, J ≤ j ∧ LocMarginAt L s.N m₀ j (t 0) (w 0) (B m₀) Pper) ∧
    ∀ j ≤ s.N, K.HasPrefix s C_L β b Y j

section RegularHistory

variable {n L : ℕ} {K : StepRules} {H P D C_L M₀ β Pper : ℝ} {s : StepScales n} {b B : ℕ → ℝ}
  {Y : ℕ → BulkPart ℝ n} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)] {J m₀ : ℕ}

/-- The densities of the history are available. -/
theorem LiftRegularHistory.available
    (h : LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀) :
    K.IsAvailable s β b Y J (rectChain t w) :=
  (h.2.2.2.2.2.2 J h.2.1.le).2 _ h.2.1

/-- Restriction of the history to a shorter length which still contains `m₀`. -/
theorem LiftRegularHistory.restrict {J' : ℕ} (hJ : J' ≤ J) (hm : m₀ < J')
    (h : LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀) :
    LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J' m₀ := by
  obtain ⟨h1, h2, h3, h4, -, ⟨j, hj, hmg⟩, h6⟩ := h
  exact ⟨h1, ⟨hJ.trans h2.le, fun i hi => h2.compatible i (hi.trans_le hJ),
    fun i hi => h2.long i (hi.trans hJ)⟩, h3, h4, hm, ⟨j, hJ.trans hj, hmg⟩, h6⟩

/-- Build the Lift history from the common Drift setup and rectangle geometry (L3809). -/
theorem RegularSetup.liftRegularHistory {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {F : FormClass}
    {cg cs Cst : ℝ} {σ : ℕ → ℕ → ℝ} {κ : ℕ → Lattice → ℝ}
    {Cf : ℕ → Lattice → Lattice → ℝ} {O : ℕ → StepOps Lattice Lattice}
    {ε : ℕ → EdgeCoef}
    (setup : RegularSetup φ K s Ag F cg cs Cst C_L σ β M₀ b B Y κ Cf O ε)
    (hs : s = ⟨L, H, P, D, gridTop n L H β⟩)
    (hadm : (rectChain t w).IsAdmitted K.grid s C_L J)
    (ht : 3 ≤ t 0) (hw : 3 ≤ w 0) (hm : m₀ < J)
    (hmargin : ∃ j, J ≤ j ∧ LocMarginAt L s.N m₀ j (t 0) (w 0) (B m₀) Pper) :
    LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀ := by
  exact ⟨⟨hs, by simpa only [hs] using setup.beta_ge, setup.strength_zero,
    fun i hi => by
      have hL : s.L = L := congrArg StepScales.L hs
      simpa only [hL] using setup.strength i (by simpa only [hs] using hi)⟩,
    hadm, ht, hw, hm, hmargin, setup.prefix⟩

end RegularHistory

/-- `LocPrefixExtension` gives an admitted rectangle past the lags at every `k ≤ m₀` (L3809). -/
theorem liftRegularHistory_exists (hE : LocPrefixExtension.Stmt) {n L : ℕ} [NeZero L] (hn : 3 ≤ n)
    (hL : 2 ≤ L) {φ : ℝ → ℝ} (P D C_L H M₀ Q C₁ : ℝ)
    (hM₀ : 0 ≤ M₀) (hH : 2 ≤ H) (hQ : 0 < Q) (hC₁ : 0 < C₁) (Pper : ℝ)
    (hP : Q + 3 < Pper) : ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (K : StepRules) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (s : StepScales n),
      K.grid = (fun _ => ordinaryGrid φ L) → LocChordScales s L P D H M₀ β b B →
      (∀ j ≤ s.N, K.HasPrefix s C_L β b Y j) →
      ∀ (m₀ j t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → B₀ ≤ B m₀ →
      LocMarginAt L s.N m₀ j t w (B m₀) Pper →
      ∃ (J : ℕ) (T W : ℕ → ℕ) (_ : ∀ k, NeZero (T k)) (_ : ∀ k, NeZero (W k)),
        T 0 = t ∧ W 0 = w ∧ (∀ k ≤ m₀, k + locLag C₁ (b k) + 2 ≤ J) ∧
        LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y T W J m₀ := by
  obtain ⟨B₀, hB₀, h⟩ := hE n L hn hL (max C_L 3) (le_max_right _ _) P D M₀ H hM₀ hH
    Q C₁ hQ hC₁ Pper hP
  refine ⟨B₀, hB₀, ?_⟩
  intro K β b B Y s hg hsc hY m₀ j t w _ _ ht hw hB hm
  have hsc' := hsc
  obtain ⟨hs, hβ, -, hst⟩ := hsc
  subst hs
  obtain ⟨J, hJ, hlag, hk⟩ := h β hβ B b (fun k hk => (hst k hk).2) m₀ j t w ht hw hB hm
  obtain ⟨t', rfl⟩ := (pow_dvd_pow L hJ).trans hm.2.2.1
  obtain ⟨w', rfl⟩ := (pow_dvd_pow L hJ).trans hm.2.2.2.1
  have it : NeZero t' := ⟨fun h => NeZero.ne (L ^ J * t') (by simp [h])⟩
  have iw : NeZero w' := ⟨fun h => NeZero.ne (L ^ J * w') (by simp [h])⟩
  have side (u : ℕ) {k : ℕ} (hk : k ≤ J) :
      ((L ^ J * u : ℕ) : ℝ) / (L : ℝ) ^ k = (L : ℝ) ^ (J - k) * u := by
    have h0 : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
    rw [div_eq_iff h0]; push_cast
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
  refine ⟨J, towerSide L t' J, towerSide L w' J, inferInstance, inferInstance, rfl, rfl,
    hlag, hsc', ?_, ht, hw, by have := hlag m₀ le_rfl; omega, ⟨j, hJ, hm⟩, hY⟩
  rw [hg]
  refine rectChain_isAdmitted φ L t' w' J _ C_L (hJ.trans hm.2.1) fun k hkJ => ?_
  obtain ⟨-, -, -, h1, h2⟩ := hk k hkJ
  rw [side _ hkJ] at h1 h2
  have := mul_le_mul_of_nonneg_right (le_max_left C_L 3) (Nat.cast_nonneg (α := ℝ)
    ((⟨L, H, P, D, gridTop n L H β⟩ : StepScales n).M k))
  exact ⟨this.trans h1, this.trans h2⟩

/-- `liftRegularHistory_exists` for a square, with one side function for both coordinates. -/
theorem squareHistory_exists (hE : LocPrefixExtension.Stmt) {n L : ℕ} [NeZero L] (hn : 3 ≤ n)
    (hL : 2 ≤ L) {φ : ℝ → ℝ} (P D C_L H M₀ Q C₁ : ℝ)
    (hM₀ : 0 ≤ M₀) (hH : 2 ≤ H) (hQ : 0 < Q) (hC₁ : 0 < C₁) (Pper : ℝ)
    (hP : Q + 3 < Pper) : ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (K : StepRules) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (s : StepScales n),
      K.grid = (fun _ => ordinaryGrid φ L) → LocChordScales s L P D H M₀ β b B →
      (∀ j ≤ s.N, K.HasPrefix s C_L β b Y j) →
      ∀ (m₀ j t : ℕ) [NeZero t], 3 ≤ t → B₀ ≤ B m₀ →
      LocMarginAt L s.N m₀ j t t (B m₀) Pper →
      ∃ (J : ℕ) (T : ℕ → ℕ) (_ : ∀ k, NeZero (T k)),
        T 0 = t ∧ (∀ k ≤ m₀, k + locLag C₁ (b k) + 2 ≤ J) ∧
        LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y T T J m₀ := by
  obtain ⟨B₀, hB₀, h⟩ := hE n L hn hL (max C_L 3) (le_max_right _ _) P D M₀ H hM₀ hH
    Q C₁ hQ hC₁ Pper hP
  refine ⟨B₀, hB₀, ?_⟩
  intro K β b B Y s hg hsc hY m₀ j t _ ht hB hm
  have hsc' := hsc
  obtain ⟨hs, hβ, -, hst⟩ := hsc
  subst hs
  obtain ⟨J, hJ, hlag, hk⟩ := h β hβ B b (fun k hk => (hst k hk).2) m₀ j t t ht ht hB hm
  obtain ⟨t', rfl⟩ := (pow_dvd_pow L hJ).trans hm.2.2.1
  have it : NeZero t' := ⟨fun h => NeZero.ne (L ^ J * t') (by simp [h])⟩
  have side (u : ℕ) {k : ℕ} (hk : k ≤ J) :
      ((L ^ J * u : ℕ) : ℝ) / (L : ℝ) ^ k = (L : ℝ) ^ (J - k) * u := by
    have h0 : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
    rw [div_eq_iff h0]; push_cast
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
  refine ⟨J, towerSide L t' J, inferInstance, rfl,
    hlag, hsc', ?_, ht, ht, by have := hlag m₀ le_rfl; omega, ⟨j, hJ, hm⟩, hY⟩
  rw [hg]
  refine rectChain_isAdmitted φ L t' t' J _ C_L (hJ.trans hm.2.1) fun k hkJ => ?_
  obtain ⟨-, -, -, h1, -⟩ := hk k hkJ
  rw [side _ hkJ] at h1
  have := mul_le_mul_of_nonneg_right (le_max_left C_L 3) (Nat.cast_nonneg (α := ℝ)
    ((⟨L, H, P, D, gridTop n L H β⟩ : StepScales n).M k))
  exact ⟨this.trans h1, this.trans h1⟩

/-- l.lift.resample, the full result (L3816–L3821, L3823–L3845).
Inputs: `LiftHistory`, `LocPrefixExtension`, `LocChords`, `Bg.CondLawDisintegration`,
`Bg.ShortestRotationCoupling` and `Bg.MaximalCoupling`. Fubini and Jensen supply the
moments of both averages. The squares are whole blocks with wrapping permitted. -/
def LiftResample.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ),
      LocRegularRules K φ L A C_L σpoly →
    ∀ P D H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ p a : ℝ, 2 ≤ p → 0 < a →
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      let μ₀ := X.locMarginal (n := n) K.grid b β 0
      ∀ (l k : ℕ), l ≤ k → k ≤ m₀ →
      ∀ (S : Finset (X.Grp (0 + l))), S.card ≤ 18 →
      ∀ (f : X.LocHistory J n → ℝ), X.IsLocFuture k f →
        MemLp f (ENNReal.ofReal (2 * p)) μ →
        let Dsites := X.liftResamplingSites K.grid l S
        let fhat := X.liftHat K.grid b f
        let Δ := fhat - liftExteriorAvg β Dsites fhat
        MemLp Δ (ENNReal.ofReal p) μ₀ ∧
        eLpNorm Δ (ENNReal.ofReal p) μ₀ ≤
          ENNReal.ofReal (C * (1 + (k - l : ℕ)) ^ (-a)) *
            eLpNorm f (ENNReal.ofReal (2 * p)) μ


/-- Both marginals are histories. The output marginal conditional on the first microscopic
configuration has the resampled forward mean at that configuration. This is the weak form
used before taking the two-moment Hölder estimate at L3844. -/
def LiftResamplePair {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (ν : Measure (X.LocHistory J n × X.LocHistory J n))
    (avg : (X.LocHistory J n → ℝ) → Config (X.Grp 0) n → ℝ) : Prop :=
  let μ := X.locHistoryLaw (n := n) g b β J
  let μ₀ := X.locMarginal (n := n) g b β 0
  ν.map Prod.fst = μ ∧ ν.map Prod.snd = μ ∧
  ∀ f : X.LocHistory J n → ℝ, Integrable f μ → Integrable (avg f) μ₀ ∧
    ∀ S : Set (Config (X.Grp 0) n), MeasurableSet S →
      (∫ v in (fun v : X.LocHistory J n × X.LocHistory J n => v.1 0) ⁻¹' S, f v.2 ∂ν) =
        ∫ q in S, avg f q ∂μ₀

/-- Common setting of the initial and coalesced pair. The offset squares are whole
blocks, and the two histories have the same original law. -/
def LiftResampleCouplingLaw (merged : Bool) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ),
      LocRegularRules K φ L A C_L σpoly →
    ∀ P D H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ a : ℝ, 0 < a →
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      let X := rectChain t w
      ∀ (l k : ℕ), l ≤ k → k ≤ m₀ →
      ∀ (S : Finset (X.Grp (0 + l))), S.card ≤ 18 →
      ∀ (hl : l ≤ J),
      let il : Fin (J + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
      let Dsites := X.liftResamplingSites K.grid l S
      ∃ ν : Measure (X.LocHistory J n × X.LocHistory J n),
        LiftResamplePair X K.grid b β ν (fun f => liftExteriorAvg β Dsites (X.liftHat K.grid b f)) ∧
        if merged then
          ν {v | ∃ j : Fin (J + 1), k ≤ j.val ∧ v.1 j ≠ v.2 j} ≤
            ENNReal.ofReal (C * (1 + (k - l : ℕ)) ^ (-a))
        else
          (∀ᵐ v ∂ν, ∀ x : X.Grp (0 + l), x ∉ S →
            v.1 il (cast (congrArg X.Grp (Nat.zero_add l)) x) =
            v.2 il (cast (congrArg X.Grp (Nat.zero_add l)) x)) ∧
          let Δ := fun v : X.LocHistory J n × X.LocHistory J n =>
            let r : ℝ≥0 := Finset.univ.sup fun x : X.Grp l =>
              (‖(v.1 il x : Amb n) - v.2 il x‖).toNNReal
            (r : ℝ)
          Integrable Δ ν ∧ (∫ v, Δ v ∂ν) ≤ C * (B l) ^ (-(1 / 2 : ℝ))

/-- l.lift.resample, initial pair (L3823–L3829). Independent resampling uses
`condLaw`, and common observations leave every unaffected block equal. The
expected longest chord follows by paths to the unchanged exterior. -/
def LiftResampleInitial.Stmt : Prop := LiftResampleCouplingLaw false

/-- l.lift.resample, probability of disagreement (L3830–L3844).
After the length tests, the two block coupling steps first contract and then
merge the histories. Once coupled, all later spins are shared. -/
def LiftResampleCoupled.Stmt : Prop := LiftResampleCouplingLaw true
end SigmaModel



