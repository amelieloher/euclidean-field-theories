module

public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Statements.Loc.Chords
public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Statements.Bg.Sphere.ZonalSmoothing

/-!
# Approximation of the true action by local formulas

u.s89.rough-action and l.spin.action (L3254–L3285). The corrected statement supplies the
bulk families before folding. The six-jet estimate and the approximation of
the score are kept separate from the higher-order moderate estimate.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

/-- The strength and regularity data used at one level. Use the Step prefix
at every admitted length. The bulk forms start at the nearest-neighbour form. -/
def SpinActionInput {n : ℕ} (K : StepRules) (s : StepScales n) (F : FormClass)
    (κ : ℕ → Lattice → ℝ) (σpoly : ℕ → ℕ → ℝ) (A β : ℝ) (b : ℕ → ℝ)
    (Y : ℕ → BulkPart ℝ n) : Prop :=
  (∀ j ≤ s.N, K.HasPrefix s A β b Y j) ∧ κ 0 = laplaceForm ∧ b 0 = β ∧ K.poly 0 = 0 ∧
    (∀ i < s.N, (K.grid i).side = s.L ∧ (K.grid i).IsLawful) ∧
    (∀ i ≤ s.N, IsForm F (κ i) ∧ CoefBound (K.poly i) σpoly A ∧ s.InRange i (b i) ∧
      EdgeCoef.IsRoot (fun z μ ν => K.geom.edge i (toPlane z) μ ν)
        (κ i) K.geom.c₀ F.rate A)

/-- Score estimate measured in `TorusChain.locMarginal`. The inputs from the
Loc prefix are positivity, smoothness and the bounds on rotation derivatives.
An order-one word tests any tangential site derivative with a unit generator. -/
def SpinScoreLe {n : ℕ} (K : StepRules) (X : TorusChain) (β : ℝ) (b : ℕ → ℝ)
    (i : ℕ) (A : Lattice → Config Lattice n → ℝ) (p : ℝ≥0) (E : ℝ) : Prop :=
  ∀ w : LocWord (X.Grp i) n, w.length = 1 → w.IsUnit →
    let score := locWordDeriv w (fun q => X.locAction K.grid b β i q -
      spinActionFold (X.per i) A q)
    StronglyMeasurable score ∧
      eLpNorm score (p : ℝ≥0∞) (X.locMarginal K.grid b β i) ≤ ENNReal.ofReal E

/-- u.s89.rough-action, L3265–L3274.
Inputs: `SpinActionInput`, the short-chord event and score bounds of Loc.
The error is stated at every inverse power so smoothing can use a higher power. -/
def SpinRoughAction.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ (Agrid : ℕ → ℝ) (F : FormClass),
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (P D H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ M : ℝ, 0 < M →
    ∃ (C : ℝ≥0 → ℝ) (P₀ : ℝ), (∀ p ≥ 1, 0 < C p) ∧ 0 < P₀ ∧
      ∀ (Pper : ℝ), P₀ ≤ Pper → ∃ b₀ : ℝ, 1 < b₀ ∧
      ∀ (β : ℝ) (N : ℕ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (κ : ℕ → Lattice → ℝ),
        let s : StepScales n := ⟨L, H, P, D, N⟩
        SpinActionInput K s F κ σpoly A β b Y → LocChordScales s L P D H M₀ β b B →
        ∀ i ≤ N, b₀ ≤ B i →
        ∀ σ : ℝ, 1 + Real.log (b i) / 2 ≤ σ → σ ≤ 2 * (1 + Real.log (b i)) →
        ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
          let X := rectChain t w
          X.IsAdmitted K.grid s A i →
          LocMargin L N i (t 0) (w 0) (B i) Pper →
          let U := fun x q => spinActionMain K i σ (b i) (κ i) x q +
            (if i = 0 then 0 else spinActionRough (Y i) (s.M i) (s.u i) σ x q)
          ∀ p ≥ 1, SpinScoreLe K X β b i U p (C p * (b i) ^ (-M))

/-- l.spin.action, L3254–L3260, proof L3275–L3285.
Inputs: `SpinRoughAction`, `Bg.SignedDilations`, `Bg.ZonalSmoothingWeighted`
and the Loc rotation estimates. The score is measurable by `LocActionDerivative` and smooth
smoothing. One remainder at accuracy `M` serves every period and moment (L3990–L3995,
L4064–L4068). The comparable logarithmic cutoffs include both the Spin and Lift choices.
Derivative exponents precede the accuracy in `Bg.ModerateRot`. -/
def SpinActionSmoothing.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ (Agrid : ℕ → ℝ) (F : FormClass),
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (P D H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∃ (d : ℕ → ℕ), ∀ M : ℝ, 0 < M →
      ∃ (Cjet : ℕ → ℝ) (Cscore : ℝ≥0 → ℝ) (P₀ : ℝ),
      (∀ r, 0 < Cjet r) ∧ (∀ p ≥ 1, 0 < Cscore p) ∧ 0 < P₀ ∧
      ∀ (Pper : ℝ), P₀ ≤ Pper → ∃ b₀ : ℝ, 1 < b₀ ∧
      ∀ (β : ℝ) (N : ℕ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (κ : ℕ → Lattice → ℝ),
        let s : StepScales n := ⟨L, H, P, D, N⟩
        SpinActionInput K s F κ σpoly A β b Y → LocChordScales s L P D H M₀ β b B →
        ∀ i ≤ N, b₀ ≤ B i →
        ∀ σ : ℝ, 1 + Real.log (b i) / 2 ≤ σ → σ ≤ 2 * (1 + Real.log (b i)) →
          let S := spinActionPatch σ 0
          ∃ R : (S → Amb n) → ℝ, ContDiff ℝ ∞ R ∧ (i = 0 → R = 0) ∧
            (∀ q : Config S n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
              R (Bg.ambientConfig (rotConfig g q)) = R (Bg.ambientConfig q)) ∧
            (∀ (w : LocWord S n) (q : Config S n), w.IsUnit →
              |Bg.rotWord w R (Bg.ambientConfig q)| ≤ Cjet w.length * (b i) ^ d w.length) ∧
            (∀ (w : LocWord S n) (q : Config S n), w.IsUnit → w.length ≤ 6 →
              spinNoise (b i) ^ w.length * |Bg.rotWord w R (Bg.ambientConfig q)| ≤
                Cjet 6 * spinNoise (b i) ^ 6 * σ ^ d 6) ∧
            (∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
              let X := rectChain t w
              X.IsAdmitted K.grid s A i →
              LocMargin L N i (t 0) (w 0) (B i) Pper →
              ∀ p ≥ 1, SpinScoreLe K X β b i
                (fun x q => spinActionMain K i σ (b i) (κ i) x q + spinActionTranslate R x q)
                p (Cscore p * (b i) ^ (-M)))

/-- l.spin.action, L3259 and L3267. The restored diagonal preserves zero mass
and the error in the kernel has an exponential absolute sum. Input: `IsForm`. -/
def SpinActionKernelSpec.Stmt : Prop :=
  ∀ F : FormClass, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ κ : Lattice → ℝ, IsForm F κ → ∀ σ ≥ 1,
    let K := spinActionKernel σ κ
    (∀ z, K (-z) = K z) ∧ HasSum K 0 ∧
    Summable (fun z => |K z - κ z|) ∧
      (∑' z, |K z - κ z|) ≤ C * Real.exp (-c * σ ^ 5)

/-- l.spin.action, L3259–L3260 and L3280–L3285. Bound the explicit part of the
whole unscaled action through each site rotation of positive order. The
remainder's estimate is `SpinActionSmoothing`. Inputs: the weighted kinetic
and polynomial coefficients and `Bg.RotDerivBounds`. -/
def SpinActionMainDerivatives.Stmt : Prop :=
  ∀ (n r : ℕ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ) (A : ℝ), 0 < A →
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (b σ : ℝ), 1 ≤ b → 1 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
    ∀ (K : StepRules) (i : ℕ) (κ : Lattice → ℝ), IsForm F κ →
    CoefBound (K.poly i) σpoly A →
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G), T.Long (4 * σ ^ 6) →
    ∀ (w : LocWord G n) (q : Config G n), w.IsUnit → w.length = r + 1 →
      |locWordDeriv w (spinActionFold T (spinActionMain K i σ b κ)) q| ≤ C * b ^ d

/-- What the proofs of Section 9 take from the prefix. A period with the margin at level `i` carries
a history through `J ≤ N`, past the lag of `LocWeightedChords`, which is admitted and
available. The side bounds from `LocPrefixExtension` hold through `J`. -/
theorem SpinActionInput.extend (hE : LocPrefixExtension.Stmt) {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ}
    (L : ℕ) [NeZero L] (hL : 3 ≤ L) (h4 : 4 ∣ L) (A P D C H : ℝ)
    (hC : 0 ≤ C) (hH : 2 ≤ H) (E C₁ : ℝ) (hE0 : 0 < E) (hC₁ : 0 < C₁)
    (Pper : ℝ) (hP : E + 3 < Pper) : ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (K : StepRules) (F : FormClass) (κ : ℕ → Lattice → ℝ) (σpoly : ℕ → ℕ → ℝ) (β : ℝ)
      (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (s : StepScales n),
      K.grid = (fun _ => ordinaryGrid φ L) → SpinActionInput K s F κ σpoly A β b Y →
      LocChordScales s L P D H C β b B →
      ∀ (i t w : ℕ) [NeZero t] [NeZero w], B₀ ≤ B i → LocMargin L s.N i t w (B i) Pper →
      ∃ (J t' w' : ℕ) (_ : NeZero t') (_ : NeZero w'),
      J ≤ s.N ∧ t = L ^ J * t' ∧ w = L ^ J * w' ∧
        i + locLag C₁ (b i) + 2 ≤ J ∧
        (rectChain (towerSide L t' J) (towerSide L w' J)).IsAdmitted K.grid s A J ∧
        K.IsAvailable s β b Y J (rectChain (towerSide L t' J) (towerSide L w' J)) ∧
        (∀ k ≤ J, (b k) ^ E ≤ (towerSide L t' J k : ℝ) ∧
          (b k) ^ E ≤ (towerSide L w' J k : ℝ)) ∧
        ∀ k < J, 4 ∣ towerSide L t' J k ∧ 4 ∣ towerSide L w' J k := by
  obtain ⟨B₀, hB₀, h⟩ :=
    hE n L hn (by omega) (max A 3) (le_max_right _ _) P D C H hC hH E C₁ hE0 hC₁ Pper hP
  refine ⟨B₀, hB₀, ?_⟩
  intro K F κ σpoly β b B Y s hg hin hsc i t w _ _ hB ⟨j, hm⟩
  obtain ⟨hs, hβ, -, hst⟩ := hsc
  subst hs
  have hLpos : 0 < L := by omega
  have h3 {u : ℕ} [NeZero u] (hu : L ^ j ∣ u) : 3 ≤ u :=
    (hL.trans (Nat.le_self_pow (by have := hm.1; omega) L)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne u)) hu)
  obtain ⟨J, hJ, hlag, hk⟩ := h β hβ B b (fun k hk => (hst k hk).2) i j t w (h3 hm.2.2.1)
    (h3 hm.2.2.2.1) hB hm
  have hJN := hJ.trans hm.2.1
  obtain ⟨t', rfl⟩ := (pow_dvd_pow L hJ).trans hm.2.2.1
  obtain ⟨w', rfl⟩ := (pow_dvd_pow L hJ).trans hm.2.2.2.1
  have it : NeZero t' := ⟨fun h => NeZero.ne (L ^ J * t') (by simp [h])⟩
  have iw : NeZero w' := ⟨fun h => NeZero.ne (L ^ J * w') (by simp [h])⟩
  have side (u : ℕ) {k : ℕ} (hk : k ≤ J) :
      ((L ^ J * u : ℕ) : ℝ) / (L : ℝ) ^ k = (L : ℝ) ^ (J - k) * u := by
    have h0 : (L : ℝ) ^ k ≠ 0 := by positivity
    rw [div_eq_iff h0]; push_cast
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
  let s₀ : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
  have adm : ∀ k ≤ J, A * s₀.M k ≤ (L : ℝ) ^ (J - k) * t' ∧
      A * s₀.M k ≤ (L : ℝ) ^ (J - k) * w' := by
    intro k hkJ
    obtain ⟨-, -, -, h1, h2⟩ := hk k hkJ
    rw [side _ hkJ] at h1 h2
    have := mul_le_mul_of_nonneg_right (le_max_left A 3)
      (Nat.cast_nonneg (α := ℝ) ((⟨L, H, P, D, gridTop n L H β⟩ : StepScales n).M k))
    exact ⟨this.trans h1, this.trans h2⟩
  have hadm := rectChain_isAdmitted φ L t' w' J _ A hJN adm
  refine ⟨J, t', w', it, iw, hJN, rfl, rfl, hlag i le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [hg]
    exact hadm
  · exact (hin.1 J hJN).2 _ (by rw [hg]; exact hadm)
  · intro k hkJ
    obtain ⟨d1, d2, hb, -, -⟩ := hk k hkJ
    have key (u : ℕ) [NeZero u] (hu : L ^ (j - k) ∣ L ^ J * u / L ^ k) :
        (b k) ^ E ≤ (towerSide L u J k : ℝ) := by
      have e : L ^ J * u / L ^ k = L ^ (J - k) * u := by
        rw [← Nat.sub_add_cancel hkJ, pow_add, mul_right_comm, Nat.mul_div_cancel _ (by positivity),
          Nat.sub_add_cancel hkJ]
      rw [e] at hu
      have h1 : L ^ (j - k) ≤ L ^ (J - k) * u :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (by positivity) (NeZero.ne u))) hu
      refine hb.trans ?_
      unfold towerSide
      exact_mod_cast h1
    exact ⟨key t' d1, key w' d2⟩
  · intro k hk
    have hd : 4 ∣ L ^ (J - k) :=
      h4.trans (by simpa using pow_dvd_pow L (show 1 ≤ J - k by omega))
    exact ⟨Nat.dvd_mul_right_of_dvd hd _, Nat.dvd_mul_right_of_dvd hd _⟩

end SigmaModel

