module

public import SigmaModel.Proofs.Loc.Chords.ChordStep
public import SigmaModel.Proofs.Loc.Chords.Rows
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Statements.Loc.ChordScore
public import SigmaModel.Statements.Loc.DerivativeAssembly

/-! The spatial and parent chord estimates at one level (L3090–L3099). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocChordWindow

private theorem predictionOne (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i : ℕ) (x Y : Lattice) : predChain g C i 1 x Y = (g i).pred (C i) x Y := by
  classical
  simp only [predChain, kerMul, kerOne, Nat.add_zero, ite_mul, one_mul, zero_mul]
  simp only [eq_comm (a := x), tsum_ite_eq]

private theorem budgetMerge {n : ℕ} {a p c c₀ K K₀ A : ℝ} {m N R : ℝ≥0∞}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hc : c ≤ c₀) (hc' : c ≤ 1) (hK₀ : 0 ≤ K₀)
    (hA : 0 ≤ A) (hK : n * K₀ + 2 * A + 2 ≤ K) :
    (n : ℝ≥0∞) * (ENNReal.ofReal (K₀ * Real.sqrt p) * m +
      ENNReal.ofReal (K₀ * Real.exp (-c₀ * a ^ 8 / p)) * N) + R +
      ENNReal.ofReal (2 * A) * m + ENNReal.ofReal (2 * Real.exp (-(a ^ 8) / p)) * N ≤
    (ENNReal.ofReal (K * Real.sqrt p) * m +
      ENNReal.ofReal (K * Real.exp (-c * a ^ 8 / p)) * N) + R := by
  let E := Real.exp (-c * a ^ 8 / p)
  have hn : 0 ≤ (n : ℝ) * K₀ := by positivity
  have hsqrt : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp
  have h₁ : n * (K₀ * Real.sqrt p) + 2 * A ≤ K * Real.sqrt p := by
    have h := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg p)
    nlinarith only [h, mul_le_mul_of_nonneg_left hsqrt hA, Real.sqrt_nonneg p]
  have hexp₁ : Real.exp (-c₀ * a ^ 8 / p) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) (pow_nonneg ha _)) (by linarith)
  have hexp₂ : Real.exp (-(a ^ 8) / p) ≤ E := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hh := mul_le_mul_of_nonneg_right (neg_le_neg hc') (pow_nonneg ha 8)
    linarith only [hh]
  have h₂ : n * (K₀ * Real.exp (-c₀ * a ^ 8 / p)) + 2 * Real.exp (-(a ^ 8) / p) ≤
      K * E := by
    calc
      _ ≤ (n * K₀ + 2) * E := by
        rw [add_mul, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hexp₁ hn)
          (mul_le_mul_of_nonneg_left hexp₂ (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  calc
    _ = (ENNReal.ofReal (n * (K₀ * Real.sqrt p) + 2 * A) * m +
          ENNReal.ofReal (n * (K₀ * Real.exp (-c₀ * a ^ 8 / p)) +
            2 * Real.exp (-(a ^ 8) / p)) * N) + R := by
      simp only [ENNReal.ofReal_add (by positivity : 0 ≤ (n : ℝ) * (K₀ * Real.sqrt p))
        (by positivity : 0 ≤ 2 * A),
        ENNReal.ofReal_add (by positivity : 0 ≤ (n : ℝ) * (K₀ * Real.exp (-c₀ * a ^ 8 / p)))
          (by positivity : 0 ≤ 2 * Real.exp (-(a ^ 8) / p)),
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, add_mul]
      ring
    _ ≤ _ := add_le_add_left (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _)) _

/-- Obtain the indexed recurrence from the named chart, moment and prediction-row inputs. -/
theorem recurrenceFromNamed (score : LocChordScore.Stmt) (free : LocFreeMoment.Stmt)
    (traceRows : TraceRows.Stmt) : ∃ D : ℕ, 1 ≤ D ∧ LocChordRecurrence.AtExponent D := by
  obtain ⟨Ds, hDs, score⟩ := score
  obtain ⟨Df, _, free⟩ := free
  let D := max Ds Df
  refine ⟨D, hDs.trans (le_max_left _ _), ?_⟩
  simp only [LocChordRecurrence.AtExponent]
  intro n hn φ A F
  obtain ⟨a, B, ℓ₀, ha, hB, hcontract, hrows⟩ := traceRows A F
  let L₀ := max ℓ₀ ⌈4 * B * (1 + 8 * Real.exp a)⌉₊
  refine ⟨L₀, ?_⟩
  intro L _ hL hLL hDyad K C_L σ κ C hK hF hκ hC P Dlog Cstrength hP hstrength
  obtain ⟨_, hscore⟩ := score n hn φ A F L hL hDyad K C_L σ κ C hK hF hκ hC
  obtain ⟨cs, Ks, bs, hcs, hKs, hbs, hscore⟩ := hscore P Dlog Cstrength hP hstrength
  obtain ⟨cf, Kf, bf, hcf, hKf, hbf, hfree⟩ :=
    free n hn φ A F L hL hDyad K C_L σ κ C hK hF hκ hC P Dlog Cstrength hP hstrength
  let chartErr := Ks ^ 2 * (2 : ℝ) ^ 60 * (Nat.factorial 60 : ℝ)
  let Kc := 1 + 2 * B + (n : ℝ) * Kf + 2 * chartErr + 2
  let c := min cf 1
  let cutoff := Real.exp (max 1 (max (2 * Real.log Ks / cs) (8 / cs)))
  let b₀ := max bs (max bf cutoff)
  have hKs₀ : 0 < Ks := zero_lt_one.trans_le hKs
  have hKf₀ : 0 ≤ Kf := zero_le_one.trans hKf
  have hce : 0 ≤ chartErr := by dsimp [chartErr]; positivity
  have hnK : 0 ≤ (n : ℝ) * Kf := by positivity
  have hKc : 1 ≤ Kc := by dsimp [Kc]; linarith
  refine ⟨c, Kc, b₀, lt_min hcf zero_lt_one, hKc, hbs.trans_le (le_max_left _ _), ?_⟩
  intro H hH s β b Bs Y J t w _ _ hs had hav i hside hb W hfuture hLp hW p he hp hpmax
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hb₁ : 1 ≤ b i := hbs.le.trans ((le_max_left _ _).trans hb)
  have hb₀ : 0 < b i := zero_lt_one.trans_le hb₁
  have hlog := (Real.le_log_iff_exp_le hb₀).mpr
    (show cutoff ≤ b i from ((le_max_right _ _).trans (le_max_right _ _)).trans hb)
  have hlog₁ : 1 ≤ Real.log (b i) := (le_max_left _ _).trans hlog
  have hscoreSide := LocDerivativeSides.of_le (le_max_left Ds Df) hb₁ hside
  have hfreeSide := LocDerivativeSides.of_le (le_max_right Ds Df) hb₁ hside
  have hrules (k : ℕ) : (K.grid k).IsRegular A ∧ ℓ₀ ≤ (K.grid k).side ∧ IsForm F (κ k) := by
    rw [hK.2.1]
    exact ⟨hK.1, (le_max_left _ _).trans hLL, hF k⟩
  have hrow (v : Lattice) :
      StarLe a ((K.grid i).index v) ((K.grid i).pred (C i) v) B := by
    have hv : predChain K.grid C i 1 v = (K.grid i).pred (C i) v :=
      funext (predictionOne K.grid C i v)
    simpa only [hv, ancestor, Nat.add_zero] using hrows K.grid κ C hrules hC i 1 v
  let T := X.per i
  let U := X.per (i.val + 1)
  let Q := foldKernel T.lift U.proj ((K.grid i).pred (C i))
  let next := ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b i.succ e)
  let budget := ENNReal.ofReal (Kc * Real.sqrt p) * locMoment μ (p : ℝ) W (fun _ => 1) +
    ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b i) ^ 8 / p)) *
      eLpNorm W 2 μ ^ (p : ℝ)⁻¹
  let freeBudget := ENNReal.ofReal (Kf * Real.sqrt p) * locMoment μ (p : ℝ) W (fun _ => 1) +
    ENNReal.ofReal (Kf * Real.exp (-cf * Real.log (b i) ^ 8 / p)) *
      eLpNorm W 2 μ ^ (p : ℝ)⁻¹
  have hradius : (1 : ℝ) ≤ 2 * Real.log (b i) ^ 14 := by
    have h := one_le_pow₀ hlog₁ (n := 14)
    linarith only [h]
  have hstep (x : X.Grp i) (y : Option (X.Grp i)) (hy : ∀ v, y = some v → T.Adj x v) :
      let o := T.blockOf (K.grid i) U x
      locMoment μ (p : ℝ) W (fun q =>
        Real.sqrt (b i) * ‖(q i.castSucc x : Amb n) -
          ((y.elim (q i.succ o) (q i.castSucc) : Sph n) : Amb n)‖) ≤
        budget + ENNReal.ofReal (∑ Y, |locRead x y (fun u => Q u Y)| * (siteDist o Y : ℝ)) *
          next := by
    obtain ⟨S, hS, hbad, hgood⟩ := hscore H hH s β b Bs Y J t w hs had hav i hscoreSide
      ((le_max_left _ _).trans hb) x y hy
    have hf := hfree H hH s β b Bs Y J t w hs had hav i hfreeSide
      (((le_max_left _ _).trans (le_max_right _ _)).trans hb) x y hy
    intro o
    refine (oneChordMoment i K.grid b (C i) x y hfuture.1 hp₁ hKs₀ hcs hb₀ hlog₁
      ((le_max_right _ _).trans hlog) hpmax hS hbad (B := freeBudget) ?_ ?_).trans ?_
    · intro q hq v hv
      have hvd : T.graphDist x v ≤ 1 := by
        rcases hv with rfl | hv
        · rw [ObsLoads.graphDist_self]
          omega
        · obtain ⟨j, hv' | hv'⟩ := hy v hv
          · rw [← ObsLoads.stepNorm_unit j]
            exact ObsLoads.graphDist_le T (by simp [Periods.step, hv'])
          · rw [ObsLoads.graphDist_symm, ← ObsLoads.stepNorm_unit j]
            exact ObsLoads.graphDist_le T (by simp [Periods.step, hv'])
      have hvd' : (T.graphDist x v : ℝ) ≤ 1 := by exact_mod_cast hvd
      have hv := (hgood q hq).1 v (hvd'.trans hradius)
      exact ⟨hv.1.le, hv.2⟩
    · intro j
      exact hf (fun e => Bg.spinProj e (EuclideanSpace.single j 1)) (coordinate_measurable j)
        (fun e => ⟨proj_tangent e _, (proj_norm e _).trans (by simp)⟩)
        W hfuture hLp hW p he hp hpmax
    · exact budgetMerge hp₁ (zero_le_one.trans hlog₁) (min_le_left _ _) (min_le_right _ _)
        hKf₀ hce (by dsimp [Kc]; linarith)
  refine ⟨?_, ?_⟩
  · intro e
    have hone : T.Adj e.1 (T.tip e) := ⟨e.2, Or.inl rfl⟩
    have h := hstep e.1 (some (T.tip e)) (by
      intro v hv
      cases hv
      exact hone)
    rw [show locChord K.grid b i (.inl e) = (fun q : X.LocHistory J n =>
      Real.sqrt (b i) * ‖(q i.castSucc e.1 : Amb n) - q i.castSucc (T.tip e)‖) by
        funext q
        simp only [locChord, Periods.diff, T]
        rw [norm_sub_rev]]
    refine h.trans (add_le_add_right (mul_le_mul_left ?_ next) budget)
    have hf := foldPredictionDiff T (hrules i).1 (hF i) (hC.cov i)
      (had.compatible i i.isLt) ha.le e.1 e.2 (hrow _) (hrow _)
      (predDifferenceStar (hcontract (K.grid i) (hrules i).1 (hrules i).2.1 (κ i)
        (C i) (hF i) (hC.cov i)) (T.lift e.1) e.2)
    have hsideL : (K.grid i).side = L := by rw [hK.2.1]; rfl
    have hLreal : (0 : ℝ) < L := by positivity
    have hLbound : 4 * B * (1 + 8 * Real.exp a) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hLL)
    have hsmall : 2 * (B / (L : ℝ) * (1 + 8 * Real.exp a)) ≤ 1 / 2 := by
      rw [show 2 * (B / (L : ℝ) * (1 + 8 * Real.exp a)) =
        (2 * B * (1 + 8 * Real.exp a)) / L by ring, div_le_iff₀ hLreal]
      linarith only [hLbound]
    dsimp only at hf
    rw [hsideL] at hf
    have hf' := hf.trans hsmall
    exact (ENNReal.ofReal_le_ofReal hf').trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num)
  · intro x
    have h := hstep x none (by simp)
    refine h.trans (add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) next) budget)
    exact (foldPredictionEval T ha.le x (hrow _)).trans (by dsimp [Kc]; linarith)

end SigmaModel.LocChordWindow
