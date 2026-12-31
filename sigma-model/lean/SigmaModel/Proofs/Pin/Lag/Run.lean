module

public import SigmaModel.Proofs.Pin.Lag.History

/-! The lag estimate on a single regular Pin run, L4668–L4677. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinLag

noncomputable section

variable {n L J m₀ : ℕ} [NeZero L] {X : TorusChain}
  {R : PinRun n L} {k : Fin (J+1)}
  {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
  {p K G M C₁ c Cch T : ℝ} {B : ℕ → ℝ}
  {Cfree : ℕ → Lattice → Lattice → ℝ}

open LiftPreliminary in
private theorem onePred_eq (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i : ℕ) : onePred (X := X) g C i = X.liftPred g C i 1 := by
  simp only [onePred, TorusChain.liftPred, predChain, Nat.add_zero, ObsFold.kerMul_one_left]

/-- The preliminary bound is monotone in its scalar constant once B is at least one. -/
theorem pre_mono {G G' B : ℝ} (hG : 0 ≤ G) (hGG : G ≤ G') (hB : 1 ≤ B) :
    G * Real.exp (G*(1+Real.log B)^3) ≤ G' * Real.exp (G'*(1+Real.log B)^3) := by
  have hlog := Real.log_nonneg hB
  have hG' := hG.trans hGG
  gcongr

/-- The one-history facts used in the lag argument. -/
structure RunData (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (B : ℕ → ℝ)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (m₀ : ℕ)
    (p K G M C₁ c Cch T : ℝ) : Prop where
  hk : k.val ≤ m₀
  hp : 2 ≤ p
  Kpos : 0 < K
  Gpos : 0 < G
  Mpos : 0 < M
  chordPos : 0 < Cch
  decayPos : 0 < c
  scales : LiftLag.HistoryBounds X R.strength B m₀ T C₁ c G
  small : ∀ j ≤ m₀, ((2+locLag (2*C₁) (R.strength j) : ℕ) : ℝ) *
    spinNoise (R.strength j) * Real.log (R.strength j)^3 ≤ 1
  smooth : PinInputs.SmoothData (X := X) R k
  tower : ∃ (Ag : ℕ → ℝ) (F : FormClass) (κ : ℕ → Lattice → ℝ),
    (∀ j, (R.grid j).IsRegular Ag) ∧ (∀ j, IsForm F (κ j)) ∧
      IsFreeTower R.grid κ Cfree
  rows : ∀ i m x, ∑ y, |X.liftPred R.grid Cfree i m x y| ≤ M
  cov : ∀ j < k.val, (R.lift j).covariance = Cfree j
  comparison : ∃ K' : ℝ, 0 < K' ∧ K' ≤ K ∧
    PinSquareStepAt R X (fun j => (R.lift j).covariance) k A p K' (1-K'⁻¹)
      (fun j => spinNoise (R.strength j)*Real.log (R.strength j))
  preliminary : ∀ j ≤ k.val, pinSup (R.law X J) (2*p) (field R X k A j) ≤
    ENNReal.ofReal (G*Real.exp (G*(1+Real.log (B j))^3))

private theorem error_step (S : RunData R X k A B Cfree m₀ p K G M C₁ c Cch T)
    (j : ℕ) (hj : j < k.val) (y : X.Grp j) :
    eLpNorm (LiftPreliminary.errorArray R.grid Cfree (field R X k A) j y)
      (ENNReal.ofReal p) (R.law X J) ≤
        ENNReal.ofReal (K*(spinNoise (R.strength j)*Real.log (R.strength j))) *
          peak R X k A p (j+1) := by
  obtain ⟨K', hK', hKK, hcmp⟩ := S.comparison
  let i : Fin J := ⟨j, by have := k.isLt; omega⟩
  have h := (hcmp i hj).1
  dsimp only [i] at h
  have he : X.liftPred R.grid (fun j => (R.lift j).covariance) j 1 =
      X.liftPred R.grid Cfree j 1 := by
    rw [← onePred_eq, ← onePred_eq]
    simp only [LiftPreliminary.onePred, S.cov j hj]
  rw [he] at h
  have hnorm : eLpNorm (LiftPreliminary.errorArray R.grid Cfree (field R X k A) j y)
      (ENNReal.ofReal p) (R.law X J) ≤
      ENNReal.ofReal (K'*(spinNoise (R.strength j)*Real.log (R.strength j))) *
        peak R X k A p (j+1) := by
    rw [peak]
    apply le_trans _ h
    unfold pinSup
    simp only [LiftPreliminary.errorArray, onePred_eq, Pi.sub_apply]
    exact Finset.le_sup (f := fun x : X.Grp j =>
      eLpNorm (fun q => field R X k A j x q -
        ∑ z, X.liftPred R.grid Cfree j 1 x z • field R X k A (j+1) z q)
        (ENNReal.ofReal p) (R.law X J)) (Finset.mem_univ y)
  exact hnorm.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKK (mul_nonneg
        (SpinPredictionBounds.noise_pos (S.scales.positive j (hj.le.trans S.hk))).le
        (by linarith [S.scales.log j (hj.le.trans S.hk)])))) le_rfl)

private theorem error_window (S : RunData R X k A B Cfree m₀ p K G M C₁ c Cch T)
    {i j : ℕ} (hi : i < k.val) (hij : i+1 ≤ j) (hjk : j < k.val)
    (hlag : j ≤ i+2+locLag (2*C₁) (R.strength i)) (y : X.Grp j) :
    eLpNorm (LiftPreliminary.errorArray R.grid Cfree (field R X k A) j y)
      (ENNReal.ofReal p) (R.law X J) ≤
        ENNReal.ofReal (4*K*spinNoise (R.strength i)*Real.log (R.strength i)) *
          peak R X k A p (i+1) := by
  obtain ⟨hlo,hhi⟩ := S.scales.close i (hi.trans_le S.hk) j (by omega)
    (le_min (hjk.le.trans S.hk) hlag)
  have h := noise_log_le (S.scales.positive i (hi.le.trans S.hk))
    (S.scales.positive j (hjk.le.trans S.hk)) (S.scales.log i (hi.le.trans S.hk))
    (S.scales.log j (hjk.le.trans S.hk)) hlo hhi
  refine (error_step S j hjk y).trans (mul_le_mul' ?_ (peak_mono p (by omega)))
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ K * (4 * spinNoise (R.strength i) * Real.log (R.strength i)) :=
      mul_le_mul_of_nonneg_left h S.Kpos.le
    _ = _ := by ring

/-- Apply the lagged moment calculation to the outgoing field of the run. -/
theorem run_moment [IsProbabilityMeasure (R.law X J)]
    (S : RunData R X k A B Cfree m₀ p K G M C₁ c Cch T)
    {support : Set (X.Grp k)} (hA : PinStart X k support A)
    (i : Fin J) (hi : i.val < k.val) (x : X.Grp (i.val+1))
    (w : X.LocHistory J n → ℝ)
    (hch : ChordEstimate (R.law X J) p (i.val+2+locLag (2*C₁) (R.strength i)) w
      Cch (Cch*Real.exp (-c*Real.log (R.strength i)^5)))
    (hw : ∀ q, w q ≤ Real.log (R.strength i)^2) :
    MemLp (fun q => w q • field R X k A (i.val+1) x q)
      (ENNReal.ofReal p) (R.law X J) ∧
    eLpNorm (fun q => w q • field R X k A (i.val+1) x q)
      (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal (M*(2*Cch+Cch*G+4*K)) *
        peak R X k A p (i.val+1) := by
  let a := i.val+1
  let m := min (k.val-a) (1+locLag (2*C₁) (R.strength i))
  let l := a+m
  have hl : l ≤ k.val := by dsimp [l,m,a]; omega
  have hlag : l = k.val ∨ i.val+2+locLag (2*C₁) (R.strength i) ≤ l := by
    dsimp [l,m,a]; omega
  have hm : m ≤ 2+locLag (2*C₁) (R.strength i) := by dsimp [m]; omega
  let d := LiftPreliminary.errorArray R.grid Cfree (field R X k A)
  obtain ⟨Ag,F,κ,hreg,hform,htower⟩ := S.tower
  have hde := LiftPreliminary.duhamel hreg hform htower (field R X k A) a m
    (fun j hj => S.smooth.compatible j (by have := k.isLt; omega))
  have hs := S.scales.log i (hi.le.trans S.hk)
  have hsmall : (m : ℝ) * spinNoise (R.strength i) * Real.log (R.strength i)^3 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ ((2+locLag (2*C₁) (R.strength i) : ℕ) : ℝ) by exact_mod_cast hm)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))) (by positivity)).trans (S.small i (hi.le.trans S.hk))
  refine lagged_moment (f := field R X k A) (g := R.grid) (C := Cfree)
    (a := a) (m := m) (k := k.val) hch (by linarith [S.hp])
    S.Mpos.le S.chordPos.le ?_ (mul_nonneg S.chordPos.le S.Gpos.le)
    (by linarith [S.Kpos]) (sq_nonneg _) hw (peak_one p a)
    (rare_budget S.chordPos.le S.Gpos.le (S.scales.rare i (hi.trans_le S.hk) l
      (by dsimp [l,a]; omega) (hl.trans S.hk)))
    (short_budget S.Kpos.le (by linarith) hsmall) hlag d x
    (fun j _ => S.rows a j x) (field_future S.smooth hA l) ?_ ?_ ?_ ?_ ?_
  · have hc := S.decayPos
    exact mul_le_of_le_one_right S.chordPos.le
      (Real.exp_le_one_iff.mpr (by simpa only [neg_mul] using neg_nonpos.mpr (by positivity :
        0 ≤ c * Real.log (R.strength i)^5)))
  · intro y
    exact ⟨field_memLp S.smooth hA _ l y, field_moment_le p (by dsimp [l]; omega) hl y⟩
  · intro y
    exact ⟨field_memLp S.smooth hA _ l y,
      (Finset.le_sup (Finset.mem_univ y)).trans (S.preliminary l hl)⟩
  · intro he q y
    have ht : a+m = k.val := he
    revert y
    rw [ht]
    exact fun y => field_terminal hA y q
  · intro j hj y
    have hjk : a+j < k.val := by dsimp [l] at hl; omega
    refine ⟨(field_memLp S.smooth hA _ (a+j) y).sub
      (liftKernelAct_memLp _ _ (field_memLp S.smooth hA _ _) y), ?_⟩
    exact error_window S hi (by dsimp [a]; omega) hjk (by dsimp [a,m] at *; omega) y
  · simpa only [Pi.add_apply, Finset.sum_apply, d] using congrFun hde x


end

end SigmaModel.PinLag
