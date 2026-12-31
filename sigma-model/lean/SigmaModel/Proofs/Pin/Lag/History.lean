module

public import SigmaModel.Proofs.Pin.Lag.Weighted
public import SigmaModel.Proofs.Pin.Lag.Scales
public import SigmaModel.Proofs.Pin.Inputs.Fibre
public import SigmaModel.Proofs.Pin.Transport.Transport
public import SigmaModel.Proofs.Lift.Chords.Lag

/-! Field regularity and the one-history inputs to PinLagMoments, L4668–L4677. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinLag

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
  {R : PinRun n L} {k : Fin (J+1)}
  {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}

/-- The sitewise plane vector in the explicit descent. -/
abbrev field (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (j : ℕ) (x : X.Grp j) (q : X.LocHistory J n) :=
  liftAtSite (R.atLevel X k A j q).1 x

/-- The maximal future site norm used throughout L4643–L4682. -/
@[expose] def peak (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (p : ℝ) (j : ℕ) : ℝ≥0∞ :=
  max 1 ((Finset.Icc j k.val).sup fun l => pinSup (R.law X J) p (field R X k A l))

theorem peak_one (p : ℝ) (j : ℕ) : 1 ≤ peak R X k A p j := le_max_left ..

theorem peak_mono (p : ℝ) {j l : ℕ} (hj : j ≤ l) :
    peak R X k A p l ≤ peak R X k A p j := by
  apply max_le_max le_rfl
  exact Finset.sup_mono fun u hu => Finset.mem_Icc.mpr
    ⟨hj.trans (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2⟩

theorem field_moment_le (p : ℝ) {j l : ℕ} (hj : j ≤ l) (hl : l ≤ k.val) (x : X.Grp l) :
    eLpNorm (field R X k A l x) (ENNReal.ofReal p) (R.law X J) ≤ peak R X k A p j := by
  exact (Finset.le_sup (f := fun x => eLpNorm (field R X k A l x)
    (ENNReal.ofReal p) (R.law X J)) (Finset.mem_univ x)).trans
    ((Finset.le_sup (f := fun u => pinSup (R.law X J) p (field R X k A u))
      (Finset.mem_Icc.mpr ⟨hj,hl⟩)).trans (le_max_right ..))

theorem field_continuous (H : PinInputs.SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A) (j : ℕ) (x : X.Grp j) :
    Continuous (field R X k A j x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun τ =>
    ((PinInputs.atLevel_smooth A H hA.2.1 j).1 (x,τ)).history_continuous)

theorem field_future (H : PinInputs.SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A) (j : ℕ) (x : X.Grp j) :
    X.IsLocFuture j (field R X k A j x) := by
  refine ⟨(field_continuous H hA j x).measurable, ?_⟩
  intro q q' he
  simp only [field, PinInputs.atLevel_depends R k A hA.1.2 j he]

theorem field_memLp [IsFiniteMeasure (R.law X J)] (H : PinInputs.SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A) (p : ℝ≥0∞) (j : ℕ) (x : X.Grp j) :
    MemLp (field R X k A j x) p (R.law X J) := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc := field_continuous H hA j x
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun q => hC q trivial)

theorem field_terminal {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (x : X.Grp k) (q : X.LocHistory J n) : ‖field R X k A k x q‖ ≤ 1 := by
  simpa only [field, PinRun.atLevel_top] using (hA.2.2.1 q x).1

/-- The clipped chord weight as a function of the two adjacent history variables. -/
@[expose] def chord (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (rate : ℝ)
    (i : Fin J) (x : X.Grp i) (q : X.LocHistory J n) : ℝ :=
  min (Real.log (b i)) (X.liftChordWeight (g i) (b i) (b (i.val+1)) rate i x
    (q i.castSucc) (q i.succ))

theorem chord_continuous (g : ℕ → StepGrid) (b : ℕ → ℝ) (rate : ℝ)
    (i : Fin J) (x : X.Grp i) : Continuous (chord (n := n) X g b rate i x) := by
  unfold chord TorusChain.liftChordWeight TorusChain.liftFineChord TorusChain.liftParentChord
    Periods.diff
  fun_prop

theorem chord_nonneg (g : ℕ → StepGrid) (b : ℕ → ℝ) (rate : ℝ)
    (i : Fin J) (x : X.Grp i) (hs : 0 ≤ Real.log (b i)) (q : X.LocHistory J n) :
    0 ≤ chord X g b rate i x q := by
  unfold chord TorusChain.liftChordWeight TorusChain.liftFineChord TorusChain.liftParentChord
  positivity

theorem chord_pow_le (g : ℕ → StepGrid) (b : ℕ → ℝ) (rate : ℝ)
    (i : Fin J) (x : X.Grp i) (hs : 1 ≤ Real.log (b i))
    (r : ℕ) (hr : r ≤ 2) (q : X.LocHistory J n) :
    chord X g b rate i x q ^ r ≤ Real.log (b i)^2 := by
  refine (pow_le_pow_left₀ (chord_nonneg g b rate i x (by linarith) q)
    (min_le_left ..) r).trans (pow_le_pow_right₀ hs hr)

end

end SigmaModel.PinLag
