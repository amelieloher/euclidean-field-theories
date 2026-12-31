import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Pane.Divisors

/-!
Arbitrarily long fixed first stages, with a single lower bound on periods.

We use the original Wait.engine on a larger entrance requirement. Its schedule
is then changed only in the periods. This reuses the native proofs of all mesh,
stage and window requirements, including those after the finite prefix.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply Finset
open scoped Topology

variable {G : Gauge} {p : Sheet G} {w : Rolls p}
  {T : Protection w} {W : Delays T} {Y : Bar W}

private def periods (s : Schedule) (M : ℕ) : Schedule :=
  { s with
    period := fun i => ⟨4*(M+i+1), by omega⟩
    period_four := fun i => by simp
    period_strict := fun i j h => by change 4*(M+i+1) < 4*(M+j+1); omega }

private lemma periods_den (s : Schedule) (M m : ℕ) :
    (periods s M).denominator m = s.denominator m := by
  induction m with
  | zero => rfl
  | succ i ih => exact congrArg (fun x => x * s.block i) ih

private lemma periods_scale (s : Schedule) (M m : ℕ) :
    (periods s M).scale m = s.scale m := by
  unfold Schedule.scale Schedule.a
  rw [periods_den]

private lemma periods_div (s : Schedule) (M : ℕ) : AsDivisors (periods s M) := by
  intro c z
  refine ⟨c.val*(M+z+1)-(M+1), ?_, ?_⟩
  · have hg : M+z+1 ≤ c.val*(M+z+1) := Nat.le_mul_of_pos_left _ c.property
    omega
  · change c.val ∣ 4*(M+(c.val*(M+z+1)-(M+1))+1)
    have hg : M+z+1 ≤ c.val*(M+z+1) := Nat.le_mul_of_pos_left _ c.property
    rw [show M+(c.val*(M+z+1)-(M+1))+1=c.val*(M+z+1) by omega]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

private def varyPeriod (a : Levels G) (M : ℕ) : Calendar G :=
  {a.clock with schedule := periods a.S M}

private lemma sameHat (a : Levels G) (M m : ℕ) :
    (varyPeriod a M).hatBeta m = a.clock.hatBeta m := by
  unfold Calendar.hatBeta
  rw [show (varyPeriod a M).schedule = periods a.S M from rfl, periods_scale]
  rfl

private lemma sameCover (a : Levels G) (M m : ℕ) :
    (varyPeriod a M).coverSize m = a.clock.coverSize m := by
  unfold Calendar.coverSize
  rw [sameHat]

private lemma firstStage {a : Levels G} {B : Wait Y} (h : Paid B a)
    {k : ℕ} (hk : a.clock.J k = p.first) (i : ℕ) (hi : i ≤ k) :
    a.clock.J i = p.first :=
  le_antisymm ((a.fits.mono hi).trans_eq hk)
    (h.firstZero.symm.trans_le (a.fits.mono (Nat.zero_le i)))

private lemma blockAt {a : Levels G} {B : Wait Y} (h : Paid B a) (i : ℕ) :
    a.S.block i = w.L (a.clock.J (i+1)) := by
  rw [← h.lengths]
  exact (a.fits.sameFactor i).symm

private lemma firstScale {a : Levels G} {B : Wait Y} (h : Paid B a)
    (k : ℕ) (hk : a.clock.J k = p.first) :
    a.S.scale k = (k:ℝ)*Real.log (w.L p.first).val := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [Schedule.scale_succ, ih (firstStage h hk i (Nat.le_succ i)), blockAt h i,
        hk, Nat.cast_succ, add_mul, one_mul]

private lemma logFirst (w : Rolls p) : 0 < Real.log (w.L p.first).val := by
  have := (w.large p.first).size
  exact Real.log_pos (by exact_mod_cast (show 1 < (w.L p.first).val by omega))

/-- The first-stage bill can be paid by a fixed period or by the denominator. -/
private lemma firstBound (Y : Bar W) (hG : G.Simple) :
    ∃ M : ℕ, ∀ i : ℕ,
      let s := (i:ℝ)*Real.log (w.L p.first).val
      Y.bill p.first s ≤ M ∨ (Y.bill p.first s:ℝ) ≤ Real.exp s := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ)*Real.log (w.L p.first).val) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (logFirst w)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually (Y.allocated hG p.first))
  let cost := fun i : ℕ => Y.bill p.first ((i:ℝ)*Real.log (w.L p.first).val)
  refine ⟨(range n).sup cost, fun i => ?_⟩
  by_cases e : i < n
  · exact Or.inl (le_sup (f:=cost) (mem_range.mpr e))
  exact Or.inr (hn i (le_of_not_gt e))

/-- Refit just the period-dependent requirements. -/
private lemma refit (a : Levels G) (M : ℕ) (B : Wait Y) (h : Paid B a)
    (hM : B.minLength ≤ M)
    (bound : ∀ i j, Y.bill (a.clock.J (i+1)) (a.S.scale i) ≤
             ((periods a.S M).side i j).val) :
    ∃ a' : Levels G, Paid B a' ∧ AsDivisors a'.S ∧
        ∀ j, (a'.S.period j).val = 4*(M+j+1) := by
  let c := varyPeriod a M
  have vol (i j : ℕ) :
      let u := c.J (i+1)
      W.shells u * (1+c.coverSize i+c.coverSize (i+1))^(W.growth u)
        ≤ (c.schedule.side i j).val ∧
      100*(c.coverSize i+1) ≤ (c.schedule.side i j).val ∧
      100*((c.op i j).patch.radius+1) ≤ (c.schedule.side (i+1) j).val := by
    intro u
    have e1 : Nat.ceil (Real.log (Y.value+G.slopeConstant*a.S.scale i)^2) =
        c.coverSize i := by
      rw [sameCover, Calendar.coverSize, Calendar.hatBeta, h.bar]
    have e2 : Nat.ceil (Real.log (Y.value+
        G.slopeConstant*(a.S.scale i+Real.log (w.L u).val))^2) = c.coverSize (i+1) := by
      rw [sameCover, Calendar.coverSize, Calendar.hatBeta, h.bar]
      change _ = Nat.ceil (Real.log (Y.value+G.slopeConstant*a.S.scale (i+1))^2)
      rw [Schedule.scale_succ, blockAt h i]; rfl
    have he : Y.bill u (a.S.scale i) ≤ (c.schedule.side i j).val := bound i j
    rw [Bar.bill, e1, e2] at he
    have hr : (c.op i j).patch.radius = (u+3)*(w.L u).val := by
      change (u+3)*(a.S.block i).val = _
      rw [blockAt h i]; rfl
    have hs : (c.schedule.side i j).val ≤ (c.schedule.side (i+1) j).val :=
      Nat.mul_le_mul_left _ (c.schedule.den_strict.monotone (Nat.le_succ i))
    rw [hr]
    omega
  have fit : c.Fits :=
    { a.fits with
      mesh := by
        change (periods a.S M).Gentle
        unfold Schedule.Gentle
        simp only [periods_scale]
        exact a.fits.mesh
      delayed := fun m => by rw [sameHat]; exact a.fits.delayed m
      smallField := fun m => by
        unfold Calendar.threshold Calendar.hatCoupling Calendar.monitor
        rw [sameHat]
        exact a.fits.smallField m
      sizeT := fun i j => (vol i j).2.1
      fitsPatch := fun i j => (vol i j).2.2 }
  have branches : ∀ P : Patch, P.Branches c.kernel G := by
    change ∀ P : Patch, P.Branches a.clock.kernel G
    rw [h.kernel]
    exact p.has
  let a' : Levels G := ⟨c, fit, c.blocks_go branches⟩
  refine ⟨a', ?_, periods_div a.S M, fun _ => rfl⟩
  refine ⟨h.kernel, h.bar, h.stage, h.firstZero, h.firstOne, h.lengths, h.theta,
    ?_, ?_, ?_, fun i j => (vol i j).1, ?_⟩
  · intro i
    change _ ≤ (varyPeriod a M).hatBeta i
    rw [sameHat]; exact h.pays i
  · intro i hi
    change _ ≤ (periods a.S M).scale i
    rw [periods_scale]; exact h.paysHigher i hi
  · intro j
    change B.minLength ≤ 4*(M+j+1)
    omega
  intro j hj
  obtain ⟨i, hi⟩ := h.run j hj
  refine ⟨i, ?_⟩
  simp only [show a'.S = periods a.S M from rfl, periods_scale]
  exact hi

def Prefixes (B : Wait Y) (M : ℕ) : Prop :=
    ∀ n : ℕ, ∃ (B' : Wait Y) (a : Levels G),
      B.readyHere ≤ B'.readyHere ∧ B.window = B'.window ∧ B.minLength = B'.minLength ∧
      Paid B' a ∧ AsDivisors a.S ∧ (∀ j, (a.S.period j).val = 4*(M+j+1)) ∧
      (∀ i ≤ n, a.clock.J i = p.first ∧
        a.S.scale i = (i:ℝ)*Real.log (w.L p.first).val ∧
        a.clock.hatBeta i = Y.value+G.slopeConstant*((i:ℝ)*Real.log (w.L p.first).val)) ∧
      ∀ i < n, a.S.block i = w.L p.first

/-- The extra threshold for later stages is used only to construct the
schedule. The statement returns Paid for the original delay data. -/
theorem fixed_prefix_of_bound (hG : G.Simple) (B : Wait Y) (m : ℕ)
    (hm : ∀ i : ℕ, let s := (i:ℝ)*Real.log (w.L p.first).val
                   Y.bill p.first s ≤ m ∨ (Y.bill p.first s:ℝ) ≤ Real.exp s) :
    let M := max m B.minLength
    Prefixes B M := by
  intro M
  unfold Prefixes
  intro n
  let B' : Wait Y := {B with readyHere := fun j => max (B.readyHere j) ((n:ℝ)*Real.log (w.L p.first).val)}
  choose t ht using fun j => eventually_atTop.1 (Y.allocated hG j)
  let W' : Delays T := {W with scaleEntry := fun j u => max (W.scaleEntry j u) (t j)}
  let Y' : Bar W' := ⟨Y.value, Y.good, Y.ready, Y.threshold⟩
  let B'' : Wait Y' := ⟨B'.readyHere, B'.window, B'.sublin, B'.minLength⟩
  obtain ⟨a, ha, _⟩ := B''.engine hG
  have ha' : Paid B' a :=
    ⟨ha.kernel, ha.bar, ha.stage, ha.firstZero, ha.firstOne, ha.lengths,
     ha.theta, ha.pays, fun i h => (le_max_left ..).trans (ha.paysHigher i h),
     ha.periods, ha.volume, ha.run⟩
  have bound (i j : ℕ) : Y.bill (a.clock.J (i+1)) (a.S.scale i)
      ≤ ((periods a.S M).side i j).val := by
    have low : Y.bill (a.clock.J (i+1)) (a.S.scale i) ≤ m ∨
        (Y.bill (a.clock.J (i+1)) (a.S.scale i) : ℝ) ≤ Real.exp (a.S.scale i) := by
      by_cases hu : a.clock.J (i+1) = p.first
      · rw [hu, firstScale ha' i (firstStage ha' hu i (Nat.le_succ i))]
        exact hm i
      have higher : p.first < a.clock.J (i+1) :=
        lt_of_le_of_ne (ha.firstZero.symm.trans_le (a.fits.mono (Nat.zero_le _))) (Ne.symm hu)
      exact Or.inr (ht _ _ ((le_max_right ..).trans (ha.paysHigher i higher)))
    rw [Schedule.side, PNat.mul_coe, periods_den]
    rcases low with H | H
    · apply H.trans
      apply le_trans _ (Nat.le_mul_of_pos_right _ (a.S.denominator i).property)
      change m ≤ 4*(M+j+1)
      have : m ≤ M := le_max_left ..
      omega
    · have hden : Real.exp (a.S.scale i) = ((a.S.denominator i).val : ℝ) := by
        rw [Schedule.scale, Schedule.a, inv_inv, Real.exp_log (by positivity)]
      rw [hden] at H
      exact le_trans (b:=(a.S.denominator i).val) (by exact_mod_cast H)
        (Nat.le_mul_of_pos_left _ ((periods a.S M).period j).property)
  obtain ⟨b, hb, hd, he⟩ := refit a M B' ha' (le_max_right ..) bound
  refine ⟨B', b, fun _ => le_max_left .., rfl, rfl, hb, hd, he, ?_⟩
  obtain ⟨k, hk, _, hflat⟩ := hb.run p.first le_rfl
  have heq : b.clock.J k = p.first := hflat k (Nat.sub_le ..) (Nat.le_add_right ..)
  have hnk : n ≤ k := by
    have hn : (n:ℝ)*Real.log (w.L p.first).val ≤ b.S.scale k := (le_max_right ..).trans hk
    rw [firstScale hb k heq] at hn
    exact_mod_cast (le_of_mul_le_mul_right hn (logFirst w))
  constructor
  · intro i hi
    have hs := firstStage hb heq i (hi.trans hnk)
    refine ⟨hs, firstScale hb i hs, ?_⟩
    change b.clock.bar+G.slopeConstant*b.S.scale i = _
    rw [hb.bar, firstScale hb i hs]
  intro i hi
  rw [blockAt hb, firstStage hb heq (i+1) (le_trans hi hnk)]

theorem fixed_prefix (hG : G.Simple) (B : Wait Y) :
    ∃ M : ℕ, Prefixes B M := by
  obtain ⟨m,hm⟩ := firstBound Y hG
  exact ⟨_,fixed_prefix_of_bound hG B m hm⟩

#print axioms fixed_prefix_of_bound
#print axioms fixed_prefix

end YM.HS
