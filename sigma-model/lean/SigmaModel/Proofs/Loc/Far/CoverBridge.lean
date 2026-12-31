module

public import SigmaModel.Statements.Loc.Differences
public import SigmaModel.Proofs.Loc.Far.Cube
import SigmaModel.Proofs.Loc.RegionFilling.Closed.LocRegionFilling

/-! Passage from the pointwise density identity to a rectangle for the action
(L2884, L3010–L3015). -/

public section

namespace SigmaModel.LocFar

open Classical

/-- The positive density identity puts the full signed cover in exponential form. -/
theorem coverExponential {Ω : Type*} (U X cover : Ω → ℝ) (Z V : ℝ)
    (hZ : 0 < Z) (h : ∀ q,
      Real.exp (V + X q) * cover q = Z * Real.exp (-U q)) :
    ∀ q, cover q = Real.exp (Real.log Z - V - U q - X q) := by
  intro q
  have he : Real.log Z - V - U q - X q = Real.log Z + (-U q) - (V + X q) := by ring
  rw [he, Real.exp_sub, Real.exp_add, Real.exp_log hZ]
  exact (eq_div_iff (Real.exp_pos _).ne').2 (by rw [mul_comm]; exact h q)

/-- A rectangular change of the action is bounded by the two rectangular changes on the
right side of the logarithmic density identity. -/
theorem actionRectangle {G V : Type*} (U X Ξ : (G → V) → ℝ) (C : ℝ)
    (h : ∀ p, Ξ p = Real.exp (C - U p - X p))
    (q : G → V) (x y : G) (v z : V) :
    |rectangle U q x y v z| ≤
      |rectangle (fun q => Real.log (Ξ q)) q x y v z| + |rectangle X q x y v z| := by
  have he : rectangle U q x y v z = -rectangle (fun q => Real.log (Ξ q)) q x y v z -
      rectangle X q x y v z := by
    simp only [rectangle_apply, h, Real.log_exp]
    ring
  rw [he]
  exact (abs_sub _ _).trans_eq (by rw [abs_neg])

/-- Measurability of the bad event in L2990. The field enters only through the finite set of
marked bonds. -/
theorem measurableSparseFailure {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (T : Periods G) (b P ε u : ℝ) (l : ℕ) (x : G) :
    MeasurableSet {q : Config G n | ¬ locSparseAt T (locMarks T q ε u) b P l x} := by
  have chord (e : EdgeOf G) : Continuous fun q : Config G n => ‖T.diff q e‖ := by
    unfold Periods.diff
    exact ((continuous_subtype_val.comp (continuous_apply (T.tip e))).sub
      (continuous_subtype_val.comp (continuous_apply e.1))).norm
  have hmark (e : EdgeOf G) :
      MeasurableSet {q : Config G n | e ∈ locMarks T q ε u} := by
    simpa [locMarks] using measurableSet_lt measurable_const (chord e).measurable
  have hfiber (I : Finset (EdgeOf G)) :
      MeasurableSet {q : Config G n | locMarks T q ε u = I} := by
    have he : {q : Config G n | locMarks T q ε u = I} =
        ⋂ e : EdgeOf G, if e ∈ I then {q | e ∈ locMarks T q ε u}
          else {q | e ∈ locMarks T q ε u}ᶜ := by
      ext q
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rw [Finset.ext_iff]
      apply forall_congr'
      intro e
      by_cases he : e ∈ I <;> simp [he]
    rw [he]
    exact MeasurableSet.iInter fun e => by
      split_ifs
      · exact hmark e
      · exact (hmark e).compl
  have he : {q : Config G n | ¬ locSparseAt T (locMarks T q ε u) b P l x} =
      ⋃ I : Finset (EdgeOf G), if ¬ locSparseAt T I b P l x then
        {q | locMarks T q ε u = I} else ∅ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨locMarks T q ε u, by simp [h]⟩
    · rintro ⟨I, h⟩
      by_cases hI : locSparseAt T I b P l x
      · simp [hI] at h
      · have e : locMarks T q ε u = I := by simpa [hI] using h
        rwa [e]
  rw [he]
  exact MeasurableSet.iUnion fun I => by
    by_cases hI : locSparseAt T I b P l x
    · simp [hI]
    · simpa [hI] using hfiber I

/-- Apply the same fillings to the four configurations of a rectangle using the marks of the
initial field. The witness is chosen before the four configurations vary. -/
theorem filledCoverRectangle (cover : LocCoverDifference.Stmt) (n : ℕ) (hn : 3 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ C E P : ℝ, 0 ≤ C → 1 ≤ E → E + 10 < P →
      ∃ c C' b₀ : ℝ, 0 < c ∧ 0 < C' ∧ 1 < b₀ ∧
        ∀ (b u ω : ℝ) (t w M l : ℕ) [NeZero t] [NeZero w],
        b₀ ≤ b → 0 < u → (Real.sqrt b)⁻¹ ≤ u →
        1 ≤ M → (M : ℝ) ≤ 5 * Real.log b ^ 2 →
        3 ≤ t → 3 ≤ w → b ^ (P + 4) ≤ min (t : ℝ) w → b ^ (P + 3) ≤ (l : ℝ) →
        4 ≤ ε * u * (⌈b ^ 2⌉₊ : ℕ) → 1 ≤ min (t : ℝ) w * ε * u →
        ω ≤ Real.exp (-(Real.log b) ^ 100) →
        let T := Periods.square t w
        ∀ (K : WeightFamily ℝ n (Site t w)), K.IsRegular T M u 64 ω →
        ∀ (U X : Config (Site t w) n → ℝ), LocSiteOscillation C E b U X →
        (∃ c₀, ∀ q, T.coverSum K u q = Real.exp (c₀ - U q - X q)) →
        ∀ (base : Config (Site t w) n) (x y : Site t w),
          locSparseAt T (locMarks T base ε u) b P l x → x ≠ y → l ≤ T.graphDist x y →
        let _ : DecidableEq (Site t w) := Classical.decEq _
        ∀ (q : Config (Site t w) n) (v z : Sph n),
          LocRegionNear base q ε u → LocRegionNear base (Function.update q x v) ε u →
          LocRegionNear base (Function.update q y z) ε u →
          LocRegionNear base (Function.update (Function.update q x v) y z) ε u →
          |rectangle (fun q => Real.log (T.coverSum K u q)) q x y v z| ≤
            C' * Real.exp (-c * l / (M : ℝ) ^ 2) := by
  obtain ⟨ε₀, hε₀, hf⟩ := LocRegionFilling.proof n hn
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hε' : ε ≤ 1 := min_le_right _ _
  refine ⟨ε, hε, hε', fun C E P hC hE hP => ?_⟩
  obtain ⟨c, C', b₀, hc, hC', hb₀, hcover⟩ :=
    cover n hn C E 5 ε hC hE (by norm_num) hε hε' P hP
  refine ⟨c, C', b₀, hc, hC', hb₀, ?_⟩
  intro b u ω t w M l _ _ hb hu hub hM hMlog ht hw hside hl hfillm hfillt hω
    T K hK U X hosc hD base x y hgood hxy hd dec q v z hq hxq hyq hxyq
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  obtain ⟨f, hloc, hfill⟩ := hf t w ⌈b ^ 2⌉₊ ht hw
    (Nat.ceil_pos.mpr (sq_pos_of_pos hbpos)) ε u hε (min_le_left _ _) hε' hu
    hfillm hfillt base
  have h := hcover b u ω t w M l hb hu hub hM hMlog hside hl hω K hK U X hosc hD base f
    (fun a ha => (hloc a ha).2) (fun p hp => (hfill p hp).1) x hgood
  have hdec : (instDecidableEqProd : DecidableEq (Site t w)) = dec := Subsingleton.elim _ _
  rw [hdec] at h
  rw [rectangle_apply]
  exact (h q v hq hxq).2 y z hxy hd hyq hxyq

end SigmaModel.LocFar
