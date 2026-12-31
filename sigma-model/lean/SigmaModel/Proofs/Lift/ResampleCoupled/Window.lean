module

public import SigmaModel.Proofs.Lift.ResampleCoupled.Iteration
public import SigmaModel.Proofs.Loc.Bonds.Closed.LocBondTail
public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! The length-test probability on the first half of a resampling window (L3832–L3835). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n J L : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)] {H : HistorySetup n J X g b β A}

/-- A positive length-test threshold independent of the period and history. -/
noncomputable def testThreshold (A : ℕ → ℝ) (L : ℕ) : ℝ :=
  (4 * (1 + |A 0| * L))⁻¹

theorem testThreshold_pos (A : ℕ → ℝ) (L : ℕ) : 0 < testThreshold A L := by
  unfold testThreshold
  positivity

theorem testThreshold_small (A : ℕ → ℝ) (L : ℕ) :
    A 0 * L * testThreshold A L ≤ 1/4 := by
  unfold testThreshold
  have hp : 0 < 4 * (1 + |A 0| * L) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (A 0)) (Nat.cast_nonneg (α := ℝ) L)]

omit [IsProbabilityMeasure (sphUnif n)] in
/-- A singleton bond probability bound implies the uniform bound over the at most eighteen
affected blocks. -/
theorem window_budget (φ : ℝ → ℝ) (hg : g = fun _ => ordinaryGrid φ L)
    (l u : ℕ) (δ : ℝ) (hδ : A 0 * L * δ ≤ 1/4) (B M : ℝ) (hB : 0 < B)
    (htail : ∀ j, l ≤ j → j ≤ l+u → j < J → ∀ e : EdgeOf (X.Grp j),
      (X.locMarginal (n := n) g b β j) {q | δ < ‖(X.per j).diff q e‖} ≤
        ENNReal.ofReal (6^M*B^(-M))) :
    WindowBudget H l u δ
      (ENNReal.ofReal (72 * (ordinaryGrid φ L).block.card * 6^M * B^(-M))) := by
  classical
  intro j hlj hj hjJ
  refine ⟨?_, fun P S hS => ?_⟩
  · rw [hg]
    exact hδ
  let T := S.image (parent X (g j) j (H.regular j hjJ).1.lawful (H.compatible j hjJ))
  have he := P.badEdges_le T δ (ENNReal.ofReal (6^M*B^(-M))) (htail j hlj hj hjJ)
  have hcard : T.card ≤ 18 := Finset.card_image_le.trans hS
  have hcard' : (T.card * (4 * (g j).block.card) : ℕ) ≤
      72 * (ordinaryGrid φ L).block.card := by
    rw [hg]
    calc
      _ ≤ 18 * (4 * (ordinaryGrid φ L).block.card) := Nat.mul_le_mul_right _ hcard
      _ = _ := by ring
  refine he.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (72 * ((ordinaryGrid φ L).block.card : ℝ)) * (6^M*B^(-M)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard'
    _ = _ := by ring

/-- The admitted history has the required single-bond tail at every tested level.
The bound is uniform in the torus and in the stiffness sequence. -/
theorem bond_tail_uniform {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L) (h4 : 4 ∣ L)
    (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
    (hR : LocRegularRules K φ L Ag C_L σ)
    (P D Hh M₀ : ℝ) (hP : 1000 ≤ P) (hH : 2 ≤ Hh) (hM₀ : 0 < M₀)
    (δ M : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 < T ∧ ∀ Pper : ℝ,
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      LiftRegularHistory (L := L) K Hh P D C_L M₀ β Pper s b B Y t w J m₀ →
      T ≤ B m₀ →
      ∀ i ≤ m₀, ∀ e : EdgeOf ((rectChain t w).Grp i),
        ((rectChain t w).locMarginal (n := n) K.grid b β i)
          {q | δ < ‖((rectChain t w).per i).diff q e‖} ≤ ENNReal.ofReal ((b i)^(-M)) := by
  obtain ⟨c,hc,htail⟩ := LocBondTail.onChain LocBondTail.proof n L hn hL φ Ag K C_L σ
    hR.1 hR.2.1 hR.2.2.2.1 hR.2.2.2.2.1 hR.2.2.2.2.2 P D hP
  obtain ⟨_,b₀,_,hb₀,htail⟩ := htail 1 (by norm_num)
  obtain ⟨b₁,hb₁,hsmall⟩ := shortBond_scales c δ M hc hδ
  let T := max (2*M₀+2) (M₀ + max b₀ b₁)
  refine ⟨T, by dsimp [T]; linarith [le_max_left (2*M₀+2) (M₀+max b₀ b₁)], ?_⟩
  intro Pper s β b B Y J m₀ t w _ _ hh hB i hi e
  let X := rectChain t w
  have hJ := hh.2.2.2.2.1
  have hsc := hh.1
  have hN : J ≤ s.N := hh.2.1.le
  have hreg (k : ℕ) (hk : k < J) : (K.grid k).IsRegular Ag ∧ 0 < b k := by
    refine ⟨by rw [hR.2.1]; exact hR.1, zero_lt_one.trans_le ?_⟩
    apply Tools.one_le_strength (s := s)
    · rw [hsc.1]
      exact Tools.stiffGamma_nonneg (L := L) hn (by omega)
    · rw [hsc.1]; exact hH
    · exact (hsc.2.2.2 k (hk.le.trans hN)).1
  have hrem (k : ℕ) (hk : k ≤ m₀) :=
    (hsc.2.2.2 k (by omega : k ≤ s.N)).2.1
  have hle := SpinPredictionBounds.remaining_anti hn hL (hrem i hi) (hrem m₀ le_rfl) hi
  have habs := (abs_le.mp (hsc.2.2.2 i (by omega : i ≤ s.N)).2.2).1
  have hb : max b₀ b₁ ≤ b i := by
    have ht := (le_max_right (2*M₀+2) (M₀+max b₀ b₁)).trans hB
    linarith
  have hside := rectChain_sides φ L t w J (by rw [← hR.2.1]; exact hh.2.1.compatible)
  have hiJ : i < J := by omega
  have hdiv : 4 ∣ t i ∧ 4 ∣ w i := by
    obtain ⟨h1,h2⟩ := hside i hiJ
    rw [h1,h2]
    exact ⟨h4.trans (Nat.dvd_mul_right L _), h4.trans (Nat.dvd_mul_right L _)⟩
  have hav : K.IsAvailable s β b Y i X := fun k hk => hh.available k (by omega)
  have hscale : LocScaleRange n L P D s i (b i) := by
    refine ⟨?_, ?_, ?_, ?_, by omega, (hsc.2.2.2 i (by omega)).1⟩
    all_goals rw [hsc.1]
    all_goals first | rfl | exact hH
  have htail' := (htail s β b Y i t w hsc.2.2.1
    (fun k hk => (hreg k (by omega)).2) (fun k hk => hside k (by omega))
    hscale ((le_max_left _ _).trans hb) hdiv.1 hdiv.2 (Or.inr hav) {e}).1
  obtain ⟨hshort, hrate⟩ := hsmall (b i) ((le_max_right _ _).trans hb)
  refine (measure_mono ?_).trans (htail'.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro q hq e' he'
    have ee : e' = e := Finset.mem_singleton.mp he'
    subst e'
    exact hshort.trans_lt hq
  · simpa using hrate

end SigmaModel.ResampleCoupled
