module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M1.Statements.Energy
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Misc.XU2

/-!
# SmallBall, helper: the fine cube `Ỹ`, the counts, the event `𝒜` (Step 1 of Lemma 7.6)

The cube `Y` of the coarse torus with corner `o` and side `d` (`LinkOfCubeSideT`); the cube `Ỹ` of the fine
torus with corner `b o - R₁` and side `b d + 2R₁ + 1` contains every point within `R₁` of a point `b y`,
`y ∈ Y` (`inCorner_side`). The counts of the points and links of `Y` and of the plaquettes within `Ỹ`
(`card_corner`, `card_of_fst`, `card_of_fst_link` copied from M1 `SmallFine/Prob.lean`; `b_pos`,
`coarsePt_add_int` from M1 `SmallFine/Cell.lean`). The event `𝒜` is closed and has probability at least
`1 - #P a` (union bound).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The corner `b o - R₁` of the fine cube `Ỹ`. -/
@[expose] def corner (h : (Lf : ℕ) = b * Lc) (o : Pt (Torus Lc)) (R₁ : ℕ) : Pt (Torus Lf) :=
  fun α => coarsePt h o α - ((R₁ : ℕ) : Torus Lf)

/-- Every point within `R₁` of `b y`, `y` in the cube `Y`, lies in `Ỹ`. -/
theorem inCorner_side (h : (Lf : ℕ) = b * Lc) {o y : Pt (Torus Lc)} {d R₁ : ℕ}
    (hy : M2.InCubeSideT o d y) (hd : b * d + 2 * R₁ + 1 ≤ (Lf : ℕ)) (x : Pt (Torus Lf))
    (hx : pdist x (coarsePt h y) ≤ R₁) :
    CubeGauge.InCornerCube (corner h o R₁) (b * d + 2 * R₁ + 1) x := by
  intro α
  obtain ⟨k, hk, hyk⟩ := hy
  set t : ℤ := (x α - coarsePt h y α).valMinAbs with htdef
  have ht : |t| ≤ R₁ := by
    have h1 : ((x α - coarsePt h y α).valMinAbs).natAbs ≤ pdist x (coarsePt h y) :=
      Finset.le_sup (f := fun i => CoordAbs.cabs (x i - coarsePt h y i)) (Finset.mem_univ α)
    have h2 : ((t.natAbs : ℕ) : ℤ) ≤ (R₁ : ℤ) := by exact_mod_cast h1.trans hx
    rwa [Int.abs_eq_natAbs]
  have hxt : x α = coarsePt h y α + (t : Torus Lf) := by
    rw [htdef, ZMod.coe_valMinAbs]; ring
  have hy' : y α = o α + ((k α : ℤ) : ZMod (Lc : ℕ)) := by
    rw [hyk]; simp [proj]
  have hc : coarsePt h y α = coarsePt h o α + (b : Torus Lf) * ((k α : ℤ) : Torus Lf) := by
    simp only [coarsePt]
    rw [hy']
    exact Lib.Taylor.coarsePt_add_int h (o α) (k α)
  set n : ℤ := (b : ℤ) * k α + R₁ + t with hn
  have hk1 := hk α
  have ht1 := abs_le.1 ht
  have hbpos : (0 : ℤ) ≤ b := by positivity
  have hn0 : 0 ≤ n := by
    have : 0 ≤ (b : ℤ) * k α := mul_nonneg hbpos hk1.1
    linarith [ht1.1]
  have hn1 : n < b * d + 2 * R₁ + 1 := by
    have : (b : ℤ) * k α ≤ (b : ℤ) * d := mul_le_mul_of_nonneg_left hk1.2 hbpos
    linarith [ht1.2]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn0
  have hm1 : m < b * d + 2 * R₁ + 1 := by
    rw [hm] at hn1
    exact_mod_cast hn1
  have e : x α - corner h o R₁ α = (m : Torus Lf) := by
    have : (m : Torus Lf) = ((m : ℤ) : Torus Lf) := by simp
    rw [this, ← hm, hn]
    simp only [corner, hxt, hc]
    push_cast
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  exact hm1

/-! ## Counting -/

theorem card_cubeSide (L : ℕ+) (o : Pt (Torus L)) (d : ℕ) (Pr : Pt (Torus L) → Prop)
    [DecidablePred Pr] (hPr : ∀ y, Pr y → M2.InCubeSideT o d y) :
    (Finset.univ.filter Pr).card ≤ (d + 1) ^ 4 := by
  classical
  have hpts : ∀ y : Pt (Torus L), M2.InCubeSideT o d y →
      y ∈ Finset.univ.image (fun k : Dir → Fin (d + 1) =>
        o + proj L (fun α => ((k α : ℕ) : ℤ))) := by
    rintro y ⟨z, hz, rfl⟩
    refine Finset.mem_image.2 ⟨fun α => ⟨(z α).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := hz α; omega
    · congr 1
      funext α
      have := hz α
      simp only [proj]
      congr 1
      exact Int.toNat_of_nonneg this.1
  have hsub : (Finset.univ.filter Pr) ⊆ Finset.univ.image (fun k : Dir → Fin (d + 1) =>
        o + proj L (fun α => ((k α : ℕ) : ℤ))) := fun y hy =>
    hpts y (hPr y (Finset.mem_filter.1 hy).2)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- The links of the cube `Y`: at most `4 (d+1)^4`. -/
theorem card_links_cube (L : ℕ+) (o : Pt (Torus L)) (d : ℕ) [DecidablePred (M2.LinkOfCubeSideT o d)] :
    (Finset.univ.filter (M2.LinkOfCubeSideT o d)).card ≤ 4 * (d + 1) ^ 4 := by
  classical
  have h1 := Lib.Graphs.card_of_fst_link (M2.InCubeSideT o d) (Finset.univ.filter (M2.LinkOfCubeSideT o d))
    (fun e he => (Finset.mem_filter.1 he).2.1)
  have h2 := card_cubeSide L o d (M2.InCubeSideT o d) (fun _ h => h)
  calc _ ≤ _ := h1
    _ ≤ (d + 1) ^ 4 * 4 := Nat.mul_le_mul_right _ (le_of_eq_of_le (by congr) h2)
    _ = _ := by ring

/-- The plaquettes with vertices in a corner cube of side `d`: at most `16 d^4`. -/
theorem card_plaq_corner (L : ℕ+) (z : Pt (Torus L)) (d : ℕ)
    [DecidablePred (PlaqWithin (CubeGauge.InCornerCube z d))] :
    (Finset.univ.filter (PlaqWithin (CubeGauge.InCornerCube z d))).card ≤ 16 * d ^ 4 := by
  classical
  have h1 := Lib.Graphs.card_of_fst (CubeGauge.InCornerCube z d)
    (Finset.univ.filter (PlaqWithin (CubeGauge.InCornerCube z d))) (fun p hp => by
      have := ((Finset.mem_filter.1 hp).2 0).1
      simpa [Plaq.links] using this)
  have h2 := Lib.Graphs.card_corner L z d (CubeGauge.InCornerCube z d) (fun _ h => h)
  calc _ ≤ _ := h1
    _ ≤ d ^ 4 * 16 := Nat.mul_le_mul_right _ (le_of_eq_of_le (by congr) h2)
    _ = _ := by ring

/-! ## The event `𝒜` -/

theorem measurableSet_good {L : ℕ+} (Ps : Finset (Plaq (Torus L))) (δ : ℝ) :
    MeasurableSet {U : Field (Torus L) (SU N) | ∀ p ∈ Ps, absSU (hol U p) ≤ δ} := by
  have : {U : Field (Torus L) (SU N) | ∀ p ∈ Ps, absSU (hol U p) ≤ δ} =
      ⋂ p ∈ Ps, {U | absSU (hol U p) ≤ δ} := by
    ext U; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun p _ =>
    measurableSet_le (Lib.Misc.continuous_absSU_hol p).measurable measurable_const

/-- **The union bound**: `μ(𝒜) ≥ 1 - #P a`. -/
theorem measure_good_ge {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure μ]
    (Ps : Finset (Plaq (Torus L))) (δ : ℝ) (a : ℝ≥0∞)
    (ha : ∀ p ∈ Ps, μ {U | δ < absSU (hol U p)} ≤ a) :
    1 - Ps.card * a ≤ μ {U | ∀ p ∈ Ps, absSU (hol U p) ≤ δ} := by
  set A := {U : Field (Torus L) (SU N) | ∀ p ∈ Ps, absSU (hol U p) ≤ δ} with hA
  have hAm : MeasurableSet A := measurableSet_good Ps δ
  have hc : Aᶜ = ⋃ p ∈ Ps, {U : Field (Torus L) (SU N) | δ < absSU (hol U p)} := by
    ext U; simp [hA]
  have hle : μ Aᶜ ≤ Ps.card * a := by
    rw [hc]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ p ∈ Ps, a := Finset.sum_le_sum fun p hp => ha p hp
      _ = Ps.card * a := by simp [Finset.sum_const, nsmul_eq_mul]
  have h := prob_compl_eq_one_sub (μ := μ) hAm.compl
  rw [compl_compl] at h
  rw [h]
  exact tsub_le_tsub_left hle 1

end YMFlow.M2.Proofs.SmallBall
