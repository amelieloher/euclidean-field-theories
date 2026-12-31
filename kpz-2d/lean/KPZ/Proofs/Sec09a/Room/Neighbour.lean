module

public import KPZ.Proofs.Sec09a.Room.Exterior
public import KPZ.Proofs.Sec09a.Room.Median
public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Sec09a.Room.Profiles
import KPZ.Proofs.Sec09a.Room.ProfileCompact
import KPZ.Proofs.Sec09a.Room.Fields
public import KPZ.Proofs.Sec09a.Room.SquareTests
import KPZ.Proofs.Sec09a.Room.Shear
import KPZ.Proofs.Common.GaussianKernels

/-!
# The free profile of a neighbour and its outer piece

The two pieces are oriented from the fixed endpoint towards the middle,
as in Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- Times of the two consecutive pieces on one side of the middle
interval, together with the direction in which they are traversed. -/
public structure NeighbourCut where
  /-- Start of the outer interval. -/
  outerStart : ℝ
  /-- End of the outer interval. -/
  outerEnd : ℝ
  /-- Start of the neighbour interval. -/
  start : ℝ
  /-- End of the neighbour interval. -/
  stop : ℝ
  /-- Whether the intervals are traversed backwards. -/
  reverse : Bool

variable {Ω : Type} [MeasurableSpace Ω]

/-- The profile from an incoming square to a terminal square. The first
sample provides the outer noise and the second the neighbouring noise. -/
@[expose] public noncomputable def neighbourProfile (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (cut : NeighbourCut)
    (test : ℕ → Plane × Plane) (c₁ c₂ : Plane) (past slab : Ω) : ℝ :=
  ⨆ j, orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd
      0 ((test j).1 + c₁) past +
    orientedFree η d v ξ cut.reverse cut.start cut.stop ((test j).1 + c₁) ((test j).2 + c₂) slab

variable {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The two free heights, with fixed samples, are continuous as a
function of the two cut positions. -/
public theorem continuous_neighbour_pair (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (cut : NeighbourCut)
    (ho : cut.outerStart + 2 ≤ cut.outerEnd) (hn : cut.start + 2 ≤ cut.stop) (past slab : Ω) :
    Continuous (fun z : Plane × Plane =>
      orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 z.1 past +
      orientedFree η d v ξ cut.reverse cut.start cut.stop z.1 z.2 slab) := by
  let f : Plane × Plane → Plane × Plane := fun q => (0, q.1)
  have hf : Continuous f := continuous_const.prodMk continuous_fst
  have h₀ := orientedFree_continuous (η := η) hξ hd hv cut.reverse ho past
  have h₁ := orientedFree_continuous (η := η) hξ hd hv cut.reverse hn slab
  exact (h₀.comp hf).add h₁

/-- In an oriented interval, the deterministic free term is the same
quadratic function of the displacement in either direction. -/
public theorem orientedFree_eq (rev : Bool) {a b : ℝ} (hab : a < b) (x y : Plane) (ω : Ω) :
    orientedFree η d v ξ rev a b x y ω =
      (if rev then twoEndedHeight η d v ξ a b y x ω else twoEndedHeight η d v ξ a b x y ω) +
        Real.log (heatKernel (b - a) (y - x)) := by
  cases rev
  · rfl
  · simp only [orientedFree, ite_true, freeHeight, KPZ.log_heatKernel_inv (sub_pos.mpr hab),
      norm_sub_rev x y]

private theorem bounded_additive_offsets (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (cut : NeighbourCut)
    (ho : cut.outerStart + 2 ≤ cut.outerEnd) (hn : cut.start + 2 ≤ cut.stop)
    {R : ℝ} {x y : ℕ → Plane} {c : Plane}
    (hx : ∀ j, x j ∈ closedSquare c R) (ω : Ω) :
    BddAbove (range fun j => orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) ω +
      Real.log (heatKernel (cut.stop - cut.start) (y j - x j))) := by
  let F : Plane → ℝ := fun z => orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 z ω
  let p : Plane → Plane × Plane := fun z => (0, z)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  have hc : Continuous F := by
    change Continuous ((fun q : Plane × Plane => orientedFree η d v ξ cut.reverse
      cut.outerStart cut.outerEnd q.1 q.2 ω) ∘ p)
    exact (orientedFree_continuous (η := η) hξ hd hv cut.reverse ho ω).comp hp
  have hK : IsCompact (F '' closedSquare c R) := (isCompact_closedSquare_room c R).image hc
  obtain ⟨U, hU⟩ := hK.bddAbove
  let t := cut.stop - cut.start
  have ht : 0 < t := by dsimp only [t]; linarith
  let V := Real.log (2 * Real.pi * t)⁻¹
  refine ⟨U + V, forall_mem_range.mpr fun i => ?_⟩
  have Hu : F (x i) ≤ U := hU (mem_image_of_mem F (hx i))
  have Hv : Real.log (heatKernel t (y i - x i)) ≤ V := by
    rw [KPZ.log_heatKernel_inv ht]
    exact sub_le_self _ (by positivity)
  exact add_le_add Hu Hv

/-- The profile concentrates under the redrawn neighbouring noise, for
every fixed value of the outer noise. -/
public theorem neighbour_redraw_tail (hc : LevelCap.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ c' : ℝ, 0 < ε₀ ∧ 0 < c' ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
      IsLevelBase η Cw ε P ξ d v N s a b ℓ →
    ∀ (cut : NeighbourCut), cut.outerStart + 2 ≤ cut.outerEnd →
      cut.start + 2 ≤ cut.stop → cut.stop = cut.start + levelSbar s ℓ →
    ∀ {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r),
      R ≤ Real.sqrt ((levelSbar s ℓ : ℝ) * b) → r ≤ Real.sqrt ((levelSbar s ℓ : ℝ) * b) →
    ∀ (c₁ c₂ : Plane) (past : Ω),
      let test (j : ℕ) := (squareTests hR hr j).1
      let S : Ω → ℝ := neighbourProfile η d v ξ cut test c₁ c₂ past
      ∀ z : ℝ, 0 ≤ z →
        P.real {ω | z * b < |S ω - lowerMedian P S|} ≤
          2 * Real.exp (-(c' * ℓ * min (z ^ 2) z)) := by
  obtain ⟨ε₀, c', hε₀, hc', hh⟩ := level_neighbour_profile hc η Cw hCw
  refine ⟨ε₀, c', hε₀, hc', ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev cut ho hn hcut R r hR hr hR' hr' c₁ c₂ past test S
  let x (j : ℕ) := (test j).1 + c₁
  let y (j : ℕ) := (test j).2 + c₂
  let α (j : ℕ) := orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) past +
    Real.log (heatKernel (cut.stop - cut.start) (y j - x j))
  have hx (j : ℕ) : x j ∈ closedSquare c₁ R := by
    simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr j).2.1 c₁
  have hy (j : ℕ) : y j ∈ closedSquare c₂ r := by
    simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr j).2.2 c₂
  have hw := hlev.2.2.1
  have hα : BddAbove (range α) :=
    bounded_additive_offsets hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le cut ho hn (y := y) hx past
  have hs : S = fun ω => ⨆ j,
      (if cut.reverse then twoEndedHeight η d v ξ cut.start (cut.start + levelSbar s ℓ) (y j) (x j) ω
        else twoEndedHeight η d v ξ cut.start (cut.start + levelSbar s ℓ) (x j) (y j) ω) + α j := by
    funext ω
    dsimp only [S, neighbourProfile]
    congr with j
    change orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) past +
      orientedFree η d v ξ cut.reverse cut.start cut.stop (x j) (y j) ω = _
    rw [orientedFree_eq cut.reverse (by linarith : cut.start < cut.stop)]
    dsimp only [α]
    rw [← hcut]
    ring
  rw [hs]
  exact hh Ω P ξ hξ ε hε d v N s a b ℓ hlev c₁ c₂ R r hR hR' hr hr' x y α hx hy hα
    cut.start cut.reverse

/-- Moving the terminal square compares the two profile medians by the
maximum quadratic change of the deterministic free term. -/
public theorem neighbour_median_shear (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (cut : NeighbourCut)
    (ho : cut.outerStart + 2 ≤ cut.outerEnd) (hn : cut.start + 2 ≤ cut.stop)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (c₁ c₂ e : Plane) (past : Ω)
    {M : ℝ} (hM : ∀ x ∈ closedSquare c₁ R, ∀ y ∈ closedSquare c₂ r, ‖y - x‖ ≤ M) :
    let test (j : ℕ) := (squareTests hR hr j).1
    let S₀ := neighbourProfile η d v ξ cut test c₁ c₂ past
    let S₁ := neighbourProfile η d v ξ cut test c₁ (c₂ + e) past
    |lowerMedian P S₀ - lowerMedian P S₁| ≤
      ‖e‖ * M / (cut.stop - cut.start) + ‖e‖ ^ 2 / (2 * (cut.stop - cut.start)) := by
  intro test S₀ S₁
  let t := cut.stop - cut.start
  have ht : 2 ≤ t := by dsimp only [t]; linarith
  have ht₀ : 0 < t := by linarith
  have he : cut.start + t = cut.stop := by dsimp only [t]; ring
  let x (j : ℕ) := (test j).1 + c₁
  let y (j : ℕ) := (test j).2 + c₂
  let α (j : ℕ) := orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) past +
    Real.log (heatKernel t (y j - x j))
  let β (j : ℕ) := orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) past +
    Real.log (heatKernel t (y j + e - x j))
  have hx (j : ℕ) : x j ∈ closedSquare c₁ R := by
    simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr j).2.1 c₁
  have hy (j : ℕ) : y j ∈ closedSquare c₂ r := by
    simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr j).2.2 c₂
  have hy' (j : ℕ) : y j + e ∈ closedSquare (c₂ + e) r := add_mem_closedSquare (hy j) e
  have hα : BddAbove (range α) := bounded_additive_offsets hξ hd hv cut ho hn (y := y) hx past
  have hβ : BddAbove (range β) := bounded_additive_offsets hξ hd hv cut ho hn (y := fun j => y j + e) hx past
  have hb (j : ℕ) : |α j - β j| ≤ ‖e‖ * M / t + ‖e‖ ^ 2 / (2 * t) := by
    dsimp only [α, β]
    rw [add_sub_add_left_eq_sub, abs_sub_comm, show y j + e - x j = y j - x j + e by abel]
    exact (free_shear_cost ht₀ (y j - x j) e).trans
      (add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM (x j) (hx j) (y j) (hy j)) (norm_nonneg e)) ht₀.le) le_rfl)
  let H (z w : Plane) (ω : Ω) := if cut.reverse then
    twoEndedHeight η d v ξ cut.start cut.stop w z ω else
    twoEndedHeight η d v ξ cut.start cut.stop z w ω
  have hb₀ : ∀ ω, BddAbove (range fun i => H (x i) (y i) ω + α i) := by
    cases hrev : cut.reverse
    · simpa only [H, hrev, Bool.false_eq_true, ite_false] using
        bounded_square_profile (η := η) hξ hd hv hn hx hy hα
    · simpa only [H, hrev, ite_true] using
        bounded_square_profile (η := η) hξ hd hv hn hy hx hα
  have hb₁ : ∀ ω, BddAbove (range fun i => H (x i) (y i + e) ω + β i) := by
    cases hrev : cut.reverse
    · simpa only [H, hrev, Bool.false_eq_true, ite_false] using
        bounded_square_profile (η := η) hξ hd hv hn hx hy' hβ
    · simpa only [H, hrev, ite_true] using
        bounded_square_profile (η := η) hξ hd hv hn hy' hx hβ
  have hshear := profile_shear_median P η hd hv ξ hξ ht cut.start cut.reverse e x y α β hb
    (bounded_square_profile (η := η) hξ hd hv (by linarith : 0 + 2 ≤ t) hx hy hα)
    (bounded_square_profile (η := η) hξ hd hv (by linarith : 0 + 2 ≤ t) hx hy hβ)
  rw [he] at hshear
  have h₀ : S₀ = fun ω => ⨆ j, H (x j) (y j) ω + α j := by
    funext ω
    dsimp only [S₀, neighbourProfile]
    congr with j
    change orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) past +
      orientedFree η d v ξ cut.reverse cut.start cut.stop (x j) (y j) ω = _
    rw [orientedFree_eq cut.reverse (by linarith : cut.start < cut.stop)]
    dsimp only [H, α, t]
    ring
  have h₁ : S₁ = fun ω => ⨆ j, H (x j) (y j + e) ω + β j := by
    funext ω
    dsimp only [S₁, neighbourProfile]
    congr with j
    rw [← add_assoc]
    change orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x j) past +
      orientedFree η d v ξ cut.reverse cut.start cut.stop (x j) (y j + e) ω = _
    rw [orientedFree_eq cut.reverse (by linarith : cut.start < cut.stop)]
    dsimp only [H, β, t]
    ring
  rw [h₀, h₁]
  exact hshear hb₀ hb₁

end KPZ.Room
