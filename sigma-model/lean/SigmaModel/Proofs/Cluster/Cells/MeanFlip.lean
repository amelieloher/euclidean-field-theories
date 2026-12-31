module

public import SigmaModel.Proofs.Cluster.Cells.Independence
public import SigmaModel.Proofs.Cluster.Grid.LabelAction
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation

/-!
# ScreenCellMeanFlip
The arcs from L6147–L6151 rotate the spins along a closed cell's boundary.
The conditional interior update transports this half turn as in L6177.
-/

public section

open MeasureTheory

namespace SigmaModel
namespace ScreenCells

private theorem axis_add (φ θ : ℝ) :
    screenAxisArc (φ + θ) = screenAxisArc φ * screenAxisArc θ := by
  apply Quaternion.ext
  · simp [screenAxisArc, Real.cos_add]
  · simp [screenAxisArc]
  · simp [screenAxisArc]
  · simp [screenAxisArc, Real.sin_add, add_comm]

private theorem axis_period (θ : ℝ) (m : ℤ) :
    screenAxisArc (θ + m * (2 * Real.pi)) = screenAxisArc θ := by
  simp only [screenAxisArc, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem edge_shift (k g h : ZMod 4) (τ : ℝ) :
    screenEdgeArc (k + g) (k + h) τ =
      screenAxisArc (screenLabelAngle k) * screenEdgeArc g h τ := by
  let m : ℕ := (k.val + g.val) / 4
  have hv : k.val + g.val = (k + g).val + 4 * m := by
    rw [ZMod.val_add]; omega
  have hr : (k.val : ℝ) + (g.val : ℝ) = ((k + g).val : ℝ) + 4 * (m : ℝ) := by
    exact_mod_cast hv
  have he : screenLabelAngle k + screenLabelAngle g =
      screenLabelAngle (k + g) + (m : ℤ) * (2 * Real.pi) := by
    unfold screenLabelAngle
    push_cast
    linear_combination (Real.pi / 2) * hr
  rw [screenEdgeArc, screenEdgeArc, ← axis_add, add_sub_add_left_eq_sub,
    ← add_assoc, he, add_right_comm (screenLabelAngle (k + g)), axis_period]

private theorem vertex_shift (k g : ZMod 4) :
    screenAxisArc (screenLabelAngle (k + g)) =
      screenAxisArc (screenLabelAngle k) * screenAxisArc (screenLabelAngle g) := by
  simpa only [(ScreenLabelAction.proof.1 _ _).1] using edge_shift k g g 0

private theorem arc_shift_owner {a b t w S : ℕ} (o : Site t w) (x : Site t w)
    (g h : ScreenLabels (Site a b)) (k : ZMod 4)
    (hh : ∀ v ∈ screenCorners (screenOwner a b o S x), h v = k + g v) :
    screenArcAt o S h x = screenAxisArc (screenLabelAngle k) * screenArcAt o S g x := by
  let v := screenOwner a b o S x
  change ∀ u ∈ screenCorners v, h u = k + g u at hh
  have h₀ := hh v (by simp [screenCorners])
  have h₁ := hh (v + (1, 0)) (by simp [screenCorners])
  have h₂ := hh (v + (0, 1)) (by simp [screenCorners])
  dsimp only [screenArcAt]
  split
  · change screenEdgeArc (h v) (h (v + (1, 0))) _ = _
    rw [h₀, h₁]
    apply edge_shift
  · change screenEdgeArc (h v) (h (v + (0, 1))) _ = _
    rw [h₀, h₂]
    apply edge_shift

private theorem arc_shift_closed {a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hS : 0 < S) (o : Site (a * S) (b * S))
    (v : Site a b) (g h : ScreenLabels (Site a b)) (k : ZMod 4)
    (hh : ∀ u ∈ screenCorners v, h u = k + g u) {i j : ℕ} (hi : i ≤ S) (hj : j ≤ S) :
    screenArcAt o S h (cellPoint o S v i j) =
      screenAxisArc (screenLabelAngle k) * screenArcAt o S g (cellPoint o S v i j) := by
  let x := cellPoint o S v i j
  obtain ⟨ho, hx, hy⟩ := cellPoint_coords hS o v hi hj
  change screenOwner a b o S x = _ at ho
  change (x.1 - o.1).val % S = _ at hx
  change (x.2 - o.2).val % S = _ at hy
  change screenArcAt o S h x = screenAxisArc (screenLabelAngle k) * screenArcAt o S g x
  have h₁ := hh (v + (1, 0)) (by simp [screenCorners])
  have h₂ := hh (v + (0, 1)) (by simp [screenCorners])
  have h₃ := hh (v + (1, 1)) (by simp [screenCorners])
  have hRight : v + (1, 0) + (0, 1) = v + (1, 1) := by simp [add_assoc]
  have hTop : v + (0, 1) + (1, 0) = v + (1, 1) := by simp [add_assoc]
  have zeroArc (r s : ZMod 4) := (ScreenLabelAction.proof.1 r s).1
  by_cases hiS : i = S
  · by_cases hjS : j = S
    · simp only [hiS, hjS, ite_true] at ho hx hy
      simpa only [screenArcAt, ho, hx, hy, ite_true, Nat.cast_zero, zero_div, zeroArc, h₃]
        using vertex_shift k (g (v + (1, 1)))
    · simp only [hiS, hjS, ite_true, ite_false] at ho hx hy
      by_cases hj₀ : j = 0
      · simpa only [screenArcAt, ho, hx, hy, hj₀, ite_true, Nat.cast_zero, zero_div, zeroArc, h₁]
          using vertex_shift k (g (v + (1, 0)))
      · simpa only [screenArcAt, ho, hy, hj₀, ite_false, hRight, h₁, h₃]
          using edge_shift k (g (v + (1, 0))) (g (v + (1, 1))) ((j : ℝ) / S)
  · by_cases hjS : j = S
    · simp only [hiS, hjS, ite_true, ite_false] at ho hx hy
      simpa only [screenArcAt, ho, hx, hy, ite_true, hTop, h₂, h₃]
        using edge_shift k (g (v + (0, 1))) (g (v + (1, 1))) ((i : ℝ) / S)
    · have ho' : screenOwner a b o S x = v := by
        simpa only [hiS, hjS, ite_false, show ((0, 0) : Site a b) = 0 from rfl, add_zero] using ho
      exact arc_shift_owner o x g h k (by rwa [ho'])

private theorem arc_norm {a b t w S : ℕ} (o : Site t w) (g : ScreenLabels (Site a b))
    (x : Site t w) : ‖screenArcAt o S g x‖ = 1 := by
  dsimp only [screenArcAt]
  split <;> exact (ScreenLabelAction.proof.1 _ _).2.2 _

private theorem action_coe {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ) (ha : ‖a‖ = 1)
    (q : Sph n) : (screenSpinAction hn a q : Amb n) = Bg.quaternionSpin hn a q := by
  obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 a ha
  have hw : ‖Bg.quaternionSpin hn a (q : Amb n)‖ = 1 := by
    rw [← hR]; simp
  simp [screenSpinAction, hw]

private theorem label_rotation {n : ℕ} (hn : 3 ≤ n) (j : Bool) :
    let k : ZMod 4 := if j then 1 else 0
    ∃ R : Amb n ≃ₗᵢ[ℝ] Amb n,
      (∀ a : Quaternion ℝ, ‖a‖ = 1 → ∀ q : Sph n,
        screenSpinAction hn (screenAxisArc (screenLabelAngle k) * a) q =
          rotSpin R (screenSpinAction hn a q)) ∧
      ∀ q : Sph n, screenFirst hn (rotSpin R q) = (if j then -1 else 1) * screenFirst hn q := by
  cases j
  · have hk : screenAxisArc (screenLabelAngle (0 : ZMod 4)) = 1 := by
      apply Quaternion.ext <;> simp [screenLabelAngle, screenAxisArc]
    refine ⟨LinearIsometryEquiv.refl ℝ (Amb n), ?_, ?_⟩
    · intro a _ q
      change screenSpinAction hn (screenAxisArc (screenLabelAngle 0) * a) q = _
      rw [hk, one_mul]
      rfl
    · intro q
      simp [rotSpin, screenFirst]
  · have hv : (1 : ZMod 4).val = 1 := by decide
    have hk : screenAxisArc (screenLabelAngle (1 : ZMod 4)) = Bg.halfTurnLift := by
      norm_num [screenLabelAngle, hv, screenAxisArc, Bg.halfTurnLift]
    have hK := Bg.Quaternion.proof.1
    obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 Bg.halfTurnLift hK
    refine ⟨R, ?_, ?_⟩
    · intro a ha q
      change screenSpinAction hn (screenAxisArc (screenLabelAngle 1) * a) q = _
      rw [hk]
      have hm : ‖Bg.halfTurnLift * a‖ = 1 := by rw [norm_mul, hK, ha, mul_one]
      apply Subtype.ext
      change (screenSpinAction hn (Bg.halfTurnLift * a) q : Amb n) =
        R (screenSpinAction hn a q : Amb n)
      rw [action_coe hn _ hm, action_coe hn _ ha, hR,
        (Bg.Quaternion.proof.2.2 n hn).2.1 _ _ hK ha]
    · intro q
      change R (q : Amb n) ⟨0, by omega⟩ = -1 * screenFirst hn q
      rw [hR, (Bg.Quaternion.proof.2.2 n hn).2.2]
      simp [screenFirst]

private theorem arc_shift_neighbour {a b t w S : ℕ} [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (ht : ScreeningTorus a b S t w) (o : Site t w) (v : Site a b)
    (g h : ScreenLabels (Site a b)) (k : ZMod 4)
    (hh : ∀ u ∈ screenCorners v, h u = k + g u) {y : Site t w}
    (hy : y ∈ Bg.exteriorNeighbours (screenCellInterior o S v)) :
    screenArcAt o S h y = screenAxisArc (screenLabelAngle k) * screenArcAt o S g y := by
  obtain ⟨hS, _, _, rfl, rfl⟩ := ht
  obtain ⟨i, j, hi, hj, rfl⟩ := neighbour_offsets hy
  exact arc_shift_closed hS o v g h k hh hi hj

private theorem update_mean_in_cell {n a b t w S : ℕ} [NeZero a] [NeZero b]
    [NeZero t] [NeZero w] (hn : 3 ≤ n) (ht : ScreeningTorus a b S t w) (o : Site t w)
    (β : ℝ) (η : Config (Site t w) n) (v : Site a b) (x : screenCellInterior o S v) :
    let Q := Finset.univ \ screenGrid o S Finset.univ
    (∫ q, screenFirst hn (q x) ∂(Bg.condUpdate β Q η)) =
      ∫ q, screenFirst hn (q x) ∂(condLaw β (screenCellInterior o S v) η) := by
  let I := screenCellInterior o S v
  have hf : Measurable (fun q : Config I n => screenFirst hn (q x)) :=
    (continuous_first hn).measurable.comp (measurable_pi_apply x)
  dsimp only
  rw [← map_update_cell (by omega) ht β o η v]
  have hI : Measurable (I.restrict : Config (Site t w) n → Config I n) :=
    Finset.measurable_restrict I
  rw [integral_map hI.aemeasurable hf.aestronglyMeasurable]
  rfl

private theorem conditional_mean_rotation {n t w : ℕ} (hn : 3 ≤ n)
    (β : ℝ) (I : Finset (Site t w)) (x : I) (ηg ηh : Config (Site t w) n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (c : ℝ)
    (hη : Set.EqOn ηh (rotConfig R ηg) (Bg.exteriorNeighbours I))
    (hR : ∀ q : Sph n, screenFirst hn (rotSpin R q) = c * screenFirst hn q) :
    (∫ q, screenFirst hn (q x) ∂(condLaw β I ηh)) =
      c * ∫ q, screenFirst hn (q x) ∂(condLaw β I ηg) := by
  have hm : Measurable (rotConfig R : Config I n → Config I n) :=
    (Bg.ProductRotation.proof n (fun _ : I => R)).measurable
  have hf : Measurable (fun q : Config I n => screenFirst hn (q x)) :=
    (continuous_first hn).measurable.comp (measurable_pi_apply x)
  rw [Bg.CondLawLocality.proof n t w β I ηh (rotConfig R ηg) hη,
    (Bg.CondLawRotation.proof n t w β I ηg R).1,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simp only [rotConfig, hR, integral_const_mul]

end ScreenCells

theorem ScreenCellMeanFlip.proof : ScreenCellMeanFlip.Stmt := by
  intro n a b t w S _ _ _ _ hn ht β o η σ g h x j hh
  let G := screenGrid o S Finset.univ
  let Q := Finset.univ \ G
  let v := screenOwner a b o S x
  let k : ZMod 4 := if j then 1 else 0
  let ηg := glue G (screenRotate hn o S G g false σ) η
  let ηh := glue G (screenRotate hn o S G h false σ) η
  obtain ⟨R, hR, hFirst⟩ := ScreenCells.label_rotation hn j
  have hgrid (y : Site t w) (hy : y ∈ G)
      (ha : screenArcAt o S h y =
        screenAxisArc (screenLabelAngle k) * screenArcAt o S g y) :
      ηh y = rotConfig R ηg y := by
    change glue G (screenRotate hn o S G h false σ) η y =
      rotSpin R (glue G (screenRotate hn o S G g false σ) η y)
    rw [glue_of_mem _ _ hy, glue_of_mem _ _ hy]
    change screenSpinAction hn (screenArcAt o S h y) (σ ⟨y, hy⟩) =
      rotSpin R (screenSpinAction hn (screenArcAt o S g y) (σ ⟨y, hy⟩))
    rw [ha]
    exact hR _ (ScreenCells.arc_norm o g y) _
  change (∫ q, screenFirst hn (q x) ∂(Bg.condUpdate β Q ηh)) =
    (if j then -1 else 1) * ∫ q, screenFirst hn (q x) ∂(Bg.condUpdate β Q ηg)
  by_cases hx : x ∈ G
  · have hxQ : x ∉ Q := fun hm => (Finset.mem_sdiff.mp hm).2 hx
    have hf := (ScreenCells.continuous_first hn).measurable
    rw [ScreenCells.integral_update_of_fixed (by omega) β Q ηh x hxQ _ hf,
      ScreenCells.integral_update_of_fixed (by omega) β Q ηg x hxQ _ hf,
      hgrid x hx (ScreenCells.arc_shift_owner o x g h k hh)]
    exact hFirst (ηg x)
  · have hmem := ScreenCells.mem_owner_of_not_mem_grid ht o hx
    let xI : screenCellInterior o S v := ⟨x, hmem⟩
    have hη : Set.EqOn ηh (rotConfig R ηg) (Bg.exteriorNeighbours (screenCellInterior o S v)) :=
      fun y hy => hgrid y (ScreenCells.neighbours_mem_grid ht o hy)
        (ScreenCells.arc_shift_neighbour ht o v g h k hh hy)
    rw [ScreenCells.update_mean_in_cell hn ht o β ηh v xI,
      ScreenCells.update_mean_in_cell hn ht o β ηg v xI]
    exact ScreenCells.conditional_mean_rotation hn β _ xI ηg ηh R _ hη hFirst

end SigmaModel
