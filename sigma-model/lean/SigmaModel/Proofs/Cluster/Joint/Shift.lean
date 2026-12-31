module

public import SigmaModel.Statements.Cluster.Expansion
public import SigmaModel.Proofs.Bg.Sphere.Quaternion.Action
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Common label shifts
The common rotation preserves the full torus grid density at L6151. The resulting
increment sum at L6169 only needs this symmetry, independently of cell locality.
-/

public section

open MeasureTheory

namespace SigmaModel.ScreenJoint

private theorem axis_mul (x y : ℝ) :
    screenAxisArc x * screenAxisArc y = screenAxisArc (x + y) := by
  ext <;> simp [screenAxisArc, Real.cos_add, Real.sin_add]
  ring

private theorem edge_shift (k g h : ZMod 4) (τ : ℝ) :
    screenEdgeArc (k + g) (k + h) τ =
      screenAxisArc (screenLabelAngle k) * screenEdgeArc g h τ := by
  let m := (k.val + g.val) / 4
  have hm : (k + g).val + 4 * m = k.val + g.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div _ _
  have hr : ((k + g).val : ℝ) + 4 * (m : ℝ) = (k.val : ℝ) + (g.val : ℝ) := by
    exact_mod_cast hm
  have ha : screenLabelAngle k + screenLabelAngle g =
      screenLabelAngle (k + g) + (m : ℤ) * (2 * Real.pi) := by
    unfold screenLabelAngle
    push_cast
    linear_combination -(Real.pi / 2) * hr
  have hd : k + h - (k + g) = h - g := by abel
  rw [screenEdgeArc, hd, screenEdgeArc, axis_mul, ← add_assoc, ha]
  have he : screenLabelAngle (k + g) + (m : ℤ) * (2 * Real.pi) +
      τ * screenLabelAngle (h - g) =
      screenLabelAngle (k + g) + τ * screenLabelAngle (h - g) +
        (m : ℤ) * (2 * Real.pi) := by ring
  rw [he]
  simp only [screenAxisArc, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem arc_shift {a b t w : ℕ} (o : Site t w) (S : ℕ)
    (k : ZMod 4) (g : ScreenLabels (Site a b)) (x : Site t w) :
    screenArcAt o S (screenShift k g) x =
      screenAxisArc (screenLabelAngle k) * screenArcAt o S g x := by
  simp only [screenArcAt]
  split <;> exact edge_shift _ _ _ _

private theorem axis_norm (θ : ℝ) : ‖screenAxisArc θ‖ = 1 := by
  have h : Quaternion.normSq (screenAxisArc θ) = 1 := by
    rw [Quaternion.normSq_def']
    simp [screenAxisArc, add_comm]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (screenAxisArc θ)]

private theorem spinAction_val {n : ℕ} (hn : 3 ≤ n) (u : Quaternion ℝ)
    (hu : ‖u‖ = 1) (q : Sph n) :
    (screenSpinAction hn u q : Amb n) = Bg.quaternionSpin hn u q := by
  obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 u hu
  have h : ‖Bg.quaternionSpin hn u (q : Amb n)‖ = 1 := by rw [← hR]; simp
  simp [screenSpinAction, h]

private theorem rotate_shift {n a b t w : ℕ} (hn : 3 ≤ n) (o : Site t w)
    (S : ℕ) (G : Finset (Site t w)) (k : ZMod 4) (g : ScreenLabels (Site a b))
    (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ v, R v = Bg.quaternionSpin hn (screenAxisArc (screenLabelAngle k)) v)
    (σ : Config G n) :
    screenRotate hn o S G (screenShift k g) false σ =
      rotConfig R (screenRotate hn o S G g false σ) := by
  funext x
  let u := screenArcAt o S g x
  let v := screenAxisArc (screenLabelAngle k)
  have hU : ‖u‖ = 1 := by
    dsimp only [u, screenArcAt]
    split <;> exact axis_norm _
  have hV : ‖v‖ = 1 := axis_norm _
  have hVU : ‖v * u‖ = 1 := by rw [norm_mul, hV, hU, mul_one]
  apply Subtype.ext
  change (screenSpinAction hn (screenArcAt o S (screenShift k g) x) (σ x) : Amb n) =
    R (screenSpinAction hn u (σ x) : Amb n)
  rw [arc_shift, spinAction_val hn _ hVU, hR, spinAction_val hn u hU]
  exact (Bg.Quaternion.proof.2.2 n hn).2.1 v u hV hU (σ x)

private theorem grid_glue_rot {n t w : ℕ} [NeZero t] [NeZero w]
    (G : Finset (Site t w)) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (η : Config (Site t w) n) (σ : Config G n)
    (q : Config (Finset.univ \ G : Finset (Site t w)) n) :
    glue (Finset.univ \ G) (rotConfig R q) (glue G (rotConfig R σ) η) =
      rotConfig R (glue (Finset.univ \ G) q (glue G σ η)) := by
  funext x
  by_cases hx : x ∈ G <;> simp [glue, rotConfig, hx]

private theorem energy_rot {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site t w) n) :
    energyOn β X (rotConfig R q) = energyOn β X q := by
  unfold energyOn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  change β / 2 * ‖R (q x : Amb n) - R (q (x + step t w i) : Amb n)‖ ^ 2 = _
  rw [← map_sub, R.norm_map]
  rfl

private theorem grid_density_rot {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ)
    (G : Finset (Site t w)) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (η : Config (Site t w) n) (σ : Config G n) :
    screenGridDensity β Finset.univ G η (rotConfig R σ) =
      screenGridDensity β Finset.univ G η σ := by
  let I : Finset (Site t w) := Finset.univ \ G
  let H (q : Config I n) :=
    Real.exp (-energyOn β Finset.univ (glue I q (glue G (rotConfig R σ) η)))
  have hH : Measurable H :=
    (Real.continuous_exp.comp (((continuous_energyOn β Finset.univ).comp
      (continuous_glue I (glue G (rotConfig R σ) η))).neg)).measurable
  have hR : MeasurePreserving (rotConfig R : Config I n → Config I n)
      (productUnif I n) (productUnif I n) :=
    Bg.ProductRotation.proof n (fun _ => R)
  have hi : (∫ q, H q ∂productUnif I n) =
      ∫ q, H (rotConfig R q) ∂productUnif I n := by
    conv_lhs => rw [← hR.map_eq]
    exact integral_map hR.measurable.aemeasurable hH.aestronglyMeasurable
  have hnum : (∫ q, H q ∂productUnif I n) =
      ∫ q, Real.exp (-energyOn β Finset.univ (glue I q (glue G σ η)))
        ∂productUnif I n := by
    rw [hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change Real.exp (-energyOn β Finset.univ
      (glue (Finset.univ \ G) (rotConfig R q) (glue G (rotConfig R σ) η))) = _
    rw [grid_glue_rot, energy_rot]
  exact congrArg (fun z : ℝ =>
    z / ∫ q, Real.exp (-energyOn β Finset.univ (glue Finset.univ q η))
      ∂productUnif (Finset.univ : Finset (Site t w)) n) hnum

private theorem logWeight_shift {n a b t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (S : ℕ) (η : Config (Site t w) n)
    (σ : Config (screenGrid o S Finset.univ) n) (k : ZMod 4)
    (g : ScreenLabels (Site a b)) :
    screenLogWeight hn β o S η σ (screenShift k g) = screenLogWeight hn β o S η σ g := by
  obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1
    (screenAxisArc (screenLabelAngle k)) (axis_norm _)
  simp only [screenLogWeight, rotate_shift hn o S _ k g R hR, grid_density_rot]

-- The prefix telescoping calculation.
private theorem sum_prefix_differences {V : Type*} [Fintype V] [DecidableEq V]
    (e : V ≃ Fin (Fintype.card V)) (F : ScreenLabels V → ℝ) (g : ScreenLabels V) :
    ∑ v, (F (Function.update (screenPrefix e v g) v (g v)) - F (screenPrefix e v g)) =
      F g - F 0 := by
  let N := Fintype.card V
  let G : ℕ → ℝ := fun j => F fun x => if (e x : ℕ) < j then g x else 0
  have h1 : ∀ v, F (Function.update (screenPrefix e v g) v (g v)) - F (screenPrefix e v g) =
      G ((e v : ℕ) + 1) - G (e v) := by
    intro v
    congr 2
    funext x
    by_cases hx : x = v
    · subst hx
      simp
    · have hne : (e x : ℕ) ≠ e v := fun h => hx (e.injective (Fin.ext h))
      simp only [Function.update_of_ne hx, screenPrefix, Fin.lt_def]
      have : (e x : ℕ) < e v ↔ (e x : ℕ) < e v + 1 := by omega
      simp [this]
  calc
    _ = ∑ v, (G ((e v : ℕ) + 1) - G (e v)) := Finset.sum_congr rfl fun v _ => h1 v
    _ = ∑ i : Fin N, (G ((i : ℕ) + 1) - G i) :=
      Equiv.sum_comp e fun i : Fin N => G ((i : ℕ) + 1) - G i
    _ = ∑ i ∈ Finset.range N, (G (i + 1) - G i) :=
      Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G i) N
    _ = G N - G 0 := Finset.sum_range_sub G N
    _ = F g - F 0 := by
      simp only [G]
      congr 2
      · funext x
        split
        · rfl
        · rename_i hx
          exact (hx (e x).isLt).elim

private theorem increment_sum {V : Type*} [Fintype V] [DecidableEq V]
    (e : V ≃ Fin (Fintype.card V)) (F : ScreenLabels V → ℝ)
    (hshift : ∀ k g, F (screenShift k g) = F g) (g : ScreenLabels V) :
    ∑ v, screenIncrement e F v g = F g - F 0 := by
  simp only [screenIncrement]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hs (k : ZMod 4) :
      ∑ v, (F (Function.update (screenPrefix e v (screenShift k g)) v (k + g v)) -
        F (screenPrefix e v (screenShift k g))) = F g - F 0 := by
    simpa only [screenShift, hshift] using sum_prefix_differences e F (screenShift k g)
  rw [Finset.sum_congr rfl fun k _ => hs k]
  simp [ZMod.card]
  ring

theorem logWeight_increment_sum {n a b t w : ℕ} [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (S : ℕ) (η : Config (Site t w) n)
    (e : Site a b ≃ Fin (Fintype.card (Site a b)))
    (σ : Config (screenGrid o S Finset.univ) n) (g : ScreenLabels (Site a b)) :
    ∑ v, screenIncrement e (screenLogWeight hn β o S η σ) v g =
      screenLogWeight hn β o S η σ g -
        screenLogWeight hn β o S η σ (0 : ScreenLabels (Site a b)) :=
  increment_sum e _ (logWeight_shift hn β o S η σ) g

end SigmaModel.ScreenJoint
