module

public import SigmaModel.Proofs.Grad.PositiveForms.Coarse
public import SigmaModel.Proofs.Grad.PositiveForms.Prediction
public import SigmaModel.Proofs.Grad.VelocityCost.Chart
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment

/-!
# Spatial estimates for GradVelocityPositiveForms
P2:L3329–3337,L3424–3434. Weighted prediction differences use a fixed coarse
decay rate and retain the inverse block scale.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

open Compact Stiff Grad Bg GradVelocityCost
open CompactLocalCentres

variable {R : ℕ} [NeZero R]

theorem average_change {a : ℝ} (ha : 0 ≤ a) (f : Site R R → ℝ) (hf : ∀ X, 0 ≤ f X)
    (x y : Site R R) :
    (∑ Z, Real.exp (-a * siteDist y Z) * f Z) ≤
      Real.exp (a * siteDist x y) * ∑ Z, Real.exp (-a * siteDist x Z) * f Z := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf Z)
  have h : (siteDist x Z : ℝ) ≤ siteDist x y + siteDist y Z := by
    exact_mod_cast siteDist_triangle x y Z
  nlinarith only [mul_le_mul_of_nonneg_left h ha]

theorem average_rate {a b : ℝ} (hab : a ≤ b) (f : Site R R → ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : Site R R) :
    (∑ Z, Real.exp (-b * siteDist x Z) * f Z) ≤
      ∑ Z, Real.exp (-a * siteDist x Z) * f Z := by
  refine Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (hf Z)
  nlinarith only [mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α := ℝ) (siteDist x Z))]

theorem projected_nonneg {n : ℕ} (V : Config (Site R R) n) (w : Site R R → Amb n) (x : Site R R)
    : 0 ≤ projectedEdge V w x := by
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> positivity

theorem degree_bound {S : ℝ} (h : ∀ x : Site R R, ∑ y, Real.exp (-1 * siteDist x y) ≤ S)
    (x : Site R R) :
    ((Finset.univ.filter fun y => siteDist x y = 1).card : ℝ) ≤ Real.exp 1 * S := by
  calc
    _ = ∑ y ∈ Finset.univ.filter (fun y => siteDist x y = 1),
        Real.exp 1 * Real.exp (-1 * siteDist x y) := by
      rw [← show (∑ _y ∈ Finset.univ.filter fun y => siteDist x y = 1, (1 : ℝ)) =
        ((Finset.univ.filter fun y => siteDist x y = 1).card : ℝ) by simp]
      exact Finset.sum_congr rfl (fun y hy => by
        rw [(Finset.mem_filter.mp hy).2, ← Real.exp_add]
        norm_num)
    _ ≤ ∑ y, Real.exp 1 * Real.exp (-1 * siteDist x y) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => by positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h x) (Real.exp_nonneg _)

variable {g : Grid} {d : ℕ}

theorem gradB_nonneg (a : ℝ) (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X) :
    0 ≤ gradB a V w x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)

theorem coarse_field_estimates {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (hw : Tangent V w)
    (x : g.X) (ht : edgeAverage a (ambientConfig V) (g.index x) ≤ 1)
    (h : ∀ Y : g.Y, ‖w Y - w (g.index x)‖ ^ 2 -
      inner ℝ (w (g.index x)) ((V Y : Amb (d+1)) - V (g.index x)) ^ 2 ≤
        C * Real.exp (9 * a * siteDist (g.index x) Y) *
          (gradB a V w x ^ 2 + edgeAverage a (ambientConfig V) (g.index x) ^ 3 *
            ‖w (g.index x)‖ ^ 2)) :
    let e := V (g.index x)
    let u := w (g.index x)
    let t := edgeAverage a (ambientConfig V) (g.index x)
    let b := gradB a V w x
    ∀ Y : g.Y,
      ‖generator V w Y - generator V w (g.index x)‖ ≤
        Real.exp (5 * a * siteDist (g.index x) Y) * ((2 * C + 6) * (b + t * ‖u‖)) ∧
      ‖projection e (generator V w Y e) - u‖ ≤
        Real.exp (10 * a * siteDist (g.index x) Y) *
          ((3 * C + 8) * (b + t * Real.sqrt t * ‖u‖)) := by
  dsimp only
  intro Y
  let r := (siteDist (g.index x) Y : ℝ)
  let F := Real.exp (5 * a * r)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hF : 1 ≤ F := Real.one_le_exp (mul_nonneg (by positivity) hr)
  have hF₁ : Real.exp (a * r) ≤ F := Real.exp_le_exp.mpr (by nlinarith)
  have hF₂ : Real.exp (9 * a * r) ≤ F ^ 2 := by
    dsimp [F]
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hT := edgeAverage_nonneg a (ambientConfig V) (g.index x)
  have hs := (norm_sub_le_edgeAverage ha.le (ambientConfig V) (g.index x) Y).trans
    (mul_le_mul_of_nonneg_right hF₁ hT)
  have hd := (h Y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hF₂ (by linarith))
    (by positivity : 0 ≤ gradB a V w x ^ 2 + edgeAverage a (ambientConfig V) (g.index x) ^ 3 *
      ‖w (g.index x)‖ ^ 2))
  obtain ⟨_, hh, hh'⟩ := coarse_increments (V (g.index x)) (V Y) (hw _) (hw _)
    hC hF (gradB_nonneg _ _ _ _) hT ht hs hd
  refine ⟨hh.trans_eq (by ring), hh'.trans_eq ?_⟩
  have hF' : F ^ 2 = Real.exp (10 * a * r) := by
    dsimp [F]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hF']
  ring

theorem coarse_generator_average {a k S N : ℝ} (ha : 0 ≤ a) (hak : a ≤ k / 2)
    (hN : 0 ≤ N)
    (hdeg : ∀ Y : g.Y, ((Finset.univ.filter fun Z => siteDist Y Z = 1).card : ℝ) ≤ N)
    (hsum : ∀ Y : g.Y, ∑ Z : g.Y, Real.exp (-(k / 2) * siteDist Y Z) ≤ S)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X)
    {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ Y : g.Y, ‖generator V w Y - generator V w (g.index x)‖ ≤
      Real.exp (a * siteDist (g.index x) Y) * U) :
    edgeAverage k (generator V w) (g.index x) ≤ Real.sqrt N * (1 + Real.exp a) * S * U := by
  let H := generator V w
  let X := g.index x
  have hEdge (Y : g.Y) :
      edgeVariation H Y ≤ Real.sqrt N * ((1 + Real.exp a) * Real.exp (a * siteDist X Y) * U) := by
    let b := (1 + Real.exp a) * Real.exp (a * siteDist X Y) * U
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hj (Z : g.Y) (hz : siteDist Y Z = 1) : ‖H Z - H Y‖ ≤ b := by
      have hr : (siteDist X Z : ℝ) ≤ siteDist X Y + 1 := by
        exact_mod_cast (siteDist_triangle X Y Z).trans (by rw [hz])
      have hb' : Real.exp (a * siteDist X Z) ≤ Real.exp a * Real.exp (a * siteDist X Y) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left hr ha]
      refine (norm_sub_le_norm_sub_add_norm_sub (H Z) (H X) (H Y)).trans ?_
      rw [norm_sub_rev (H X) (H Y)]
      have := (h Z).trans (mul_le_mul_of_nonneg_right hb' hU)
      dsimp [b, H, X] at *
      nlinarith only [this, h Y]
    unfold edgeVariation
    rw [← Finset.sum_filter]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (by rw [Real.sqrt_mul hN, Real.sqrt_sq hb])
    calc
      _ ≤ ∑ _Z ∈ Finset.univ.filter (fun Z => siteDist Y Z = 1), b ^ 2 :=
        Finset.sum_le_sum fun Z hZ => pow_le_pow_left₀ (norm_nonneg _) (hj Z
          (Finset.mem_filter.mp hZ).2) 2
      _ ≤ _ := by
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (hdeg Y) (sq_nonneg b)
  unfold edgeAverage
  calc
    _ ≤ ∑ Y : g.Y, (Real.sqrt N * (1 + Real.exp a) * U) *
        Real.exp (-(k / 2) * siteDist X Y) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      refine (mul_le_mul_of_nonneg_left (hEdge Y) (Real.exp_nonneg _)).trans ?_
      calc
        _ = (Real.sqrt N * (1 + Real.exp a) * U) *
            Real.exp ((a - k) * siteDist X Y) := by
          rw [show (a - k) * siteDist X Y =
            -k * siteDist X Y + a * siteDist X Y by ring, Real.exp_add]
          ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_right_comm (Real.sqrt N * (1 + Real.exp a)) S U]
      exact mul_le_mul_of_nonneg_left (hsum X) (by positivity)

end SigmaModel.GradVelocityPositiveForms
