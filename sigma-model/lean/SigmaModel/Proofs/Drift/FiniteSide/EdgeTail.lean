module

public import SigmaModel.Defs.Step.Prefix
import SigmaModel.Proofs.Loc.Far.PlaneDistances
import SigmaModel.Proofs.Model.Plane.StepGeometrySeries
import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-!
# A uniform bound on the kinetic rows for `DriftFiniteSide`

The exponential coefficient bound of L946 applies uniformly in the level.
L2666 uses this bound for the stiffness test on centered displacements.
-/

public section

namespace SigmaModel.DriftFiniteSide

open LocFar ObsLoads

variable {G : Type} [AddCommGroup G]

/-- The edge square root applied to the periodic extension of a scalar field's gradient. -/
@[expose] noncomputable def scalarRoot (T : Periods G) (S : StepGeometry) (i : ℕ)
    (q : G → ℝ) (f : EdgeOf G) : ℝ :=
  S.apply i (fun e : Bond 0 => q (T.proj (toLattice e.tip)) - q (T.proj (toLattice e.1)))
    (T.liftBond f)

open Classical in
theorem scalarRoot_delta_le [DecidableEq G] {L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {S : StepGeometry} {C : ℝ}
    (hS : S.IsValid φ L C) (T : Periods G) (i : ℕ) (f : EdgeOf G) (x : G) :
    |scalarRoot T S i (Pi.single x (1 : ℝ)) f| ≤
      C * Real.exp ((2 / S.rStar) * (1 - (T.graphDist f.1 x : ℝ))) := by
  let a := 2 / S.rStar
  let d := (T.graphDist f.1 x : ℝ)
  let A (y : Site 0 0) (ν : Fin 2) := |S.edge i y f.2 ν| * Real.exp (a * siteDist y 0)
  let W (y : Site 0 0) := ∑ ν, A y ν
  let l := (T.liftBond f).1
  let p : G → ℝ := Pi.single x 1
  let F (y : Site 0 0) (ν : Fin 2) :=
    S.edge i y f.2 ν *
      (p (T.proj (toLattice (Bond.tip (l + y, ν)))) - p (T.proj (toLattice (l + y))))
  have hW : Summable W :=
    summable_of_sum_le (fun y => Finset.sum_nonneg fun ν _ => by unfold A; positivity)
      (hS.bound i f.2)
  have ha : 0 < a := div_pos (by norm_num) hS.pos.2.2
  let B := Real.exp (a * (1 - d))
  have hl : T.proj (toLattice l) = f.1 := by
    change T.proj (toLattice (toPlane (T.lift f.1))) = f.1
    rw [latticeOnPlane, T.proj_lift]
  have hterm (y : Site 0 0) (ν : Fin 2) : |F y ν| ≤ A y ν * B := by
    let v : Bond 0 := (l + y, ν)
    change |S.edge i y f.2 ν * (p (T.proj (toLattice v.tip)) - p (T.proj (toLattice v.1)))| ≤ _
    by_cases h : T.proj (toLattice v.tip) = x ∨ T.proj (toLattice v.1) = x
    · have hd : d ≤ (siteDist y 0 : ℝ) + 1 := by
        have h₁ := projectedDistance T l v.1
        have h₂ := projectedTipDistance T l v
        have hs : siteDist v.1 l = siteDist y 0 := by simp [v, siteDist]
        rw [hl, hs] at h₁ h₂
        dsimp only [d]
        rcases h with h | h
        · rw [h] at h₂
          exact_mod_cast h₂
        · rw [h] at h₁
          exact_mod_cast h₁.trans (Nat.le_succ _)
      have hb : 1 ≤ Real.exp (a * siteDist y 0) * B := by
        dsimp only [B]
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have h := mul_nonneg ha.le (show 0 ≤ (siteDist y 0 : ℝ) + 1 - d by linarith)
        linarith only [h]
      have hp : |p (T.proj (toLattice v.tip)) - p (T.proj (toLattice v.1))| ≤ 1 := by
        simp only [p, Pi.single_apply]
        split_ifs <;> norm_num
      dsimp only [A]
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp.trans hb) (abs_nonneg _)
    · have hn := not_or.mp h
      simp only [p, Pi.single_apply, ite_eq_right hn.1, ite_eq_right hn.2, sub_self, mul_zero,
        abs_zero]
      unfold A B
      positivity
  have hs : Summable (fun y => |∑ ν, F y ν|) :=
    (hW.mul_right B).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => by
      dsimp only [W]
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => hterm y ν)
  change |∑' y, ∑ ν, F y ν| ≤ C * B
  have hw : (∑' y, W y) ≤ C := hW.tsum_le_of_sum_le (hS.bound i f.2)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs)).trans ?_
  simp only [Real.norm_eq_abs]
  refine (hs.tsum_le_tsum (fun y => ?_) (hW.mul_right B)).trans ?_
  · dsimp only [W]
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => hterm y ν)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem scalarRoot_add [Fintype G] {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {S : StepGeometry}
    {C : ℝ} (hS : S.IsValid φ L C) (T : Periods G) (i : ℕ) (f : EdgeOf G) (q r : G → ℝ) :
    scalarRoot T S i (q + r) f = scalarRoot T S i q f + scalarRoot T S i r f := by
  let d (q : G → ℝ) (e : Bond 0) := q (T.proj (toLattice e.tip)) - q (T.proj (toLattice e.1))
  have hb (q : G → ℝ) (e : Bond 0) : ‖d q e‖ ≤ ‖q‖ + ‖q‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
  let e := T.liftBond f
  have hs (q : G → ℝ) := (StepGeometrySeries.proof ℝ S φ L C hS i e (d q) _ (hb q)).2
  let F (q : G → ℝ) (y : Site 0 0) := ∑ ν, S.edge i y e.2 ν • d q (e.1 + y, ν)
  have hadd (y : Site 0 0) : F (q + r) y = F q y + F r y := by
    dsimp only [F, d, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by simp only [smul_eq_mul]; ring
  change ∑' y, F (q + r) y = (∑' y, F q y) + ∑' y, F r y
  rw [tsum_congr hadd, (hs q).tsum_add (hs r)]

open scoped Matrix in
theorem freeKernel_entry_eq_edges {L w : ℕ} [NeZero L] [NeZero w] {φ : ℝ → ℝ}
    {S : StepGeometry} {C : ℝ} (hS : S.IsValid φ L C) (i : ℕ) (hw : 3 ≤ w)
    (hK : ∀ x y, freeKernel φ L w i x y = freeKernel φ L w i y x)
    (x y : Site w w) :
    let T := Periods.square w w
    let a : Site w w → ℝ := Pi.single x 1
    let b : Site w w → ℝ := Pi.single y 1
    freeKernel φ L w i x y = ∑ f : Bond w, (S.c₀ *
      (a f.tip - a f.1) * (b f.tip - b f.1) +
      scalarRoot T S i a f * scalarRoot T S i b f) := by
  classical
  intro T a b
  let K := freeKernel φ L w i
  let Q (q : Site w w → ℝ) := ∑ f : Bond w, (S.c₀ *
    (q f.tip - q f.1) ^ 2 + scalarRoot T S i q f ^ 2)
  have hq (q : Site w w → ℝ) : Q q = q ⬝ᵥ (K *ᵥ q) := hS.root i w hw q
  have hP : Q (a + b) = Q a + Q b + 2 * ∑ f : Bond w,
      (S.c₀ * (a f.tip - a f.1) * (b f.tip - b f.1) +
        scalarRoot T S i a f * scalarRoot T S i b f) := by
    simp only [Q, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [scalarRoot_add hS]
    simp only [Pi.add_apply]
    ring
  have hab : a ⬝ᵥ (K *ᵥ b) = K x y := by
    simp [K, a, b, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, ite_mul]
  have hba : b ⬝ᵥ (K *ᵥ a) = K y x := by
    simp [K, a, b, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, ite_mul]
  rw [hq, hq, hq] at hP
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hab, hba] at hP
  change K x y = _
  linarith only [hP, hK x y]

end SigmaModel.DriftFiniteSide
