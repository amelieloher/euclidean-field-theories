module

public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Lattice sums for `DriftHighPrediction`

L2364–L2372. Shortest displacements control the fine-site weights and
block distances on both the plane and compatible quotients.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftHighPrediction

noncomputable section

open ObsTorus

theorem dist_nonneg {X : Type} [AddCommGroup X] (P : Periods X) (x y : X) :
    0 ≤ P.dist x y := by
  obtain ⟨z, _, hz⟩ := exists_shortest P x y
  exact hz ▸ euclNorm_nonneg z

theorem dist_symm {X : Type} [AddCommGroup X] (P : Periods X) (x y : X) :
    P.dist x y = P.dist y x := by
  have h (u v : X) : P.dist u v ≤ P.dist v u := by
    obtain ⟨z, hz, he⟩ := exists_shortest P v u
    rw [← he, ← euclNorm_neg z]
    exact dist_le P (by rw [map_neg, hz, neg_sub])
  exact le_antisymm (h x y) (h y x)

theorem dist_triangle {X : Type} [AddCommGroup X] (P : Periods X) (x y z : X) :
    P.dist x z ≤ P.dist x y + P.dist y z := by
  obtain ⟨u, hu, hu'⟩ := exists_shortest P x y
  obtain ⟨v, hv, hv'⟩ := exists_shortest P y z
  rw [← hu', ← hv']
  exact (dist_le P (z := u + v) (by rw [map_add, hu, hv]; abel)).trans (euclNorm_add_le _ _)

theorem plane_dist (x y : Lattice) : Periods.plane.dist x y = euclNorm (y - x) := by
  obtain ⟨z, hz, he⟩ := exists_shortest Periods.plane x y
  change z = y - x at hz
  rw [← he, hz]

theorem plane_coarse (φ : ℝ → ℝ) (L : ℕ) :
    Periods.plane.IsCoarse (ordinaryGrid φ L) Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y, Y = 0 ∧ x = (ordinaryGrid φ L).mat *ᵥ Y
  simp

theorem lattice_exp_summable {r : ℝ} (hr : 0 < r) :
    Summable (fun x : Lattice => Real.exp (-r * euclNorm x)) := by
  let f (n : ℤ) := Real.exp (-(r / 2) * |(n : ℝ)|)
  have hg : Summable (fun n : ℕ => Real.exp (- (r / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-(r / 2))] using hg
  have hp := hf.mul_of_nonneg hf (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have he := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => f p.1 * f p.2)).mpr hp
  apply he.of_nonneg_of_le (fun _ => Real.exp_nonneg _)
  intro x
  change _ ≤ f (x 0) * f (x 1)
  dsimp only [f]
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (coord_abs_le x 0) hr.le,
    mul_le_mul_of_nonneg_left (coord_abs_le x 1) hr.le]

@[expose] def latticeExpSum (r : ℝ) := ∑' z : Lattice, Real.exp (-r * euclNorm z)

theorem latticeExpSum_pos {r : ℝ} (hr : 0 < r) : 0 < latticeExpSum r :=
  (Real.exp_pos _).trans_le ((lattice_exp_summable hr).le_tsum 0
    (fun _ _ => Real.exp_nonneg _))

theorem dist_exp_mass {X : Type} [AddCommGroup X] (P : Periods X) {r : ℝ} (hr : 0 < r)
    (x : X) :
    Summable (fun y => Real.exp (-r * P.dist x y)) ∧
      (∑' y, Real.exp (-r * P.dist x y)) ≤ latticeExpSum r := by
  classical
  choose f hf₁ hf₂ using exists_shortest P x
  have hinj : Function.Injective f := by
    intro y z hyz
    have h := congrArg P.proj hyz
    rwa [hf₁, hf₁, sub_left_inj] at h
  rw [show (fun y => Real.exp (-r * P.dist x y)) =
      (fun z => Real.exp (-r * euclNorm z)) ∘ f by funext y; rw [← hf₂ y]; rfl]
  have h := (lattice_exp_summable hr).comp_injective hinj
  exact ⟨h, Summable.tsum_le_tsum_of_inj f hinj (fun _ _ => Real.exp_nonneg _) (fun _ => le_rfl)
    h (lattice_exp_summable hr)⟩

theorem blockOf_project {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {P : Periods X} {Q : Periods Y}
    (hP : P.IsCoarse g Q) (x : Lattice) :
    P.blockOf g Q (P.proj x) = Q.proj (g.index x) := by
  have hz : P.proj (x - P.lift (P.proj x)) = 0 := by simp [P.proj_lift]
  obtain ⟨t, ht, he⟩ := (hP _).mp hz
  have hx : x = P.lift (P.proj x) + g.mat *ᵥ t := by rw [← he]; abel
  conv_rhs => rw [hx, hg.index_add, map_add, ht, add_zero]
  rfl

theorem blockOf_dist {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {P : Periods X} {Q : Periods Y}
    (hP : P.IsCoarse g Q) (x y : X) :
    Q.dist (P.blockOf g Q x) (P.blockOf g Q y) ≤ 4 * (1 + P.dist x y / g.side) := by
  obtain ⟨z, hz, he⟩ := exists_shortest P x y
  have hx : P.proj (P.lift x + z) = y := by rw [map_add, P.proj_lift, hz]; abel
  have h := (IndexSpread.proof g hg (P.lift x) (P.lift x + z)).1
  rw [show P.lift x - (P.lift x + z) = -z by abel, euclNorm_neg, he] at h
  have hb₁ := blockOf_project hg hP (P.lift x)
  have hb₂ := blockOf_project hg hP (P.lift x + z)
  rw [P.proj_lift] at hb₁
  rw [hx] at hb₂
  rw [hb₁, hb₂]
  exact (dist_sub_le Q _ _).trans ((ObsLoads.euclNorm_le_stepNorm _).trans h)

private theorem stepNorm_signed (a : Fin 2 × Bool) : stepNorm (Bg.signedStep a) = 1 := by
  unfold Bg.signedStep
  change stepNorm (if a.2 = true then unitStep a.1 else -unitStep a.1) = 1
  split <;> simp [ObsLoads.stepNorm_neg, ObsLoads.stepNorm_unit]

private theorem offset_stepNorm (z : Lattice) (j : ℕ) (hj : j ≤ (Bg.coordinatePath z).length) :
    stepNorm (Bg.pathOffset z j) ≤ j := by
  induction j with
  | zero => simp [Bg.PathGeometry.offset_zero, ObsLoads.stepNorm_zero]
  | succ j ih =>
    have hj' : j < (Bg.coordinatePath z).length := hj
    rw [Bg.PathGeometry.offset_succ z ⟨j, hj'⟩]
    exact (ObsLoads.stepNorm_add_le _ _).trans (by
      rw [stepNorm_signed]; exact Nat.add_le_add_right (ih hj'.le) 1)

theorem stepNorm_le_two_eucl (z : Lattice) : (stepNorm z : ℝ) ≤ 2 * euclNorm z := by
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith [coord_abs_le z 0, coord_abs_le z 1]

private theorem exponent_shift {r a b q : ℝ} (hr : 0 ≤ r)
    (h : a ≤ 4 * (1 + 2 * q) + b) :
    -r * b ≤ -r * a + 4 * r + 8 * r * q := by
  have ht := mul_le_mul_of_nonneg_left h hr
  nlinarith only [ht]

private theorem step_at_anchor {g : StepGrid} (hg : g.IsLawful)
    {r : ℝ} (hr : 0 ≤ r) (x u y : Lattice) {D : ℝ} (hD : euclNorm (x - u) ≤ 2 * D) :
    -r * euclNorm (g.index u - y) ≤
      -r * euclNorm (g.index x - y) + 4 * r + 8 * r * D / g.side := by
  have hL : (0 : ℝ) < g.side := Nat.cast_pos.mpr hg.side_pos
  have hi := (ObsLoads.euclNorm_le_stepNorm (g.index x - g.index u)).trans
    (IndexSpread.proof g hg x u).1
  have ht := euclNorm_add_le (g.index x - g.index u) (g.index u - y)
  rw [sub_add_sub_cancel] at ht
  have hn : euclNorm (x - u) / g.side ≤ 2 * (D / g.side) := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hL).mpr hD
  have hm : 4 * (1 + euclNorm (x - u) / g.side) ≤ 4 * (1 + 2 * (D / g.side)) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (by norm_num)
  have hb := ht.trans (add_le_add (hi.trans hm) (le_refl (euclNorm (g.index u - y))))
  simpa only [mul_div_assoc] using exponent_shift hr hb

private theorem abs_telescope (f : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (h : ∀ j < n, |f (j + 1) - f j| ≤ B) :
    |f n - f 0| ≤ n * B := by
  rw [← Finset.sum_range_sub f n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j hj => h j (Finset.mem_range.mp hj))).trans_eq ?_)
  simp

private theorem path_increment_bound {p : Lattice → ℝ} {v : ℕ → Lattice}
    {j : ℕ} {a : Fin 2 × Bool} {b : ℝ}
    (he : v (j + 1) = v j + Bg.signedStep a)
    (h₁ : |p (v j + unitStep a.1) - p (v j)| ≤ b)
    (h₂ : |p (v (j + 1) + unitStep a.1) - p (v (j + 1))| ≤ b) :
    |p (v (j + 1)) - p (v j)| ≤ b := by
  by_cases ha : a.2 = true
  · have hpos : v (j + 1) = v j + unitStep a.1 := by
      rw [he, Bg.signedStep, ite_eq_left ha]
      rfl
    rwa [hpos]
  · have hneg : v (j + 1) = v j + -unitStep a.1 := by
      rw [he, Bg.signedStep, ite_eq_right ha]
      rfl
    have hback : v (j + 1) + unitStep a.1 = v j := by rw [hneg]; abel
    rw [abs_sub_comm]
    simpa only [hback] using h₂

theorem plane_prediction_difference {g : StepGrid} (hg : g.IsLawful)
    {p : Lattice → Lattice → ℝ} {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hd : ∀ x Y a, |p (x + unitStep a) Y - p x Y| ≤
      M / g.side * Real.exp (-r * euclNorm (g.index x - Y)))
    (x y Y : Lattice) :
    |p y Y - p x Y| ≤ 2 * M / g.side * euclNorm (y - x) *
      Real.exp (-r * euclNorm (g.index x - Y) + 4 * r + 8 * r * euclNorm (y - x) / g.side) := by
  let z := y - x
  let n := (Bg.coordinatePath z).length
  let v (j : ℕ) := x + Bg.pathOffset z j
  have hzero : v 0 = x := by simp [v, Bg.PathGeometry.offset_zero]
  have hend : v n = y := by simp [v, n, z, Bg.PathGeometry.offset_end]
  have hlen : (n : ℝ) ≤ 2 * euclNorm z := by
    rw [show n = stepNorm z from Bg.PathGeometry.length_coordinatePath z]
    exact stepNorm_le_two_eucl z
  have hnorm (j : ℕ) (hj : j ≤ n) : euclNorm (x - v j) ≤ 2 * euclNorm z := by
    rw [show x - v j = -Bg.pathOffset z j by dsimp [v]; abel, euclNorm_neg]
    exact (ObsLoads.euclNorm_le_stepNorm _).trans
      ((Nat.cast_le.mpr (le_trans (offset_stepNorm z j hj) hj)).trans hlen)
  have hgL : (0 : ℝ) < g.side := Nat.cast_pos.mpr hg.side_pos
  let b := M / g.side *
    Real.exp (-r * euclNorm (g.index x - Y) + 4 * r + 8 * r * euclNorm z / g.side)
  have hbound (j : ℕ) (hj : j ≤ n) (a : Fin 2) :
      |p (v j + unitStep a) Y - p (v j) Y| ≤ b :=
    (hd (v j) Y a).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (step_at_anchor hg hr x (v j) Y (hnorm j hj)))
      (div_nonneg hM hgL.le))
  have hed (j : ℕ) (hj : j < n) : |p (v (j + 1)) Y - p (v j) Y| ≤ b := by
    let a := (Bg.coordinatePath z).get ⟨j, hj⟩
    have he : v (j + 1) = v j + Bg.signedStep a := by
      dsimp only [v, a]
      rw [Bg.PathGeometry.offset_succ z ⟨j, hj⟩, add_assoc]
    exact path_increment_bound (p := fun u => p u Y) he (hbound j hj.le a.1)
      (hbound (j + 1) hj a.1)
  have htel := abs_telescope (fun j => p (v j) Y) n b hed
  rw [hend, hzero] at htel
  refine (htel.trans (mul_le_mul_of_nonneg_right hlen (by dsimp [b]; positivity))).trans_eq ?_
  dsimp only [b, z]
  ring

private theorem ordinary_block_card {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) :
    Fintype.card (ordinaryGrid φ L).block ≤ L ^ 2 := by
  let g := ordinaryGrid φ L
  let e₀ : g.block ↪ Fin L × Fin L :=
    { toFun := fun z => (⟨(z.val 0).toNat, by
          have h := ((OrdinaryWeight.proof φ L hL).1 z.val).mp z.property 0
          omega⟩, ⟨(z.val 1).toNat, by
          have h := ((OrdinaryWeight.proof φ L hL).1 z.val).mp z.property 1
          omega⟩)
      inj' := by
        intro x y hxy
        have h₀ := congrArg (fun k : Fin L × Fin L => k.1.val) hxy
        have h₁ := congrArg (fun k : Fin L × Fin L => k.2.val) hxy
        change (x.val 0).toNat = (y.val 0).toNat at h₀
        change (x.val 1).toNat = (y.val 1).toNat at h₁
        have hx := ((OrdinaryWeight.proof φ L hL).1 x.val).mp x.property
        have hy := ((OrdinaryWeight.proof φ L hL).1 y.val).mp y.property
        have hx₀ := (hx 0).1
        have hx₁ := (hx 1).1
        have hy₀ := (hy 0).1
        have hy₁ := (hy 1).1
        apply Subtype.ext
        funext i
        fin_cases i
        · exact (by omega : x.val 0 = y.val 0)
        · exact (by omega : x.val 1 = y.val 1) }
  simpa [pow_two] using Fintype.card_le_of_injective e₀ e₀.injective

private theorem block_encode {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {P : Periods X} {Q : Periods Y}
    (hP : P.IsCoarse g Q) (Y₀ : Y) :
    ∃ e : X ↪ g.block × Lattice, ∀ x, euclNorm (e x).2 = Q.dist (P.blockOf g Q x) Y₀ := by
  classical
  let v (x : X) := P.lift x - g.mat *ᵥ g.index (P.lift x)
  have hv (x : X) : g.index (v x) = 0 := by
    have h := hg.index_add (v x) (g.index (P.lift x))
    have he : v x + g.mat *ᵥ g.index (P.lift x) = P.lift x := by dsimp [v]; abel
    rw [he] at h
    exact add_right_cancel (by simpa only [zero_add] using h.symm)
  let k (x : X) : g.block := ⟨v x, (ObsFold.mem_block hg _).mpr (hv x)⟩
  choose f hf₁ hf₂ using exists_shortest Q Y₀
  let e (x : X) : g.block × Lattice := (k x, f (P.blockOf g Q x))
  have hex (x : X) : x = P.proj
      (g.mat *ᵥ (Q.lift Y₀ + (e x).2) + (e x).1.val) := by
    let t := g.index (P.lift x) - (Q.lift Y₀ + (e x).2)
    have ht : Q.proj t = 0 := by
      change Q.proj (g.index (P.lift x) - (Q.lift Y₀ + f (P.blockOf g Q x))) = 0
      rw [map_sub, map_add, Q.proj_lift, hf₁]
      change Q.proj (g.index (P.lift x)) - (Y₀ + (Q.proj (g.index (P.lift x)) - Y₀)) = 0
      abel
    have hz := (hP (g.mat *ᵥ t)).mpr ⟨t, ht, rfl⟩
    have hsplit : P.lift x =
        g.mat *ᵥ (Q.lift Y₀ + (e x).2) + (e x).1.val + g.mat *ᵥ t := by
      have ht' : Q.lift Y₀ + (e x).2 + t = g.index (P.lift x) := by dsimp [t]; abel
      rw [show _ + (e x).1.val + g.mat *ᵥ t =
        g.mat *ᵥ (Q.lift Y₀ + (e x).2 + t) + (e x).1.val by
          simp only [Matrix.mulVec_add]
          abel, ht']
      change P.lift x = _ + (P.lift x - _)
      abel
    simpa only [map_add, P.proj_lift, hz, add_zero] using congrArg P.proj hsplit
  have he : Function.Injective e := by
    intro x y hxy
    rw [hex x, hxy, ← hex y]
  exact ⟨⟨e, he⟩, fun x => (hf₂ _).trans (dist_symm Q _ _)⟩

private theorem mass_embed {X Z U : Type} [Fintype Z] (e : X ↪ Z × U)
    {f : U → ℝ} (hf : Summable f) (h₀ : ∀ u, 0 ≤ f u) :
    Summable (fun x => f (e x).2) ∧
      (∑' x, f (e x).2) ≤ (Fintype.card Z : ℝ) * (∑' u, f u) := by
  let q (z : Z × U) := f z.2
  have hs : Summable q := by
    change Summable (fun z : Z × U => f z.2)
    apply (summable_prod_of_nonneg (fun z => h₀ z.2)).2
    exact ⟨fun _ => hf, (hasSum_fintype (fun _ : Z => ∑' u, f u)).summable⟩
  have ht : (∑' z, q z) = (Fintype.card Z : ℝ) * (∑' u, f u) := by
    calc
      _ = ∑' _ : Z, ∑' u, f u := hs.tsum_prod
      _ = _ := by rw [tsum_fintype]; simp
  have hsum : Summable (q ∘ e) := hs.comp_injective e.injective
  have hi : (∑' x, (q ∘ e) x) ≤ ∑' z, q z :=
    Summable.tsum_le_tsum_of_inj e e.injective (fun z _ => h₀ z.2) (fun _ => le_rfl) hsum hs
  exact ⟨hsum, hi.trans_eq ht⟩


/-- Summing a block-scale exponential over fine sites costs one block's area. -/
theorem block_exp_mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {P : Periods X} {Q : Periods Y}
    (hP : P.IsCoarse (ordinaryGrid φ L) Q) {r : ℝ} (hr : 0 < r) (Y₀ : Y) :
    let g := ordinaryGrid φ L
    Summable (fun x => Real.exp (-r * Q.dist (P.blockOf g Q x) Y₀)) ∧
      (∑' x, Real.exp (-r * Q.dist (P.blockOf g Q x) Y₀)) ≤
        (L : ℝ) ^ 2 * latticeExpSum r := by
  obtain ⟨e, he⟩ := block_encode (ordinaryGrid_isLawful φ hL) hP Y₀
  obtain ⟨hs, hb⟩ := mass_embed e (lattice_exp_summable hr) (fun _ => Real.exp_nonneg _)
  simp_rw [he] at hs hb
  exact ⟨hs, hb.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ordinary_block_card (φ := φ) hL) (latticeExpSum_pos hr).le)⟩

end

end SigmaModel.DriftHighPrediction
