module

public import SigmaModel.Statements.Obs.Trace
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Weighted folded prediction rows for the chord recurrence (L3090–L3094). -/

public section

open scoped Matrix

namespace SigmaModel.LocChordWindow

private theorem starWeightGe {a : ℝ} (ha : 0 ≤ a) {u : Lattice} :
    1 + euclNorm u ≤ (1 + euclNorm u) ^ 3 * Real.exp (a * euclNorm u) := by
  have hu : 0 ≤ euclNorm u := Real.sqrt_nonneg _
  have hp : 1 + euclNorm u ≤ (1 + euclNorm u) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + euclNorm u)
      (by omega : 1 ≤ 3)
  exact hp.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg ha hu)))

private theorem starSummable {a B : ℝ} (ha : 0 ≤ a) {z : Lattice} {f : Lattice → ℝ}
    (h : StarLe a z f B) : Summable fun Y => |f Y| := by
  let b := fun Y => (1 + euclNorm (Y - z)) ^ 3 * Real.exp (a * euclNorm (Y - z)) * |f Y|
  have hb (Y : Lattice) : 0 ≤ b Y := by dsimp [b, euclNorm]; positivity
  refine (summable_of_sum_le hb h).of_nonneg_of_le (fun _ => abs_nonneg _) fun Y => ?_
  exact le_mul_of_one_le_left (abs_nonneg _)
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (starWeightGe ha))

private theorem foldedFirstMoment {H : Type*} [Fintype H] (proj : Lattice → H)
    {a B : ℝ} (ha : 0 ≤ a) (z : Lattice) {f : Lattice → ℝ} (hf : StarLe a z f B)
    (d : H → ℝ) (hd : ∀ Y, 0 ≤ d Y) (hle : ∀ Y, d (proj Y) ≤ 2 * euclNorm (Y - z)) :
    ∑ Y, |∑' u : {u // proj u = Y}, f u| * d Y ≤ 2 * B := by
  let w := fun Y => (1 + euclNorm (Y - z)) ^ 3 * Real.exp (a * euclNorm (Y - z)) * |f Y|
  have hw (Y : Lattice) : 0 ≤ w Y := by dsimp [w, euclNorm]; positivity
  have hsw := summable_of_sum_le hw hf
  have htw := Real.tsum_le_of_sum_le hw hf
  have hs := starSummable ha hf
  have hfiber (Y : H) :
      |∑' u : {u // proj u = Y}, f u| * d Y ≤
        ∑' u : {u // proj u = Y}, 2 * w u := by
    have hsub : Summable (fun u : {u // proj u = Y} => |f u|) :=
      hs.subtype (fun u => proj u = Y)
    calc
      _ ≤ (∑' u : {u // proj u = Y}, |f u|) * d Y :=
        mul_le_mul_of_nonneg_right (by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (f := fun u : {u // proj u = Y} => f u)
              (by simpa only [Real.norm_eq_abs] using hsub)) (hd Y)
      _ = ∑' u : {u // proj u = Y}, |f u| * d Y := tsum_mul_right.symm
      _ ≤ _ := (hsub.mul_right _).tsum_le_tsum (fun u => by
        have h₁ := hle u.val
        rw [u.property] at h₁
        have h₂ := starWeightGe (u := u.val - z) ha
        have h₃ : 0 ≤ euclNorm (u.val - z) := Real.sqrt_nonneg _
        dsimp [w]
        calc
          _ ≤ |f u| * (2 * ((1 + euclNorm (u.val - z)) ^ 3 *
              Real.exp (a * euclNorm (u.val - z)))) := by
            gcongr
            linarith
          _ = _ := by ring) ((hsw.mul_left 2).subtype _)
  refine (Finset.sum_le_sum fun Y _ => hfiber Y).trans ?_
  let e := Equiv.sigmaFiberEquiv proj
  have he := e.summable_iff.mpr (hsw.mul_left 2)
  have heq := (he.tsum_sigma.symm.trans (e.tsum_eq (fun Y => 2 * w Y))).trans tsum_mul_left
  rw [tsum_fintype] at heq
  exact heq.le.trans (mul_le_mul_of_nonneg_left htw (by norm_num))


private theorem unit_eucl (j : Fin 2) : euclNorm (unitStep j) = 1 := by
  fin_cases j
  · change euclNorm (unitStep 0) = 1
    norm_num [euclNorm, unitStep, Pi.single_apply]
  · change euclNorm (unitStep 1) = 1
    norm_num [euclNorm, unitStep, Pi.single_apply]

private theorem deltaDiffStar (a : ℝ) (x : Lattice) (j : Fin 2) :
    let f := fun v => (if v = x then (1 : ℝ) else 0) -
      (if v = x + unitStep j then 1 else 0)
    StarLe a x f (1 + 8 * Real.exp a) ∧ HasSum f 0 := by
  classical
  dsimp
  constructor
  · intro S
    let M := fun v => (1 + euclNorm (v - x)) ^ 3 * Real.exp (a * euclNorm (v - x))
    calc
      _ ≤ ∑ v ∈ S, ((if v = x then M v else 0) +
          (if v = x + unitStep j then M v else 0)) := by
        apply Finset.sum_le_sum
        intro v _
        change M v * |(if v = x then (1 : ℝ) else 0) -
          (if v = x + unitStep j then 1 else 0)| ≤ _
        have hv : 0 ≤ M v := by dsimp [M, euclNorm]; positivity
        have ha₁ : 0 ≤ (if v = x then (1 : ℝ) else 0) := by split <;> norm_num
        have ha₂ : 0 ≤ (if v = x + unitStep j then (1 : ℝ) else 0) := by split <;> norm_num
        refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg ha₁, abs_of_nonneg ha₂])) hv).trans_eq ?_
        rw [mul_add, mul_ite, mul_ite, mul_one, mul_zero]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have h₀ : M x = 1 := by simp [M, euclNorm]
        have h₁ : M (x + unitStep j) = 8 * Real.exp a := by
          norm_num [M, add_sub_cancel_left, unit_eucl]
        rw [h₀, h₁]
        split <;> split <;> linarith [Real.exp_nonneg a]
  · simpa only [sub_self] using
      (hasSum_ite_eq x (1 : ℝ)).sub (hasSum_ite_eq (x + unitStep j) (1 : ℝ))

private theorem foldedPredLift {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hC : g.IsCovariance κ C) (hTU : T.IsCoarse g U) {x : G} {v : Lattice}
    (hv : T.proj v = x) (Y : H) :
    foldKernel T.lift U.proj (g.pred C) x Y =
      ∑' Z : {Z : Lattice // U.proj Z = Y}, g.pred C v Z := by
  have hp : T.proj (v - T.lift x) = 0 := by rw [map_sub, hv, T.proj_lift, sub_self]
  obtain ⟨t, ht, hvt⟩ := (hTU _).mp hp
  have hx : v = T.lift x + g.mat *ᵥ t := by
    rw [← hvt]
    abel
  let e : {Z : Lattice // U.proj Z = Y} ≃ {Z : Lattice // U.proj Z = Y} :=
    { toFun Z := ⟨Z.val + t, by simp [Z.property, ht]⟩
      invFun Z := ⟨Z.val - t, by simp [Z.property, ht]⟩
      left_inv Z := Subtype.ext (add_sub_cancel_right _ _)
      right_inv Z := Subtype.ext (sub_add_cancel _ _) }
  rw [foldKernel, ← e.tsum_eq (fun Z => g.pred C v Z)]
  refine tsum_congr fun Z => ?_
  rw [StepGrid.pred, StepGrid.pred, hx]
  apply Finset.sum_congr rfl
  intro k _
  change C (T.lift x) (g.mat *ᵥ Z.val + k) * _ =
    C (T.lift x + g.mat *ᵥ t) (g.mat *ᵥ (Z.val + t) + k) * _
  rw [Matrix.mulVec_add, show g.mat *ᵥ Z.val + g.mat *ᵥ t + k =
    (g.mat *ᵥ Z.val + k) + g.mat *ᵥ t by abel, ObsFold.cov_translate hg hκ hC]

private theorem siteDist_le_two_eucl {t w : ℕ} (x y : Lattice) :
    (siteDist ((Periods.square t w).proj x) ((Periods.square t w).proj y) : ℝ) ≤
      2 * euclNorm (y - x) := by
  let T := Periods.square t w
  have h : (Bg.reduceSite t w) (y - x) = T.proj y - T.proj x := T.proj.map_sub y x
  have h' := Nat.cast_le (α := ℝ) |>.mpr (Bg.PathGeometry.dist_le_of_reduce _ _ _ h)
  simp only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at h'
  exact h'.trans (by linarith [ObsTorus.coord_abs_le (y - x) 0,
    ObsTorus.coord_abs_le (y - x) 1])


theorem predDifferenceStar {g : StepGrid} {C : Lattice → Lattice → ℝ}
    {a B : ℝ}
    (hc : ∀ z f t, StarLe a z f t → HasSum f 0 →
      StarLe a (g.index z) (fun Y => ∑' y, f y * g.pred C y Y) (B / g.side * t))
    (x : Lattice) (j : Fin 2) :
    StarLe a (g.index x) (fun Y => g.pred C x Y - g.pred C (x + unitStep j) Y)
      (B / g.side * (1 + 8 * Real.exp a)) := by
  classical
  rcases deltaDiffStar a x j with ⟨h₁, h₂⟩
  have h := hc x _ _ h₁ h₂
  have he (Y : Lattice) :
      (∑' v, ((if v = x then (1 : ℝ) else 0) -
        (if v = x + unitStep j then 1 else 0)) * g.pred C v Y) =
        g.pred C x Y - g.pred C (x + unitStep j) Y := by
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
    have hf (u : Lattice) : Summable (fun v => if v = u then g.pred C v Y else 0) :=
      (hasSum_single u (fun _ hv => ite_eq_right hv)).summable
    rw [Summable.tsum_sub (hf x) (hf (x + unitStep j)), tsum_ite_eq, tsum_ite_eq]
  simpa only [he] using h

theorem foldPredictionEval {G : Type} [AddCommGroup G] {t w : ℕ} [NeZero t] [NeZero w]
    (T : Periods G) {g : StepGrid} {C : Lattice → Lattice → ℝ}
    {a B : ℝ} (ha : 0 ≤ a) (x : G)
    (h : StarLe a (g.index (T.lift x)) (g.pred C (T.lift x)) B) :
    let U := Periods.square t w
    let Q := foldKernel T.lift U.proj (g.pred C)
    let X := T.blockOf g U x
    ∑ Y, |Q x Y| * (siteDist X Y : ℝ) ≤ 2 * B := by
  exact foldedFirstMoment (Periods.square t w).proj ha _ h _ (fun _ => Nat.cast_nonneg _)
    (siteDist_le_two_eucl (g.index (T.lift x)))

theorem foldPredictionDiff {G : Type} [AddCommGroup G] {t w : ℕ} [NeZero t] [NeZero w]
    (T : Periods G) {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hC : g.IsCovariance κ C) (hTU : T.IsCoarse g (Periods.square t w))
    {a B R : ℝ} (ha : 0 ≤ a) (x : G) (j : Fin 2)
    (hx : StarLe a (g.index (T.lift x)) (g.pred C (T.lift x)) B)
    (hy : StarLe a (g.index (T.lift x + unitStep j)) (g.pred C (T.lift x + unitStep j)) B)
    (hd : StarLe a (g.index (T.lift x))
      (fun Y => g.pred C (T.lift x) Y - g.pred C (T.lift x + unitStep j) Y) R) :
    let U := Periods.square t w
    let Q := foldKernel T.lift U.proj (g.pred C)
    let X := T.blockOf g U x
    ∑ Y, |Q x Y - Q (x + T.step j) Y| * (siteDist X Y : ℝ) ≤ 2 * R := by
  dsimp only
  have hv : T.proj (T.lift x + unitStep j) = x + T.step j := by
    simp only [map_add, T.proj_lift, Periods.step]
  let U := Periods.square t w
  let o := g.index (T.lift x)
  let f (v : Lattice) := g.pred C (T.lift x) v - g.pred C (T.lift x + unitStep j) v
  have hrow (Y : Site t w) :
      foldKernel T.lift U.proj (g.pred C) x Y -
          foldKernel T.lift U.proj (g.pred C) (x + T.step j) Y =
        ∑' u : {u // U.proj u = Y}, f u := by
    rw [foldedPredLift T U hg hκ hC hTU hv]
    unfold foldKernel
    have hxs : Summable (fun v => g.pred C (T.lift x) v) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using starSummable ha hx)
    have hys : Summable (fun v => g.pred C (T.lift x + unitStep j) v) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using starSummable ha hy)
    exact (Summable.tsum_sub (hxs.subtype (fun u => U.proj u = Y))
      (hys.subtype (fun u => U.proj u = Y))).symm
  change ∑ Y, |foldKernel T.lift U.proj (g.pred C) x Y -
    foldKernel T.lift U.proj (g.pred C) (x + T.step j) Y| * (siteDist (U.proj o) Y : ℝ) ≤ _
  simp_rw [hrow]
  exact foldedFirstMoment U.proj ha o (f := f) hd (fun Y => (siteDist (U.proj o) Y : ℝ))
    (fun _ => Nat.cast_nonneg _) (siteDist_le_two_eucl o)

end SigmaModel.LocChordWindow
