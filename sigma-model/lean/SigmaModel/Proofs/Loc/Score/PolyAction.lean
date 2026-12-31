module

public import SigmaModel.Proofs.Loc.Score.PolyTerms
public import SigmaModel.Proofs.Loc.Score.GoodGeometry
public import SigmaModel.Proofs.Obs.Classes.PolyTerms
import Mathlib.Analysis.Calculus.SmoothSeries
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! The summed polynomial contribution to `LocChordScore`, L3065. -/

public section

namespace SigmaModel.LocScore

open Bg

private theorem polyWeights_bound {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    Summable (fun r => |a p.1 p.2 r| * polyDerivativeWeight r) ∧
      (∑' r, |a p.1 p.2 r| * polyDerivativeWeight r) ≤ C := by
  have hw (x : Site 0 0) : 1 ≤ polyWeight (σ p.1 p.2) x := by
    unfold polyWeight
    refine one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm x)])) ?_
    exact Real.one_le_exp (mul_nonneg (hC p hp).1.le (Real.sqrt_nonneg _))
  have hW (r : Fin p.2 → Site 0 0 × Site 0 0) :
      polyDerivativeWeight r ≤
        (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) +
        if p.2 = 1 then
          (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2 else 0 := by
    unfold polyDerivativeWeight
    apply add_le_add
    · exact Finset.one_le_prod₀ fun i _ => one_le_mul_of_one_le_of_one_le (hw _) (hw _)
    · split_ifs <;> try rfl
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) (one_le_pow₀ (hw _))
  have hS (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      ∑ r ∈ S, |a p.1 p.2 r| * polyDerivativeWeight r ≤ C :=
    (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hW r) (abs_nonneg _))).trans
      ((hC p hp).2 S)
  exact ⟨summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (polyDerivativeWeight_pos r).le) hS,
    Real.tsum_le_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (polyDerivativeWeight_pos r).le) hS⟩

private theorem hasDerivAt_extendedCurve {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (j : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) (q : Config G n)
    (t : ℝ) (x : Site 0 0) :
    ∃ v : Amb n, HasDerivAt (fun s => (T.extend (siteCurve j R q s) x : Amb n)) v t ∧
      ‖v‖ ≤ ‖R‖ := by
  classical
  let y := T.proj (toLattice x)
  by_cases hy : y = j
  · refine ⟨R (NormedSpace.exp (t • R) (q j : Amb n)), ?_, ?_⟩
    · change HasDerivAt (fun s => (siteCurve j R q s y : Amb n)) _ t
      simpa only [siteCurve_apply j hR, ite_eq_left hy] using
        hasDerivAt_rotationExp_apply R t (q j)
    · exact (R.le_opNorm _).trans_eq (by rw [rotationExp_norm R hR, spinNorm, mul_one])
  · refine ⟨0, ?_, norm_zero.trans_le (norm_nonneg _)⟩
    change HasDerivAt (fun s => (siteCurve j R q s y : Amb n)) _ t
    simpa only [siteCurve_apply j hR, ite_eq_right hy] using hasDerivAt_const t (q y : Amb n)

private theorem polySeries_deriv {h : ℕ} {f : (Fin h → Site 0 0 × Site 0 0) → ℝ → ℝ}
    {a : (Fin h → Site 0 0 × Site 0 0) → ℝ} {E D B t : ℝ} (hD : 0 ≤ D)
    (hs : Summable (fun r => |a r| * polyDerivativeWeight r))
    (hC : (∑' r, |a r| * polyDerivativeWeight r) ≤ E)
    (hf : ∀ r s, DifferentiableAt ℝ (f r) s)
    (hval : ∀ r, |f r t| ≤ polyDerivativeWeight r)
    (hgrad : ∀ r s, |deriv (f r) s| ≤ B * polyDerivativeWeight r)
    (hgrad' : ∀ r, |deriv (f r) t| ≤ D * polyDerivativeWeight r) :
    ∃ v, HasDerivAt (fun s => ∑' r, a r * f r s) v t ∧ |v| ≤ D * E := by
  let W := fun r => |a r| * polyDerivativeWeight r
  have hsum : Summable (fun r => a r * f r t) := hs.of_norm_bounded fun r => by
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (hval r) (abs_nonneg (a r))
  have hb r s : ‖a r * deriv (f r) s‖ ≤ B * W r := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hgrad r s) (abs_nonneg _)).trans_eq (by dsimp [W]; ring)
  have hd := hasDerivAt_tsum (hs.mul_left B)
    (fun r s => ((hf r s).hasDerivAt.const_mul (a r))) hb hsum t
  refine ⟨_, hd, ?_⟩
  have hsmall r : ‖a r * deriv (f r) t‖ ≤ D * W r := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hgrad' r) (abs_nonneg _)).trans_eq (by dsimp [W]; ring)
  have hs' : Summable (fun r => ‖a r * deriv (f r) t‖) :=
    (hs.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _) hsmall
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum hsmall (hs.mul_left D)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hC hD

open Classical in
@[expose] noncomputable def retainedPolyOrder {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (u r : ℝ) (p : ℕ × ℕ)
    (base q : Config G n) : ℝ :=
  ∑ o : G, ∑' a : Fin p.2 → Site 0 0 × Site 0 0,
    let Y := polyGraphOn K.sym a (toPlane (T.lift o))
    if IsShort u Y (T.extend base) ∧
      LocWithin Periods.plane r (Periods.plane.sites (Y.image fun e => (toLattice e.1, e.2))) then
      K.poly i p.1 p.2 a * polyTermOn K.sym a (toPlane (T.lift o)) (T.extend q)
    else 0

theorem retainedPolyOrder_bound {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    {σ : ℕ → ℕ → ℝ} {C u r D : ℝ} (hc : CoefBound (K.poly i) σ C)
    (hSym : K.sym = Finset.univ) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (q : Config G n) (j : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (hchord : ∀ x y, (T.graphDist j x : ℝ) ≤ r → (T.graphDist j y : ℝ) ≤ r →
      ‖(q x : Amb n) - q y‖ ≤ D) :
    ∃ v, HasDerivAt (fun t => retainedPolyOrder T K i u r p q (siteCurve j R q t)) v 0 ∧
      |v| ≤ (2 * r + 1) ^ 2 * C * (8 * (p.2 : ℝ) * (D ^ 2) ^ (p.2 - 1) * D * ‖R‖) := by
  classical
  let Q (t : ℝ) := T.extend (siteCurve j R q t)
  let S : Finset G := Finset.univ.filter fun o => T.graphDist j o ≤ ⌊r⌋₊
  let B := 8 * (p.2 : ℝ) * ((2 : ℝ) ^ 2) ^ (p.2 - 1) * 2 * ‖R‖
  let J := 8 * (p.2 : ℝ) * (D ^ 2) ^ (p.2 - 1) * D * ‖R‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hJS (o : G) : 0 ≤ if o ∈ S then J else 0 := by
    split_ifs
    · exact hJ
    · exact le_rfl
  obtain ⟨hs, hsum⟩ := polyWeights_bound hc p hp
  have hc0 : 0 ≤ C := (tsum_nonneg (fun a => mul_nonneg (abs_nonneg _)
    (polyDerivativeWeight_pos a).le)).trans hsum
  have hhp : 1 ≤ p.2 := by
    rcases p with ⟨k, h⟩
    simp [polyOrders] at hp
    rcases hp with h | h | h | h | h <;> omega
  let f (o : G) (a : Fin p.2 → Site 0 0 × Site 0 0) (t : ℝ) :=
    let Y := polyGraphOn K.sym a (toPlane (T.lift o))
    if IsShort u Y (T.extend q) ∧
      LocWithin Periods.plane r (Periods.plane.sites (Y.image fun e => (toLattice e.1, e.2))) then
      polyTermOn K.sym a (toPlane (T.lift o)) (Q t) else 0
  have hVal (o : G) (a : Fin p.2 → Site 0 0 × Site 0 0) :
      |f o a 0| ≤ polyDerivativeWeight a := by
    unfold f
    dsimp only
    split_ifs
    · exact polyTerm_bound _ _ _ _
    · exact (abs_zero (α := ℝ)).trans_le (polyDerivativeWeight_pos _).le
  have hd (o : G) (a : Fin p.2 → Site 0 0 × Site 0 0) (t : ℝ) :
      ∃ v, HasDerivAt (f o a) v t ∧ |v| ≤ B * polyDerivativeWeight a := by
    unfold f
    dsimp only
    split_ifs
    · choose v hv hV using hasDerivAt_extendedCurve T j R hR q t
      apply polyTerm_deriv_bound (D := 2) (A := ‖R‖) K.sym a _ Q v (by norm_num)
        (norm_nonneg R) hv _ hV
      intro x _
      exact (norm_sub_le _ _).trans (by rw [spinNorm, spinNorm]; norm_num)
    · exact ⟨0, hasDerivAt_const _ _, abs_zero.trans_le
        (mul_nonneg hB (polyDerivativeWeight_pos a).le)⟩
  have hd' (o : G) (a : Fin p.2 → Site 0 0 × Site 0 0) :
      |deriv (f o a) 0| ≤ (if o ∈ S then J else 0) * polyDerivativeWeight a := by
    let o' := toPlane (T.lift o)
    let Y := polyGraphOn K.sym a o'
    by_cases hKeep : IsShort u Y (T.extend q) ∧
        LocWithin Periods.plane r (Periods.plane.sites (Y.image fun e => (toLattice e.1, e.2)))
    · have hP := hKeep.2
      have hSet : f o a = fun t => polyTermOn K.sym a o' (Q t) := by
        funext t
        exact ite_eq_left hKeep
      rw [hSet]
      by_cases hj : ∃ y ∈ bondSites Y, T.proj (toLattice y) = j
      · obtain ⟨y, hy, hEq⟩ := hj
        have hloc (x : Site 0 0) (hx : x ∈ bondSites Y) :
            (T.graphDist j (T.proj (toLattice x)) : ℝ) ≤ r := by
          rw [← hEq]
          exact (Nat.cast_le.mpr (projected_graphDist T _ _)).trans
            (hP _ (polyGraphSites_map _ Y hy) _ (polyGraphSites_map _ Y hx))
        have ho : o ∈ S := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, (Nat.le_floor_iff hr).mpr ?_⟩
          have h := hloc o' (polyAnchor_mem K.sym a o')
          have ho' : T.proj (toLattice o') = o := by
            rw [LocSiteSums.toLattice_toPlane, T.proj_lift]
          rwa [ho'] at h
        rw [ite_eq_left ho]
        choose v hv hV using hasDerivAt_extendedCurve T j R hR q 0
        have hQ0 : Q 0 = T.extend q := by simp only [Q, siteCurve_zero j hR]
        obtain ⟨d, hd, hb⟩ := polyTerm_deriv_bound K.sym a o' Q v hD (norm_nonneg R) hv
          (fun x hx => by
            rw [hQ0]
            exact hchord _ _ (hloc x hx) (hloc o' (polyAnchor_mem K.sym a o'))) hV
        rw [hd.deriv]
        exact hb
      · have hconst (t : ℝ) : polyTermOn K.sym a o' (Q t) = polyTermOn K.sym a o' (T.extend q) := by
          apply (PolyTerms.proof n p.2 K.sym a o' hhp (Or.inl hSym)).1
          intro x hx
          apply Subtype.ext
          have hne : T.proj (toLattice x) ≠ j := fun he => hj ⟨x, hx, he⟩
          simp only [Q, Periods.extend, siteCurve_apply j hR, ite_eq_right hne]
        simp only [hconst, deriv_const, abs_zero]
        exact mul_nonneg (hJS o) (polyDerivativeWeight_pos a).le
    · have hSet : f o a = fun _ => 0 := by funext t; exact ite_eq_right hKeep
      rw [hSet, deriv_const, abs_zero]
      exact mul_nonneg (hJS o) (polyDerivativeWeight_pos a).le
  let w (o : G) := deriv (fun t => ∑' a, K.poly i p.1 p.2 a * f o a t) 0
  have hW (o : G) : HasDerivAt (fun t => ∑' a, K.poly i p.1 p.2 a * f o a t) (w o) 0 ∧
      |w o| ≤ (if o ∈ S then J else 0) * C := by
    obtain ⟨d, hd', hDb⟩ := polySeries_deriv (hJS o)
      hs hsum (fun a t => (hd o a t).choose_spec.1.differentiableAt) (hVal o)
      (fun a t => by rw [(hd o a t).choose_spec.1.deriv]; exact (hd o a t).choose_spec.2) (hd' o)
    have h : w o = d := hd'.deriv
    rw [h]
    exact ⟨hd', hDb⟩
  refine ⟨∑ o, w o, ?_, ?_⟩
  · convert HasDerivAt.fun_sum (u := Finset.univ) (fun o _ => (hW o).1) using 1
    funext t
    unfold retainedPolyOrder
    apply Finset.sum_congr rfl
    intro o _
    apply tsum_congr
    intro a
    simp only [f, Q, mul_ite, mul_zero]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ => (hW o).2).trans ?_)
    have he (o : G) : (if o ∈ S then J else 0) * C = if o ∈ S then J * C else 0 := by
      split_ifs <;> simp
    simp_rw [he, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul]
    have hh : (S.card : ℝ) ≤ (2 * r + 1) ^ 2 := by
      have hh₀ : (S.card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ 2 := by
        exact_mod_cast graphBallSize T j ⌊r⌋₊
      exact hh₀.trans (by gcongr; exact Nat.floor_le hr)
    exact (mul_le_mul_of_nonneg_right hh (by unfold J; positivity)).trans_eq (by
      dsimp [J]; ring)

end SigmaModel.LocScore
