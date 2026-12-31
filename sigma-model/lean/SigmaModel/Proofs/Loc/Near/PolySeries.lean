module

public import SigmaModel.Proofs.Loc.Near.PolyJets
public import SigmaModel.Proofs.Loc.Near.PolygonBudget
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith

/-! Local ambient polynomial series for `LocDerivativeNear` (L2890,
L3002 and L3008). The sum uses only anchors whose terms read one of the moving sites. -/

public section

namespace SigmaModel.LocNear

open LocDerivative LocSiteSums

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

open Classical in
private noncomputable def activeAnchors {k : ℕ}
    (S : Finset G) (r : Fin k → Site 0 0 × Site 0 0) : Finset G :=
  S.biUnion fun x => Finset.univ.filter fun o => T.graphDist x o ≤ polyRadius r

open Classical in
private theorem anchor_bound {k : ℕ} (S : Finset G) (r : Fin k → Site 0 0 × Site 0 0) :
    ((activeAnchors T S r).card : ℝ) ≤ S.card * (25 * displacementFactor r ^ 2) := by
  have hsub : (activeAnchors T S r).card ≤ S.card * (2 * polyRadius r + 1) ^ 2 := by
    unfold activeAnchors
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ S, (2 * polyRadius r + 1) ^ 2 :=
        Finset.sum_le_sum fun x _ => graphBall_card T x _
      _ = _ := by simp
  have hs : ((activeAnchors T S r).card : ℝ) ≤ S.card * (2 * (polyRadius r : ℝ) + 1) ^ 2 :=
    by exact_mod_cast hsub
  refine hs.trans ?_
  gcongr
  nlinarith [polyRadius_le r, displacement_one_le r, sq_nonneg (displacementFactor r)]

open Classical in
@[expose] noncomputable def polygonOrder (a : PolyCoef) (p : ℕ × ℕ)
    (sym : Finset (Bool × Bool × Bool))
    (keep : G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop) (q : Config G n) : ℝ :=
  ∑ o, ∑' d, if keep o d
    then a p.1 p.2 d * polyTermOn sym d (toPlane (T.lift o)) (T.extend q) else 0

open Classical in
theorem polygon_order_local (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
      (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (C_L : ℝ) (_ha : CoefBound a σ C_L)
      (p : ℕ × ℕ) (_hp : p ∈ polyOrders) (sym : Finset (Bool × Bool × Bool))
      (keep : G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop) (R : ℝ)
      (_hR : ∀ o d, keep o d → R ≤ polyLength d) (S : Finset G) (q : Config G n),
      ∃ f : (G → Amb n) → ℝ, ∃ c : ℝ, ContDiff ℝ r f ∧
        (∀ z : Config G n, (∀ x ∉ S, z x = q x) →
          polygonOrder T a p sym keep z = f (Bg.ambientConfig z) + c) ∧
        ∀ z : G → Amb n, ∀ j ≤ r,
          ‖iteratedFDeriv ℝ j f z‖ ≤ C * S.card * C_L *
            Real.exp (-σ p.1 p.2 * R) * (18 : ℝ) ^ j := by
  obtain ⟨C, hC, h⟩ := ambientPoly_jets n r
  refine ⟨50 * C, by positivity, ?_⟩
  intro G _ _ T a σ CL ha p hp sym keep R hR S q
  have hk : p.2 ≤ 3 := by
    simp [polyOrders] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  let Y := Fin p.2 → Site 0 0 × Site 0 0
  let s := σ p.1 p.2
  have hs : 0 < s := (ha p hp).1
  let W := fun d : Y => |a p.1 p.2 d| * ((displacementFactor d) ^ 3 *
    Real.exp (s * polyLength d))
  obtain ⟨hW, hWC⟩ : Summable W ∧ (∑' d, W d) ≤ CL := weighted_polygon_budget ha hp
  let F := fun (o : G) (d : Y) (v : G → Amb n) => if keep o d then
    a p.1 p.2 d * ambientPoly (T.proj ∘ toLattice) sym d (toPlane (T.lift o)) v else 0
  let A := fun d : Y => activeAnchors T S d
  let Gp := fun d : Y => fun v : G → Amb n => ∑ o ∈ A d, F o d v
  let f := fun v : G → Amb n => ∑' d, Gp d v
  let c := polygonOrder T a p sym keep q - f (Bg.ambientConfig q)
  have hFs (o d) : ContDiff ℝ (⊤ : ℕ∞) (F o d) := by
    by_cases hd : keep o d
    · simpa only [F, ite_eq_left hd] using
        contDiff_const.mul (h hk (T.proj ∘ toLattice) sym d (toPlane (T.lift o))).1
    · simp only [F, ite_eq_right hd]
      exact contDiff_const
  have hFj (o d) (v : G → Amb n) :
      JetBound r (F o d) v
        (if keep o d then |a p.1 p.2 d| * (C * polygonMagnitude d) else 0) 18 := by
    by_cases hd : keep o d
    · have hh := h hk (T.proj ∘ toLattice) sym d (toPlane (T.lift o))
      simpa only [F, ite_eq_left hd, smul_eq_mul, polygonMagnitude] using
        (hh.2 v).const_smul hh.1 (a p.1 p.2 d)
    · simpa only [F, ite_eq_right hd, abs_zero] using
        JetBound.const (E := G → Amb n) (r := r) (x := v) 0 18 (by norm_num)
  have hGs (d : Y) : ContDiff ℝ (⊤ : ℕ∞) (Gp d) :=
    ContDiff.sum fun o _ => hFs o d
  have hGn (d : Y) (v : G → Amb n) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (Gp d) v‖ ≤
        (50 * C * S.card * Real.exp (-s * R) * (18 : ℝ) ^ j) * W d := by
    have hD : 0 ≤ displacementFactor d := zero_le_one.trans (displacement_one_le d)
    have hj' := JetBound.sum (s := A d) (fun o _ => hFj o d v) (fun o _ => hFs o d) j hj
    apply hj'.trans
    by_cases hd : ∃ o ∈ A d, keep o d
    · obtain ⟨o, _, hkeep⟩ := hd
      have hA : ((A d).card : ℝ) ≤ S.card * (25 * displacementFactor d ^ 2) :=
        anchor_bound T S d
      have hW' := polygonMagnitude_bound d
      have he : 1 ≤ Real.exp (-s * R) * Real.exp (s * polyLength d) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (hR o d hkeep))])
      calc
        _ ≤ (∑ _ ∈ A d, |a p.1 p.2 d| * (C * (2 * displacementFactor d))) * (18 : ℝ) ^ j := by
          gcongr with o ho
          split
          · gcongr
          · positivity
        _ ≤ (S.card * (25 * displacementFactor d ^ 2)) *
            (|a p.1 p.2 d| * (C * (2 * displacementFactor d))) * (18 : ℝ) ^ j := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
        _ ≤ _ := by
          have hh := le_mul_of_one_le_right
            (show 0 ≤ ((S.card : ℝ) * (25 * displacementFactor d ^ 2)) *
              (|a p.1 p.2 d| * (C * (2 * displacementFactor d))) * (18 : ℝ) ^ j by positivity) he
          exact hh.trans_eq (by dsimp [W]; ring)
    · have hg (o : G) (ho : o ∈ A d) : ¬ keep o d := fun h => hd ⟨o, ho, h⟩
      have hsum : (∑ o ∈ A d, if keep o d then |a p.1 p.2 d| * (C * polygonMagnitude d)
          else 0) = 0 := Finset.sum_eq_zero fun o ho => by rw [ite_eq_right (hg o ho)]
      rw [hsum, zero_mul]
      positivity
  have hcast (j : ℕ) (hj : (j : ℕ∞) ≤ r) : j ≤ r := by exact_mod_cast hj
  have hlocal : ContDiff ℝ r f :=
    contDiff_tsum (fun d => (hGs d).of_le (by simp))
      (fun j _ => hW.mul_left (50 * C * (S.card : ℝ) * Real.exp (-s * R) * (18 : ℝ) ^ j))
      (fun j d v hj => hGn d v j (hcast j hj))
  refine ⟨f, c, hlocal, ?_, ?_⟩
  · intro z hz
    have he (v : Config G n) (o d) :
        F o d (Bg.ambientConfig v) = if keep o d then
          a p.1 p.2 d * polyTermOn sym d (toPlane (T.lift o)) (T.extend v) else 0 := by
      simp only [F, ambientPoly_eq]
      rfl
    have hsum (v : G → Amb n) (o : G) : Summable fun d => F o d v := by
      refine (hW.mul_left (2 * C)).of_norm_bounded fun d => ?_
      have hD : 0 ≤ displacementFactor d := zero_le_one.trans (displacement_one_le d)
      have hh := hFj o d v 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hh
      refine hh.trans ?_
      dsimp [W]
      split
      · have hD := displacement_one_le d
        have hD3 : displacementFactor d ≤ displacementFactor d ^ 3 := by
          simpa only [pow_one] using pow_le_pow_right₀ hD (show 1 ≤ 3 by decide)
        have hs' : Real.exp (s * polyLength d) ≥ 1 :=
          Real.one_le_exp (show 0 ≤ s * polyLength d by unfold polyLength; positivity)
        calc
          _ ≤ |a p.1 p.2 d| * (C * (2 * displacementFactor d ^ 3)) := by
            gcongr
            exact (polygonMagnitude_bound d).trans (mul_le_mul_of_nonneg_left hD3 (by norm_num))
          _ ≤ |a p.1 p.2 d| * (C * (2 * displacementFactor d ^ 3)) *
              Real.exp (s * polyLength d) := le_mul_of_one_le_right (by positivity) hs'
          _ = _ := by ring
      · positivity
    have hd (d : Y) : Gp d (Bg.ambientConfig z) - Gp d (Bg.ambientConfig q) =
        ∑ o, (F o d (Bg.ambientConfig z) - F o d (Bg.ambientConfig q)) := by
      dsimp only [Gp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
      have hh : ∀ x ∈ S, polyRadius d < T.graphDist o x := by
        intro x hx
        rw [ObsLoads.graphDist_symm T o x]
        exact lt_of_not_ge fun hm => ho (Finset.mem_biUnion.mpr ⟨x, hx,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
      rw [he, he, polyTerm_eq_of_disjoint T sym d o S z q hz hh, sub_self]
    have hGp (v) : Summable fun d => Gp d v := by
      refine (hW.mul_left (50 * C * (S.card : ℝ) * Real.exp (-s * R))).of_norm_bounded fun d => ?_
      simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hGn d v 0 (Nat.zero_le _)
    have heq (v : Config G n) : polygonOrder T a p sym keep v =
        ∑' d, ∑ o, F o d (Bg.ambientConfig v) := by
      unfold polygonOrder
      simp_rw [← he]
      exact (Summable.tsum_finsetSum fun o _ => hsum _ o).symm
    rw [heq z]
    dsimp only [c, f]
    rw [heq q]
    apply sub_eq_zero.mp
    rw [show (∑' d, ∑ o, F o d (Bg.ambientConfig z)) -
        ((∑' d, Gp d (Bg.ambientConfig z)) +
          ((∑' d, ∑ o, F o d (Bg.ambientConfig q)) - (∑' d, Gp d (Bg.ambientConfig q)))) =
        ((∑' d, ∑ o, F o d (Bg.ambientConfig z)) - (∑' d, ∑ o, F o d (Bg.ambientConfig q))) -
        ((∑' d, Gp d (Bg.ambientConfig z)) - (∑' d, Gp d (Bg.ambientConfig q))) by ring,
      ← (summable_sum fun o _ => hsum (Bg.ambientConfig z) o).tsum_sub
        (summable_sum fun o _ => hsum (Bg.ambientConfig q) o),
      ← (hGp (Bg.ambientConfig z)).tsum_sub (hGp (Bg.ambientConfig q))]
    simp only [hd, Finset.sum_sub_distrib, sub_self]
  · intro v j hj
    have hj' : (j : ℕ∞) ≤ r := by exact_mod_cast hj
    rw [iteratedFDeriv_tsum_apply (fun d => (hGs d).of_le (by simp))
      (fun j _ => hW.mul_left (50 * C * S.card * Real.exp (-s * R) * (18 : ℝ) ^ j))
      (fun j d v hj => hGn d v j (hcast j hj)) hj']
    have hmajor := hW.mul_left (50 * C * S.card * Real.exp (-s * R) * (18 : ℝ) ^ j)
    have hnorm := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => hGn d v j hj)
    refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum
      (fun d => hGn d v j hj) hmajor).trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hWC (by positivity)).trans_eq (by ring)

end SigmaModel.LocNear
