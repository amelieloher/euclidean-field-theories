module

public import SigmaModel.Proofs.Grad.MassPair.Pair
import SigmaModel.Proofs.Loc.Score.Chart

/-!
# Normalized prediction for GradVelocityMassPair
The signed one-site bracket and the local reciprocal error, P2:L3384–3393.
-/

public section

namespace SigmaModel.GradVelocityMassPair

open Compact Grad Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

/-- First order expansion of the reciprocal, with a quantitative scalar error. -/
private theorem reciprocal_error {m n l B q K : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l) (hl' : l ≤ 1) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hq : |q| ≤ K*l^2) (hq' : 1/2 ≤ 1-q) (hvel : |m-n| ≤ K*(B+l*n)) :
    m^2/(1-q) ≤ m^2 + q*n^2 + (16*K^3+2*K^2)*(B^2+l^3*n^2) := by
  let U := B + l*n
  let e := B^2+l^3*n^2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hprod : l^2*U*(n+U) ≤ 4*e := local_product_le hl hl' hB hn
  have hnorm : m+n ≤ 2*K*(n+U) := by
    have h := (le_abs_self (m-n)).trans hvel
    change m - n ≤ K * U at h
    nlinarith [mul_le_mul_of_nonneg_right hK hn, mul_nonneg (by linarith : 0 ≤ K) hU]
  have hsq : |m^2-n^2| ≤ 2*K^2*(U*(n+U)) := by
    rw [show m^2-n^2 = (m-n)*(m+n) by ring, abs_mul, abs_of_nonneg (add_nonneg hm hn)]
    calc _ ≤ (K*U)*(2*K*(n+U)) :=
           mul_le_mul hvel hnorm (add_nonneg hm hn) (by positivity)
         _ = _ := by ring
  have hq1 : |q| * |m^2-n^2| ≤ 8*K^3 * e := calc
    _ ≤ (K*l^2)*(2*K^2*(U*(n+U))) := mul_le_mul hq hsq (abs_nonneg _) (by positivity)
    _ = (2*K^3)*(l^2*U*(n+U)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2*K^3)
      linarith
  have hq2 : |q| * (|q| * n^2) ≤ K^2*e := calc
    _ ≤ (K*l^2)*(K*l^2*n^2) := by gcongr
    _ = K^2*(l^4*n^2) := by ring
    _ ≤ _ := by
      have hh : l^4 ≤ l^3 := by nlinarith [mul_le_mul_of_nonneg_right hl' (pow_nonneg hl 3)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hh (sq_nonneg n)).trans (le_add_of_nonneg_left (sq_nonneg B)))
        (sq_nonneg K)
  have hq3 : q*(m^2-n^2+q*n^2) ≤ (8*K^3+K^2)*e := calc
    _ ≤ |q*(m^2-n^2+q*n^2)| := le_abs_self _
    _ ≤ |q| * (|m^2-n^2|+|q| * n^2) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans_eq ?_) (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (sq_nonneg n)]
    _ ≤ _ := by rw [mul_add]; linarith
  apply (div_le_iff₀ (by linarith : 0 < 1-q)).2
  have hh : 0 ≤ (16*K^3+2*K^2)*e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hq' hh]

private theorem spin_chord_le {D : ConditionalData g d} {α ε C : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    (x : g.X) (Y : g.Y) :
    ‖(V Y : Amb (d+1)) - V (g.index x)‖ ≤
      Real.exp (ε * siteDist (g.index x) Y) * localScale D α V x := by
  refine (norm_sub_le_edgeAverage h.alpha.le (Bg.ambientConfig V) (g.index x) Y).trans ?_
  refine mul_le_mul ?_ (le_add_of_nonneg_left (Real.rpow_nonneg h.strength _))
    (edgeAverage_nonneg ..) (Real.exp_nonneg _)
  gcongr
  exact h.rate

private theorem norm_bracket_le {D : ConditionalData g d} {α ε C K : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    {P : Matrix g.X g.Y ℝ} (hP : PredictionControl g P ε K) (hK : 0 ≤ K) (x : g.X) :
    |bracket (P x) (Bg.ambientConfig V) (fun s => ‖s‖^2)| ≤ 2*K^2*localScale D α V x^2 := by
  let l := localScale D α V x
  let f Y := Real.exp (4*ε*siteDist (g.index x) Y)
  let S := ∑ Y, ∑ Z, P x Y * P x Z * ‖(V Y : Amb (d+1)) - V Z‖ ^ 2
  have hε : 0 ≤ ε := h.alpha.le.trans h.rate
  have ht (Y Z : g.Y) : |‖(V Y : Amb (d+1)) - V Z‖ ^ 2 - 0| ≤ 4*l^2*(f Y*f Z) := by
    let a := Real.exp (ε*siteDist (g.index x) Y)
    let b := Real.exp (ε*siteDist (g.index x) Z)
    have ha : 1 ≤ a := Real.one_le_exp (by positivity)
    have hb : 1 ≤ b := Real.one_le_exp (by positivity)
    have hY := spin_chord_le h x Y
    have hZ := spin_chord_le h x Z
    have hl : 0 ≤ l := scale_nonneg D h.strength α V x
    have hc := norm_sub_le_norm_sub_add_norm_sub (V Y : Amb (d+1))
      (V (g.index x) : Amb (d+1)) (V Z : Amb (d+1))
    rw [norm_sub_rev (V (g.index x) : Amb (d+1)) (V Z : Amb (d+1))] at hc
    have hs : ‖(V Y : Amb (d+1)) - V Z‖ ≤ 2*(a*b)*l := by
      have ha' := le_mul_of_one_le_right (by linarith : 0 ≤ a) hb
      have hb' := le_mul_of_one_le_left (by linarith : 0 ≤ b) ha
      linarith [mul_le_mul_of_nonneg_right ha' hl, mul_le_mul_of_nonneg_right hb' hl]
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ?_
    have hab (Y : g.Y) : Real.exp (ε*siteDist (g.index x) Y)^2 ≤ f Y := by
      dsimp [f]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) Y))]
    calc _ = 4*l^2*(a^2*b^2) := by ring
         _ ≤ _ := by gcongr <;> apply hab
  have hs := abs_double_weighted_sum_le (P x) (P x) (fun Y Z => ‖(V Y : Amb (d+1)) - V Z‖^2)
    (fun _ _ => 0) f f (by positivity : 0 ≤ 4*l^2) hK (fun _ => Real.exp_nonneg _)
    ht (hP.budget x) (hP.budget x)
  change |S/2| ≤ 2*K^2*l^2
  simp only [mul_zero, Finset.sum_const_zero, sub_zero] at hs
  rw [abs_div, abs_two]
  change |S| ≤ 4*l^2*(K*K) at hs
  linarith

private theorem velocity_bracket_le {D : ConditionalData g d} {α ε C K : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    {P : Matrix g.X g.Y ℝ} (hP : PredictionControl g P ε K) (hK : 0 ≤ K) (x : g.X) :
    |bracket (P x) w (fun s => ‖s‖^2) -
      bracket (P x) (Bg.ambientConfig V) (fun s => inner ℝ (w (g.index x)) s ^ 2)| ≤
      C*K^2/2*gradError D α V w x := by
  have hE : 0 ≤ gradError D α V w x := error_nonneg h.strength x
  have hε : 0 ≤ ε := h.alpha.le.trans h.rate
  let f Y := Real.exp (4*ε*siteDist (g.index x) Y)
  have hh (Y Z : g.Y) :
      Real.exp (ε * max (siteDist (g.index x) Y) (siteDist (g.index x) Z)) ≤ f Y*f Z := by
    dsimp [f]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := max_le_add_of_nonneg (Nat.zero_le (siteDist (g.index x) Y))
      (Nat.zero_le (siteDist (g.index x) Z))
    have hd' : (max (siteDist (g.index x) Y) (siteDist (g.index x) Z) : ℝ) ≤
        (siteDist (g.index x) Y : ℝ) + siteDist (g.index x) Z := by exact_mod_cast hd
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd' hε,
      mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) Y)),
      mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) Z))]
  have habs := abs_double_weighted_sum_le (P x) (P x) (fun Y Z => ‖w Y - w Z‖^2)
    (fun Y Z => inner ℝ (w (g.index x)) ((V Y : Amb (d+1))-V Z)^2) f f
    (mul_nonneg h.pathConstant hE) hK (fun _ => Real.exp_nonneg _)
    (fun Y Z => (h.path x Y Z).trans (by
      calc _ = (C*gradError D α V w x) *
        Real.exp (ε*max (siteDist (g.index x) Y) (siteDist (g.index x) Z)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hh Y Z) (mul_nonneg h.pathConstant hE)))
    (hP.budget x) (hP.budget x)
  unfold bracket
  rw [← sub_div, abs_div, abs_two]
  dsimp [Bg.ambientConfig]
  linarith

/-- The normalized prediction square carries one copy of the signed area bracket. -/
theorem dotT_le {D : ConditionalData g d} {α ε C K : ℝ}
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)} (h : LocalControl D α ε C V w)
    (hP : PredictionControl g (g.P D.φ D.incoming.K) ε K) (hK : 1 ≤ K)
    (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E)
    (ha : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) (x : g.X) :
    let P := g.P D.φ D.incoming.K
    let J := 2*(C+1)*K^2
    ‖dotT D V w x‖^2 ≤ (∑ Y, P x Y * ‖w Y‖^2) + areaBracket P V w x +
      (16*J^3+2*J^2+C*K^2/2)*gradError D α V w x := by
  intro P J
  let V' := Bg.ambientConfig V
  let q := bracket (P x) V' (fun s => ‖s‖^2)
  let pw := ∑ Y, P x Y • w Y
  let n := ‖w (g.index x)‖
  let l := localScale D α V x
  let B := gradB α V w x
  let U := gradU D α V w x
  have hl : 0 ≤ l := scale_nonneg D h.strength α V x
  have hB : 0 ≤ B := by dsimp [B, gradB]; positivity
  have hU : 0 ≤ U := add_nonneg hB (mul_nonneg hl (norm_nonneg _))
  have hJ : 1 ≤ J := by
    dsimp [J]
    nlinarith [h.pathConstant, mul_nonneg h.pathConstant
      (show 0 ≤ K^2 - 1 by nlinarith)]
  have hq : |q| ≤ J*l^2 := (norm_bracket_le h hP (by linarith) x).trans (by
    gcongr
    dsimp [J]; nlinarith [mul_nonneg h.pathConstant (sq_nonneg K)])
  have hp : ‖g.predict D.φ D.incoming.K V x‖^2 = 1-q := by
    change ‖∑ Y, P x Y • V' Y‖^2 = _
    rw [norm_bracket _ (hP.row x)]
    have hu (Y : g.Y) : ‖V' Y‖ = 1 := by
      change ‖(V Y : Amb (d+1))‖ = 1
      simp
    simp only [hu, one_pow, mul_one, hP.row, q]
    rfl
  have hp' : 1/2 ≤ 1-q := by rw [← hp]; nlinarith [ha x]
  have hv : |‖pw‖-n| ≤ J*U := by
    refine (abs_norm_sub_norm_le pw (w (g.index x))).trans ?_
    have hsum : pw - w (g.index x) = ∑ Y, P x Y • (w Y - w (g.index x)) := by
      have hrow : ∑ Y, P x Y = 1 := hP.row x
      simp only [pw, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
    rw [hsum]
    refine (norm_sum_le ..).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ∑ Y, |P x Y| * Real.exp (4*ε*siteDist (g.index x) Y) * ((C+1)*U) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((h.velocity x (le_refl (siteDist (g.index x) Y))).trans
          ?_) (abs_nonneg _)
        rw [mul_right_comm (C+1), mul_comm ((C+1)*gradU D α V w x)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (by linarith [h.pathConstant]) hU)
        have hε := h.alpha.le.trans h.rate
        nlinarith [mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) Y))]
      _ ≤ K*((C+1)*U) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hP.budget x)
          (mul_nonneg (by linarith [h.pathConstant]) hU)
      _ ≤ J*U := by
        dsimp [J]; rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hU
        nlinarith [mul_nonneg (show 0 ≤ C+1 by linarith [h.pathConstant])
          (show 0 ≤ 2*K^2-K by nlinarith)]
  have hnorm : ‖dotT D V w x‖^2 ≤ ‖pw‖^2/(1-q) := by
    have hunit : ‖D.pred V x‖ = 1 := (hE x).1
    let T : Sph (d+1) := ⟨D.pred V x, by simpa [Metric.mem_sphere, dist_zero_right]⟩
    have ht : ‖Bg.spinProj (D.pred V x) pw‖ ≤ ‖pw‖ := LocScore.spinProj_norm T pw
    rw [← hp, div_eq_mul_inv, mul_comm]
    simp only [dotT, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by positivity)
  have hrec := reciprocal_error (norm_nonneg pw) (norm_nonneg (w (g.index x)))
    hl (h.small x) hB hJ hq hp' hv
  have hvar := norm_bracket (P x) (hP.row x) w
  have harea : areaBracket P V w x = q*n^2 -
      bracket (P x) V' (fun s => inner ℝ (w (g.index x)) s ^ 2) := by
    unfold areaBracket bracket area
    simp only [mul_sub, Finset.sum_sub_distrib]
    dsimp [q, n, V']
    simp only [bracket]
    have hsum : (∑ Y, ∑ Z, P x Y * P x Z *
        (‖w (g.index x)‖^2 * ‖Bg.ambientConfig V Y - Bg.ambientConfig V Z‖^2)) =
        ∑ Y, ∑ Z, P x Y * P x Z *
          ‖Bg.ambientConfig V Y - Bg.ambientConfig V Z‖^2 * ‖w (g.index x)‖^2 := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [hsum, ← Finset.sum_mul]
    ring
  change ‖pw‖^2 = _ at hvar
  change _ ≤ ‖pw‖^2 + q*n^2 + (16*J^3+2*J^2)*gradError D α V w x at hrec
  rw [harea]
  have hv' := (neg_le_abs _).trans (velocity_bracket_le h hP (by linarith) x)
  nlinarith [hnorm.trans hrec, hvar, hv']

end
end SigmaModel.GradVelocityMassPair

