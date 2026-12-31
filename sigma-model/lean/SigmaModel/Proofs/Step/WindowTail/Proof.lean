module

public import SigmaModel.Proofs.Step.WindowTail.Coefficients
public import SigmaModel.Proofs.Step.WindowTail.PlaneJets

/-! LowWindowTailBound, omitted supports and displacement errors (L2050–L2060). -/

public section

namespace SigmaModel.WindowTail

open Classical FormalBoundsEstimates StepEvaluation

private theorem window_buffer {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) (h : X.g.IsLawful) (hM : (2 : ℝ) ≤ X.M')
    (Y : Lattice) :
    WindowBuffer (X.shortIn n) Y ((X.M' : ℝ) / 2)
      ((X.onPlane D).windowLegs (lowMomentWindow X Y)) (lowMomentWindow X Y) := by
  refine ⟨by positivity, ?_⟩
  intro Z hz
  change Periods.plane.dist Y Z ≤ (X.M' : ℝ) / 2 at hz
  have hz' : Periods.plane.dist Y Z ≤ (X.M' : ℝ) := by linarith
  refine ⟨near_mem_window X hz', ?_⟩
  intro a ha
  cases a with
  | pole => exact (ha (by simp [StepOn.windowLegs])).elim
  | out z =>
    have hnot : z ∉ lowMomentWindow X Y := fun hm => ha (by
      simp only [StepOn.windowLegs]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))
    have hd := lt_of_not_ge ((ball_iff Y z (2 * X.M' + 1)).not.mp hnot)
    push_cast at hd
    change (X.M' : ℝ) / 2 ≤ Periods.plane.dist Z z
    linarith [Tools.dist_triangle Periods.plane Y Z z]
  | noise x =>
    have hnot : x ∉ (X.onPlane D).free (lowMomentWindow X Y) ∅ := fun hm => ha (by
      simp only [StepOn.windowLegs]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)))
    exact noise_window_buffer X D h hM hz' hnot

private theorem eps_le_one (X : StepData) (hb : 1 ≤ X.b) : X.eps ≤ 1 := by
  unfold StepData.eps
  exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hb)

private theorem error_absorption (X : StepData) {s A C K : ℝ} {d : ℕ}
    (hs : 0 < s) (hA : 0 ≤ A) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hCK : 108 * A * C ≤ K) (hKs : 4 / s ≤ K)
    (h : X.IsLarge (2 * d + 3) K) :
    9 * (6 * (A * Real.exp (-s * ((X.M' : ℝ) / 2)) *
      (C * X.b ^ (2 * d)))) ≤ K * X.eps ^ 6 / 2 := by
  have hb : 1 ≤ X.b := h.normal.strength
  have hb₀ : 0 < X.b := zero_lt_one.trans_le hb
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hrate : 4 ≤ K * s := by
    have hh := (div_le_iff₀ hs).mp hKs
    linarith
  have he : Real.exp (-s * ((X.M' : ℝ) / 2)) ≤ Real.exp (-(X.M : ℝ) / K) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hK₀).mpr
    nlinarith only [h.ratioM.2, mul_le_mul_of_nonneg_right hrate
      (Nat.cast_nonneg (α := ℝ) X.M')]
  have htail : K * X.b ^ (2 * d + 3) * Real.exp (-(X.M : ℝ) / K) ≤ 1 := by
    apply le_trans ?_ h.tail
    have hbig := one_le_pow₀ (n := 2 * d + 3) h.normal.big
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hK₀.le hbig) (pow_nonneg hb₀.le _)) (Real.exp_nonneg _)
  have heps : X.eps ^ 6 * X.b ^ 3 = 1 := by
    unfold StepData.eps
    rw [inv_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul,
      Real.sq_sqrt hb₀.le, inv_mul_cancel₀ (pow_ne_zero _ hb₀.ne')]
  apply le_of_mul_le_mul_right _ (pow_pos hb₀ 3)
  calc
    _ ≤ K * X.b ^ (2 * d + 3) * Real.exp (-(X.M : ℝ) / K) / 2 := by
      rw [pow_add]
      have hh := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤
        9 * (6 * (A * (C * X.b ^ (2 * d)))) * X.b ^ 3)
      calc
        _ ≤ (108 * A * C) * (X.b ^ (2 * d) * X.b ^ 3 *
          Real.exp (-(X.M : ℝ) / K)) / 2 := by nlinarith only [hh]
        _ ≤ _ := by
          have hmul := mul_le_mul_of_nonneg_right hCK (show 0 ≤
            X.b ^ (2 * d) * X.b ^ 3 * Real.exp (-(X.M : ℝ) / K) by positivity)
          nlinarith only [hmul]
    _ ≤ 1 / 2 := by linarith
    _ ≤ _ := by
      calc
        _ ≤ K / 2 := by linarith
        _ = _ := by
          have he' : K * X.eps ^ 6 / 2 * X.b ^ 3 = K / 2 :=
            by rw [show K * X.eps ^ 6 / 2 * X.b ^ 3 = K / 2 * (X.eps ^ 6 * X.b ^ 3)
              by ring, heps, mul_one]
          exact he'.symm

private theorem unit_directions (X : StepData) {d : ℕ} {K : ℝ} (hd : 9 ≤ d)
    (hK : 1024 ≤ K) (h : X.IsLarge d K) :
    X.u' * (1 + 2 * (X.M' : ℝ)) ^ 8 ≤ 1 := by
  have hbig := h.normal.big
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hMp : (X.M' : ℝ) ≤ X.M := by exact_mod_cast h.ratioM.1
  have hM : 1 + 2 * (X.M' : ℝ) ≤ 2 * X.big := by
    unfold StepData.big
    linarith [h.one_le_p]
  have hu : X.u' ≤ 4 * (X.eps * X.p) := by linarith [h.ratioU.2.2, h.window.2]
  calc
    _ ≤ (4 * (X.eps * X.big)) * (2 * X.big) ^ 8 := by
      apply mul_le_mul
      · exact hu.trans (by gcongr)
      · exact pow_le_pow_left₀ (by positivity) hM _
      · positivity
      · have := h.normal.big; positivity
    _ = 1024 * X.big ^ 9 * X.eps := by ring
    _ ≤ K * X.big ^ d * X.eps := by gcongr
    _ ≤ _ := h.small

theorem plane_tail {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) (Y : Lattice) {q c B N C K : ℝ}
    (h : TailBounds (X.shortIn n) 3000 q c B N)
    (hC : 1 ≤ C)
    (hEval : ∀ (V : Config Lattice n) (F : Gram Lattice Lattice) (A : ℝ),
      LetterDegree 12000 F → F.NormLe (fun _ => 1) A →
      JetAt 8 1 (fun v => F.eval (X.legs Y v 0)) V (A * (C * X.b ^ 24000)))
    (hK : 1024 ≤ K) (hK' : 4 / min (q / 8) (c / 4) ≤ K)
    (hK'' : 108 * (wickConstant n 3000 B * N +
      6 * connectedConstant n 3000 3000 B * N ^ 2 *
      DriftHighPrediction.latticeExpSum (min (q / 8) (c / 4))) * C ≤ K)
    (hLarge : X.IsLarge 24003 K) (r : ℕ) (hr : r ≤ 8) :
    LowWindowTail (X.onPlane D) r Y (lowMomentWindow X Y) (K * X.eps ^ 6 / 2) := by
  let I := X.shortIn n
  let S := lowMomentWindow X Y
  let J := (X.onPlane D).windowLegs S
  let s := min (q / 8) (c / 4)
  let A := wickConstant n 3000 B * N + 6 * connectedConstant n 3000 3000 B * N ^ 2 *
    DriftHighPrediction.latticeExpSum s
  let E := A * Real.exp (-s * ((X.M' : ℝ) / 2))
  let f := fun j => I.windowMoment J S Y j - I.lowCoef j Y
  have hq := h.q_pos
  have hc := h.c_pos
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hA : 0 ≤ A := add_nonneg
    (mul_nonneg (wickConstant_nonneg n 3000 h.B_nonneg) h.N_nonneg)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (connectedConstant_nonneg n 3000 3000 h.B_nonneg)) (sq_nonneg N))
      (DriftHighPrediction.latticeExpSum_pos hs).le)
  have hE : 0 ≤ E := mul_nonneg hA (Real.exp_nonneg _)
  have hb := hLarge.normal.strength
  have hBudget : 0 ≤ E * (C * X.b ^ 24000) :=
    mul_nonneg hE (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hb) _))
  have hBudget6 : 0 ≤ 6 * (E * (C * X.b ^ 24000)) :=
    mul_nonneg (by norm_num) hBudget
  have hR : (2 : ℝ) ≤ X.M' := le_trans (by linarith) hLarge.range.2
  have hw := window_buffer X D h.lawful hR Y
  have hd j (hj : j < 6) := moment_degree h J S Y (by omega : j ≤ 5)
  have hnorm j (hj : j < 6) : (f j).NormLe (fun _ => 1) E :=
    moment_error h hw (by omega : j ≤ 5)
  refine ⟨?_, fun j hj V _ => ⟨
    noiseless_hasEvalJets X Y V (hd j hj).1, noiseless_hasEvalJets X Y V (hd j hj).2⟩⟩
  let F : Config Lattice n → ℝ := fun v =>
    ∑ j ∈ Finset.range 6, X.eps ^ j * (f j).eval (X.legs Y v 0)
  have hF (V : Config Lattice n) : JetAt 8 1 F V (6 * (E * (C * X.b ^ 24000))) := by
    have he₀ : 0 ≤ X.eps := by unfold StepData.eps; positivity
    have he₁ := eps_le_one X hLarge.normal.strength
    apply Tools.jetAt_weighted_sum (Finset.range 6) (fun j => X.eps ^ j)
      (fun j v => (f j).eval (X.legs Y v 0)) hBudget
    · calc
        _ ≤ ∑ _j ∈ Finset.range 6, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_of_nonneg (pow_nonneg he₀ _)]
          exact pow_le_one₀ he₀ he₁
        _ = 6 := by simp
    · intro j hj _
      have hj' := Finset.mem_range.mp hj
      exact hEval V (f j) E ((hd j hj').1.sub (hd j hj').2) (hnorm j hj')
  have hRCLike : ∀ V, JetAt r 1 (fun v => (F v : 𝕜)) V
      (6 * (E * (C * X.b ^ 24000))) := by
    let L := RCLike.ofRealCLM (K := 𝕜)
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simp [L]
    intro V
    have ht := Tools.jetAt_map (Tools.jetAt_restrict (hF V) hr le_rfl) L
    exact Tools.jetAt_mono ht (mul_le_of_le_one_left hBudget6 hL)
  have hlocal : DependsOn (fun v => (F v : 𝕜)) (Periods.plane.ball X.M' Y : Set Lattice) := by
    intro V W he
    apply congrArg (fun a : ℝ => (a : 𝕜))
    apply Finset.sum_congr rfl
    intro j hj
    have hx := noiseless_depends X Y (f j) he
    change (f j).eval (X.legs Y V 0) = (f j).eval (X.legs Y W 0) at hx
    rw [hx]
  have hsmall := smoothLe_of_unit_jet X Y hRCLike hlocal
    (unit_directions X (d := 24003) (by decide) hK hLarge)
    (hLarge.ratioU.1.le.trans hLarge.ratioU.2.1)
  have heq : (fun v => (F v : 𝕜)) = fun V =>
      shortWindowValue (X.onPlane D) Y S V -
      ((∑ j ∈ Finset.range 6, X.eps ^ j * (I.lowCoef j Y).eval
        (X.legs Y V 0) : ℝ) : 𝕜) := by
    funext V
    unfold shortWindowValue
    rw [← RCLike.ofReal_sub]
    congr 1
    unfold F
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hd' := hd j (Finset.mem_range.mp hj)
    rw [show f j = I.windowMoment J S Y j - I.lowCoef j Y from rfl,
      noiseless_eval_sub X Y V hd'.1 hd'.2, mul_sub]
    rfl
  rw [heq] at hsmall
  obtain ⟨hsm, a, ha, hj⟩ := hsmall
  refine ⟨hsm, a, ha.trans ?_, hj⟩
  have hbound := error_absorption X (d := 12000) hs hA hC (by linarith) hK'' hK' hLarge
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ 9))
    hBudget6).trans hbound

end SigmaModel.WindowTail
