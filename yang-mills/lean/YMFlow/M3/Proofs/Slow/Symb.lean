module

public import YMFlow.M3.Proofs.Slow.Mom
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace03

/-!
# l.slow, helper: the symbols at small `k`

If the moments of order zero and one of the rows of a kernel at `t = 0` are `V` and `0`, and its second moments are
bounded, then its symbol is `V + O(|k|²)` (`EqModK2`), from `|e^{-iθ} - 1 + iθ| ≤ 3θ²`. The rows of an `RB` kernel give
`SymbolSummable`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow YMFlow.M3

variable {N : ℕ}

theorem norm_expI_sub_le (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1 + Complex.I * (θ : ℂ)‖ ≤ 3 * θ ^ 2 := by
  have hx : ‖-(Complex.I * (θ : ℂ))‖ = |θ| := by simp
  by_cases h : |θ| ≤ 1
  · have := Complex.norm_exp_sub_one_sub_id_le (x := -(Complex.I * (θ : ℂ))) (by rw [hx]; exact h)
    rw [hx, sq_abs] at this
    calc _ = ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1 - -(Complex.I * (θ : ℂ))‖ := by ring_nf
      _ ≤ θ ^ 2 := this
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_nonneg θ]
  · push Not at h
    have he : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_I_mul_ofReal _
    have hI : ‖Complex.I * (θ : ℂ)‖ = |θ| := by simp
    calc _ ≤ ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1‖ + ‖Complex.I * (θ : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ + ‖(1 : ℂ)‖) + ‖Complex.I * (θ : ℂ)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = 2 + |θ| := by rw [he, hI]; norm_num
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ]

theorem abs_dot_le (k Δ : Dir → ℝ) : |∑ j, k j * Δ j| ≤ 4 * (‖k‖ * ‖Δ‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |k j * Δ j| ≤ ∑ _j : Dir, ‖k‖ * ‖Δ‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm k j) (norm_le_pi_norm Δ j) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp


/-- The entry `αβ` of `symbolAt`. -/
theorem symbolAt_entry {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (w : S' → ℝ)
    (k : Dir → ℝ) (s : S) (α β : LieIdx N) (hs : Summable fun s' => |w s'| * ‖F 0 s s'‖) :
    symbolAt dS dS' F w k s α β = ∑' s', Complex.exp (-(Complex.I * ((∑ j, k j * (dS.pos s j - dS'.pos s' j) : ℝ) : ℂ))) *
      ((w s' * F 0 s s' α β : ℝ) : ℂ) := by
  have hz : ∀ s', ‖Complex.exp (-(Complex.I * ((∑ j, k j * (dS.pos s j - dS'.pos s' j) : ℝ) : ℂ))) * (w s' : ℂ)‖ =
      |w s'| := fun s' => by
    rw [norm_mul, show -(Complex.I * ((∑ j, k j * (dS.pos s j - dS'.pos s' j) : ℝ) : ℂ)) =
      Complex.I * ((-(∑ j, k j * (dS.pos s j - dS'.pos s' j)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold symbolAt
  have hsum : Summable fun s' => (Complex.exp (-(Complex.I * ((∑ j, k j * (dS.pos s j - dS'.pos s' j) : ℝ) : ℂ))) *
      (w s' : ℂ)) • (F 0 s s').map fun r => (r : ℂ) := by
    refine Summable.of_norm_bounded hs fun s' => ?_
    rw [norm_smul, hz, Matrix.norm_map_eq _ _ fun a => Complex.norm_real a]
  have hc : Continuous (Matrix.entryAddMonoidHom ℂ α β : Matrix (LieIdx N) (LieIdx N) ℂ → ℂ) :=
    (continuous_apply β).comp (continuous_apply α)
  have := hsum.map_tsum (Matrix.entryAddMonoidHom ℂ α β) hc
  simp only [Matrix.entryAddMonoidHom_apply] at this
  rw [this]
  refine tsum_congr fun s' => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast; ring

theorem tsum_entry {S' : Type} (G : S' → LieEnd N) (hG : Summable fun s' => ‖G s'‖) (α β : LieIdx N) :
    (∑' s', G s') α β = ∑' s', G s' α β :=
  (hG.of_norm).map_tsum (Matrix.entryAddMonoidHom ℝ α β) ((continuous_apply β).comp (continuous_apply α))

/-- The real moments of the row `s` of a kernel, entry `αβ`, with a bounded weight. -/
theorem real_moments {S S' : Type} (p : S → Dir → ℝ) (p' : S' → Dir → ℝ) (F : S → S' → LieEnd N)
    (w : S' → ℝ) (V : LieEnd N) (s : S) (α β : LieIdx N) (g : S' → ℝ) (hg : Summable g)
    (hle : ∀ s', |w s'| * ‖F s s'‖ * (1 + ‖p s - p' s'‖) ≤ g s')
    (h0 : ∑' s', w s' • F s s' = V)
    (h1 : ∀ k, ∑' s', (w s' * (p' s' k - p s k)) • F s s' = 0) (k : Dir → ℝ) :
    ∑' s', w s' * F s s' α β = V α β ∧
      ∑' s', (∑ j, k j * (p s j - p' s' j)) * (w s' * F s s' α β) = 0 := by
  have hn : ∀ s', 0 ≤ |w s'| * ‖F s s'‖ := fun s' => by positivity
  have hd : ∀ s', |w s'| * ‖F s s'‖ ≤ g s' := fun s' =>
    (le_mul_of_one_le_right (hn s') (by linarith [norm_nonneg (p s - p' s')])).trans (hle s')
  have hj : ∀ j s', |w s' * (p' s' j - p s j)| * ‖F s s'‖ ≤ g s' := fun j s' => by
    rw [abs_mul, mul_comm |w s'|, mul_assoc]
    refine le_trans ?_ (hle s')
    refine (mul_le_mul_of_nonneg_right ?_ (hn s')).trans (le_of_eq (mul_comm _ _))
    have := norm_le_pi_norm (p s - p' s') j
    rw [Pi.sub_apply, Real.norm_eq_abs, ← abs_neg, neg_sub] at this
    exact this.trans (by linarith [norm_nonneg (p s - p' s')])
  have hsj : ∀ j, Summable fun s' => w s' * (p' s' j - p s j) * F s s' α β := fun j =>
    Summable.of_norm_bounded hg fun s' => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm (F s s')) (abs_nonneg _)).trans (hj j s')
  refine ⟨?_, ?_⟩
  · rw [← h0, tsum_entry _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun s' => by rw [norm_smul, Real.norm_eq_abs]; exact hd s') hg)]
    rfl
  · have e : ∀ j, ∑' s', w s' * (p' s' j - p s j) * F s s' α β = 0 := fun j => by
      have := congrFun (congrFun (h1 j) α) β
      rw [tsum_entry _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun s' => by rw [norm_smul, Real.norm_eq_abs]; exact hj j s') hg)] at this
      exact this
    have e2 : ∀ s', (∑ j, k j * (p s j - p' s' j)) * (w s' * F s s' α β) =
        ∑ j, -k j * (w s' * (p' s' j - p s j) * F s s' α β) := fun s' => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e2]
    rw [Summable.tsum_finsetSum fun j _ => (hsj j).mul_left _]
    exact Finset.sum_eq_zero fun j _ => by rw [tsum_mul_left, e j, mul_zero]

/-- Moments of order zero `V` and one `0`, and bounded second moments, give `symbol = V + O(|k|²)`. -/
theorem eqModK2_of_moments {P S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S')
    (row : P → S) (w : P → S' → ℝ) (V : P → LieEnd N) (Bm : P → Matrix (LieIdx N) (LieIdx N) ℂ)
    (hF : Lib.Resolvent.RB dS.pos dS'.pos (F 0)) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ π s', |w π s'| ≤ W)
    (h0 : ∀ π, ∑' s', w π s' • F 0 (row π) s' = V π)
    (h1 : ∀ π k, ∑' s', (w π s' * (dS'.pos s' k - dS.pos (row π) k)) • F 0 (row π) s' = 0)
    (hV : ∀ π α β, Bm π α β = ((V π α β : ℝ) : ℂ)) :
    EqModK2 (fun k π => symbolAt dS dS' F (w π) k (row π)) (fun _ π => Bm π) := by
  obtain ⟨B, hB0, hB⟩ := hF.le 2
  refine ⟨48 * W * B, 1, one_pos, fun k _ π α β => ?_⟩
  set s := row π
  set g : S' → ℝ := fun s' => ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖) ^ 2
  have hg : Summable g := (hB s).1
  have hgB : ∑' s', g s' ≤ B := (hB s).2.1
  have g0 : ∀ s', 0 ≤ g s' := fun s' => by positivity
  have hwg : ∀ s', |w π s'| * ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖) ≤ W * g s' := fun s' => by
    have h1' : 1 + ‖dS.pos s - dS'.pos s'‖ ≤ (1 + ‖dS.pos s - dS'.pos s'‖) ^ 2 := by
      nlinarith [norm_nonneg (dS.pos s - dS'.pos s')]
    calc _ ≤ W * ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖) := by
          gcongr; exacts [hw π s']
      _ ≤ W * g s' := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' (norm_nonneg _)) hW
  obtain ⟨m0, m1⟩ := real_moments dS.pos dS'.pos (F 0) (w π) (V π) s α β _ (hg.mul_left W) hwg (h0 π) (h1 π) k
  set r : S' → ℝ := fun s' => w π s' * F 0 s s' α β
  set θ : S' → ℝ := fun s' => ∑ j, k j * (dS.pos s j - dS'.pos s' j)
  have hr : ∀ s', |r s'| ≤ W * g s' := fun s' => by
    have : |r s'| ≤ |w π s'| * ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖) := by
      simp only [r, abs_mul]
      refine (mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm (F 0 s s')) (abs_nonneg _)).trans ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (dS.pos s - dS'.pos s')])
    exact this.trans (hwg s')
  have hθ : ∀ s', |θ s'| ≤ 4 * (‖k‖ * ‖dS.pos s - dS'.pos s'‖) := fun s' => by
    simpa [θ] using abs_dot_le k (dS.pos s - dS'.pos s')
  have habs : ∀ s', |r s'| ≤ |w π s'| * ‖F 0 s s'‖ := fun s' => by
    simp only [r, abs_mul]; exact mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm (F 0 s s')) (abs_nonneg _)
  have hwg2 : ∀ s', |w π s'| * ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖) ^ 2 ≤ W * g s' := fun s' => by
    simp only [g]; rw [← mul_assoc]; gcongr; exacts [hw π s']
  have hθr : ∀ s', |θ s' * r s'| ≤ 4 * ‖k‖ * (W * g s') := fun s' => by
    rw [abs_mul]
    calc |θ s'| * |r s'| ≤ (4 * (‖k‖ * ‖dS.pos s - dS'.pos s'‖)) * (|w π s'| * ‖F 0 s s'‖) :=
          mul_le_mul (hθ s') (habs s') (abs_nonneg _) (by positivity)
      _ ≤ 4 * ‖k‖ * (|w π s'| * ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖)) := by
          have := mul_nonneg (abs_nonneg (w π s')) (norm_nonneg (F 0 s s'))
          nlinarith [norm_nonneg k]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hwg s') (by positivity)
  have hk0 : 0 ≤ esq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : ∀ s', 3 * θ s' ^ 2 * |r s'| ≤ 48 * esq k * (W * g s') := fun s' => by
    have h2 : θ s' ^ 2 ≤ 16 * (‖k‖ ^ 2 * ‖dS.pos s - dS'.pos s'‖ ^ 2) := by
      have := hθ s'
      rw [← sq_abs]
      nlinarith [abs_nonneg (θ s'), norm_nonneg k, norm_nonneg (dS.pos s - dS'.pos s')]
    have hk : ‖k‖ ^ 2 ≤ esq k := (YMFlow.Lib.Laplace.norm_pow_le_enorm4 k 2).trans_eq (Real.sq_sqrt hk0)
    have hD : ‖dS.pos s - dS'.pos s'‖ ^ 2 ≤ (1 + ‖dS.pos s - dS'.pos s'‖) ^ 2 := by
      nlinarith [norm_nonneg (dS.pos s - dS'.pos s')]
    have hn := mul_nonneg (abs_nonneg (w π s')) (norm_nonneg (F 0 s s'))
    calc 3 * θ s' ^ 2 * |r s'| ≤ 3 * (16 * (esq k * (1 + ‖dS.pos s - dS'.pos s'‖) ^ 2)) *
          (|w π s'| * ‖F 0 s s'‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans ?_) (by norm_num)) (habs s')
            (abs_nonneg _) (by positivity)
          have := mul_le_mul hk hD (sq_nonneg _) hk0
          linarith
      _ = 48 * esq k * (|w π s'| * ‖F 0 s s'‖ * (1 + ‖dS.pos s - dS'.pos s'‖) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hwg2 s') (mul_nonneg (by norm_num) hk0)
  have hWg : Summable fun s' => W * g s' := hg.mul_left W
  have hsr : Summable r := Summable.of_norm_bounded hWg fun s' => (hr s')
  have hsθ : Summable fun s' => θ s' * r s' := Summable.of_norm_bounded (hWg.mul_left (4 * ‖k‖)) hθr
  have hentry := symbolAt_entry dS dS' F (w π) k s α β (Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun s' => (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (dS.pos s - dS'.pos s')])).trans
      (hwg s')) hWg)
  have hse : Summable fun s' => Complex.exp (-(Complex.I * (θ s' : ℂ))) * ((r s' : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded hWg fun s' => ?_
    rw [norm_mul, show -(Complex.I * (θ s' : ℂ)) = Complex.I * ((-θ s' : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hr s'
  have hdiff : (symbolAt dS dS' F (w π) k s - Bm π) α β = ∑' s', (Complex.exp (-(Complex.I * (θ s' : ℂ))) - 1 +
      Complex.I * (θ s' : ℂ)) * ((r s' : ℝ) : ℂ) := by
    have ez : ∑' s', Complex.I * ((θ s' * r s' : ℝ) : ℂ) = 0 := by
      rw [tsum_mul_left, ← Complex.ofReal_tsum, m1, Complex.ofReal_zero, mul_zero]
    have hsr' : Summable fun s' => ((r s' : ℝ) : ℂ) := Complex.summable_ofReal.mpr hsr
    have hsθ' : Summable fun s' => Complex.I * ((θ s' * r s' : ℝ) : ℂ) :=
      (Complex.summable_ofReal.mpr hsθ).mul_left _
    rw [Matrix.sub_apply, hentry, hV, ← m0, Complex.ofReal_tsum]
    rw [← add_zero (_ - _), ← ez, ← hse.tsum_sub hsr', ← (hse.sub hsr').tsum_add hsθ']
    refine tsum_congr fun s' => ?_
    push_cast; ring
  rw [hdiff]
  refine (tsum_of_norm_bounded ((hWg.mul_left (48 * esq k)).hasSum) fun s' => ?_).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (norm_expI_sub_le _) (abs_nonneg _)).trans (hq s')
  · rw [tsum_mul_left, tsum_mul_left]
    nlinarith [mul_le_mul_of_nonneg_left hgB hW]

theorem symbolSummable_of_RB {S S' : Type} {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} (F : TKer N S S')
    (hF : Lib.Resolvent.RB p p' (F 0)) (w : S' → ℝ) (W : ℝ) (hw : ∀ s', |w s'| ≤ W) : SymbolSummable F w := by
  intro s α β
  obtain ⟨B, -, hB⟩ := hF.le 0
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun s' => ?_) (((hB s).1).mul_left W)
  simp only [pow_zero, mul_one]
  exact mul_le_mul (hw s') (Matrix.norm_entry_le_entrywise_sup_norm (F 0 s s')) (abs_nonneg _) ((abs_nonneg _).trans (hw s'))

end YMFlow.M3.Proofs.Slow
