module

public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Step.Orbit.FixedChart

/-! Chord control along segments of small tangent coordinates (L1842–L1859). -/

public section

namespace SigmaModel.Orbit

/-- On the tangent half-ball, the fixed-pole graph chart is two-Lipschitz in chord norm. -/
theorem chart_half_ball_chord {n : ℕ} (e : Sph n) (a b : Amb n)
    (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2)
    (hta : inner ℝ (e : Amb n) a = 0) (htb : inner ℝ (e : Amb n) b = 0) :
    ‖(chartSpin e a : Amb n) - chartSpin e b‖ ≤ 2 * ‖a - b‖ := by
  have hta' : tang (e : Amb n) a = a := by simp [tang, hta]
  have htb' : tang (e : Amb n) b = b := by simp [tang, htb]
  have hna : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hnb : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  let A := √(1 - ‖a‖ ^ 2)
  let B := √(1 - ‖b‖ ^ 2)
  have hA : 1 / 2 ≤ A := by
    dsimp [A]
    rw [Real.le_sqrt (by norm_num) hna]
    nlinarith [norm_nonneg a]
  have hB : 1 / 2 ≤ B := by
    dsimp [B]
    rw [Real.le_sqrt (by norm_num) hnb]
    nlinarith [norm_nonneg b]
  have heq : (A - B) * (A + B) = (‖b‖ - ‖a‖) * (‖b‖ + ‖a‖) := by
    have hA' : A ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt hna
    have hB' : B ^ 2 = 1 - ‖b‖ ^ 2 := Real.sq_sqrt hnb
    nlinarith only [hA', hB']
  have hd : |A - B| ≤ ‖a - b‖ := by
    have h := congrArg abs heq
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + B),
      abs_of_nonneg (by positivity : 0 ≤ ‖b‖ + ‖a‖)] at h
    calc
      _ ≤ |A - B| * (A + B) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |‖b‖ - ‖a‖| * (‖b‖ + ‖a‖) := h
      _ ≤ ‖b - a‖ * 1 :=
        mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith) (by positivity) (norm_nonneg _)
      _ = _ := by rw [mul_one, norm_sub_rev]
  have ha' : ‖tang (e : Amb n) a‖ ≤ 1 := by rw [hta']; exact ha.trans (by norm_num)
  have hb' : ‖tang (e : Amb n) b‖ ≤ 1 := by rw [htb']; exact hb.trans (by norm_num)
  rw [chartSpin, chartSpin, dite_eq_left ha', dite_eq_left hb']
  change ‖√(1 - ‖tang (e : Amb n) a‖ ^ 2) • (e : Amb n) + tang (e : Amb n) a -
    (√(1 - ‖tang (e : Amb n) b‖ ^ 2) • (e : Amb n) + tang (e : Amb n) b)‖ ≤ _
  rw [hta', htb']
  change ‖A • (e : Amb n) + a - (B • (e : Amb n) + b)‖ ≤ _
  rw [show A • (e : Amb n) + a - (B • (e : Amb n) + b) =
    (A - B) • (e : Amb n) + (a - b) by module]
  exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; simp; linarith)

/-- The segment between two small tangent fields preserves the chord margin. -/
theorem chart_segment_chord {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (e : Sph n) (a b : G → Amb n) (u : ℝ) (E : Finset (EdgeOf G))
    (hu : 0 < u)
    (ha : ∀ y ∈ T.sites E, ‖a y‖ ≤ 1 / 2 ∧ inner ℝ (e : Amb n) (a y) = 0)
    (hb : ∀ y ∈ T.sites E, ‖b y‖ ≤ 1 / 2 ∧ inner ℝ (e : Amb n) (b y) = 0)
    (hca : ∀ k ∈ E, ‖a (T.tip k) - a k.1‖ ≤ u / 2)
    (hcb : ∀ k ∈ E, ‖b (T.tip k) - b k.1‖ ≤ u / 2)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∀ k ∈ E, ‖T.diff (fun y => chartSpin e ((1 - t) • a y + t • b y)) k‖ < 4 * u := by
  classical
  let w := fun y => (1 - t) • a y + t • b y
  have hw (y : G) (hy : y ∈ T.sites E) : ‖w y‖ ≤ 1 / 2 ∧
      inner ℝ (e : Amb n) (w y) = 0 := by
    constructor
    · dsimp [w]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left (ha y hy).1 (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (hb y hy).1 ht]
    · simp [w, inner_add_right, inner_smul_right, (ha y hy).2, (hb y hy).2]
  intro k hk
  have hbase := hw k.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk))
  have htip := hw (T.tip k) (Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip hk))
  have hwd : ‖w (T.tip k) - w k.1‖ ≤ u / 2 := by
    rw [show w (T.tip k) - w k.1 =
      (1 - t) • (a (T.tip k) - a k.1) + t • (b (T.tip k) - b k.1) by dsimp [w]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left (hca k hk) (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left (hcb k hk) ht]
  exact (chart_half_ball_chord e _ _ htip.1 hbase.1 htip.2 hbase.2).trans_lt
    (by linarith [hwd])

end SigmaModel.Orbit
