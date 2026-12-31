module

public import SigmaModel.Statements.Drift.Map

/-!
# Scalar input to `DriftMapPeriod`

L2430. A quadratic series with bounded strip norms stays in the prescribed
scalar neighbourhood for a uniform interval about zero.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapFold

private theorem norm_cos_le_im_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [← Complex.two_cos, norm_mul] at h
  norm_num [Complex.norm_ofNat, Complex.norm_exp, Complex.mul_re, Complex.I_re,
    Complex.I_im] at h
  have hp := Real.exp_le_exp.mpr (le_abs_self z.im)
  have hn := Real.exp_le_exp.mpr (neg_le.mp (neg_abs_le z.im))
  linarith

private theorem summable_strip_terms {h : ℝ} {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| < h)
    {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) :
    Summable (fun x => (κ x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ))) := by
  refine hκ.of_norm_bounded fun x => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_cos_le_im_exp _).trans
  apply Real.exp_le_exp.mpr
  rw [Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_im, Complex.intCast_im, mul_zero, Complex.intCast_re,
    zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_right (hp i).le (abs_nonneg _)

private theorem strip_symbol_add {h : ℝ} {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| < h)
    {κ k : Lattice → ℝ} (hκ : Summable fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|))
    (hk : Summable fun x => |k x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) :
    driftStripSymbol (fun x => κ x + k x) p = driftStripSymbol κ p + driftStripSymbol k p := by
  unfold driftStripSymbol
  simp only [Complex.ofReal_add, add_mul]
  exact (summable_strip_terms hp hκ).tsum_add (summable_strip_terms hp hk)

private theorem strip_symbol_mul (b : ℝ) (κ : Lattice → ℝ) (p : Fin 2 → ℂ) :
    driftStripSymbol (fun x => b * κ x) p = (b : ℂ) * driftStripSymbol κ p := by
  unfold driftStripSymbol
  simp only [Complex.ofReal_mul, mul_assoc, tsum_mul_left]

def StripWeightedSummable (h : ℝ) (κ : Lattice → ℝ) : Prop :=
  Summable (fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|))

private theorem weighted_add {h : ℝ} {κ k : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hk : StripWeightedSummable h k) :
    StripWeightedSummable h (fun x => κ x + k x) := by
  unfold StripWeightedSummable at *
  refine (hκ.add hk).of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun x => ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

private theorem weighted_mul {h : ℝ} {κ : Lattice → ℝ} (hκ : StripWeightedSummable h κ) (t : ℝ) :
    StripWeightedSummable h (fun x => t * κ x) := by
  unfold StripWeightedSummable at *
  simpa only [abs_mul, mul_assoc] using hκ.mul_left |t|

private theorem unweighted {h : ℝ} {κ : Lattice → ℝ} (hh : 0 ≤ h) (hκ : StripWeightedSummable h κ) :
    Summable κ := by
  unfold StripWeightedSummable at hκ
  apply Summable.of_norm
  refine hκ.of_nonneg_of_le (fun x => norm_nonneg _) fun x => ?_
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

theorem quadratic_scalar_neighbourhood_signed {F : FormClass} {h B ε t : ℝ}
    {κ κ₁ κ₂ : Lattice → ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hF : IsForm F κ)
    (hκ : StripWeightedSummable h κ) (hκ₁ : StripWeightedSummable h κ₁)
    (hκ₂ : StripWeightedSummable h κ₂)
    (hz : ∑' x, κ x = 0) (hz₁ : ∑' x, κ₁ x = 0) (hz₂ : ∑' x, κ₂ x = 0)
    (hs : ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x)
    (hs₁ : ∀ x, κ₁ (quarterTurn x) = κ₁ x ∧ κ₁ (swapAxes x) = κ₁ x)
    (hs₂ : ∀ x, κ₂ (quarterTurn x) = κ₂ x ∧ κ₂ (swapAxes x) = κ₂ x)
    (hb₁ : driftStripNorm κ₁ h ≤ ENNReal.ofReal B)
    (hb₂ : driftStripNorm κ₂ h ≤ ENNReal.ofReal B)
    (ht' : |t| ≤ 1) (htε : 2 * B * |t| ≤ ε) :
    IsDriftScalar F h ε (fun x => κ x + t * κ₁ x + t ^ 2 * κ₂ x) := by
  have h₁ := weighted_mul hκ₁ t
  have h₂ := weighted_mul hκ₂ (t ^ 2)
  refine ⟨weighted_add (weighted_add hκ h₁) h₂, ?_, ?_, κ, hF, hκ, ?_⟩
  · rw [((unweighted hh hκ).add (unweighted hh h₁)).tsum_add (unweighted hh h₂),
      (unweighted hh hκ).tsum_add (unweighted hh h₁), tsum_mul_left, tsum_mul_left, hz, hz₁, hz₂]
    simp
  · intro x
    simp only [(hs x).1, (hs x).2, (hs₁ x).1, (hs₁ x).2, (hs₂ x).1, (hs₂ x).2, and_self]
  have he : (fun x => κ x + t * κ₁ x + t ^ 2 * κ₂ x) - κ =
      fun x => t * κ₁ x + t ^ 2 * κ₂ x := by
    funext x
    change κ x + t * κ₁ x + t ^ 2 * κ₂ x - κ x = _
    ring
  rw [he]
  unfold driftStripNorm at *
  refine iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ?_
  have ha₁ := (ENNReal.ofReal_le_ofReal_iff hB).mp ((le_iSup₂_of_le p hp le_rfl).trans hb₁)
  have ha₂ := (ENNReal.ofReal_le_ofReal_iff hB).mp ((le_iSup₂_of_le p hp le_rfl).trans hb₂)
  rw [strip_symbol_add hp h₁ h₂, strip_symbol_mul, strip_symbol_mul]
  calc
    _ ≤ ‖(t : ℂ) * driftStripSymbol κ₁ p‖ + ‖((t ^ 2 : ℝ) : ℂ) * driftStripSymbol κ₂ p‖ :=
      norm_add_le _ _
    _ ≤ |t| * B + t ^ 2 * B := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg t)]
      exact add_le_add (mul_le_mul_of_nonneg_left ha₁ (abs_nonneg t))
        (mul_le_mul_of_nonneg_left ha₂ (sq_nonneg t))
    _ ≤ ε := by
      have he := mul_le_mul_of_nonneg_right ht' (abs_nonneg t)
      have he' : t ^ 2 ≤ |t| := by nlinarith [sq_abs t]
      linarith [mul_le_mul_of_nonneg_right he' hB]

theorem eval_scalar_neighbourhood_signed {d : ℕ} (T : DriftSeries d Lattice)
    {F : FormClass} {h B ε t : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (hK : T.K 0 = convKer κ)
    (hT : IsDriftJetLocal h T) (hN : driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B)
    (ht' : |t| ≤ 1) (htε : 2 * B * |t| ≤ ε) :
    ∃ k, (T.eval t).K = convKer k ∧ IsDriftScalar F h ε k := by
  obtain ⟨k₀, hk₀, hq₀, hz₀, hs₀⟩ := hT.1 0
  obtain ⟨k₁, hk₁, hq₁, hz₁, hs₁⟩ := hT.1 1
  obtain ⟨k₂, hk₂, hq₂, hz₂, hs₂⟩ := hT.1 2
  have he : k₀ = κ := by
    funext x
    have hx := congrFun (congrFun (hk₀.symm.trans hK) (0 : Lattice)) x
    simpa [convKer] using hx
  subst k₀
  have hb (j : Fin 3) : driftStripNorm (T.K j 0) h ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hN
    unfold driftSeriesNorm
    simp only [Pi.zero_apply, sub_zero]
    have hk : driftStripNorm (T.K j 0) h ≤ ∑ i : Fin 3, driftStripNorm (T.K i 0) h :=
      Finset.single_le_sum (f := fun i : Fin 3 => driftStripNorm (T.K i 0) h)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    exact hk.trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
  have hes (k : Lattice → ℝ) : convKer k 0 = k := by
    funext x
    simp [convKer]
  have hb₁ : driftStripNorm k₁ h ≤ ENNReal.ofReal B := by simpa [hk₁, hes] using hb 1
  have hb₂ : driftStripNorm k₂ h ≤ ENNReal.ofReal B := by simpa [hk₂, hes] using hb 2
  refine ⟨fun x => κ x + t * k₁ x + t ^ 2 * k₂ x, ?_,
    quadratic_scalar_neighbourhood_signed hh hB hκ hq₀ hq₁ hq₂ hz₀ hz₁ hz₂ hs₀ hs₁ hs₂
      hb₁ hb₂ ht' htε⟩
  funext x y
  simp only [DriftSeries.eval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    pow_zero, one_mul, pow_one, hK, hk₁, hk₂, convKer]
  rfl

theorem eval_local_tensor_bounds_signed {d : ℕ} (T : DriftSeries d Lattice)
    {h B t : ℝ} (hB : 0 ≤ B) (ht' : |t| ≤ 1)
    (hT : IsDriftJetLocal h T) (hN : driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B) :
    let dist := fun x y => euclNorm (y - x)
    IsDriftTensor h (T.eval t).F ∧ IsDriftTensor h (T.eval t).G ∧
      driftTensorNorm dist h (T.eval t).F ≤ ENNReal.ofReal (2 * B) ∧
      driftTensorNorm dist h (T.eval t).G ≤ ENNReal.ofReal B := by
  intro dist
  have hF (j : Fin 2) : driftTensorNorm dist h (T.F j) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hN
    unfold driftSeriesNorm
    simp only [Pi.zero_apply, sub_zero]
    have ht : driftTensorNorm dist h (T.F j) ≤ ∑ i : Fin 2, driftTensorNorm dist h (T.F i) :=
      Finset.single_le_sum (f := fun i : Fin 2 => driftTensorNorm dist h (T.F i))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    exact ht.trans ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
  have hG : driftTensorNorm dist h T.G ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hN
    unfold driftSeriesNorm
    simp only [Pi.zero_apply, sub_zero]
    exact le_add_of_nonneg_left zero_le
  have he (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) :
      (T.eval t).F I w = T.F 0 I w + t * T.F 1 I w := by
    simp only [DriftSeries.eval, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, one_mul, pow_one]
  have hf : driftTensorNorm dist h (T.eval t).F ≤ ENNReal.ofReal (2 * B) := by
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    let W := Real.exp (h * ⨆ a, ⨆ b, dist (I a) (I b))
    have hn (j : Fin 2) : W * |T.F j I w| ≤ B := by
      apply (ENNReal.ofReal_le_ofReal_iff hB).mp
      refine le_trans ?_ (hF j)
      unfold driftTensorNorm
      apply le_iSup_of_le I
      apply le_iSup_of_le w
      exact le_iSup_of_le hw le_rfl
    change W * |(T.eval t).F I w| ≤ _
    rw [he]
    calc
      _ ≤ W * (|T.F 0 I w| + |t| * |T.F 1 I w|) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa only [abs_mul] using abs_add_le (T.F 0 I w) (t * T.F 1 I w)
      _ = W * |T.F 0 I w| + |t| * (W * |T.F 1 I w|) := by ring
      _ ≤ B + |t| * B := add_le_add (hn 0) (mul_le_mul_of_nonneg_left (hn 1) (abs_nonneg t))
      _ ≤ 2 * B := by linarith [mul_le_mul_of_nonneg_right ht' hB]
  refine ⟨⟨hf.trans_lt ENNReal.ofReal_lt_top, ?_, ?_⟩, hT.2.2, hf, hG⟩
  · intro I
    obtain ⟨A, hA⟩ := (hT.2.1 0).2.1 I
    obtain ⟨D, hD⟩ := (hT.2.1 1).2.1 I
    refine ⟨A + t • D, fun w => ?_⟩
    rw [he, hA, hD]
    rfl
  · intro x I w
    rw [he, he, (hT.2.1 0).2.2, (hT.2.1 1).2.2]

end SigmaModel.DriftMapFold

