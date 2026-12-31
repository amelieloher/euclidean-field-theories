module

public import SigmaModel.Proofs.Step.LowKernels.RegularBounds
public import SigmaModel.Proofs.Step.LowKernels.PlaneCovariance
public import SigmaModel.Proofs.Step.LowKernels.Precision
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! LowKernelRows: short and full kernels, paper L2040–L2055. -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical FormalContraction ObsEnergy

private theorem cut_scale (M : ℕ) (hM : 2000000 ≤ (M : ℝ)) :
    (M : ℝ) / 2000000 ≤ cutRange M := by
  have h := Nat.div_add_mod M 1000000
  have h' := Nat.mod_lt M (by decide : 0 < 1000000)
  have he : cutRange M = M / 1000000 := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    norm_num
  rw [he]
  have h₁ : (1000000 : ℝ) * (M / 1000000 : ℕ) + (M % 1000000 : ℕ) = M := by
    exact_mod_cast h
  have h₂ : (M % 1000000 : ℕ) < (1000000 : ℝ) := by exact_mod_cast h'
  linarith

private theorem range_scale (X : StepData) (hM : 2000000 ≤ (X.M : ℝ)) :
    (X.M : ℝ) / 2000000 ≤ X.range :=
  (cut_scale X.M hM).trans (by
    unfold cutRange StepData.range
    exact_mod_cast Nat.div_le_self (X.M / 10 ^ 5) 10)

private theorem precision_mono {X : StepData} {K K' : ℝ}
    (hK : 1 ≤ K) (hKK : K ≤ K')
    (h : IsWindowPrecision (X.cutO.gram Periods.plane.step X.S.c₀)
      Periods.plane.dist K⁻¹ K K⁻¹ X.range) :
    IsWindowPrecision (X.cutO.gram Periods.plane.step X.S.c₀)
      Periods.plane.dist K'⁻¹ K' K'⁻¹ X.range := by
  have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKK
  exact ⟨h.symm, fun S f =>
    (mul_le_mul_of_nonneg_right hi (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (h.coercive S f), h.range,
    kernel_bound_mono (kernel_rate_mono h.bound hi plane_dist_nonneg) hKK hKK⟩

private theorem bounds_uniform (hPred : Prediction.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => RegularBounds X K ∧
      IsWindowPrecision (X.cutO.gram Periods.plane.step X.S.c₀)
        Periods.plane.dist K⁻¹ K K⁻¹ X.range := by
  have h := Uniformly.mono (by omega : 2 ≤ n) (PrecisionAt.proof n Cl hn hCl)
    (Q' := fun _ K X => IsWindowPrecision (X.cutO.gram Periods.plane.step X.S.c₀)
      Periods.plane.dist K⁻¹ K K⁻¹ X.range)
    (fun _ _ X _ _ h => by
      simpa only [StepOps.fold_plane] using h Lattice Lattice Periods.plane Periods.plane
        (plane_coarse X.g))
  exact Uniformly.and (by omega) (regular_bounds hPred n Cl hn hCl) h
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk)
    (fun _ _ _ _ _ _ _ hK hk h => precision_mono hK hk h)

private theorem row_comparison (X : StepData) {K N : ℝ} (hK : 1 ≤ K) (hN : 0 < N)
    (h : RegularBounds X K) (hc₀ : X.S.c₀ ≤ 1) (hM : 2000000 ≤ (X.M : ℝ))
    (hD : IsWindowPrecision (X.cutO.gram Periods.plane.step X.S.c₀)
      Periods.plane.dist K⁻¹ K K⁻¹ X.range)
    (hInv : ∀ (S : Finset Lattice) (y : S),
      ∑ j : S, |(ObsWindow.precision (X.cutO.gram Periods.plane.step X.S.c₀) S 0)⁻¹ y j| ≤ N) :
    let d := (4000000 * K ^ 2)⁻¹
    let J := K * Real.exp (2 / K)
    let R := 8 * K
    let B := R * R + K * K
    let F := N * (8 * R * J * K + B * K) + K
    let q := d / 4
    ((X.shortO).sub X.O).SmallOn X.g Periods.plane Periods.plane q
      ((J + F * DriftHighPrediction.latticeExpSum q) * Real.exp (-q * X.M)) := by
  let d := (4000000 * K ^ 2)⁻¹
  let q := d / 4
  let J := K * Real.exp (2 / K)
  let R := 8 * K
  let B := R * R + K * K
  let F := N * (8 * R * J * K + B * K) + K
  let t := J * Real.exp (-d * X.M)
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hda : d ≤ K⁻¹ := by
    apply inv_anti₀ hKp
    nlinarith only [hK, mul_nonneg hKp.le (sub_nonneg.mpr hK)]
  have hqa : q ≤ K⁻¹ / 2 := by dsimp [q]; linarith
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hF : 0 ≤ F := by dsimp [F, R, B]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast h.lawful.side_pos
  have hcut := cut_tail h.lawful (a := K⁻¹ / 2) (s := cutRange X.M)
    (by positivity : 0 < K⁻¹ / 2)
    (by rw [show (2 : ℝ) * (K⁻¹ / 2) = K⁻¹ by ring]; exact h.small :
      X.O.SmallOn X.g Periods.plane Periods.plane (2 * (K⁻¹ / 2)) K)
  have hsc := cut_scale X.M hM
  have hs : (X.M : ℝ) / (2000000 * K) ≤ (cutRange X.M : ℝ) / X.g.side := by
    rw [div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_left (by positivity) hl h.side).trans
      (div_le_div_of_nonneg_right hsc hl.le)
  have htail : K * Real.exp (-(K⁻¹ / 2) * ((cutRange X.M : ℝ) / X.g.side - 4)) ≤ t := by
    dsimp [t, J, d]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKp.le
    have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ K⁻¹ / 2 by positivity)
    have heq : K⁻¹ / 2 * (X.M / (2000000 * K)) =
        (4000000 * K ^ 2)⁻¹ * X.M := by field_simp; ring
    rw [heq] at he
    rw [show 2 / K = K⁻¹ / 2 * 4 by ring]
    linarith
  have hcut' := smallOn_bound_mono hcut htail
  have hcut0 : KernelLe (fun _ _ => 0) 0
      (fun e f => X.cutO.root e f - X.O.root e f) t t :=
    kernel_unweighted (d := fun e f : EdgeOf Lattice => Periods.plane.dist e.1 f.1)
      (show 0 ≤ K⁻¹ / 2 by positivity) (fun e f => plane_dist_nonneg e.1 f.1) hcut'.root
  have hprec := precision_error (g := X.g) (O := X.O) (s := cutRange X.M) (c₀ := X.S.c₀)
    (inv_nonneg.mpr hKp.le) hKp.le ht h.small hcut0
  have hroot : (√X.S.c₀ + K) * 4 ≤ R := by
    have hc : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
    dsimp [R]
    linarith
  have hroot0 : 0 ≤ (√X.S.c₀ + K) * 4 := by positivity
  have hA : KernelLe (fun _ _ => 0) 0 (X.O.gram unitStep X.S.c₀) B B :=
    kernel_bound_mono hprec.1 (by
      dsimp [B]; nlinarith [mul_le_mul hroot hroot hroot0 hR]) (by
      dsimp [B]; nlinarith [mul_le_mul hroot hroot hroot0 hR])
  have hCe := kernel_entry h.small.cov
  have hC0 : KernelLe (fun _ _ => 0) 0 X.O.cov K K :=
    kernel_unweighted (d := Periods.plane.dist) (inv_nonneg.mpr hKp.le)
      plane_dist_nonneg h.small.cov
  have hA0 (i : Lattice) : Summable (fun j => |X.O.gram unitStep X.S.c₀ i j|) ∧
      ∑' j, |X.O.gram unitStep X.S.c₀ i j| ≤ B := by
    simpa [Real.norm_eq_abs] using hA.1 i
  have hC (j : Lattice) : Summable (fun i => |X.O.cov i j|) ∧
      ∑' i, |X.O.cov i j| ≤ K := by
    simpa [Real.norm_eq_abs] using hC0.2 j
  have hAD' (i j : Lattice) :
      |X.cutO.gram unitStep X.S.c₀ i j - X.O.gram unitStep X.S.c₀ i j| ≤ 8 * R * t := by
    exact (hprec.2 i j).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hroot ht])
  have hstep : Periods.plane.step = unitStep := by
    funext i
    simp [Periods.step, Periods.plane]
  have hD' : IsWindowPrecision (X.cutO.gram unitStep X.S.c₀)
      Periods.plane.dist K⁻¹ K K⁻¹ X.range := by simpa only [hstep] using hD
  have hInv' (S : Finset Lattice) (y : S) :
      ∑ j : S, |(ObsWindow.precision (X.cutO.gram unitStep X.S.c₀) S 0)⁻¹ y j| ≤ N := by
    simpa only [hstep] using hInv S y
  have hE (x y : Lattice) := plane_window_error (show 0 ≤ (X.range : ℝ) by positivity)
    (inv_pos.mpr hKp) (inv_pos.mpr hKp) hB hKp.le
    (show 0 ≤ 8 * R * t by positivity) hD' hA0 hC (exact_normal_right h.exact)
    h.exact.cov_symm hAD' hCe hInv' x y
  have hr := range_scale X hM
  have hdr : d * X.M ≤ K⁻¹ * X.range := by
    have hmul := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hKp.le)
    refine le_trans ?_ hmul
    dsimp [d]
    rw [show K⁻¹ * ((X.M : ℝ) / 2000000) = (2000000 * K)⁻¹ * X.M by field_simp]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply inv_anti₀ (by positivity)
    nlinarith only [hK, mul_le_mul_of_nonneg_right hK hKp.le]
  have hcovEntry (x y : Lattice) :
      |X.shortO.cov x y - X.O.cov x y| ≤
        (F * Real.exp (-q * X.M)) * Real.exp (-(2 * q) * Periods.plane.dist x y) := by
    have he : |X.shortO.cov x y - X.O.cov x y| ≤
        if Periods.plane.dist x y ≤ X.range then
          N * (8 * R * t * K + B * (K * Real.exp (-K⁻¹ * X.range)))
        else K * Real.exp (-K⁻¹ * Periods.plane.dist x y) := by
      simpa only [StepData.shortO, hstep] using hE x y
    by_cases hxy : Periods.plane.dist x y ≤ X.range
    · rw [ite_eq_left hxy] at he
      have hExp : Real.exp (-K⁻¹ * X.range) ≤ Real.exp (-d * X.M) :=
        Real.exp_le_exp.mpr (by nlinarith only [hdr])
      have hbound : N * (8 * R * t * K + B * (K * Real.exp (-K⁻¹ * X.range))) ≤
          F * Real.exp (-d * X.M) := by
        dsimp [t, F]
        nlinarith only [mul_nonneg hKp.le (Real.exp_nonneg (-d * X.M)),
          mul_le_mul_of_nonneg_left hExp (mul_nonneg hN.le (mul_nonneg hB hKp.le))]
      refine he.trans (hbound.trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF
      have hrM : (X.range : ℝ) ≤ X.M := by
        exact_mod_cast Nat.div_le_self X.M (10 ^ 5)
      dsimp [q]
      nlinarith only [mul_le_mul_of_nonneg_left (hxy.trans hrM) hd.le,
        mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) X.M)]
    · rw [ite_eq_right hxy] at he
      refine he.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul
      · dsimp [F]; linarith [show 0 ≤ N * (8 * R * J * K + B * K) by positivity]
      · apply Real.exp_le_exp.mpr
        have hdist := plane_dist_nonneg x y
        have hdxy : d * X.M ≤ K⁻¹ * Periods.plane.dist x y :=
          hdr.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hxy) (inv_nonneg.mpr hKp.le))
        dsimp [q]
        nlinarith only [hdxy, mul_le_mul_of_nonneg_right hda hdist,
          mul_nonneg (inv_nonneg.mpr hKp.le) hdist]
      · positivity
      · exact hF
  have hc := plane_kernel_of_entry hq (by positivity) hcovEntry
  let T := (J + F * DriftHighPrediction.latticeExpSum q) * Real.exp (-q * X.M)
  have htT : t ≤ T := by
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hJ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hF
        (DriftHighPrediction.latticeExpSum_pos hq).le)) (Real.exp_nonneg _))
    dsimp [q]
    nlinarith only [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) X.M)]
  have hct : F * Real.exp (-q * X.M) * DriftHighPrediction.latticeExpSum q ≤ T := by
    dsimp [T]
    nlinarith only [mul_nonneg hJ (Real.exp_nonneg (-q * X.M))]
  have hsmall := smallOn_bound_mono (smallOn_rate_mono hcut' hqa) htT
  exact ⟨kernel_bound_mono hc hct hct, hsmall.pred, hsmall.avg, hsmall.root,
    hsmall.root', hsmall.isoM, hsmall.isoN⟩

end SigmaModel.LowKernelEstimates

namespace SigmaModel

open LowKernelEstimates FormalContraction in
theorem LowKernelRows.proof : LowKernelRows.Stmt := by
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, h⟩ := bounds_uniform Prediction.proof n Cl hn hCl
  refine ⟨m, max L₀ 2, P₀, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, h⟩ := h Kc hKc
  have hKp := zero_lt_one.trans_le hK
  obtain ⟨N, hN, hInv⟩ := principal_rows K⁻¹ K K⁻¹
    (inv_pos.mpr hKp) hKp (inv_pos.mpr hKp)
  let q := (4000000 * K ^ 2)⁻¹ / 4
  let J := K * Real.exp (2 / K)
  let R := 8 * K
  let B := R * R + K * K
  let F := N * (8 * R * J * K + B * K) + K
  let T := J + F * DriftHighPrediction.latticeExpSum q
  let K' := max 1 (max q⁻¹ T)
  have hq : 0 < q := by dsimp [q]; positivity
  have hK' : 1 ≤ K' := le_max_left _ _
  have hq' : K'⁻¹ ≤ q := by
    simpa using inv_anti₀ (inv_pos.mpr hq)
      ((le_max_left q⁻¹ T).trans (le_max_right 1 _))
  have hT : T ≤ K' := (le_max_right q⁻¹ T).trans (le_max_right 1 _)
  refine ⟨K', hK', ?_⟩
  intro P hP
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨max H₀ (Real.exp 2000000), ?_⟩
  intro H hH k hk X hX
  obtain ⟨hR, hD⟩ := h H ((le_max_left _ _).trans hH) k hk X hX
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by
    exact_mod_cast (show 1 ≤ L by omega)
  have hg : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hstep : H ≤ stepH n L H k := le_add_of_nonneg_right (by positivity)
  have hlog : 2000000 ≤ Real.log (stepH n L H k) := by
    rw [← Real.log_exp 2000000]
    exact Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans hH).trans hstep)
  have hM : 2000000 ≤ (X.M : ℝ) := by
    rw [hX.scaleM.1]
    exact hlog.trans ((le_self_pow₀ (by linarith : 1 ≤ Real.log (stepH n L H k))
      (by decide : 2 ≠ 0)).trans (Nat.le_ceil _))
  obtain ⟨ε, κ, C, hS, _, _⟩ := hX.kernels
  have hc₀ : X.S.c₀ ≤ 1 := by rw [hS]; exact hCl.c₀_lt.le
  have hcompare := row_comparison X hK hN hR hc₀ hM hD (hInv _ _ hD)
  simp only [StepData.shortIn, StepData.formalIn, formalInput, StepOps.fold_plane]
  apply smallOn_bound_mono (smallOn_rate_mono hcompare hq')
  change T * Real.exp (-q * X.M) ≤ K' * Real.exp (-K'⁻¹ * X.M)
  exact mul_le_mul hT (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) X.M)]))
    (Real.exp_nonneg _) (zero_le_one.trans hK')

end SigmaModel

