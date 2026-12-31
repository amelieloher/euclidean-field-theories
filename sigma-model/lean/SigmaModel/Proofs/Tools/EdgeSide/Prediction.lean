module

public import SigmaModel.Proofs.Tools.EdgeSide.SymbolDifference
public import SigmaModel.Proofs.Obs.EdgeMap.Metric

/-! Fourier inversion of the fixed-side prediction comparison, L6790–L6802. -/

public section

open scoped Matrix

namespace SigmaModel.Tools.EdgeSide

open FreeStep ObsPrediction ObsFold ObsEdgeMap DriftSchur

private theorem pred_diff_coeff {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ₁ κ₂ : Lattice → ℝ} {D : Finset Lattice} {C₁ C₂ : Lattice → Lattice → ℝ}
    (H₁ : AliasSetup A F g κ₁ D) (H₂ : AliasSetup A F g κ₂ D)
    (h₁ : g.IsCovariance κ₁ C₁) (h₂ : g.IsCovariance κ₂ C₂)
    (x : Lattice) {f : (Fin 2 → ℂ) → ℂ}
    (hf : Set.EqOn f (fun p => predSymbol g κ₁ D [] x p-predSymbol g κ₂ D [] x p)
      (momentumBox (7/2) (coarseRate A))) :
    Bg.planeCoeff (fun p => f (realMomentum p)) =
      fun Y => ((g.pred C₁ x Y - g.pred C₂ x Y : ℝ) : ℂ) := by
  let k Y := g.pred C₁ x Y - g.pred C₂ x Y
  obtain ⟨a₁,ha₁,hs₁⟩ := pred_initial_summable H₁.grid h₁
  obtain ⟨a₂,ha₂,hs₂⟩ := pred_initial_summable H₂.grid h₂
  let a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  have hw (Y : Lattice) : 0 ≤ latticeSize Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum {C : Lattice → Lattice → ℝ} {b : ℝ} (hb : a ≤ b)
      (hs : Summable (fun Y => Real.exp (b*latticeSize Y)*|g.pred C x Y|)) :
      Summable (fun Y => Real.exp (a*latticeSize Y)*|g.pred C x Y|) :=
    hs.of_nonneg_of_le (fun _ => by positivity) fun Y =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hb (hw Y))) (abs_nonneg _)
  have hsum₁ := hsum (min_le_left a₁ a₂) (hs₁ [] x)
  have hsum₂ := hsum (min_le_right a₁ a₂) (hs₂ [] x)
  have hs : Summable (fun Y => Real.exp (a*latticeSize Y)*‖(k Y : ℂ)‖) := by
    refine (hsum₁.add hsum₂).of_nonneg_of_le (fun _ => by positivity) fun Y => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
  obtain ⟨_,_,hcf⟩ := Bg.KernelSymbol.proof a _ ha (fun Y => (k Y : ℂ)) hs le_rfl
  change Bg.planeCoeff (fun p => waveSymbol k (realMomentum p)) = _ at hcf
  change Bg.planeCoeff (fun p => f (realMomentum p)) = fun Y => (k Y : ℂ)
  rw [← hcf]
  funext Y
  unfold Bg.planeCoeff
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro p hp
  have hp' (i : Fin 2) : |2*Real.pi*p i| ≤ Real.pi := by
    have h : |p i| ≤ 1/2 := abs_le.mpr ⟨by linarith [hp.1 i],hp.2 i⟩
    rw [abs_mul,abs_of_pos Real.two_pi_pos]
    linarith only [mul_le_mul_of_nonneg_left h Real.two_pi_pos.le]
  let q : Fin 2 → ℝ := fun i => 2*Real.pi*p i
  have hpi : Real.pi < 7/2 := by linarith [Real.pi_lt_d2]
  have hq : realMomentum q ∈ momentumBox (7/2) (coarseRate A) :=
    ⟨fun i => by simpa [q] using (hp' i).trans_lt hpi,
      fun i => by simpa using coarseRate_pos A⟩
  have hs' (C : Lattice → Lattice → ℝ) (h : Summable (fun Y =>
      Real.exp (a*latticeSize Y)*|g.pred C x Y|)) :
      Summable (fun Y => (g.pred C x Y : ℂ)*Bg.latticeWave (realMomentum q) Y) := by
    apply Summable.of_norm
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_real_norm,mul_one]
    exact h.of_nonneg_of_le (fun _ => abs_nonneg _) fun Y =>
      le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha.le (hw Y)))
  change f (realMomentum q)*_ = waveSymbol k (realMomentum q)*_
  rw [hf hq]
  change (predSymbol g κ₁ D [] x (realMomentum q)-predSymbol g κ₂ D [] x
    (realMomentum q))*_ = _
  rw [← predSymbol_real H₁ h₁ [] x q hq, ← predSymbol_real H₂ h₂ [] x q hq]
  congr 1
  simp only [waveSymbol,k,latticeDiff,Complex.ofReal_sub,sub_mul]
  exact ((hs' C₁ hsum₁).tsum_sub (hs' C₂ hsum₂)).symm

/-- Fixed-side prediction comparison at a rate independent of the side. -/
theorem prediction_diff (A : ℕ → ℝ) (F : FormClass) :
    ∃ a : ℝ, 0 < a ∧ ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ M : ℝ, 0 < M ∧
      ∀ (g : StepGrid) (κ₁ κ₂ : Lattice → ℝ) (C₁ C₂ : Lattice → Lattice → ℝ) (t : ℝ),
        g.IsRegular A → g.side = ℓ → IsForm F κ₁ → IsForm F κ₂ →
        g.IsCovariance κ₁ C₁ → g.IsCovariance κ₂ C₂ →
        FormDistLe κ₁ κ₂ F.rate t → ∀ x Y,
        |g.pred C₁ x Y-g.pred C₂ x Y| ≤ M*t*Real.exp (-a*(g.centreDist x Y/g.side)) := by
  let a := coarseRate A / 2
  have ha : 0 < a := half_pos (coarseRate_pos A)
  have ha' : a < coarseRate A := by dsimp [a]; linarith [coarseRate_pos A]
  obtain ⟨N₁,hN₁⟩ := principal_approximation F
  obtain ⟨N₂,hN₂⟩ := nonprincipal_alias_bound F
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt (1/F.rate)
  let ℓ₀ := max (max N₁ N₂) N₃
  refine ⟨a,ha,ℓ₀,?_⟩
  intro ℓ hℓ
  obtain ⟨M,hM,hbound⟩ := predSymbol_difference_bound A F ℓ
  obtain ⟨_,_,hdec⟩ := Bg.StripCoefficientDecay.proof (coarseRate A) a ha.le ha'
  refine ⟨M*Real.exp a,by positivity,?_⟩
  intro g κ₁ κ₂ C₁ C₂ t hg hside hκ₁ hκ₂ hC₁ hC₂ hd x Y
  have ht : 0 ≤ t := by simpa using hd ∅
  have hlarge : ℓ₀ ≤ g.side := hside ▸ hℓ
  have h1 := (le_max_left N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hlarge)
  have h2 := (le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hlarge)
  have hs : 1/F.rate ≤ (g.side : ℝ) :=
    hN₃.le.trans (by exact_mod_cast (le_max_right (max N₁ N₂) N₃).trans hlarge)
  obtain ⟨D,hD,h0⟩ := digits_containing_zero g.matᵀ
    (by rw [Matrix.det_transpose]; exact grid_det_ne hg.lawful)
  have setup (κ : Lattice → ℝ) (hκ : IsForm F κ) : AliasSetup A F g κ D :=
    ⟨hg,hκ,hD,h0,hs,hN₂ g hg.lawful h2 κ hκ D hD h0,hN₁ g hg.lawful h1 κ hκ⟩
  let H₁ := setup κ₁ hκ₁
  let H₂ := setup κ₂ hκ₂
  let Z := g.index x
  let z := x-g.mat *ᵥ Z
  let W := Y-Z
  have hz : z ∈ g.block := ObsEnergy.offset_mem hg.lawful x
  obtain ⟨f,hf,he⟩ := strip_of_box (by linarith [Real.pi_lt_d2] : Real.pi < 7/2)
    ((predSymbol_differentiable H₁ [] z).sub (predSymbol_differentiable H₂ [] z))
    (hbound H₁ H₂ hside t hd z hz)
    (fun p n hp hp' => by
      change predSymbol g κ₁ D [] z (p+periodShift n) -
        predSymbol g κ₂ D [] z (p+periodShift n) =
        predSymbol g κ₁ D [] z p - predSymbol g κ₂ D [] z p
      rw [predSymbol_periodic_overlap H₁ [] z p n hp hp',
        predSymbol_periodic_overlap H₂ [] z p n hp hp'])
  have hcf := pred_diff_coeff H₁ H₂ hC₁ hC₂ z he
  have hpoint := (hdec (M*t) (by positivity) f hf).1 W a ha.le ha'
  rw [hcf,Complex.norm_real,Real.norm_eq_abs] at hpoint
  change |g.pred C₁ z W-g.pred C₂ z W| ≤ M*t*Real.exp (-a*latticeSize W) at hpoint
  have hdist : g.centreDist z W/g.side ≤ 1+latticeSize W := by
    have hi := (ObsGrid.mem_block_iff_index hg.lawful z).mp hz
    have h := (IndexSpread.proof g hg.lawful z z).2.1
    rw [hi] at h
    have hL : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
    have h' : g.centreDist z 0/g.side ≤ 1 := (div_le_one hL).mpr (by simpa using h)
    have h'' := coarse_triangle hg.lawful z 0 W
    rw [zero_sub,ObsTorus.euclNorm_neg] at h''
    linarith only [h',h'',euclNorm_le_latticeSize W]
  have hx : z+g.mat *ᵥ Z = x := sub_add_cancel _ _
  have hY : W+Z = Y := sub_add_cancel _ _
  rw [← hx,← hY, LiftFlat.centreDist_shift,
    prediction_translate hg.lawful (precision_abs hg hκ₁) hC₁,
    prediction_translate hg.lawful (precision_abs hg hκ₂) hC₂]
  refine hpoint.trans ?_
  rw [show M*Real.exp a*t*Real.exp (-a*(g.centreDist z W/g.side)) =
    M*t*Real.exp (a-a*(g.centreDist z W/g.side)) by
      rw [show a-a*(g.centreDist z W/g.side) = a+(-a*(g.centreDist z W/g.side)) by ring,
        Real.exp_add]
      ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hdist ha.le])) (by positivity)

end SigmaModel.Tools.EdgeSide
