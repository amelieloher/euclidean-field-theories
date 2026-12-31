module

public import Phi44Eps.Statements.S16.Dependence
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Dependence.Compare
import Phi44Eps.Proofs.S16.Dependence.Forget
import Phi44Eps.Proofs.S16.Dependence.Kernel
import Phi44Eps.Proofs.S16.Dependence.Static
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.Laws.Translation
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Size.Mean
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# Lemma 16.13, averages of the kernel

Paper `paper/phi44eps.tex`, `l.obs.avg`, line 6712, proof lines 6721–6725. The target is `responseRowAverage`. Under `E_R` the mean of the row sum does not depend on the row, since the law of `h_ρ` is invariant under
translations; so it is the mean of `Γ_κ^{ρ,h_ρ}[v₀]`, which is at most `ℓ_R(κ)^α` by Lemma 16.3(iii). This mean is the average of the means under `E_{s,k'}` over `k' = h_s`, and by Lemma 16.12 the source `k'` may be
replaced by `k`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace Dependence

variable {M : ObsModel}

/-! ### The zero wave -/

private theorem sum_smooth (M : ObsModel) (ρ : ℝ) (y : TorusSite M.N) : ∑ x, M.smooth ρ x y = 1 :=
  ((Equiv.subRight y).sum_comp (halfSmoothKernel M.N ρ)).trans (Kernels.sum_torusHeatKernel M.N (ρ ^ 2 / 2))

private theorem sum_smooth' (M : ObsModel) (ρ : ℝ) (x : TorusSite M.N) : ∑ y, M.smooth ρ x y = 1 :=
  ((Equiv.subLeft x).sum_comp (halfSmoothKernel M.N ρ)).trans (Kernels.sum_torusHeatKernel M.N (ρ ^ 2 / 2))

/-- The sum of all entries does not change under the smoothing. -/
private theorem sum_rowResponse (M : ObsModel) (ρ : ℝ) (h : M.Fld) (κ : ℝ) : ∑ x, M.rowResponse ρ h κ x = ∑ x, ∑ y, M.responseMat (.ofReal ρ) h κ x y := by
  simp only [ObsModel.rowResponse, ObsModel.smoothResponse, Matrix.mul_apply]
  calc ∑ x, ∑ y, ∑ z, (∑ w, M.smooth ρ x w * M.responseMat (.ofReal ρ) h κ w z) * M.smooth ρ z y
      = ∑ x, ∑ z, ∑ w, M.smooth ρ x w * M.responseMat (.ofReal ρ) h κ w z := Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, sum_smooth', mul_one]
    _ = ∑ z, ∑ w, ∑ x, M.smooth ρ x w * M.responseMat (.ofReal ρ) h κ w z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ w, M.responseMat (.ofReal ρ) h κ w z := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by rw [← Finset.sum_mul, sum_smooth, one_mul]
    _ = _ := Finset.sum_comm

private theorem zeroWave_mul (N : ℕ) [NeZero N] (x y : TorusSite N) : zeroWave N x * zeroWave N y = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  rw [zeroWave, zeroWave, ← Real.rpow_add hN, hc]
  norm_num [Real.rpow_neg_one]

/-- `Γ_κ^{ρ,h}[v₀]` is the average of the row sums. -/
private theorem response_zeroWave (hM : M.IsAdmissible) {ρ : ℝ} {h : M.Fld} (hb : M.IsBase (.ofReal ρ) h) (κ : ℝ) :
    M.response (.ofReal ρ) h κ (zeroWave M.N) (zeroWave M.N) = (Fintype.card (TorusSite M.N) : ℝ)⁻¹ * ∑ x, M.rowResponse ρ h κ x := by
  rw [ObsForm.response_eq_responseMat hM hb, sum_rowResponse, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [← zeroWave_mul M.N x y]; ring

/-! ### Translations -/

private theorem rowResponse_translate (hM : M.IsAdmissible) {ρ : ℝ} {h : M.Fld} (hb : M.IsBase (.ofReal ρ) h) {κ : ℝ} (hκ : 0 < κ) (a x : TorusSite M.N) :
    M.rowResponse ρ (fun z => h (z + a)) κ x = M.rowResponse ρ h κ (x + a) := by
  have hΓ := (responseTranslation M hM _ h hb a).2 κ hκ
  have hK (u v : TorusSite M.N) : M.smooth ρ (u + a) (v + a) = M.smooth ρ u v := by
    change halfSmoothKernel M.N ρ (u + a - (v + a)) = halfSmoothKernel M.N ρ (u - v)
    rw [add_sub_add_right_eq_sub]
  have h1 (y : TorusSite M.N) : M.smoothResponse ρ (fun z => h (z + a)) κ x y = M.smoothResponse ρ h κ (x + a) (y + a) := by
    simp only [ObsModel.smoothResponse, Matrix.mul_apply]
    rw [← Equiv.sum_comp (Equiv.addRight a) fun z => (∑ w, M.smooth ρ (x + a) w * M.responseMat (.ofReal ρ) h κ w z) * M.smooth ρ z (y + a)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight a) fun w => M.smooth ρ (x + a) w * M.responseMat (.ofReal ρ) h κ w (Equiv.addRight a z)]
    simp only [Equiv.coe_addRight, hK, hΓ]
  simp only [ObsModel.rowResponse, h1]
  exact Equiv.sum_comp (Equiv.addRight a) fun y => M.smoothResponse ρ h κ (x + a) y

/-- **The mean of the row sum under `E_R`** (line 6723). -/
private theorem integral_rowResponse_le (hM : M.IsAdmissible) {ρ R : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ R) {κ : ℝ} (hκ : 0 < κ)
    (hi : ∀ x, Integrable (fun q => M.rowResponse ρ q κ x) (M.obsLaw ρ (.ofReal R) 0)) (x : TorusSite M.N) :
    ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal R) 0 ≤ M.length (.ofReal R) κ ^ M.α := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hb (k : M.Fld) : M.IsBase (.ofReal ρ) k := ⟨⟨ENNReal.ofReal_pos.2 hρ0, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)⟩
  have hbR : M.IsBase (.ofReal R) 0 := ObsSlopes.isBase_zero hM (ENNReal.ofReal_le_ofReal (hρ.trans hR))
  have hle := ENNReal.ofReal_le_ofReal hR
  -- the mean does not depend on the row
  have hx (y : TorusSite M.N) : ∫ q, M.rowResponse ρ q κ y ∂M.obsLaw ρ (.ofReal R) 0 = ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal R) 0 := by
    have h1 := (responseTranslation M hM _ 0 hbR (y - x)).1 ρ hρ0 hle
    have hT : Measurable fun (k : M.Fld) z => k (z + (y - x)) := by fun_prop
    have h2 := (hi x).aestronglyMeasurable
    have h3 : (fun z : TorusSite M.N => (0 : M.Fld) (z + (y - x))) = 0 := rfl
    rw [h3] at h1
    nth_rewrite 2 [← h1]
    rw [← h1] at h2
    rw [integral_map hT.aemeasurable h2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h4 := rowResponse_translate hM (hb q) hκ (y - x) x
    rw [add_sub_cancel] at h4
    exact h4.symm
  have hf := ((obsOrderFreezing M hM _ 0 ⟨hbR, ENNReal.ofReal_le_ofReal (hρ.trans hR)⟩ ρ hρ hle).1 κ hκ (zeroWave M.N)).2
  have hc : (Fintype.card (TorusSite M.N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∫ k, M.response (.ofReal ρ) k κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal R) 0 = ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal R) 0 := by
    simp only [response_zeroWave hM (hb _)]
    rw [integral_const_mul, integral_finsetSum _ fun y _ => hi y, Finset.sum_congr rfl fun y _ => hx y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]
  rw [e] at hf
  rw [ObsSlopes.length_rpow hM hbR hκ]
  exact hf

/-- The law of `h_ρ` under `E_{R,h}` is the average of its laws under `E_{s,k}` over `k = h_s` (line 5992). -/
private theorem obsLaw_average (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : IsChainBase R h) {ρ s : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : .ofReal s ≤ R) {F : M.Fld → ℝ}
    (hF : Integrable F (M.obsLaw ρ R h)) : Integrable (fun k => ∫ q, F q ∂M.obsLaw ρ (.ofReal s) k) (M.obsLaw s R h) ∧
      ∫ q, F q ∂M.obsLaw ρ R h = ∫ k, ∫ q, F q ∂M.obsLaw ρ (.ofReal s) k ∂M.obsLaw s R h := by
  have ht := observationTower M hM R h hb ρ hρ ((ENNReal.ofReal_le_ofReal hρs).trans hsR)
  obtain ⟨hm, he⟩ := ht.2.2.2.1 s hρs hsR
  let κ : Kernel M.Fld (M.Fld × M.Fld) := ⟨fun k => M.pairLaw ρ (.ofReal s) k, hm⟩
  have hκ (k : M.Fld) : (κ.map Prod.snd) k = M.obsLaw ρ (.ofReal s) k := by
    rw [Kernel.map_apply _ measurable_snd]
    rfl
  have e : M.obsLaw ρ R h = κ.map Prod.snd ∘ₘ M.obsLaw s R h := by
    refine (congrArg (Measure.map Prod.snd) he).trans ?_
    exact Measure.map_comp (M.obsLaw s R h) κ measurable_snd
  simp only [← hκ]
  rw [e] at hF ⊢
  exact ⟨ObsResponse.integrable_mean hF, (ObsResponse.integral_mean hF).symm⟩

/-! ### The change of the source -/

/-- `ς(k - k')^{1/6} ≤ ς(k)^{1/6} + ς(k')^{1/6}`. -/
private theorem size_sub_rpow_le {s : ℝ} (hs : 0 < s) (x : TorusSite M.N) (k k' : M.Fld) :
    M.size s x (k - k') ^ (1 / 6 : ℝ) ≤ M.size s x k ^ (1 / 6 : ℝ) + M.size s x k' ^ (1 / 6 : ℝ) := by
  have h1 (q : M.Fld) : 1 ≤ M.size s x q := one_le_obsSize hs.le x q
  have h2 : M.size s x (k - k') ≤ M.size s x k + M.size s x k' := by
    have h3 : M.size s x (k - k') ≤ 1 + ((M.size s x k - 1) + (M.size s x k' - 1)) := by
      refine NaturalSize.obsSize_le hs fun z => ?_
      have hw := one_pos.trans_le (NaturalSize.weight_one_le hs (z - x))
      have h4 (f : M.Fld) : s ^ ((3 + alphaExp M.ε) / 2) * |f z| ≤ (M.size s x f - 1) * √(Real.log (Real.exp 1 + torusNorm (z - x) / s)) := by
        rw [← div_le_iff₀ hw, ObsModel.size, obsSize, add_sub_cancel_left]
        exact le_ciSup (f := fun z : TorusSite M.N => s ^ ((3 + alphaExp M.ε) / 2) * |f z| / √(Real.log (Real.exp 1 + torusNorm (z - x) / s))) (Set.finite_range _).bddAbove z
      have h5 := mul_le_mul_of_nonneg_left (abs_sub (k z) (k' z)) (Real.rpow_nonneg hs.le ((3 + alphaExp M.ε) / 2))
      rw [Pi.sub_apply]
      linarith [h4 k, h4 k']
    linarith
  exact (Real.rpow_le_rpow (by linarith [h1 (k - k')]) h2 (by norm_num)).trans
    (Real.rpow_add_le_add_rpow (by linarith [h1 k]) (by linarith [h1 k']) (by norm_num) (by norm_num))

/-- Lemma 16.2(i) together with the sign of its constants. -/
private theorem momentsWithPos : ForObsSettingsMoments fun _ C M _ Rmax => (∀ m, 0 < C m) ∧
    ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ (x : TorusSite M.N) (m : ℝ), 0 ≤ m →
      Integrable (fun k => M.size s x k ^ m) (M.obsLaw s R h) ∧
      ∫ k, M.size s x k ^ m ∂M.obsLaw s R h ≤ C m * (1 + (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h) ^ m := fun K => by
  filter_upwards [obsNaturalSizeMoments K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
  refine ⟨C, hC, g₀, hg₀, ?_⟩
  filter_upwards [H] with Rs ⟨ε₀, hε₀, H⟩
  exact ⟨ε₀, hε₀, fun M gb Rm h1 h2 => ⟨hC, H M gb Rm h1 h2⟩⟩

end Dependence

open Dependence in
/-- **Lemma 16.13, Averages of the kernel** (`Phi44Eps.ResponseRowAverage.Stmt`, line 6712). -/
theorem responseRowAverage : Phi44Eps.ResponseRowAverage.Stmt := by
  have hmom : ForObsSettings fun _ C M _ Rmax => M.IsAdmissible → ∀ s R : ℝ, 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → ∀ x : TorusSite M.N,
      Integrable (fun k => M.size s x k ^ (1 / 6 : ℝ)) (M.obsLaw s (.ofReal R) 0) ∧ ∫ k, M.size s x k ^ (1 / 6 : ℝ) ∂M.obsLaw s (.ofReal R) 0 ≤ C * 2 ^ (1 / 6 : ℝ) := by
    refine forObsSettings_of_moments (1 / 6) (momentsWithPos) fun c₁ C M gbar Rmax H hM s R hs hsR hR x => ?_
    have h0 := hM.s₀_pos
    have hs0 : 0 < s := by linarith
    have hR0 : 0 < R := by linarith
    have hb : M.IsSizedBase Rmax (.ofReal R) 0 := ⟨⟨ObsSlopes.isBase_zero hM (ENNReal.ofReal_le_ofReal (hs.trans hsR)), ENNReal.ofReal_le_ofReal (hs.trans hsR)⟩, Or.inl (ENNReal.ofReal_le_ofReal hR)⟩
    obtain ⟨h1, h2⟩ := H.2 (.ofReal R) 0 hb s (by linarith) (ENNReal.ofReal_le_ofReal hsR) (hsR.trans hR) x (1 / 6) (by norm_num)
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (H.1 _).le)⟩
    · rw [ENNReal.toReal_ofReal hR0.le]
      exact add_nonneg zero_le_one (mul_nonneg (by positivity) (zero_le_one.trans (one_le_obsSize hR0.le x 0)))
    · rw [ENNReal.toReal_ofReal hR0.le]
      have h3 : M.size R x 0 = 1 := by simp [ObsModel.size, obsSize]
      have h4 : (s / R) ^ ((3 - M.α) / 2) ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ((div_le_one hR0).2 hsR) ?_
        rw [ObsModel.α, alphaExp]
        linarith [hM.ε_le]
      rw [h3, mul_one]
      linarith
  have hboth : ForObsSettings fun c₁ C M _ Rmax => ∀ ρ s R : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ R → R ≤ Rmax → M.IsAdmissible → ∀ κ : ℝ, 0 < κ → ∀ x : TorusSite M.N,
      (∀ (t : ℝ) (k : M.Fld), ρ ≤ t → t ≤ Rmax → Integrable (fun q => M.rowResponse ρ q κ x) (M.obsLaw ρ (.ofReal t) k)) ∧
      ∀ k k' : M.Fld, ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k ≤ ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k' +
        C * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) ^ (1 / 6 : ℝ) := by
    refine MobilityBounds.forObsSettings_of responseDependenceForgetKernel responseDependenceForgetKernel fun c₁ C _ hc _ hC _ => ⟨C, hC, ?_⟩
    intro M _ Rmax _ hs2 _ H _ ρ s R hρ hρs hsR hR hM κ hκ x
    have hρ0 : 0 < ρ := by linarith
    refine ⟨fun t k h1 h2 => integrable_finsetSum _ fun y _ => (H ρ t hρ h1 h2 κ hκ).1 k x y, fun k k' => ?_⟩
    obtain ⟨a1, a2⟩ := H ρ s hρ hρs (hsR.trans hR) κ hκ
    have a3 := a2 k k' x
    simp only [ObsModel.rowResponse]
    rw [integral_finsetSum _ fun y _ => a1 k x y, integral_finsetSum _ fun y _ => a1 k' x y, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun y _ => ?_).trans a3
    refine (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ?_)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (decayWeight_pos _ _ _) (decayWeight_le_one hc.le hρ0.le _) (by norm_num)
  refine MobilityBounds.forObsSettings_of hmom hboth fun c₁ B C _ _ hB hC => ?_
  refine ⟨C * (1 + B * 2 ^ (1 / 6 : ℝ)), by positivity, fun M _ Rmax hM hs2 _ hm hf ρ s R hρ hρs hsR hR κ hκ k x => ?_⟩
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨i1, hsub⟩ := hf ρ s R hρ hρs hsR hR hM κ hκ x
  obtain ⟨m1, m2⟩ := hm hM s R (hρ.trans hρs) hsR hR x
  refine ⟨i1 s k hρs (hsR.trans hR), ?_⟩
  set r := (ρ / s) ^ ((3 - M.α) / 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have hς (q : M.Fld) : 1 ≤ M.size s x q := one_le_obsSize hs0.le x q
  have hbR : IsChainBase (ENNReal.ofReal R) (0 : M.Fld) := (ObsSlopes.isBase_zero hM (ENNReal.ofReal_le_ofReal (hρ.trans (hρs.trans hsR)))).chain
  have hP : IsProbabilityMeasure (M.obsLaw s (.ofReal R) 0) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 s _ 0
  have hall (y : TorusSite M.N) : Integrable (fun q => M.rowResponse ρ q κ y) (M.obsLaw ρ (.ofReal R) 0) := (hf ρ s R hρ hρs hsR hR hM κ hκ y).1 R 0 (hρs.trans hsR) hR
  -- the mean under `E_R` is the average over the source `h_s`
  obtain ⟨t1, t2⟩ := obsLaw_average hM hbR hρ0 hρs (ENNReal.ofReal_le_ofReal hsR) (hall x)
  have hle := integral_rowResponse_le hM hρ (hρs.trans hsR) hκ hall x
  rw [t2] at hle
  -- the bound for every source
  set J := ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k with hJ
  have hpt (k' : M.Fld) : J ≤ ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k' + C * ρ ^ M.α * r ^ (1 / 6 : ℝ) * (M.size s x k ^ (1 / 6 : ℝ) + M.size s x k' ^ (1 / 6 : ℝ)) := by
    refine (hsub k k').trans (add_le_add le_rfl ?_)
    rw [Real.mul_rpow hr0 (zero_le_one.trans (hς _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (size_sub_rpow_le hs0 x k k') (by positivity)
  have i2 : Integrable (fun k' => C * ρ ^ M.α * r ^ (1 / 6 : ℝ) * (M.size s x k ^ (1 / 6 : ℝ) + M.size s x k' ^ (1 / 6 : ℝ))) (M.obsLaw s (.ofReal R) 0) := ((integrable_const _).add m1).const_mul _
  have h1 := integral_mono (integrable_const J) (t1.add i2) hpt
  rw [integral_const, probReal_univ, one_smul] at h1
  have h2 : ∫ k', ((fun k' => ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k') + fun k' => C * ρ ^ M.α * r ^ (1 / 6 : ℝ) * (M.size s x k ^ (1 / 6 : ℝ) + M.size s x k' ^ (1 / 6 : ℝ))) k'
      ∂M.obsLaw s (.ofReal R) 0 = ∫ k', ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k' ∂M.obsLaw s (.ofReal R) 0 +
        C * ρ ^ M.α * r ^ (1 / 6 : ℝ) * (M.size s x k ^ (1 / 6 : ℝ) + ∫ k', M.size s x k' ^ (1 / 6 : ℝ) ∂M.obsLaw s (.ofReal R) 0) := by
    rw [integral_add' t1 i2, integral_const_mul, integral_add (integrable_const _) m1, integral_const, probReal_univ, one_smul]
  rw [h2] at h1
  refine h1.trans (add_le_add hle ?_)
  have h3 : 1 ≤ M.size s x k ^ (1 / 6 : ℝ) := Real.one_le_rpow (hς k) (by norm_num)
  have h4 : M.size s x k ^ (1 / 6 : ℝ) + ∫ k', M.size s x k' ^ (1 / 6 : ℝ) ∂M.obsLaw s (.ofReal R) 0 ≤ (1 + B * 2 ^ (1 / 6 : ℝ)) * M.size s x k ^ (1 / 6 : ℝ) := by
    have h5 : B * 2 ^ (1 / 6 : ℝ) ≤ B * 2 ^ (1 / 6 : ℝ) * M.size s x k ^ (1 / 6 : ℝ) := le_mul_of_one_le_right (by positivity) h3
    linarith
  rw [Real.mul_rpow hr0 (zero_le_one.trans (hς k))]
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

end Phi44Eps.Proofs
