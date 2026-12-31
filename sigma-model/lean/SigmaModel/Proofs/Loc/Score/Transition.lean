module

public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Fold.BlockSupport
public import SigmaModel.Proofs.Obs.Law.Normaliser
public import SigmaModel.Proofs.Obs.Law.BlockKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The score of the mean branch of an observation, L3054–L3064 of `LocChordScore`. -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.LocScore

open Bg ObsEnergy

private noncomputable def normalizeVector {n : ℕ} (v : Amb n) : Amb n :=
  ‖v‖⁻¹ • v

private theorem hasDerivAt_normalize {n : ℕ} {m : ℝ → Amb n} {v : Amb n}
    (hm : HasDerivAt m v 0) (hr : 0 < ‖m 0‖) :
    HasDerivAt (fun t => normalizeVector (m t))
      (‖m 0‖⁻¹ • (v - inner ℝ (normalizeVector (m 0)) v • normalizeVector (m 0))) 0 := by
  have hsq : 0 < ‖m 0‖ ^ 2 := by positivity
  have hnorm : HasDerivAt (fun t => ‖m t‖) (inner ℝ (m 0) v / ‖m 0‖) 0 := by
    have hs := hm.norm_sq.sqrt hsq.ne'
    simp only [Real.sqrt_sq (norm_nonneg _)] at hs
    convert hs using 1
    field_simp
  have h := (hnorm.inv hr.ne').smul hm
  refine h.congr_deriv ?_
  unfold normalizeVector
  simp only [real_inner_smul_left, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  field_simp [hr.ne']

private theorem hasDerivAt_meanCost {n : ℕ} (b : ℝ) (V : Sph n)
    {m : ℝ → Amb n} {v : Amb n} (hm : HasDerivAt m v 0) (hr : 0 < ‖m 0‖) :
    HasDerivAt (fun t => b / 2 * ‖(V : Amb n) - normalizeVector (m t)‖ ^ 2)
      (b * ‖m 0‖⁻¹ *
        (inner ℝ (normalizeVector (m 0) - (V : Amb n)) v -
          inner ℝ (normalizeVector (m 0)) v *
            inner ℝ (normalizeVector (m 0) - (V : Amb n)) (normalizeVector (m 0)))) 0 := by
  have h := (((hasDerivAt_normalize hm hr).const_sub (V : Amb n)).norm_sq).const_mul (b / 2)
  convert h using 1
  rw [inner_neg_right, ← inner_neg_left, neg_sub, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right]
  ring

theorem blockMean_hasDerivAt {X : TorusChain} {n : ℕ} {i : ℕ} {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (hT : (X.per i).IsCoarse g (X.per (i + 1)))
    (j : X.Grp i) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) (q : Config (X.Grp i) n)
    (Y : X.Grp (i + 1)) :
    let T := X.per i
    let U := X.per (i + 1)
    HasDerivAt
      (fun t => g.mean (fun k => (siteCurve j R q t (T.siteOf g U Y k) : Amb n)))
      (foldKernel U.lift T.proj g.avg Y j • R (q j)) 0 := by
  classical
  intro T U
  let e := blockSiteEquiv hg.lawful hT
  have hh := HasDerivAt.fun_sum (u := g.block) fun k _ =>
    (hasDerivAt_siteCurve j hR q (T.siteOf g U Y k)).const_smul (g.weight k)
  unfold StepGrid.mean
  convert hh using 1
  have h : ∃ k : g.block, T.siteOf g U (T.blockOf g U j) k = j := by
    obtain ⟨⟨Z, k⟩, hj⟩ := e.surjective j
    rw [show e (Z, k) = T.siteOf g U Z k from blockSiteEquiv_apply hg.lawful hT _] at hj
    have hZ : Z = T.blockOf g U j := by
      have hp : T.proj (T.lift j - (g.mat *ᵥ U.lift Z + k.val)) = 0 := by
        rw [map_sub, T.proj_lift, ← Periods.siteOf, hj, sub_self]
      obtain ⟨w, hw, hzw⟩ := (hT _).mp hp
      have he : T.lift j = k.val + g.mat *ᵥ (U.lift Z + w) := by
        rw [Matrix.mulVec_add, ← hzw]
        abel
      rw [Periods.blockOf, he, hg.lawful.index_add,
        (ObsFold.mem_block hg.lawful k).mp k.property, zero_add, map_add, U.proj_lift, hw, add_zero]
    exact ⟨k, hZ ▸ hj⟩
  obtain ⟨k₀, hk₀⟩ := h
  have hUnique (k : g.block) (hk : T.siteOf g U Y k = j) :
      (Y, k) = (T.blockOf g U j, k₀) := by
    apply e.injective
    change blockSiteEquiv hg.lawful hT (Y, k) =
      blockSiteEquiv hg.lawful hT (T.blockOf g U j, k₀)
    rw [blockSiteEquiv_apply, blockSiteEquiv_apply]
    exact hk.trans hk₀.symm
  have hAvg := avg_at_site hg.lawful hT Y (T.blockOf g U j) k₀
  rw [blockSiteEquiv_apply, hk₀] at hAvg
  by_cases hY : T.blockOf g U j = Y
  · rw [hAvg, ite_eq_left hY]
    subst Y
    symm
    rw [Finset.sum_eq_single_of_mem k₀.val k₀.property]
    · rw [ite_eq_left hk₀]
    · intro k hk hne
      have hn : T.siteOf g U (T.blockOf g U j) k ≠ j := fun h => hne
        (congrArg (fun p : X.Grp (i + 1) × g.block => p.2.val) (hUnique ⟨k, hk⟩ h))
      rw [ite_eq_right hn, smul_zero]
  · rw [hAvg, ite_eq_right hY, zero_smul]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hn : T.siteOf g U Y k ≠ j := fun h => hY
      (congrArg Prod.fst (hUnique ⟨k, hk⟩ h)).symm
    rw [ite_eq_right hn, smul_zero]

private theorem blockOf_site {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} (hg : g.IsLawful) (hT : T.IsCoarse g U)
    (Y : H) {k : Lattice} (hk : k ∈ g.block) :
    T.blockOf g U (T.siteOf g U Y k) = Y := by
  let j := T.siteOf g U Y k
  have hp : T.proj (T.lift j - (g.mat *ᵥ U.lift Y + k)) = 0 := by
    rw [map_sub, T.proj_lift, ← Periods.siteOf, sub_self]
  obtain ⟨w, hw, hzw⟩ := (hT _).mp hp
  have he : T.lift j = k + g.mat *ᵥ (U.lift Y + w) := by
    rw [Matrix.mulVec_add, ← hzw]
    abel
  change U.proj (g.index (T.lift j)) = Y
  rw [he, hg.index_add, (ObsFold.mem_block hg k).mp hk, zero_add, map_add,
    U.proj_lift, hw, add_zero]

private theorem blockKernel_congr {n : ℕ} (g : StepGrid) (b : ℝ)
    {q q' : Lattice → Amb n} (hq : ∀ k ∈ g.block, q k = q' k) (v : Amb n) :
    g.blockKernel b q v = g.blockKernel b q' v := by
  have h : g.mean q = g.mean q' := Finset.sum_congr rfl fun k hk => by rw [hq k hk]
  unfold StepGrid.blockKernel
  dsimp only
  rw [h]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [hq k hk]

private theorem mean_normNormalized {n : ℕ} (m : Amb n) (hm : 0 < ‖m‖) :
    normalizeVector m ∈ Metric.sphere (0 : Amb n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, normalizeVector, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne']

private theorem meanBranchCost {n : ℕ} (g : StepGrid) (b : ℝ) (q : Lattice → Amb n)
    (V e₀ : Sph n) (hm : 3 / 4 ≤ ‖g.mean q‖)
    (hConst : ∀ e : Sph n,
      (∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n) =
      ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e₀‖ ^ 2 / 2) ∂sphUnif n)
    (hPos : 0 < ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e₀‖ ^ 2 / 2) ∂sphUnif n) :
    -Real.log (g.blockKernel b q V) =
      b / 2 * ‖(V : Amb n) - normalizeVector (g.mean q)‖ ^ 2 +
        Real.log (∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e₀‖ ^ 2 / 2) ∂sphUnif n) := by
  let e : Sph n := ⟨normalizeVector (g.mean q), mean_normNormalized _ (by linarith)⟩
  have hsel : selector ‖g.mean q‖ = 1 := by
    rw [selector, ite_eq_right (by linarith), ite_eq_left hm]
  unfold StepGrid.blockKernel
  simp only [hsel, one_mul, sub_self, zero_mul, add_zero]
  change -Real.log (Real.exp (-b * ‖(V : Amb n) - e‖ ^ 2 / 2) /
    (∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n)) = _
  rw [hConst e, Real.log_div (Real.exp_pos _).ne' hPos.ne', Real.log_exp]
  change -(-b * ‖(V : Amb n) - (e : Amb n)‖ ^ 2 / 2 - _) =
    b / 2 * ‖(V : Amb n) - (e : Amb n)‖ ^ 2 + _
  ring

theorem transitionCost_hasDerivAt {X : TorusChain} {n : ℕ} (hn : 2 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ) {A : ℕ → ℝ}
    (hg : (g i).IsRegular A) (hT : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    (hb : 1 ≤ b i) (j : X.Grp i) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hm : 3 / 4 < ‖(g i).mean (fun k =>
      (q ((X.per i).siteOf (g i) (X.per (i + 1))
        ((X.per i).blockOf (g i) (X.per (i + 1)) j) k) : Amb n))‖) :
    let T := X.per i
    let U := X.per (i + 1)
    let Y := T.blockOf (g i) U j
    let m := (g i).mean (fun k => (q (T.siteOf (g i) U Y k) : Amb n))
    let u := normalizeVector m
    let v := foldKernel U.lift T.proj (g i).avg Y j • R (q j)
    HasDerivAt (fun t => -Real.log (X.locTransition g b i (siteCurve j R q t) V))
      (b i * ‖m‖⁻¹ *
        (inner ℝ (u - (V Y : Amb n)) v - inner ℝ u v * inner ℝ (u - (V Y : Amb n)) u)) 0 := by
  classical
  intro T U Y m u v
  let M (t : ℝ) := (g i).mean (fun k =>
    (siteCurve j R q t (T.siteOf (g i) U Y k) : Amb n))
  have hm0 : M 0 = m := by simp only [M, m, siteCurve_zero j hR]
  have hM := blockMean_hasDerivAt hg hT j R hR q Y
  change HasDerivAt M v 0 at hM
  have hnorm : ContinuousAt (fun t => ‖M t‖) 0 := hM.continuousAt.norm
  have hnear : ∀ᶠ t in nhds (0 : ℝ), 3 / 4 ≤ ‖M t‖ := by
    have hh : 3 / 4 < ‖M 0‖ := hm0.symm ▸ hm
    exact (hnorm.eventually (lt_mem_nhds hh)).mono fun _ ht => ht.le
  let J (Z : X.Grp (i + 1)) (t : ℝ) :=
    (g i).blockKernel (b i)
      (fun k => (siteCurve j R q t (T.siteOf (g i) U Z k) : Amb n)) (V Z)
  have hJ (Z : X.Grp (i + 1)) (hZ : Z ≠ Y) (t : ℝ) : J Z t = J Z 0 := by
    apply blockKernel_congr
    intro k hk
    have hne : T.siteOf (g i) U Z k ≠ j := by
      intro he
      have hh := blockOf_site T U hg.lawful hT Z hk
      rw [he] at hh
      exact hZ hh.symm
    rw [siteCurve_apply j hR, ite_eq_right hne, siteCurve_zero j hR]
  have hPosBlock (Z : X.Grp (i + 1)) (t : ℝ) : 0 < J Z t :=
    ((BlockKernel.proof n (g i) A (b i) hn hg (zero_lt_one.trans_le hb)).2
      (fun k => siteCurve j R q t (T.siteOf (g i) U Z k))).1 (V Z)
  obtain ⟨C₁, _, hC, _, hc⟩ := Normaliser.proof n hn
  let c := ∫ v : Sph n, Real.exp (-(b i) * ‖(v : Amb n) - V Y‖ ^ 2 / 2) ∂sphUnif n
  have hPos : 0 < c := (by
    dsimp [c]; exact (hc (b i) (V Y) hb).1 |> lt_of_lt_of_le (by positivity))
  let J₀ := Real.log c - ∑ Z ∈ Finset.univ.erase Y, Real.log (J Z 0)
  have hd := (hasDerivAt_meanCost (b i) (V Y) hM (by rw [hm0]; linarith)).add_const J₀
  rw [hm0] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with t ht
  change -Real.log (∏ Z, J Z t) =
    b i / 2 * ‖(V Y : Amb n) - normalizeVector (M t)‖ ^ 2 + J₀
  rw [Real.log_prod (fun Z _ => (hPosBlock Z t).ne'),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ Y)]
  have hrest : ∑ Z ∈ Finset.univ.erase Y, Real.log (J Z t) =
      ∑ Z ∈ Finset.univ.erase Y, Real.log (J Z 0) :=
    Finset.sum_congr rfl fun Z hZ => congrArg Real.log (hJ Z (Finset.mem_erase.mp hZ).1 t)
  rw [hrest, neg_add]
  have htree := meanBranchCost (g i) (b i)
    (fun k => (siteCurve j R q t (T.siteOf (g i) U Y k) : Amb n))
    (V Y) (V Y) ht (fun e => (hc (b i) (V Y) hb).2.2 e) hPos
  change -Real.log (J Y t) = _ at htree
  rw [htree]
  dsimp only [J₀, c, M]
  ring

private theorem chartTangent_norm {n : ℕ} (b : ℝ) (e : Sph n) (v : Amb n) :
    ‖chartCoord b e v‖ ≤ Real.sqrt b * ‖v - (e : Amb n)‖ := by
  have hn : spinProj e (v - (e : Amb n)) = spinProj e v := by
    simp only [spinProj, inner_sub_right, spinInner, sub_smul, one_smul]
    abel
  simp only [chartCoord, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hn]
  exact mul_le_mul_of_nonneg_left (spinProj_norm e _) (Real.sqrt_nonneg _)

private theorem sq_dist_spin {n : ℕ} (e q : Sph n) :
    ‖(q : Amb n) - (e : Amb n)‖ ^ 2 = 2 * (1 - inner ℝ (e : Amb n) q) := by
  rw [norm_sub_sq_real, spinNorm, spinNorm, real_inner_comm]
  ring

/-- The mean-branch score error at a common input and output strength. -/
theorem meanCost_chart_error {n : ℕ} {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 4) (e q V : Sph n) (m : Amb n) (d : Amb n)
    (hd : inner ℝ (e : Amb n) d = 0) (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) q)
    (hq : ‖(q : Amb n) - e‖ ≤ 2 * ε) (hV : ‖(V : Amb n) - e‖ ≤ 2 * ε)
    (hm : ‖m - (e : Amb n)‖ ≤ 2 * ε) (hmr : 0 ≤ 1 - ‖m‖)
    (hmr' : 1 - ‖m‖ ≤ ε ^ 2) :
    let u := normalizeVector m
    let v := chartVelocity b e q d
    |b * ‖m‖⁻¹ * (inner ℝ (u - (V : Amb n)) v -
      inner ℝ u v * inner ℝ (u - (V : Amb n)) u) -
      inner ℝ d (chartCoord b e m - chartCoord b e V)| ≤
        300 * Real.sqrt b * ε ^ 3 * ‖d‖ := by
  intro u v
  let r := ‖m‖
  let γ := Real.sqrt b
  let ξ := inner ℝ (e : Amb n) q
  let Z := inner ℝ (chartCoord b e q) d
  have hr : 1 / 2 ≤ r := by
    change 1 / 2 ≤ ‖m‖
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε')]
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith
  have hri : r⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hr0]; linarith
  have hri0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hdR : r⁻¹ - 1 ≤ 2 * ε ^ 2 := by
    have h : r⁻¹ - 1 = (1 - r) * r⁻¹ := by field_simp [hr0.ne']
    rw [h]
    calc
      _ ≤ ε ^ 2 * 2 := mul_le_mul hmr' hri hri0 (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hdR0 : 0 ≤ r⁻¹ - 1 := by
    rw [sub_nonneg, ← one_div, le_div_iff₀ hr0, one_mul]
    exact hr1
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by norm_num) hξ
  have hξi : ξ⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hξ0]; linarith
  have hU : u ∈ Metric.sphere (0 : Amb n) 1 := mean_normNormalized m hr0
  let U : Sph n := ⟨u, hU⟩
  have hUm : ‖u - m‖ = 1 - r := by
    change ‖r⁻¹ • m - m‖ = _
    rw [show r⁻¹ • m - m = (r⁻¹ - 1) • m by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hdR0]
    rw [← show r = ‖m‖ from rfl]
    field_simp [hr0.ne']
  have hUe : ‖u - (e : Amb n)‖ ≤ 3 * ε := calc
    _ ≤ ‖u - m‖ + ‖m - (e : Amb n)‖ := by
      rw [show u - (e : Amb n) = (u - m) + (m - (e : Amb n)) by abel]
      exact norm_add_le _ _
    _ ≤ _ := by rw [hUm]; nlinarith [mul_nonneg hε (sub_nonneg.mpr hε')]
  have hUV : ‖u - (V : Amb n)‖ ≤ 5 * ε := calc
    _ ≤ ‖u - (e : Amb n)‖ + ‖(V : Amb n) - e‖ := by
      rw [show u - (V : Amb n) = (u - (e : Amb n)) - ((V : Amb n) - e) by abel]
      exact norm_sub_le _ _
    _ ≤ _ := by linarith
  have hdξ : |inner ℝ (e : Amb n) (u - (V : Amb n))| ≤ 7 * ε ^ 2 := by
    change |inner ℝ (e : Amb n) ((U : Amb n) - V)| ≤ _
    have hh : inner ℝ (e : Amb n) ((U : Amb n) - V) =
        (‖(V : Amb n) - e‖ ^ 2 - ‖(U : Amb n) - e‖ ^ 2) / 2 := by
      rw [inner_sub_right, sq_dist_spin e V, sq_dist_spin e U]
      ring
    have hy := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hUe
    have hz := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hV
    rw [hh, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖(V : Amb n) - e‖, sq_nonneg ‖(U : Amb n) - e‖]
  have ha : |inner ℝ (u - (V : Amb n)) u| ≤ 13 * ε ^ 2 := by
    change |inner ℝ ((U : Amb n) - V) (U : Amb n)| ≤ _
    have h : inner ℝ ((U : Amb n) - V) (U : Amb n) =
        ‖(V : Amb n) - U‖ ^ 2 / 2 := by
      rw [sq_dist_spin U V, inner_sub_left, spinInner, real_inner_comm]
      ring
    rw [h, abs_of_nonneg (by positivity)]
    have hx := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hUV
    rw [norm_sub_rev] at hx
    nlinarith
  have hz : |Z| ≤ 2 * γ * ε * ‖d‖ := by
    dsimp only [Z, γ]
    calc
      _ ≤ ‖chartCoord b e q‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt b * (2 * ε) * ‖d‖ :=
        mul_le_mul_of_nonneg_right ((chartTangent_norm b e q).trans
          (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  let A := inner ℝ d (chartCoord b e u - chartCoord b e V)
  let A₀ := inner ℝ d (chartCoord b e m - chartCoord b e V)
  let B := Z * (inner ℝ (e : Amb n) (u - (V : Amb n)) / ξ)
  let J := inner ℝ d (chartCoord b e u) - Z * (inner ℝ (e : Amb n) u / ξ)
  let E := inner ℝ (u - (V : Amb n)) u
  have zsub (x y : Amb n) :
      chartCoord b e (x - y) = chartCoord b e x - chartCoord b e y := by
    simp only [← chartLinear_apply, map_sub]
  have hA : |A - A₀| ≤ 4 * γ * ε ^ 3 * ‖d‖ := by
    have he : A - A₀ = (r⁻¹ - 1) * inner ℝ d (chartCoord b e m) := by
      change inner ℝ d (chartCoord b e (r⁻¹ • m) - chartCoord b e V) - A₀ = _
      dsimp only [A₀]
      simp only [← chartLinear_apply, map_smul, inner_sub_right, real_inner_smul_right]
      ring
    rw [he, abs_mul, abs_of_nonneg hdR0]
    have hZm := (chartTangent_norm b e m).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    calc
      _ ≤ (2 * ε ^ 2) * (‖d‖ * (γ * (2 * ε))) := mul_le_mul hdR
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hZm (norm_nonneg _)))
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hA₀ : |A₀| ≤ 4 * γ * ε * ‖d‖ := by
    have hZm := (chartTangent_norm b e m).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    have hZV := (chartTangent_norm b e V).trans (mul_le_mul_of_nonneg_left hV (by positivity))
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hZm hZV)) (norm_nonneg _)).trans ?_)
    dsimp only [γ]
    ring_nf
    rfl
  have hB : |B| ≤ 28 * γ * ε ^ 3 * ‖d‖ := by
    dsimp only [B]
    rw [abs_mul, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hξ0.le)]
    calc
      _ ≤ (2 * γ * ε * ‖d‖) * ((7 * ε ^ 2) * 2) :=
        mul_le_mul hz (mul_le_mul hdξ hξi (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hJ : |J| ≤ 7 * γ * ε * ‖d‖ := by
    have hu₀ : |inner ℝ (e : Amb n) u| ≤ 1 := by
      simpa only [show u = (U : Amb n) from rfl, spinNorm, one_mul] using
        abs_real_inner_le_norm (e : Amb n) (U : Amb n)
    have hu₁ := (chartTangent_norm b e u).trans (mul_le_mul_of_nonneg_left hUe (by positivity))
    dsimp only [J]
    refine (show |inner ℝ d (chartCoord b e u) - Z * (inner ℝ (e : Amb n) u / ξ)| ≤
      |inner ℝ d (chartCoord b e u)| + |Z * (inner ℝ (e : Amb n) u / ξ)| by
        simpa using abs_sub_le (inner ℝ d (chartCoord b e u)) 0 (Z * (inner ℝ (e : Amb n) u / ξ))
      ).trans ?_
    rw [abs_mul, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hξ0.le)]
    calc
      _ ≤ ‖d‖ * (γ * (3 * ε)) + (2 * γ * ε * ‖d‖) * (1 * 2) :=
        add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hu₁ (norm_nonneg _))) (mul_le_mul hz
            (mul_le_mul hu₀ hξi (by positivity) (by norm_num)) (by positivity) (by positivity))
      _ = _ := by ring
  have hEq : b * r⁻¹ * (inner ℝ (u - (V : Amb n)) v - inner ℝ u v * E) - A₀ =
      r⁻¹ * ((A - A₀) - B - J * E) + (r⁻¹ - 1) * A₀ := by
    have h₁ := chartVelocity_pairing hb hd hξ0 (u - (V : Amb n))
    have h₂ := chartVelocity_pairing hb hd hξ0 u
    rw [zsub] at h₁
    change b * inner ℝ v (u - (V : Amb n)) = A - B at h₁
    change b * inner ℝ v u = J at h₂
    rw [real_inner_comm v (u - (V : Amb n)), real_inner_comm v u]
    linear_combination (r⁻¹ * h₁) - (r⁻¹ * E * h₂)
  change |b * r⁻¹ * (inner ℝ (u - (V : Amb n)) v - inner ℝ u v * E) - A₀| ≤ _
  rw [hEq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hri0, abs_mul, abs_of_nonneg hdR0]
  have hJE : |J * E| ≤ 91 * γ * ε ^ 3 * ‖d‖ := by
    rw [abs_mul]
    calc
      _ ≤ (7 * γ * ε * ‖d‖) * (13 * ε ^ 2) :=
        mul_le_mul hJ ha (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hh : |(A - A₀) - B - J * E| ≤ (4 + 28 + 91) * γ * ε ^ 3 * ‖d‖ := by
    have hSub (a b : ℝ) : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
    refine (hSub _ _).trans (add_le_add ((hSub _ _).trans (add_le_add hA hB)) hJE) |>.trans ?_
    ring_nf
    rfl
  calc
    _ ≤ 2 * ((4 + 28 + 91) * γ * ε ^ 3 * ‖d‖) + (2 * ε ^ 2) * (4 * γ * ε * ‖d‖) :=
      add_le_add (mul_le_mul hri hh (abs_nonneg _) (by norm_num))
        (mul_le_mul hdR hA₀ (abs_nonneg _) (by positivity))
    _ = 254 * γ * ε ^ 3 * ‖d‖ := by ring
    _ ≤ _ := by dsimp [γ]; gcongr; norm_num

theorem foldedAverage_vector {G H V : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Periods G) (U : Periods H) {g : StepGrid} (hg : g.IsLawful) (hT : T.IsCoarse g U)
    (Y : H) (v : G → V) :
    (∑ k, foldKernel U.lift T.proj g.avg Y k • v k) =
      ∑ k ∈ g.block, g.weight k • v (T.siteOf g U Y k) := by
  classical
  let e := blockSiteEquiv hg hT
  let Q := foldKernel U.lift T.proj g.avg
  have he := (Equiv.sum_comp e (fun k => Q Y k • v k)).symm
  rw [he, Fintype.sum_prod_type]
  have hEq (Z : H) (k : g.block) : Q Y (e (Z, k)) • v (e (Z,k)) =
      if Z = Y then g.weight k • v (T.siteOf g U Z k) else 0 := by
    change foldKernel U.lift T.proj g.avg Y (blockSiteEquiv hg hT (Z, k)) • _ = _
    rw [avg_at_site hg hT, show e (Z, k) = T.siteOf g U Z k from blockSiteEquiv_apply hg hT _]
    split_ifs <;> simp
  simp_rw [hEq]
  rw [Finset.sum_eq_single Y]
  · simpa using Finset.sum_attach g.block
      (fun k : Lattice => g.weight k • v (T.siteOf g U Y k))
  · intro Z _ hZ
    simp [hZ]
  · intro h
    exact (h (Finset.mem_univ Y)).elim

open Classical in
theorem foldedAverage_column_at {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (hT : T.IsCoarse g U) (j : G) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ Y, foldKernel U.lift T.proj g.avg Y j =
      if Y = T.blockOf g U j then c else 0 := by
  classical
  obtain ⟨⟨Z, k⟩, hk⟩ := (blockSiteEquiv hg.lawful hT).surjective j
  have hk' : T.siteOf g U Z k = j := (blockSiteEquiv_apply hg.lawful hT _).symm.trans hk
  have hZ := blockOf_site T U hg.lawful hT Z k.property
  rw [hk'] at hZ
  refine ⟨g.weight k, grid_weight_nonneg hg k, ?_, fun Y => ?_⟩
  · have hs : (∑ l : g.block, g.weight l) = 1 := grid_weight_sum hg
    exact (Finset.single_le_sum (f := fun l : g.block => g.weight l)
      (fun l _ => grid_weight_nonneg hg l) (Finset.mem_univ k)).trans_eq hs
  rw [← hk, avg_at_site hg.lawful hT, hk, hZ]
  by_cases he : Y = Z
  · simp [he]
  · simp [he, Ne.symm he]

private theorem mean_chart_control {n : ℕ} (g : StepGrid) {A : ℕ → ℝ} (hg : g.IsRegular A)
    (e : Sph n) (q : Lattice → Sph n) {ε : ℝ} (_hε : 0 ≤ ε)
    (hNear : ∀ k ∈ g.block, ‖(q k : Amb n) - e‖ ≤ 2 * ε)
    (hHeight : ∀ k ∈ g.block, 1 - inner ℝ (e : Amb n) (q k : Amb n) ≤ ε ^ 2) :
    let m := g.mean (fun k => (q k : Amb n))
    ‖m - (e : Amb n)‖ ≤ 2 * ε ∧ 0 ≤ 1 - ‖m‖ ∧ 1 - ‖m‖ ≤ ε ^ 2 := by
  intro m
  have hsum : (∑ k ∈ g.block, g.weight k) = 1 := by
    simpa only [Finset.sum_coe_sort] using grid_weight_sum hg
  have hnorm : ‖m‖ ≤ 1 := by
    change ‖∑ k ∈ g.block, g.weight k • (q k : Amb n)‖ ≤ 1
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, Real.norm_of_nonneg (grid_weight_nonneg hg _), spinNorm, mul_one]
    exact hsum.le
  have hmean : 1 - inner ℝ (e : Amb n) m ≤ ε ^ 2 := by
    change 1 - inner ℝ (e : Amb n) (∑ k ∈ g.block, g.weight k • (q k : Amb n)) ≤ _
    simp only [inner_sum, real_inner_smul_right]
    calc
      _ = ∑ k ∈ g.block, g.weight k * (1 - inner ℝ (e : Amb n) (q k : Amb n)) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
      _ ≤ ∑ k ∈ g.block, g.weight k * ε ^ 2 := by
        exact Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hHeight k hk) (grid_weight_nonneg hg _)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hb : inner ℝ (e : Amb n) m ≤ ‖m‖ := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (e : Amb n) m)
    rwa [spinNorm, one_mul] at h
  have hDist : ‖m - (e : Amb n)‖ ≤ 2 * ε := by
    change ‖(∑ k ∈ g.block, g.weight k • (q k : Amb n)) - (e : Amb n)‖ ≤ 2 * ε
    rw [show (∑ k ∈ g.block, g.weight k • (q k : Amb n)) - (e : Amb n) =
      ∑ k ∈ g.block, g.weight k • ((q k : Amb n) - e) by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => g.weight k * (2 * ε)) fun k hk => ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (grid_weight_nonneg hg k)]
      exact mul_le_mul_of_nonneg_left (hNear k hk) (grid_weight_nonneg hg k)
    · rw [← Finset.sum_mul, hsum, one_mul]
  exact ⟨hDist, sub_nonneg.mpr hnorm, by linarith⟩

private theorem sqrt_change {b b' c : ℝ} (hb : 0 < b) (hb' : 0 ≤ b')
    (hc : |b' - b| ≤ c) : |Real.sqrt b - Real.sqrt b'| ≤ c * (Real.sqrt b)⁻¹ := by
  have hr := Real.sqrt_pos.2 hb
  have hr' := Real.sqrt_nonneg b'
  have hsum : 0 < Real.sqrt b + Real.sqrt b' := add_pos_of_pos_of_nonneg hr hr'
  have h : |Real.sqrt b - Real.sqrt b'| * (Real.sqrt b + Real.sqrt b') ≤ c := by
    rw [← abs_of_pos hsum, ← abs_mul, show (Real.sqrt b - Real.sqrt b') *
      (Real.sqrt b + Real.sqrt b') = b - b' by
        nlinarith [Real.sq_sqrt hb.le, Real.sq_sqrt hb']]
    rwa [abs_sub_comm]
  rw [← div_eq_mul_inv, le_div_iff₀ hr]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr') (abs_nonneg _)).trans h

theorem transitionChart_bound {X : TorusChain} {n : ℕ} (hn : 2 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ) {A : ℕ → ℝ} (hg : (g i).IsRegular A)
    (hT : (X.per i).IsCoarse (g i) (X.per (i + 1))) (hb : 1 ≤ b i)
    (hb' : 0 ≤ b (i + 1)) {δ ε : ℝ} (hδ : |b (i + 1) - b i| ≤ δ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (j : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (e : Sph n) (d : Amb n)
    (hd : inner ℝ (e : Amb n) d = 0) (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) (q j : Amb n))
    (hq : ‖(q j : Amb n) - e‖ ≤ 2 * ε)
    (hV : ‖(V ((X.per i).blockOf (g i) (X.per (i + 1)) j) : Amb n) - e‖ ≤ 2 * ε)
    (hBlock : ∀ k ∈ (g i).block,
      let q' := q ((X.per i).siteOf (g i) (X.per (i + 1))
        ((X.per i).blockOf (g i) (X.per (i + 1)) j) k)
      ‖(q' : Amb n) - e‖ ≤ 2 * ε ∧ 1 - inner ℝ (e : Amb n) (q' : Amb n) ≤ ε ^ 2) :
    let T := X.per i
    let U := X.per (i + 1)
    let R := chartGenerator (b i) e (q j) d
    let Q := foldKernel U.lift T.proj (g i).avg
    ∃ v, HasDerivAt (fun t => -Real.log (X.locTransition g b i (siteCurve j R q t) V)) v 0 ∧
      |v - inner ℝ d
        (∑ Y, Q Y j • ((∑ k, Q Y k • chartCoord (b i) e (q k)) -
          chartCoord (b (i + 1)) e (V Y)))| ≤
        (300 * Real.sqrt (b i) * ε ^ 3 + 2 * δ * (Real.sqrt (b i))⁻¹ * ε) * ‖d‖ := by
  classical
  intro T U R Q
  let Y := T.blockOf (g i) U j
  let m := (g i).mean (fun k => (q (T.siteOf (g i) U Y k) : Amb n))
  let u := normalizeVector m
  let η := chartVelocity (b i) e (q j) d
  obtain ⟨c, hc0, hc1, hc⟩ := foldedAverage_column_at T U hg hT j
  have hmean := mean_chart_control (g i) hg e (fun k => q (T.siteOf (g i) U Y k)) hε
    (fun k hk => (hBlock k hk).1) (fun k hk => (hBlock k hk).2)
  change ‖m - (e : Amb n)‖ ≤ 2 * ε ∧ 0 ≤ 1 - ‖m‖ ∧ 1 - ‖m‖ ≤ ε ^ 2 at hmean
  have hm : 3 / 4 < ‖m‖ := by
    nlinarith [hmean.2.2, mul_nonneg hε (sub_nonneg.mpr hε')]
  have hb0 := zero_lt_one.trans_le hb
  have hξ0 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hξ
  have hD := transitionCost_hasDerivAt hn g b i hg hT hb j R
    (chartGenerator_skew (b i) e (q j) d) q V hm
  let J := b i * ‖m‖⁻¹ *
    (inner ℝ (u - (V Y : Amb n)) η - inner ℝ u η * inner ℝ (u - (V Y : Amb n)) u)
  have hcY : Q Y j = c := by simpa [Q, Y] using hc Y
  have hDer : HasDerivAt (fun t => -Real.log (X.locTransition g b i (siteCurve j R q t) V))
      (c * J) 0 := by
    convert hD using 1
    change _ = b i * ‖m‖⁻¹ *
      (inner ℝ (u - (V Y : Amb n)) (Q Y j • R (q j)) -
       inner ℝ u (Q Y j • R (q j)) * inner ℝ (u - (V Y : Amb n)) u)
    rw [hcY, show R (q j) = η from chartGenerator_apply hb0 hd hξ0,
      real_inner_smul_right, real_inner_smul_right]
    dsimp only [J]
    ring
  refine ⟨c * J, hDer, ?_⟩
  have hZsum : (∑ k, Q Y k • chartCoord (b i) e (q k)) = chartCoord (b i) e m := by
    rw [foldedAverage_vector T U hg.lawful hT Y]
    simp only [m, StepGrid.mean, ← chartLinear_apply, map_sum, map_smul]
  have hcol : (∑ Z, Q Z j • ((∑ k, Q Z k • chartCoord (b i) e (q k)) -
      chartCoord (b (i + 1)) e (V Z))) =
      c • (chartCoord (b i) e m - chartCoord (b (i + 1)) e (V Y)) := by
    rw [Finset.sum_eq_single Y]
    · rw [hcY, hZsum]
    · intro Z _ hz
      have h := hc Z
      change Q Z j = if Z = Y then c else 0 at h
      simp [h, hz]
    · intro h
      exact (h (Finset.mem_univ Y)).elim
  rw [hcol, real_inner_smul_right, ← mul_sub, abs_mul, abs_of_nonneg hc0]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc1).trans ?_
  let A₀ := inner ℝ d (chartCoord (b i) e m - chartCoord (b i) e (V Y))
  let A₁ := inner ℝ d (chartCoord (b i) e m - chartCoord (b (i + 1)) e (V Y))
  have hA₀ : |J - A₀| ≤ 300 * Real.sqrt (b i) * ε ^ 3 * ‖d‖ :=
    meanCost_chart_error hb0 hε hε' e (q j) (V Y) m d hd hξ hq hV hmean.1 hmean.2.1 hmean.2.2
  have hA₁ : |A₀ - A₁| ≤ 2 * δ * (Real.sqrt (b i))⁻¹ * ε * ‖d‖ := by
    have he : A₀ - A₁ = (Real.sqrt (b (i + 1)) - Real.sqrt (b i)) *
        inner ℝ d (spinProj e (V Y)) := by
      simp only [A₀, A₁, chartCoord, inner_sub_right, real_inner_smul_right]
      ring
    rw [he, abs_mul, abs_sub_comm]
    have hnorm : ‖spinProj e (V Y : Amb n)‖ ≤ 2 * ε := by
      have he : spinProj e ((V Y : Amb n) - (e : Amb n)) = spinProj e (V Y : Amb n) := by
        simp only [spinProj, inner_sub_right, spinInner, sub_smul, one_smul]
        abel
      rw [← he]
      exact (spinProj_norm e _).trans hV
    calc
      _ ≤ (δ * (Real.sqrt (b i))⁻¹) * (‖d‖ * (2 * ε)) :=
        mul_le_mul (sqrt_change hb0 hb' hδ)
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
          (abs_nonneg _) (by have hd := (abs_nonneg _).trans hδ; positivity)
      _ = _ := by ring
  change |J - A₁| ≤ _
  exact (abs_sub_le J A₀ A₁).trans ((add_le_add hA₀ hA₁).trans_eq (by ring))

end SigmaModel.LocScore
