module

public import SigmaModel.Proofs.Drift.Schur.AffineLimit
public import SigmaModel.Proofs.Drift.Schur.AliasMass
public import SigmaModel.Proofs.Drift.Schur.Covariance
public import SigmaModel.Proofs.Drift.Schur.OrdinaryDispersion
public import SigmaModel.Proofs.Drift.Schur.PredictionBounds
public import SigmaModel.Proofs.Drift.Schur.PredictionDecay
public import SigmaModel.Proofs.Drift.Schur.SchurIdentification
public import SigmaModel.Proofs.Drift.Schur.StripComparison

/-!
# Scalar Schur bounds for the drift map

Proves `DriftSchurBounds.Stmt`, the scalar part of p.drift.map at
L2310–L2340. The covariance rate and the complex box are chosen before the
input strip and the side.
-/

public section

open Filter
open scoped ENNReal Matrix Topology

namespace SigmaModel

namespace DriftSchur

open FreeStep

private theorem radius_mono {F : FormClass} {h ε ε' : ℝ} {κ : Lattice → ℝ}
    (hle : ε ≤ ε') (hk : IsDriftScalar F h ε κ) : IsDriftScalar F h ε' κ := by
  obtain ⟨hs, hz, ht, κ₀, h₀, hsum, hclose⟩ := hk
  exact ⟨hs, hz, ht, κ₀, h₀, hsum, hclose.trans (ENNReal.ofReal_le_ofReal hle)⟩

private theorem abs_of_weighted {κ : Lattice → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |κ x|) :=
  hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => le_mul_of_one_le_right
    (abs_nonneg _) (Real.one_le_exp (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

private theorem weighted_mono {κ : Lattice → ℝ} {h h' : ℝ} (hle : h' ≤ h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |κ x| * Real.exp (h' * latticeSize x)) := by
  exact hs.of_nonneg_of_le (fun _ => by positivity) fun x => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (abs_nonneg _)

private theorem weight_second_of_moment {κ : Lattice → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hs : Summable (fun x => |κ x| * (latticeSize x ^ 2 * Real.exp (h * latticeSize x)))) :
    Summable (fun x => |κ x| * latticeSize x ^ 2) := by
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

private theorem aliasBox_open (a b : ℝ) : IsOpen (aliasBox a b) := by
  rw [show aliasBox a b = (⋂ i : Fin 2, {p : Fin 2 → ℂ | |(p i).re| < a}) ∩
      ⋂ i : Fin 2, {p : Fin 2 → ℂ | |(p i).im| < b} by ext p; simp [aliasBox]]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_lt (Complex.continuous_re.comp (continuous_apply i)).abs continuous_const).inter
    (isOpen_iInter_of_finite fun i =>
      isOpen_lt (Complex.continuous_im.comp (continuous_apply i)).abs continuous_const)

private theorem alias_product_mass {g : StepGrid} {p : Fin 2 → ℂ} {U : ℝ}
    (hU : 0 ≤ U) (hzero : 0 ∈ g.block)
    (hA : (∑ l : g.block, ‖aliasPlus g p l‖) ≤ U)
    (hB : (∑ l : g.block, ‖aliasMinus g p l‖) ≤ U) :
    ‖aliasPlus g p 0 * aliasMinus g p 0‖ ≤ U ^ 2 ∧
      (∑ l ∈ g.block.erase 0, ‖aliasPlus g p l * aliasMinus g p l‖) ≤ U ^ 2 := by
  have hplus (l : Lattice) (hl : l ∈ g.block) : ‖aliasPlus g p l‖ ≤ U :=
    (Finset.single_le_sum (fun x _ => norm_nonneg (aliasPlus g p x.val))
      (Finset.mem_univ (⟨l, hl⟩ : g.block))).trans hA
  have hminus₀ : ‖aliasMinus g p 0‖ ≤ U :=
    (Finset.single_le_sum (fun x _ => norm_nonneg (aliasMinus g p x.val))
      (Finset.mem_univ (⟨0, hzero⟩ : g.block))).trans hB
  constructor
  · rw [norm_mul, pow_two]
    exact mul_le_mul (hplus 0 hzero) hminus₀ (norm_nonneg _) hU
  · calc
      _ ≤ ∑ l ∈ g.block.erase 0, U * ‖aliasMinus g p l‖ := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hplus l (Finset.mem_of_mem_erase hl)) (norm_nonneg _)
      _ ≤ U * ∑ l ∈ g.block, ‖aliasMinus g p l‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => norm_nonneg _))
          hU
      _ ≤ _ := by
        rw [← Finset.sum_coe_sort g.block (fun l => ‖aliasMinus g p l‖), pow_two]
        exact mul_le_mul_of_nonneg_left hB hU

private theorem axis_value_zero {f : Lattice → ℝ} (hf : Summable (fun x => |f x|)) :
    waveSymbol f 0 = (↑(∑' x, f x) : ℂ) := by
  have h : Summable f := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hf)
  simpa [waveSymbol, Bg.latticeWave] using (Complex.ofRealCLM.map_tsum h).symm

private theorem SchurAffine {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {κ S : Lattice → ℝ} {h h' b : ℝ}
    (hh : 0 < h) (hh' : 0 < h') (hb : 0 < b)
    (hκ : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hS : Summable (fun x => |S x| * Real.exp (h' * latticeSize x)))
    (ht : ∀ x, κ (quarterTurn x) = κ x) (ht' : ∀ x, S (quarterTurn x) = S x)
    (hz : (∑' x, κ x) = 0)
    (hD : DifferentiableOn ℂ (aliasDenominator (ordinaryGrid φ L) κ) (aliasBox (7 / 2) b))
    (hId : Set.EqOn (waveSymbol S) (coarseAlias (ordinaryGrid φ L) κ) (aliasBox (7 / 2) b)) :
    (∑' x, S x) = 0 ∧ driftAffine S = driftAffine κ := by
  let g := ordinaryGrid φ L
  have hL := hg.lawful.side_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : (0 : Fin 2 → ℂ) ∈ aliasBox (7 / 2) b := by
    exact ⟨fun i => by simp, fun i => by simpa using hb⟩
  have hk (t : ℝ) : Bg.aliasMomentum g.mat (axisMomentum t) 0 = axisMomentum (t / L) := by
    funext i
    change Bg.aliasMomentum (ordinaryGrid φ L).mat (axisMomentum t) 0 i = _
    rw [ordinaryAlias_apply φ (L := L) hL]
    fin_cases i <;> simp [axisMomentum, momentumPeriod, Complex.ofReal_div]
  have hax : axisMomentum 0 = 0 := by
    funext i
    fin_cases i <;> simp [axisMomentum]
  have hd : aliasDispersion g κ 0 0 = 0 := by
    unfold aliasDispersion
    rw [← hax, hk, zero_div, hax, axis_value_zero (abs_of_weighted hh.le hκ), hz,
      Complex.ofReal_zero, mul_zero]
  have hW : (∑ x : g.block, g.weight x) = 1 := ObsEnergy.grid_weight_sum hg
  have ha : aliasPlus g 0 0 = 1 := by
    unfold aliasPlus Bg.blockAmplitude
    rw [← hax, hk, zero_div, hax]
    simp only [Bg.latticeWave, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.exp_zero, mul_one, ← Complex.ofReal_sum]
    rw [hW, Complex.ofReal_one]
  have ham : aliasMinus g 0 0 = 1 := by
    unfold aliasMinus Bg.blockAmplitude
    rw [← hax, hk, zero_div, hax, neg_zero]
    simp only [Bg.latticeWave, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.exp_zero, mul_one, ← Complex.ofReal_sum]
    rw [hW, Complex.ofReal_one]
  have hD0 : aliasDenominator g κ 0 = 1 := by
    unfold aliasDenominator schurDenominator
    rw [hd, ha, ham, one_mul, zero_mul, add_zero]
  have hsum : (∑' x, S x) = 0 := by
    have h := hId h0
    rw [axis_value_zero (abs_of_weighted hh'.le hS), coarseAlias, hd, zero_div] at h
    exact_mod_cast h
  refine ⟨hsum, ?_⟩
  have hct : Continuous axisMomentum := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_ofReal
    · exact continuous_const
  have hcont : ContinuousAt (aliasDenominator g κ) 0 :=
    hD.continuousOn.continuousAt ((aliasBox_open _ _).mem_nhds h0)
  have hDlim : Tendsto (fun t : ℝ => aliasDenominator g κ (axisMomentum t)) (𝓝[≠] 0) (𝓝 1) := by
    rw [← hD0]
    have h := hct.continuousAt.tendsto (x := (0 : ℝ))
    rw [hax] at h
    exact (hcont.tendsto.comp h).mono_left nhdsWithin_le_nhds
  refine affine_of_axis_quotient hh hh' hLr hκ hS ht ht' hz hsum hDlim ?_
  have hev : ∀ᶠ t : ℝ in 𝓝 0, axisMomentum t ∈ aliasBox (7 / 2) b :=
    hct.continuousAt ((aliasBox_open _ _).mem_nhds (by rwa [hax]))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht₀
  have h := hId ht₀
  rw [coarseAlias, aliasDispersion, hk, ordinaryBlock_card hg.lawful] at h
  simpa only [Nat.cast_pow, Complex.ofReal_natCast] using h

private theorem schurOutput {φ : ℝ → ℝ} {L : ℕ} {Ag : ℕ → ℝ} {F : FormClass}
    {h ε r B b c M A : ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag) (hgR : (ordinaryGrid φ L).IsReflective)
    (hh : 0 < h) (hr : 0 < r) (hB : 0 ≤ B) (hb : 0 < b) (hbCov : b ≤ r / 4)
    (hc : 0 ≤ c) (hcR : c ≤ r) (hcr : 2 * c ≤ r / 4) (hcHalf : c ≤ b / 2)
    (hM : 0 ≤ M) (hA : 0 < A) (hBA : B ≤ A) (hMA : 3 * M ≤ A)
    (hk : IsDriftScalar F h ε κ) (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hCb : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L)) :
    let g := ordinaryGrid φ L
    (∀ x, Set.EqOn (waveSymbol (g.pred C x)) (predictionAlias g κ x) (aliasBox (7 / 2) b)) →
    Set.EqOn (waveSymbol (g.nextForm C)) (coarseAlias g κ) (aliasBox (7 / 2) b) →
    DifferentiableOn ℂ (aliasDenominator g κ) (aliasBox (7 / 2) b) →
    (∀ p ∈ aliasBox (7 / 2) b, ∀ x ∈ g.block, ‖predictionAlias g κ x p‖ ≤ M ∧
      ∀ i, (L : ℝ) * ‖predictionAlias g κ (x + unitStep i) p - predictionAlias g κ x p‖ ≤ M) →
    ∃ C', g.IsCovariance κ C' ∧ driftAffine (g.nextForm C') = driftAffine κ ∧
      Summable (fun x => |g.nextForm C' x| * Real.exp (2 * c * euclNorm x)) ∧
      (∑' x, g.nextForm C' x = 0) ∧
      (∀ x, g.nextForm C' (quarterTurn x) = g.nextForm C' x ∧
        g.nextForm C' (swapAxes x) = g.nextForm C' x) ∧
      (∀ x y, |C' x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-c * euclNorm (x - y) / L)) ∧
      ∀ x Y, |g.pred C' x Y| + L * (∑ i, |g.pred C' (x + unitStep i) Y - g.pred C' x Y|) ≤
        A * Real.exp (-c * euclNorm (g.index x - Y)) := by
  intro g hpred hID hD' hpoint
  have hLr : (0 : ℝ) < L := by exact_mod_cast hg.lawful.side_pos
  have hs : Summable (fun x => |κ x|) := abs_of_weighted hh.le hk.1
  have hT := hk.2.2.1
  have hturn := nextForm_turn_of_summable hg hs (fun x => (hT x).1) hC
  have hswap := nextForm_swap_of_summable hg hgR hs (fun x => (hT x).2) hC
  have hS := nextFormWeightedSummable hg hr hB hCb
  have hweighted : Summable (fun x => |g.nextForm C x| * Real.exp (2 * c * euclNorm x)) := by
    refine hS.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) fun x => ?_
    rw [mul_comm |g.nextForm C x|]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hn := euclNorm_le_latticeSize x
    exact (mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) hc)).trans
      (mul_le_mul_of_nonneg_right hcr ((Real.sqrt_nonneg _).trans hn))
  obtain ⟨hzero', haff⟩ := SchurAffine hg hh (by positivity : 0 < r / 4) hb hk.1
    (by simpa only [mul_comm] using hS) (fun x => (hT x).1) hturn hk.2.1 hD' hID
  refine ⟨C, hC, haff, hweighted, hzero', fun x => ⟨hturn x, hswap x⟩, ?_, ?_⟩
  · intro x y
    refine (hCb x y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hBA (sq_nonneg _)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hcR) (Real.sqrt_nonneg _)) hLr.le
  · have hrb (x : Lattice) (hx : x ∈ g.block) (p : Fin 2 → ℂ) (hp : p ∈ aliasBox (7 / 2) b) :
        ‖waveSymbol (g.pred C x) p‖ ≤ M := by
      rw [hpred x hp]
      exact (hpoint p hp x hx).1
    have hrd (x : Lattice) (hx : x ∈ g.block) (i : Fin 2) (p : Fin 2 → ℂ)
        (hp : p ∈ aliasBox (7 / 2) b) :
        (L : ℝ) * ‖waveSymbol (g.pred C (x + unitStep i)) p -
          waveSymbol (g.pred C x) p‖ ≤ M := by
      rw [hpred (x + unitStep i) hp, hpred x hp]
      exact (hpoint p hp x hx).2 i
    intro x Y
    refine (predictionDecay hg hr hB hb hbCov hM hC
      (precision_abs_of_summable hg hs) hCb hrb hrd x Y).trans
        (mul_le_mul hMA (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hA.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hcHalf)
      (Real.sqrt_nonneg _)

end DriftSchur

open DriftSchur FreeStep

theorem DriftSchurBounds.proof : DriftSchurBounds.Stmt := by
  intro φ hφ F
  obtain ⟨Ag, Lg, hGrid⟩ := GridInstances.proof φ hφ
  obtain ⟨r, hCov, B, hr, hhCov, hB, hCovariance⟩ := ordinaryCovarianceEstimates φ hφ F
  obtain ⟨hDisp, b₀, P, β, hhDisp, hb₀, hb₁, hP, hβ, hDispersion⟩ :=
    ordinaryDispersionBounds F
  obtain ⟨U, hU, hMass⟩ := ordinaryAliasAmplitudeSum Ag
  let R := U ^ 2 + P * (1 + U ^ 2 / β) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨b₁, hb₁pos, hb₁lt, hDen⟩ :=
    aliasDenominatorLower b₀ R (1 / 16) hb₀ hR (by norm_num)
  let b := min b₁ (r / 4)
  let c := b / 4
  let m : ℝ := 1 / 32
  have hb : 0 < b := lt_min hb₁pos (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hbCov : b ≤ r / 4 := min_le_right _ _
  have hbDen : b ≤ b₁ := min_le_left _ _
  have hbInput : b ≤ b₀ := hbDen.trans hb₁lt.le
  have hcB : c ≤ b := by dsimp [c]; linarith
  have hcR : c ≤ r := by linarith
  have hm : 0 < m := by norm_num [m]
  obtain ⟨M, hM, hPred⟩ := predictionAliasBoxBounds U P β m hU hP hβ hm
  obtain ⟨_, _, hMoment⟩ := inputMomentBound F 2
  refine ⟨c, min (min hCov hDisp) F.rate, hc, lt_min (lt_min hhCov hhDisp) F.rate_pos, ?_⟩
  intro h hh hh₀
  have hhc : h ≤ hCov := hh₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhd : h ≤ hDisp := hh₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhF : h ≤ F.rate := hh₀.trans (min_le_right _ _)
  obtain ⟨εc, hεc, Lc, hCovAt⟩ := hCovariance h hh hhc
  obtain ⟨εd, hεd, Ld, hDispAt⟩ := hDispersion h hh hhd
  obtain ⟨εe, hεe, hEllAt⟩ := inputElliptic F hh
  obtain ⟨εm, hεm, hMomAt⟩ := hMoment h hh hhF
  obtain ⟨N, hN, hV⟩ := stripVanishingBounds hh
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 / h)
  let ε := min (min εc εd) (min εe εm)
  let K := ((625 * U ^ 2 + P ^ 2 * (16 / β ^ 2) * U ^ 2) / m ^ 2) * N
  let A := 1 + B + 3 * M + K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hBA : B ≤ A := by dsimp [A]; linarith [hM, hK]
  have hMA : 3 * M ≤ A := by dsimp [A]; linarith [hB, hK]
  have hKA : K ≤ A := by dsimp [A]; linarith [hM, hB]
  refine ⟨ε, A, lt_min (lt_min hεc hεd) (lt_min hεe hεm), hA,
    max (max Lg Lc) (max Ld J), ?_⟩
  intro L hL g
  have hLg := (le_max_left Lg Lc).trans ((le_max_left _ _).trans hL)
  have hLc := (le_max_right Lg Lc).trans ((le_max_left _ _).trans hL)
  have hLd := (le_max_left Ld J).trans ((le_max_right _ _).trans hL)
  have hLJ := (le_max_right Ld J).trans ((le_max_right _ _).trans hL)
  obtain ⟨hg, hgR, _⟩ := hGrid L hLg
  have hLpos := hg.lawful.side_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hside : (L : ℝ)⁻¹ ≤ h / 4 := by
    have hJ' : 4 / h ≤ (L : ℝ) := hJ.le.trans (by exact_mod_cast hLJ)
    rw [div_le_iff₀ hh] at hJ'
    rw [inv_eq_one_div, div_le_iff₀ hLr]
    nlinarith only [hJ']
  have hbL : b₀ / (L : ℝ) ≤ h :=
    (div_le_div_of_nonneg_right hb₁ hLr.le).trans
      ((by simpa only [one_div] using hside : 1 / (L : ℝ) ≤ h / 4).trans (by linarith))
  have hbL' : b / (L : ℝ) ≤ h := (div_le_div_of_nonneg_right hbInput hLr.le).trans hbL
  have hzero : (0 : Lattice) ∈ g.block :=
    (ObsGrid.ordinary_mem_block φ (L := L) hLpos _).mpr fun i => by
      change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < L
      exact ⟨le_rfl, by exact_mod_cast hLpos⟩
  have hsub₁ : aliasBox (7 / 2) b ⊆ aliasBox (7 / 2) b₁ :=
    fun _ hp => ⟨hp.1, fun i => (hp.2 i).trans_le hbDen⟩
  have hsub₄ : aliasBox (7 / 2) b₁ ⊆ aliasBox 4 b₀ :=
    fun _ hp => ⟨fun i => (hp.1 i).trans (by norm_num), fun i => (hp.2 i).trans hb₁lt⟩
  have hCovFor (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) :=
    hCovAt L hLc κ (radius_mono ((min_le_left _ _).trans (min_le_left _ _)) hk)
  have hMomentFor (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) :=
    hMomAt κ (radius_mono ((min_le_right _ _).trans (min_le_right _ _)) hk)
  have hDispFor (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) :=
    hDispAt L hLd hg.lawful (radius_mono ((min_le_left _ _).trans (min_le_right _ _)) hk)
  have hEllipse (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) :=
    hEllAt κ (radius_mono ((min_le_right _ _).trans (min_le_left _ _)) hk)
  have hAmp (p : Fin 2 → ℂ) (hp : p ∈ aliasBox 4 b₀) :=
    hMass hg (fun i => (hp.1 i).le) (fun i => (hp.2 i).le.trans hb₁)
  have hProd (p : Fin 2 → ℂ) (hp : p ∈ aliasBox 4 b₀) :=
    alias_product_mass hU.le hzero (hAmp p hp).1 (hAmp p hp).2
  have hOff (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) (l : Lattice)
      (hl : l ∈ g.block.erase 0) (p : Fin 2 → ℂ) (hp : p ∈ aliasBox 4 b₀) :
      β ≤ ‖aliasDispersion g κ p l‖ := by
    obtain ⟨_, _, _, _, hf, hd⟩ := (hDispFor κ hk p hp).2 l hl
    exact (le_mul_of_one_le_right hβ.le (by nlinarith [hf])).trans hd
  have hHol (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) :
      DifferentiableOn ℂ (aliasDenominator g κ) (aliasBox 4 b₀) := by
    have hs := hk.1
    have ht := hk.2.2.1
    obtain ⟨_, hstrip, _, _⟩ := stripKernel hh hs (even_of_turn fun x => (ht x).1)
    exact aliasDenominator_differentiable hLpos
      (aliasDispersion_differentiable hLpos hbL hstrip.2.1)
      (fun l hl p hp => norm_pos_iff.mp (hβ.trans_le (hOff κ hk l hl p hp)))
  have hDenFor (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ)
      (p : Fin 2 → ℂ) (hp : p ∈ aliasBox (7 / 2) b) : m ≤ ‖aliasDenominator g κ p‖ := by
    have hs := hk.1
    have ht := hk.2.2.1
    have hlo (q : Fin 2 → ℝ) (hq : ∀ i, |q i| ≤ Real.pi) : 0 ≤ formSymbol κ q := by
      have hn : 0 ≤ latticeSymbol q := Finset.sum_nonneg fun i _ => by
        linarith [Real.cos_le_one (q i)]
      exact (mul_nonneg (half_pos F.lower_pos).le hn).trans (hEllipse κ hk q hq).1
    have hhigh (z : Fin 2 → ℂ) (hz : z ∈ aliasBox 4 b₀) : ‖aliasDenominator g κ z‖ ≤ R :=
      (aliasDenominator_upper hU.le hP.le hβ hzero (hAmp z hz).1 (hAmp z hz).2
        (hDispFor κ hk z hz).1 (fun l hl => hOff κ hk l hl z hz)).trans
        (le_add_of_nonneg_right zero_le_one)
    unfold m
    convert hDen (hHol κ hk) hhigh
      (aliasDenominator_real_lower hg (abs_of_weighted hh.le hs)
        (even_of_turn fun x => (ht x).1) hlo) p (hsub₁ hp) using 1
    norm_num
  have hIdentify (κ : Lattice → ℝ) (hk : IsDriftScalar F h ε κ) (C : Lattice → Lattice → ℝ)
      (hc' : g.IsCovariance κ C)
      (hCb : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L)) := by
    have hs := hk.1
    have ht := hk.2.2.1
    exact schurIdentification (C := C) hg hr hB.le hh hb hbCov hbL' (abs_of_weighted hh.le hs) hs
      (even_of_turn fun x => (ht x).1) hc' hCb
      (fun l hl p hp => norm_pos_iff.mp
        (hβ.trans_le (hOff κ hk l hl p (hsub₄ (hsub₁ hp)))))
      (fun p hp => norm_pos_iff.mp (hm.trans_le (hDenFor κ hk p hp)))
  constructor
  · intro κ hk
    obtain ⟨C, hC, hCb⟩ := hCovFor κ hk
    obtain ⟨hpred, hID⟩ := hIdentify κ hk C hC hCb
    have hpoint (p : Fin 2 → ℂ) (hp : p ∈ aliasBox (7 / 2) b) :=
      hPred hg.lawful
        (fun i => ((hsub₄ (hsub₁ hp)).1 i).le)
        (fun i => ((hsub₄ (hsub₁ hp)).2 i).le.trans hb₁)
        (hAmp p (hsub₄ (hsub₁ hp))).2 (hDispFor κ hk p (hsub₄ (hsub₁ hp))).1
        (hDenFor κ hk p hp)
        (fun l hl => by
          obtain ⟨n, hn, hre, him, hf, hd⟩ := (hDispFor κ hk p (hsub₄ (hsub₁ hp))).2 l hl
          exact ⟨_, n, hn, hre, fun i => (him i).trans (by
            rw [← one_div]; exact div_le_div_of_nonneg_right hb₁ hLr.le), hf, hd⟩)
    exact schurOutput hg hgR hh hr hB.le hb hbCov hc.le hcR
      (by dsimp [c]; linarith) (by dsimp [c]; linarith) hM.le hA hBA hMA hk hC hCb hpred hID
      ((hHol κ hk).mono fun _ hp => hsub₄ (hsub₁ hp)) hpoint
  · intro κ κ' C C' hk hk' hC hC'
    obtain ⟨C₁, hC₁, hCb₁⟩ := hCovFor κ hk
    obtain ⟨C₂, hC₂, hCb₂⟩ := hCovFor κ' hk'
    have hs := abs_of_weighted hh.le hk.1
    have hs' := abs_of_weighted hh.le hk'.1
    have he₁ := covariance_unique (precision_abs_of_summable hg hs) hC hC₁
    have he₂ := covariance_unique (precision_abs_of_summable hg hs') hC' hC₂
    subst C
    subst C'
    obtain ⟨_, hID⟩ := hIdentify κ hk C₁ hC₁ hCb₁
    obtain ⟨_, hID'⟩ := hIdentify κ' hk' C₂ hC₂ hCb₂
    have ht := nextForm_turn_of_summable hg hs (fun x => (hk.2.2.1 x).1) hC₁
    have ht' := nextForm_turn_of_summable hg hs' (fun x => (hk'.2.2.1 x).1) hC₂
    have hS₁ : Summable (fun x => |g.nextForm C₁ x| * Real.exp (c * latticeSize x)) :=
      weighted_mono (show c ≤ r / 4 by linarith)
        (by simpa only [mul_comm] using nextFormWeightedSummable hg hr hB.le hCb₁)
    have hS₂ : Summable (fun x => |g.nextForm C₂ x| * Real.exp (c * latticeSize x)) :=
      weighted_mono (show c ≤ r / 4 by linarith)
        (by simpa only [mul_comm] using nextFormWeightedSummable hg hr hB.le hCb₂)
    have hBox (p : Fin 2 → ℂ) (hp : p ∈ aliasBox (7 / 2) b) :
        ‖aliasDispersion g κ p 0‖ ≤ P ∧ ‖aliasDispersion g κ' p 0‖ ≤ P ∧
        m ≤ ‖aliasDenominator g κ p‖ ∧ m ≤ ‖aliasDenominator g κ' p‖ ∧
        ∀ l ∈ g.block.erase 0, let q := aliasCenter φ hLpos p l
          let s := (L : ℝ) * ‖fun i => (q i).re‖
          1 ≤ s ∧ (∀ i, |(q i).im| ≤ b / L) ∧
          β * s ^ 2 ≤ ‖aliasDispersion g κ p l‖ ∧ β * s ^ 2 ≤ ‖aliasDispersion g κ' p l‖ := by
      have H := hDispFor κ hk p (hsub₄ (hsub₁ hp))
      have H' := hDispFor κ' hk' p (hsub₄ (hsub₁ hp))
      refine ⟨H.1, H'.1, hDenFor κ hk p hp, hDenFor κ' hk' p hp, ?_⟩
      intro l hl q s
      obtain ⟨_, _, _, _, hf, hd⟩ := H.2 l hl
      obtain ⟨_, _, _, _, _, hd'⟩ := H'.2 l hl
      have hbq (i : Fin 2) : |(q i).im| ≤ b / L := by
        obtain ⟨_, _, _, hcoord⟩ := aliasCenter_data φ (L := L) hLpos p l
        change |(aliasCenter φ (L := L) hLpos p l i).im| ≤ _
        rw [(hcoord i).2, abs_div, abs_of_pos hLr]
        exact div_le_div_of_nonneg_right (hp.2 i).le hLr.le
      exact ⟨hf, hbq, hd, hd'⟩
    have h := coarseStripComparison hg.lawful hh hc hcB (hbInput.trans hb₁) hside
      hU.le hP.le hβ hm hN.le hk.1 hk'.1 (fun x => (hk.2.2.1 x).1)
      (fun x => (hk'.2.2.1 x).1) hk.2.1 hk'.2.1
      (weight_second_of_moment (by positivity) (hMomentFor κ hk).1)
      (weight_second_of_moment (by positivity) (hMomentFor κ' hk').1)
      hS₁ hS₂ (even_of_turn ht) (even_of_turn ht') hV
      (fun p hp => hProd p (hsub₄ (hsub₁ hp))) hBox hID hID'
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKA) zero_le),
      fun ha => (h.2 ha).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hKA (sq_nonneg _))) zero_le

end SigmaModel
