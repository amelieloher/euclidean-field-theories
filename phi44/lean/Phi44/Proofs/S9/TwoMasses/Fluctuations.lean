module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Proofs.S9.TwoMasses.Susceptibility
import Phi44.Proofs.S1011.Cov.LevelMoments
import Phi44.Proofs.S1011.Cov.AliasSymbol
import Phi44.Proofs.S9.TwoMasses.SpinInfraredLocal
import Phi44.Proofs.S9.TwoMasses.TorusScaleLocal
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-! Second moments of the observations in the below-tuned phase, paper lines 2841–2847. -/

open MeasureTheory
open scoped Matrix ENNReal

namespace Phi44.Proofs

private theorem linear_memLp {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    (hμ : ∀ i : X, MemLp (fun φ => φ i) 2 μ) (v : X → ℝ) :
    MemLp (fun φ => v ⬝ᵥ φ) 2 μ := by
  unfold dotProduct
  exact memLp_finsetSum _ fun i _ => (hμ i).const_mul (v i)

private theorem transition_L2 {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} {ν : Measure (Y → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i : X, MemLp (fun φ => φ i) 2 μ)
    (hν : ∀ i : Y, MemLp (fun φ => φ i) 2 ν)
    (A : Matrix Y X ℝ) (i : Y) :
    MemLp (fun φ => φ i) 2 (((μ.prod ν).map fun z => A *ᵥ z.1 + z.2)) := by
  have hm : Measurable (fun z : (X → ℝ) × (Y → ℝ) => A *ᵥ z.1 + z.2) := by
    refine Measurable.of_eval fun j => ?_
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop
  rw [memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm.aemeasurable]
  exact ((linear_memLp hμ (A i)).comp_fst ν).add ((hν i).comp_snd μ)

private theorem spin_coord_L2 (hd : DataGibbsIsProbability.Stmt)
    {N : ℕ} [NeZero N] {g mass : ℝ} (hg : 0 < g) (i : TorusSite N) :
    MemLp (fun φ => φ i) 2 (torusGibbs N mass g) := by
  apply (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
  simpa only [pow_two] using twoMasses_spinPair_integrable hd hg mass i i

private theorem level_zero_coord_L2 (hc : LevelLawChain.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {g mass : ℝ} (hg : 0 < g)
    (i : TorusSite (levelSide Q b M 0)) :
    MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g 0) := by
  let L := levelSide Q b M 0
  let μ := spinLaw b Q M mass g
  have H := hc b Q M mass g hg
  rw [H.2.2.2.1, firstObservationLaw_levelSide b Q M mass g H.1]
  let : IsProbabilityMeasure μ := H.1.isProbabilityMeasure
  let : IsProbabilityMeasure (noiseLaw L) := by unfold noiseLaw; infer_instance
  have hs (x : TorusSite L) : MemLp (fun φ => φ x) 2 μ := spin_coord_L2 hd hg x
  exact transition_L2 hs (covariance_first_noise L).1 (smoothing L) i

private theorem level_succ_coord_L2 (hc : LevelLawChain.Stmt)
    {b Q M j : ℕ} [NeZero b] [NeZero Q] {g mass : ℝ} (hg : 0 < g) (hj : j + 1 ≤ M)
    (hprev : ∀ i, MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g j))
    (i : TorusSite (levelSide Q b M (j + 1))) :
    MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g (j + 1)) := by
  let μ := levelLaw b Q M mass g j
  let N := levelSide Q b M (j + 1)
  let e := siteCast (levelSide_succ Q b M j hj).symm
  let F (φ : TorusField (levelSide Q b M j)) : TorusField (b * N) := φ ∘ e
  have hF : Measurable F := Measurable.of_eval fun x => measurable_pi_apply (e x)
  have H := hc b Q M mass g hg
  let : IsProbabilityMeasure μ := (H.2.1.1 j (Nat.le_of_succ_le hj)).isProbabilityMeasure
  let : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hL₂ (x : TorusSite (b * N)) : MemLp (fun φ => φ x) 2 (μ.map F) :=
    (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable hF.aemeasurable).2 (hprev (e x))
  let ν := stdGaussianField (TorusSite N)
  let : IsProbabilityMeasure ν := by unfold ν stdGaussianField; infer_instance
  have he : levelLaw b Q M mass g (j + 1) =
      (((μ.map F).prod ν).map fun p => blockAvg b N *ᵥ p.1 + p.2) := H.2.2.2.2 j hj
  rw [he]
  exact transition_L2 (μ := μ.map F) (ν := ν) hL₂
    (covariance_standard_noise (X := TorusSite N)).1 (blockAvg b N) i

private theorem level_coord_L2 (hc : LevelLawChain.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {g mass : ℝ} (hg : 0 < g)
    (m : ℕ) (hm : m ≤ M) :
    ∀ i, MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g m) := by
  induction m with
  | zero => exact level_zero_coord_L2 hc hd hg
  | succ j ih => exact level_succ_coord_L2 hc hg hm (ih (Nat.le_of_succ_le hm))

/-- The observation chain preserves existence of finite second moments. -/
public theorem twoMasses_level_L2 (hc : LevelLawChain.Stmt) (hd : DataGibbsIsProbability.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {g mass : ℝ} (hg : 0 < g) (m : ℕ) (hm : m ≤ M) :
    MemLp id 2 (levelLaw b Q M mass g m) := by
  let μ := levelLaw b Q M mass g m
  have hh : MemLp (fun φ : TorusField (levelSide Q b M m) => ∑ i, ‖φ i‖) 2 μ :=
    memLp_finsetSum _ fun i _ => (level_coord_L2 hc hd hg m hm i).norm
  refine hh.mono' measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun φ => ?_)
  exact (pi_norm_le_iff_of_nonempty φ).mpr fun i => Finset.single_le_sum
    (fun j (_ : j ∈ Finset.univ) => norm_nonneg (φ j)) (Finset.mem_univ i)

private theorem dispersion_gap {N : ℕ} [NeZero N] {j : TorusSite N} (hj : j ≠ 0) :
    2 * (N : ℝ)⁻¹ ^ 2 ≤ omegaSymbol (torusMomentum j) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, j i ≠ 0 := by
    by_contra! h
    exact hj (funext h)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : (j i).valMinAbs ≠ 0 := fun h => hi ((ZMod.valMinAbs_eq_zero _).mp h)
  have hmi : (1 : ℝ) ≤ |((j i).valMinAbs : ℝ)| := by
    have h : (1 : ℤ) ≤ |(j i).valMinAbs| := by
      rcases le_or_gt 0 (j i).valMinAbs with hs | hs
      · rw [abs_of_nonneg hs]; omega
      · rw [abs_of_neg hs]; omega
    exact_mod_cast h
  have hp : (2 * Real.pi / (N : ℝ)) ^ 2 ≤ momNorm j ^ 2 := by
    unfold momNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine le_trans ?_ (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => sq_nonneg
      (2 * Real.pi * ((j k).valMinAbs : ℝ) / N)) (Finset.mem_univ i))
    have hh' : 2 * Real.pi * 1 ≤ 2 * Real.pi * |((j i).valMinAbs : ℝ)| :=
      mul_le_mul_of_nonneg_left hmi (by positivity)
    have hh := pow_le_pow_left₀ (show 0 ≤ (2 * Real.pi * 1) / (N : ℝ) by positivity)
      (div_le_div_of_nonneg_right hh' hN.le) 2
    simpa only [mul_one, div_pow, mul_pow, sq_abs] using hh
  have hh : 2 * (N : ℝ)⁻¹ ^ 2 ≤ (2 * Real.pi / (N : ℝ)) ^ 2 / 4 := by
    have hπ : 2 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    have h := mul_le_mul_of_nonneg_right hπ (sq_nonneg ((N : ℝ)⁻¹))
    linarith only [h, show (2 * Real.pi / (N : ℝ)) ^ 2 / 4 =
      Real.pi ^ 2 * ((N : ℝ)⁻¹) ^ 2 by ring]
  exact hh.trans ((div_le_div_of_nonneg_right hp (by norm_num)).trans (S9.TwoMassesLocal.torus_dispersion j).1)

private theorem alias_sum_one (s : ℕ) (hs : s = 1) (q : Fin 4 → ℝ) (ν t : ℝ) :
    (∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 / aliasA s ν t q k) =
      (ν * omegaSymbol q / (1 - omegaSymbol q / 64) + t)⁻¹ := by
  subst s
  have hM (k : Fin 4 → Fin 1) : aliasMomentum 1 q k = q := by
    ext i
    simp only [aliasMomentum, Fin.fin_one_eq_zero (k i), Fin.val_zero, Nat.cast_zero, mul_zero,
      add_zero, Nat.cast_one, div_one]
  have hF (p : ℝ) : aliasFactor 1 p = 1 := by
    simp only [aliasFactor, Nat.cast_one, one_mul]
    split_ifs with hs
    · have hcos : Real.cos (p / 2) ≠ 0 := by
        intro hz
        have hsq := Real.sin_sq_add_cos_sq (p / 2)
        rw [hs, hz] at hsq
        norm_num at hsq
      exact div_self hcos
    · exact div_self hs
  simp only [aliasF, hF, Finset.prod_const_one, one_pow, aliasA, hM, Nat.cast_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const_one,
    one_nsmul, one_div]

private theorem ref_zero_eigen (ha : GaussianReference.alias.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (he : Even N)
    (j x : TorusSite N) :
    ∑ y, (refCov b 0 N (1 / 2) ((N : ℝ)⁻¹ ^ 2) x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      ((((1 / 2 : ℝ) * omegaSymbol (torusMomentum j) /
        (1 - omegaSymbol (torusMomentum j) / 64) + (N : ℝ)⁻¹ ^ 2)⁻¹ : ℝ) : ℂ) *
        Complex.exp (wavePhase j x * Complex.I) := by
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h := ha b hb ho N he 0 (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 2)
    ((N : ℝ)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hN0) _) j x
  rw [alias_sum_one _ (pow_zero b)] at h
  simpa only [tau, Finset.range_zero, Finset.sum_empty, zero_add] using h

private theorem fourier_form (hf : TorusFourier.Stmt) {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (eig : TorusSite N → ℝ)
    (hA : ∀ j x, ∑ y, (A x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      (eig j : ℂ) * Complex.exp (wavePhase j x * Complex.I)) (v : TorusField N) :
    v ⬝ᵥ (A *ᵥ v) = ((N : ℝ) ^ 4)⁻¹ *
      ∑ j, eig j * ‖torusFourier (fun x => (v x : ℂ)) j‖ ^ 2 := by
  have he := congrArg Complex.re (((hf N).2.2.2 A (fun j => (eig j : ℂ)) hA).2 v)
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] using he

/-- At scale zero the infrared bound dominates every nonconstant mode
by the reference with stiffness one half and mass equal to the inverse squared side. -/
private theorem first_form_le (hd : DataGibbsIsProbability.Stmt) (hi : InfraredBound.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (he : Even N)
    {g mass : ℝ} (hg : 0 < g) (v : TorusField N) (hv : ∑ x, v x = 0) :
    let B := smoothing N
    let A := B * covariance_secondMoments (torusGibbs N mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
    v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (refCov b 0 N (1 / 2) ((N : ℝ)⁻¹ ^ 2) *ᵥ v) := by
  intro B A
  let ω (j : TorusSite N) := omegaSymbol (torusMomentum j)
  let β (j : TorusSite N) := 1 - ω j / 64
  let G (j : TorusSite N) := ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g
  let e (j : TorusSite N) := β j ^ 2 * G j + β j / 64
  let q (j : TorusSite N) := ((1 / 2 : ℝ) * ω j / β j + (N : ℝ)⁻¹ ^ 2)⁻¹
  have hA (j x : TorusSite N) : ∑ y, (A x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      (e j : ℂ) * Complex.exp (wavePhase j x * Complex.I) := by
    exact congrFun (covariance_first_symbol mass g (twoMasses_spinPair_integrable hd hg mass) j) x
  have hR (j x : TorusSite N) : ∑ y, (refCov b 0 N (1 / 2) ((N : ℝ)⁻¹ ^ 2) x y : ℂ) *
      Complex.exp (wavePhase j y * Complex.I) = (q j : ℂ) * Complex.exp (wavePhase j x * Complex.I) :=
    ref_zero_eigen ha hb ho he j x
  rw [fourier_form hf _ e hA, fourier_form hf _ q hR]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  by_cases hj : j = 0
  · subst j
    have hz : torusFourier (fun x => (v x : ℂ)) 0 = 0 := by
      rw [← Complex.ofReal_zero, ← hv, Complex.ofReal_sum, torusFourier]
      simp only [wavePhase, Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero,
        Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, mul_zero]
  · have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hω : 0 < ω j := (show 0 < 2 * (N : ℝ)⁻¹ ^ 2 by positivity).trans_le (dispersion_gap hj)
    have hβ : 0 < β j := by dsimp [β]; linarith only [(S9.TwoMassesLocal.torus_dispersion j).2.2]
    have hβ₁ : β j ≤ 1 := by dsimp [β]; linarith only [hω]
    have hg' : G j ≤ (ω j)⁻¹ :=
      S9.TwoMassesLocal.spin_wave_infrared hi hg he mass (spin_coord_L2 hd hg) hj
    have he' : e j ≤ β j / ω j := by
      change β j ^ 2 * G j + β j / 64 ≤ _
      refine (add_le_add_left (mul_le_mul_of_nonneg_left hg' (sq_nonneg (β j))) (β j / 64)).trans_eq ?_
      dsimp [β]
      field_simp [hω.ne']
      ring
    have harg : 0 < (1 / 2 : ℝ) * ω j / β j + (N : ℝ)⁻¹ ^ 2 := by positivity
    have hle : (1 / 2 : ℝ) * ω j / β j + (N : ℝ)⁻¹ ^ 2 ≤ ω j / β j := by
      have ha' := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hω.le hβ₁)
      have hd' := dispersion_gap hj
      change 2 * (N : ℝ)⁻¹ ^ 2 ≤ ω j at hd'
      rw [mul_div_assoc]
      linarith only [ha', hd']
    have hq : β j / ω j ≤ q j := by
      rw [← inv_div]
      exact inv_anti₀ harg hle
    exact mul_le_mul_of_nonneg_right (he'.trans hq) (sq_nonneg _)

private theorem form_sandwich {X Y : Type*} [Fintype X] [Fintype Y]
    (w : Y → ℝ) (A : Matrix Y X ℝ) (C : Matrix X X ℝ) :
    w ⬝ᵥ ((A * C * Aᵀ) *ᵥ w) = (Aᵀ *ᵥ w) ⬝ᵥ (C *ᵥ (Aᵀ *ᵥ w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private theorem centered_blockAdj {b N : ℕ} [NeZero b] [NeZero N] (ho : Odd b)
    (v : TorusField N) (hv : ∑ x, v x = 0) : ∑ x, ((blockAvg b N)ᵀ *ᵥ v) x = 0 := by
  rw [← dotProduct_one, dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  change v ⬝ᵥ (blockAvg b N *ᵥ fun _ => 1) = 0
  rw [blockAvg_const gaussianReferencePlaneWave b N ho]
  simp only [dotProduct, ← Finset.sum_mul, hv, zero_mul]

private theorem transfer_reference_side (b m L N : ℕ) [NeZero b] [NeZero L] [NeZero N]
    (h : L = N) :
    (refCov b m L (1 / 2) ((L : ℝ)⁻¹ ^ 2)).submatrix (siteCast h.symm) (siteCast h.symm) =
      refCov b m N (1 / 2) ((N : ℝ)⁻¹ ^ 2) := by
  subst N
  rfl

private theorem form_transport {L N : ℕ} [NeZero L] [NeZero N] (h : L = N)
    (A : Matrix (TorusSite L) (TorusSite L) ℝ) (v : TorusField N) :
    v ⬝ᵥ ((A.submatrix (siteCast h.symm) (siteCast h.symm)) *ᵥ v) =
      (v ∘ siteCast h) ⬝ᵥ (A *ᵥ (v ∘ siteCast h)) := by
  subst N
  rfl

private theorem level_succ_form_le (hc : LevelLawChain.Stmt) (hr : ReferenceChain.Stmt)
    {b Q M j : ℕ} [NeZero b] [NeZero Q] {g mass : ℝ} (hg : 0 < g) (ho : Odd b) (hj : j + 1 ≤ M)
    (hprev : ∀ i, MemLp (fun φ => φ i) 2 (levelLaw b Q M mass g j))
    (hprevForm : ∀ v : TorusField (levelSide Q b M j), (∑ x, v x) = 0 →
      v ⬝ᵥ (covariance_secondMoments (levelLaw b Q M mass g j) *ᵥ v) ≤
        v ⬝ᵥ (refCov b j (levelSide Q b M j) (1 / 2) ((levelSide Q b M j : ℝ)⁻¹ ^ 2) *ᵥ v))
    (v : TorusField (levelSide Q b M (j + 1))) (hv : ∑ x, v x = 0) :
    v ⬝ᵥ (covariance_secondMoments (levelLaw b Q M mass g (j + 1)) *ᵥ v) ≤
      v ⬝ᵥ (refCov b (j + 1) (levelSide Q b M (j + 1)) (1 / 2)
        ((levelSide Q b M (j + 1) : ℝ)⁻¹ ^ 2) *ᵥ v) := by
  let N := levelSide Q b M (j + 1)
  let L := levelSide Q b M j
  let q : L = b * N := levelSide_succ Q b M j hj
  let A := blockAvg b N
  let w := Aᵀ *ᵥ v
  let C := covariance_secondMoments (levelLaw b Q M mass g j)
  let R := refCov b j L (1 / 2) ((L : ℝ)⁻¹ ^ 2)
  have hw : ∑ x, (w ∘ siteCast q) x = 0 := by
    calc
      _ = ∑ x, w x := Fintype.sum_equiv (siteCast q) _ _ (fun _ => rfl)
      _ = _ := centered_blockAdj ho v hv
  have hp := hprevForm (w ∘ siteCast q) hw
  change _ ≤ (w ∘ siteCast q) ⬝ᵥ (R *ᵥ (w ∘ siteCast q)) at hp
  rw [← form_transport q C w, ← form_transport q R w] at hp
  have ht : 0 < ((b * N : ℕ) : ℝ)⁻¹ ^ 2 :=
    pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))) _
  have hs : (b : ℝ) ^ 2 * (((b * N : ℕ) : ℝ)⁻¹ ^ 2) = (N : ℝ)⁻¹ ^ 2 := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne b)]
  have he := (hr b ho N j (1 / 2) (((b * N : ℕ) : ℝ)⁻¹ ^ 2) (by norm_num) ht).1
  rw [hs, ← transfer_reference_side b j L (b * N) q] at he
  rw [covariance_level_succ_moments hc hg hj hprev, he]
  change v ⬝ᵥ ((A * C.submatrix (siteCast q.symm) (siteCast q.symm) * Aᵀ + 1) *ᵥ v) ≤
    v ⬝ᵥ ((A * R.submatrix (siteCast q.symm) (siteCast q.symm) * Aᵀ + 1) *ᵥ v)
  simp only [Matrix.add_mulVec, dotProduct_add, form_sandwich, Matrix.one_mulVec]
  exact add_le_add_left hp _

private theorem level_form_le (hc : LevelLawChain.Stmt) (hd : DataGibbsIsProbability.Stmt)
    (hi : InfraredBound.Stmt) (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hr : ReferenceChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q)
    {g mass : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    ∀ v : TorusField (levelSide Q b M j), (∑ x, v x) = 0 →
      v ⬝ᵥ (covariance_secondMoments (levelLaw b Q M mass g j) *ᵥ v) ≤
        v ⬝ᵥ (refCov b j (levelSide Q b M j) (1 / 2) ((levelSide Q b M j : ℝ)⁻¹ ^ 2) *ᵥ v) := by
  induction j with
  | zero =>
    intro v hv
    rw [covariance_level_zero_moments hc hg (spin_coord_L2 hd hg)]
    exact first_form_le hd hi ha hf hb ho (hQ.mul_right _) hg v hv
  | succ j ih =>
    exact level_succ_form_le hc hr hg ho hj
      (level_coord_L2 hc hd hg j (Nat.le_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))

/-- The arithmetic mean of the spins on a torus. -/
@[expose] public noncomputable def twoMassesFieldMean {N : ℕ} [NeZero N] (φ : TorusField N) : ℝ :=
    ((N : ℝ) ^ 4)⁻¹ * twoMassesSpinSum φ

private theorem torus_count_real (N : ℕ) [NeZero N] : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 4 := by
  simp [TorusSite, ZMod.card]

private theorem secondMoments_form {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    (hμ : ∀ i, MemLp (fun φ => φ i) 2 μ) (v : X → ℝ) :
    (∫ φ, (v ⬝ᵥ φ) ^ 2 ∂μ) = v ⬝ᵥ ((covariance_secondMoments μ) *ᵥ v) := by
  classical
  have he (φ : X → ℝ) : (v ⬝ᵥ φ) ^ 2 = ∑ j, ∑ i, v i * (φ i * φ j) * v j := by
    rw [dotProduct, pow_two, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  have hi (i j : X) : Integrable (fun φ => v i * (φ i * φ j) * v j) μ :=
    (((hμ i).integrable_mul (hμ j)).const_mul (v i)).mul_const (v j)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun i _ => hi i _), integral_mul_const, integral_const_mul]
  rw [Matrix.dot_mulVec_eq_sum_sum]
  rfl

private theorem form_le_of_entry_abs {X : Type*} [Fintype X] (A : Matrix X X ℝ) (v : X → ℝ)
    {C : ℝ} (_hC : 0 ≤ C) (hA : ∀ x y, |A x y| ≤ C) :
    v ⬝ᵥ (A *ᵥ v) ≤ C * (∑ x, |v x|) ^ 2 := by
  rw [Matrix.dot_mulVec_eq_sum_sum, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ |v i * A i j * v j| := le_abs_self _
    _ = (|v i| * |v j|) * |A i j| := by simp only [abs_mul]; ring
    _ ≤ (|v i| * |v j|) * C := mul_le_mul_of_nonneg_left (hA i j) (by positivity)
    _ = _ := by ring

/-- Uniform second moments of the centered level field, as in paper lines 2841–2847. -/
public theorem twoMasses_centered_L2_bound (hc : LevelLawChain.Stmt)
    (hd : DataGibbsIsProbability.Stmt) (hi : InfraredBound.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hr : ReferenceChain.Stmt) (hG : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], 3 ≤ b → Odd b → Even Q →
      ∀ (mass g : ℝ), 0 < g → ∀ j ≤ M, ∀ x : TorusSite (levelSide Q b M j),
        Integrable (fun φ => (φ x - twoMassesFieldMean φ) ^ 2) (levelLaw b Q M mass g j) ∧
        ∫ φ, (φ x - twoMassesFieldMean φ) ^ 2 ∂levelLaw b Q M mass g j ≤ B := by
  obtain ⟨_, _, B, hB, hG⟩ := hG
  refine ⟨4 * B, by positivity, ?_⟩
  intro b Q M _ _ hb ho hQ mass g hg j hj x
  let N := levelSide Q b M j
  let v : TorusField N := Pi.single x 1 - ((N : ℝ) ^ 4)⁻¹ • 1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he (φ : TorusField N) : v ⬝ᵥ φ = φ x - twoMassesFieldMean φ := by
    rw [show v = _ from rfl, sub_dotProduct, smul_dotProduct, single_dotProduct,
      one_mul, one_dotProduct, twoMassesFieldMean, twoMassesSpinSum, smul_eq_mul]
  have hv : ∑ x, v x = 0 := by
    rw [← dotProduct_one, he]
    simp only [Pi.one_apply, twoMassesFieldMean, twoMassesSpinSum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, torus_count_real, mul_one]
    rw [inv_mul_cancel₀ (pow_ne_zero _ hN0), sub_self]
  have habs : ∑ x, |v x| ≤ 2 := by
    calc
      _ ≤ ∑ y, (|(Pi.single x 1 : TorusField N) y| + ((N : ℝ) ^ 4)⁻¹) :=
        Finset.sum_le_sum fun y _ => by
          simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
          have hp : (0 : ℝ) ≤ ((N : ℝ) ^ 4)⁻¹ := by positivity
          have ha' := abs_add_le ((Pi.single x 1 : TorusField N) y) (-((N : ℝ) ^ 4)⁻¹)
          rw [abs_neg, abs_of_nonneg hp, ← sub_eq_add_neg] at ha'
          exact ha'
      _ = _ := by
        have hsingle (y : TorusSite N) :
            |(Pi.single x 1 : TorusField N) y| = (Pi.single x 1 : TorusField N) y := by
          rw [abs_of_nonneg]; simp [Pi.single_apply, apply_ite]
        simp only [Finset.sum_add_distrib, hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          torus_count_real, mul_inv_cancel₀ (pow_ne_zero _ hN0)]
        norm_num [Pi.single_apply]
  have hh := level_coord_L2 hc hd (b := b) (Q := Q) (M := M) (mass := mass) hg j hj
  have hIR : 1 ≤ ((N : ℝ)⁻¹ ^ 2) * (N : ℝ) ^ 2 := by
    rw [inv_pow (N : ℝ) 2, inv_mul_cancel₀ (pow_ne_zero _ hN0)]
  have ht : (N : ℝ)⁻¹ ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := by
    have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
    exact ⟨pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))) _,
      pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ hN₁)⟩
  have hcov := ((hG b hb ho).1 N (hQ.mul_right _) j (1 / 2)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 2) _ ht).2.2.2.2.2.2.2.1 hIR
  have hCov (y z : TorusSite N) : |refCov b j N (1 / 2) ((N : ℝ)⁻¹ ^ 2) y z| ≤ B :=
    (hcov y z).trans (div_le_self hB.le (one_le_pow₀ (by
      have hh : 0 ≤ torusDist y z := Real.sqrt_nonneg _
      linarith) : 1 ≤ (1 + torusDist y z) ^ 2))
  refine ⟨by simpa only [he] using (linear_memLp hh v).integrable_sq, ?_⟩
  simp_rw [← he]
  rw [secondMoments_form hh]
  exact (level_form_le hc hd hi ha hf hr (b := b) (Q := Q) (M := M) (mass := mass) hb ho hQ hg j hj v hv).trans
    ((form_le_of_entry_abs _ v hB.le hCov).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) habs 2)
        hB.le).trans_eq (by ring)))

end Phi44.Proofs
