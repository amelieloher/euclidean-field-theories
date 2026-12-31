module

public import SigmaModel.Proofs.Cal.ScalarShort.Regular
public import SigmaModel.Proofs.Cal.ScalarShort.History
public import SigmaModel.Proofs.Cal.ScalarShort.SpinMoments
public import SigmaModel.Proofs.Cal.ScalarShort.Grid
public import SigmaModel.Proofs.Cal.ScalarLong.Test
public import SigmaModel.Proofs.Cal.BondStep.Restart
public import SigmaModel.Proofs.Cal.BondStep.Moments

/-!
# Centered reverse fluctuations for CalScalarShort, P2:L5025–5029

Apply the regular moment bound with square weights, use the history coupling to compare
centered observables, and integrate the pointwise bound over the coarse field.
-/

public section

namespace SigmaModel.CalScalarShort

open MeasureTheory ProbabilityTheory Compact Stiff Cal Grad
open scoped ENNReal NNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

theorem average_lp_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j)
    (f : Ω → s.LevelSite true i → F) (M : ℝ)
    (h : fieldLpLe μ p f M) :
    MemLp (fun q => average s hs true i j (f q) y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun q => average s hs true i j (f q) y) ≤ M := by
  let A := descendants s hs true i j {y}
  have hA : (0 : ℝ) < A.card := by
    exact_mod_cast (CalScalarLong.card_descendants_pos (hs := hs) hij y)
  have he : (fun q => average s hs true i j (f q) y) =
      fun q => ∑ x ∈ A, ((A.card : ℝ)⁻¹) • f q x := by
    funext q
    exact Finset.smul_sum
  rw [he]
  obtain ⟨hm, hb⟩ := CalScalarRelativeTail.euclidLp_sum_smul_le hp A
    (fun _ => (A.card : ℝ)⁻¹) (fun _ => M) (fun x q => f q x)
    (fun x _ => (h x).1) (fun x _ => (h x).2)
  refine ⟨hm, hb.trans_eq ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, abs_of_pos (inv_pos.mpr hA), ← mul_assoc,
    mul_inv_cancel₀ hA.ne', one_mul]

private theorem center_bound {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {f : Ω → F} (hf : MemLp f (p : ℝ≥0∞) μ) :
    ‖∫ q, f q ∂μ‖ ≤ euclidLp μ p f := by
  have hnorm : ∫ q, ‖f q‖ ∂μ = euclidLp μ 1 f := by
    rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable, euclidLp, ENNReal.coe_one,
      eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact (norm_integral_le_integral_norm f).trans (hnorm ▸
    CalScalarLong.euclidLp_mono_exponent hp hf)

private theorem transfer_center {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → F}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hδ : MemLp (fun q => g q-f q) (p : ℝ≥0∞) μ)
    (hF : MemLp (fun q => f q-∫ z, f z ∂μ) (p : ℝ≥0∞) μ) :
    MemLp (fun q => g q-∫ z, g z ∂μ) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun q => g q-∫ z, g z ∂μ) ≤
        euclidLp μ p (fun q => f q-∫ z, f z ∂μ) + 2*euclidLp μ p (fun q => g q-f q) := by
  let a := fun q => f q-∫ z, f z ∂μ
  let b := fun q => g q-f q
  let c := (∫ z, f z ∂μ) - (∫ z, g z ∂μ)
  have hrep : (fun q => g q-∫ z, g z ∂μ) = fun q => (a q+b q)+c := by
    funext q
    dsimp [a,b,c]
    abel
  rw [hrep]
  have hC : MemLp (fun _ : Ω => c) (p : ℝ≥0∞) μ := memLp_const _
  refine ⟨(hF.add hδ).add hC, (CalScalarLong.euclidLp_add_le hp (hF.add hδ) hC).trans ?_⟩
  have he : ‖c‖ ≤ euclidLp μ p b := by
    have hc : c = -(∫ q, b q ∂μ) := by
      dsimp [c,b]
      rw [integral_sub hg hf, neg_sub]
    rw [hc, norm_neg]
    exact center_bound hp hδ
  have hCc : euclidLp μ p (fun _ : Ω => c) ≤ euclidLp μ p b :=
    CalScalarLong.euclidLp_le_of_bound p (by fun_prop) ((norm_nonneg _).trans he) (fun _ => he)
  linarith only [hCc, CalScalarLong.euclidLp_add_le hp hF hδ]

private theorem spin_average_weights (n : ℕ) (p : ℝ≥0) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I],
      ∀ (μ : Measure (Config I n)) [IsProbabilityMeasure μ]
      (chartSet : Set (Config I n)) (S : ℝ), 0 ≤ S →
      (∀ G : Config I n → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart chartSet) →
        varL2 μ G ≤ S * ∫ q, ∑ x, complexSiteSq G q x ∂μ) →
      ∀ A : Finset I, let f := fun q : Config I n =>
        ((A.card : ℝ)⁻¹) • ∑ x ∈ A, (q x : Amb n)
      MemLp (fun q => f q-∫ z, f z ∂μ) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun q => f q-∫ z, f z ∂μ) ≤ C * Real.sqrt (S/A.card) := by
  obtain ⟨C, hC, h⟩ := spin_average_lp_of_poincare n p hp
  refine ⟨C, hC, ?_⟩
  intro I _ _ μ _ chartSet S hS hP A f
  let w := fun x : I => if x ∈ A then (A.card : ℝ)⁻¹ else 0
  have he : (fun q : Config I n => ∑ x, w x • (q x : Amb n)) = f := by
    funext q
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.smul_sum.symm
  have hw : ∑ x, (w x)^2 = (A.card : ℝ)⁻¹ := by
    by_cases hA : A.card = 0
    · have : A = ∅ := Finset.card_eq_zero.mp hA
      simp [w, this]
    · have hA' : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA
      simp only [w, ite_pow, zero_pow two_ne_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
  have hh := h μ chartSet w S hS hP
  dsimp only at hh
  simp_rw [congrFun he, hw, ← div_eq_mul_inv] at hh
  exact hh

private theorem centered_pair {p : ℝ≥0} (hp : 1 ≤ p) (i : Fin s.J) {j : Fin (s.J+1)}
    (hij : i.succ ≤ j) (y : s.LevelSite true j)
    {μ : Measure (Level s true i.castSucc × Level s true i.castSucc)}
    [IsProbabilityMeasure μ] {Cm Cδ : ℝ}
    (hδ : ∀ x, MemLp (fun z => (z.2 x : Amb s.n) - z.1 x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => (z.2 x : Amb s.n) - z.1 x) ≤ Cδ)
    (hM : let F := fun q : Level s true i.castSucc =>
        average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
      MemLp (fun q => F q-∫ q', F q' ∂μ.map Prod.fst) (p : ℝ≥0∞) (μ.map Prod.fst) ∧
        euclidLp (μ.map Prod.fst) p (fun q => F q-∫ q', F q' ∂μ.map Prod.fst) ≤ Cm) :
    let F := fun q : Level s true i.castSucc =>
      average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
    MemLp (fun q => F q-∫ q', F q' ∂μ.map Prod.snd) (p : ℝ≥0∞) (μ.map Prod.snd) ∧
      euclidLp (μ.map Prod.snd) p (fun q => F q-∫ q', F q' ∂μ.map Prod.snd) ≤ Cm+2*Cδ := by
  intro F
  have hFm : Measurable F := CalScalarLong.measurable_average_spin _ _ _
  have hf := Integrable.of_bound (hFm.comp measurable_fst).aestronglyMeasurable 1
    (ae_of_all μ fun q => CalScalarLong.norm_average_spin i.castSucc j q.1 y)
  have hg := Integrable.of_bound (hFm.comp measurable_snd).aestronglyMeasurable 1
    (ae_of_all μ fun q => CalScalarLong.norm_average_spin i.castSucc j q.2 y)
  let a := fun q : Level s true i.castSucc × Level s true i.castSucc => F q.1
  let b := fun q : Level s true i.castSucc × Level s true i.castSucc => F q.2
  have ha : (∫ q', F q' ∂μ.map Prod.fst) = ∫ q', a q' ∂μ :=
    integral_map measurable_fst.aemeasurable hFm.aestronglyMeasurable
  have hb : (∫ q', F q' ∂μ.map Prod.snd) = ∫ q', b q' ∂μ :=
    integral_map measurable_snd.aemeasurable hFm.aestronglyMeasurable
  have hdiff : (fun q => b q-a q) = fun q =>
      average s hs true i.castSucc j (fun x => (q.2 x : Amb s.n)-q.1 x) y := by
    funext q
    unfold Cal.average
    dsimp only [a,b,F]
    rw [Finset.sum_sub_distrib, smul_sub]
    rfl
  have hCA := average_lp_le (hs := hs) hp ((Fin.castSucc_le_succ i).trans hij) y _ Cδ hδ
  rw [← hdiff] at hCA
  obtain ⟨hm, hL⟩ := hM
  change MemLp (fun q => F q-∫ q', F q' ∂μ.map Prod.fst) _ _ at hm
  change euclidLp (μ.map Prod.fst) p (fun q => F q-∫ q', F q' ∂μ.map Prod.fst) ≤ _ at hL
  have hMp : Measurable (fun q => F q-∫ q', F q' ∂μ.map Prod.fst) := hFm.sub measurable_const
  have hm' := (memLp_map_measure_iff hMp.aestronglyMeasurable measurable_fst.aemeasurable).mp hm
  have hL' := CalBondStep.lp_map (μ := μ) (p := p) measurable_fst hMp
  change MemLp (fun q => a q-∫ q', F q' ∂μ.map Prod.fst) _ _ at hm'
  change euclidLp (μ.map Prod.fst) p _ =
    euclidLp μ p (fun q => a q-∫ q', F q' ∂μ.map Prod.fst) at hL'
  have hL'' := hL'.symm.trans_le hL
  rw [ha] at hm' hL''
  obtain ⟨hp', hpB⟩ := transfer_center hp hf hg hCA.1 hm'
  have hB' : Measurable (fun q => F q-∫ q', F q' ∂μ.map Prod.snd) := hFm.sub measurable_const
  have hmB := memLp_map_measure_iff (μ := μ) (p := (p : ℝ≥0∞))
    hB'.aestronglyMeasurable measurable_snd.aemeasurable
  refine ⟨hmB.mpr (by
    change MemLp (fun q => b q-∫ q', F q' ∂μ.map Prod.snd) _ _
    rw [hb]
    exact hp'), ?_⟩
  rw [CalBondStep.lp_map (μ := μ) measurable_snd hB']
  change euclidLp μ p (fun q => b q-∫ q', F q' ∂μ.map Prod.snd) ≤ _
  rw [hb]
  exact hpB.trans (add_le_add hL'' (mul_le_mul_of_nonneg_left hCA.2 zero_le_two))


private theorem arithmetic_scale {b b' C : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hb' : 0 < b')
    (hbb : b' ≤ 2*b) (i : Fin s.J) {j : Fin (s.J+1)} (hij : i.succ ≤ j)
    (y : s.LevelSite true j) :
    Real.sqrt (C*(s.L:ℝ)^2/b/(descendants s hs true i.castSucc j {y}).card) ≤
      2 * Real.sqrt C * (spinNoise b' / (s.L : ℝ)^(j.val-i.succ.val)) := by
  let l := (s.L : ℝ)^(j.val-i.succ.val)
  have hL : 0 < (s.L : ℝ) := by exact_mod_cast (show 0 < s.L by have := hs.2.1; omega)
  have hl : 0 < l := pow_pos hL _
  have hdiff : j.val-i.castSucc.val = (j.val-i.succ.val)+1 := by
    have h : i.succ.val ≤ j.val := hij
    change i.val+1 ≤ j.val at h
    change j.val-i.val = (j.val-(i.val+1))+1
    omega
  rw [reference_descendants_card hs ((Fin.castSucc_le_succ i).trans hij), Nat.cast_pow,
    Nat.cast_pow, hdiff, pow_succ]
  change Real.sqrt (C*(s.L:ℝ)^2/b/(l*s.L)^2) ≤ _
  have he : C*(s.L:ℝ)^2/b/(l*s.L)^2 = C/b/(l^2) := by
    field_simp
  rw [he, Real.sqrt_div (div_nonneg hC hb.le), Real.sqrt_div hC, Real.sqrt_sq hl.le]
  change Real.sqrt C / Real.sqrt b / l ≤ 2 * Real.sqrt C * ((Real.sqrt b')⁻¹ / l)
  have hs1 := Real.sqrt_pos.mpr hb
  have hs2 := Real.sqrt_pos.mpr hb'
  have hbs : Real.sqrt b' ≤ 2*Real.sqrt b := by
    refine (Real.sqrt_le_sqrt (hbb.trans (show 2*b ≤ 4*b by linarith))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdiv : (Real.sqrt b)⁻¹ ≤ 2*(Real.sqrt b')⁻¹ := by
    field_simp
    exact hbs.trans_eq (mul_comm _ _)
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg C))
      (inv_nonneg.mpr hl.le)

/-- Centered fluctuation of the arithmetic average under a supported reverse run. -/
theorem exists_fluctuation (hr : r.Valid) {C H₀ : ℝ} (hC : 0 < C) (hH₀ : 1 ≤ H₀)
    (reg : ResidualPoincare r C H₀) :
    ∃ H₁ : ℝ, 1 ≤ H₁ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ K : ℝ, 0 < K ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₁ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ w ν,
      Cal.Supported ν (levelSupport D r.t true w) →
      ∀ (i : Fin s.J) (j : Fin (s.J+1)), i.succ ≤ j → j ≤ w →
        let g := spinNoise (D.b (i.val+1 : ℕ))
        fieldLpLe (E.restart w ν) p (fun v y =>
          let F := fun q : Level s true i.castSucc =>
            average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
          F (v.v i.castSucc) - ∫ q, F q ∂E.reverse.steps i (v.v i.succ))
          (K*(g/(s.L : ℝ)^(j.val-i.succ.val) + g^2)) := by
  obtain ⟨Hu, hHu, undo⟩ := exists_undo r hr
  refine ⟨max H₀ Hu, hH₀.trans (le_max_left _ _), fun p hp => ?_⟩
  obtain ⟨Cu, hCu, undo⟩ := undo p hp
  obtain ⟨Cr, hCr, mom⟩ := spin_average_weights r.n p hp
  refine ⟨2*Cr*Real.sqrt C+4*Cu, by positivity, ?_⟩
  intro s hs D hH E hE w ν hν i j hij hjw g y
  let X := Level s true i.castSucc
  let Y := Level s true i.succ
  let F := fun q : X => average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
  let K : Kernel Y X := E.reverse.steps i
  let U := fun z : Y × X => F z.2 - ∫ q, F q ∂K z.1
  have hF : Measurable F := CalScalarLong.measurable_average_spin _ _ _
  have hU : Measurable U := (hF.comp measurable_snd).sub
    ((hF.stronglyMeasurable.integral_kernel (κ := K)).measurable.comp measurable_fst)
  have hM := hE.2.2.2.1
  have hL := hE.2.2.2.2.2.1
  have hK : IsMarkovKernel K := hM.2.2.2.1 i
  obtain ⟨ν', hν', hpair⟩ := CalBondStep.restart_pair hM hL
    (fun i V hV => CalScalarRelative.downKernel_support hE i V hV)
    i w (hij.trans hjw) ν hν
  have := hν'.1
  have hpair' : (E.restart w ν).map (fun z => (z.v i.succ,z.v i.castSucc)) = ν' ⊗ₘ K := hpair
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hb := hclock.1.2.2.1 i.val i.isLt.le
  have hb' := hclock.1.2.2.1 (i.val+1) i.isLt
  have hbb : D.b (i.val+1 : ℕ) ≤ 2*D.b i.val := by
    have h := (div_le_iff₀ hb).mp (hclock.1.2.2.2 i.val i.isLt).2
    exact mod_cast h
  let ell := (s.L : ℝ)^(j.val-i.succ.val)
  have hgn : 0 ≤ g := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let M := (2*Cr*Real.sqrt C+4*Cu)*(g/ell + g^2)
  have hM0 : 0 ≤ M := by dsimp [M,ell]; positivity
  have hpoint : ∀ V ∈ levelSupport D r.t true i.succ,
      MemLp (fun q => U (V,q)) (p : ℝ≥0∞) (K V) ∧
        euclidLp (K V) p (fun q => U (V,q)) ≤ M := by
    intro V hV
    obtain ⟨hprob, hP⟩ := reg s hs D ((le_max_left _ _).trans hH) hE.1 i V hV
    obtain ⟨J, hJ, hJ1, hJ2, hJδ⟩ :=
      undo s hs D ((le_max_right _ _).trans hH) E hE i V hV hprob
    let G := s.grid hs true i
    let A : Finset G.X := descendants s hs true i.castSucc j {y}
    let S := C*(s.L:ℝ)^2/(D.b i.val)
    have hn : s.n = r.n := hE.1.1
    rw [← hn] at mom
    let νreg : Measure (Config G.X s.n) := Cal.residual D r i V
    have : IsProbabilityMeasure νreg := hprob
    have hRS := mom νreg (chart r.t.τ) S (by dsimp [S]; positivity) hP A
    let T := Cr*Real.sqrt (S/(A.card:ℝ))
    have hF' : MemLp (fun q => F q-∫ q', F q' ∂J.map Prod.fst) (p : ℝ≥0∞) (J.map Prod.fst) ∧
        euclidLp (J.map Prod.fst) p (fun q => F q-∫ q', F q' ∂J.map Prod.fst) ≤ T := by
      rw [hJ1]
      exact hRS
    have hJc := centered_pair hp i hij y hJδ hF'
    dsimp only at hJc
    rw [hJ2] at hJc
    refine ⟨hJc.1, hJc.2.trans ?_⟩
    have hS := mul_le_mul_of_nonneg_left
      (arithmetic_scale (hs := hs) hC.le hb hb' hbb i hij y) hCr.le
    change T ≤ Cr*(2*Real.sqrt C*(g/ell)) at hS
    have hgsq : g^2 = (D.b (i.val+1 : ℕ))⁻¹ := by
      change ((Real.sqrt (D.b (i.val+1 : ℕ)))⁻¹)^2 = _
      rw [inv_pow, Real.sq_sqrt hb'.le]
    have hbi : (D.b i.val)⁻¹ ≤ 2*g^2 := by
      rw [hgsq]
      field_simp
      exact hbb.trans_eq (mul_comm _ _)
    have hCu' : 2*(Cu/D.b i.val) ≤ 4*Cu*g^2 := by
      rw [div_eq_mul_inv, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hbi (by positivity)).trans_eq (by ring)
    have hnon : 0 ≤ 4*Cu * (g/ell) + (2*Cr*Real.sqrt C)*g^2 := by
      dsimp [ell]
      positivity
    dsimp [M]
    linarith only [hS, hCu', hnon]
  have hnorm : ∀ᵐ V ∂ν', MemLp (fun q => ‖U (V,q)‖) (p : ℝ≥0∞) (K V) ∧
      euclidLp (K V) p (fun q => ‖U (V,q)‖) ≤ M := by
    filter_upwards [(ae_iff.mpr hν'.2 : ∀ᵐ V ∂ν', V ∈ levelSupport D r.t true i.succ)]
      with V hV
    obtain ⟨hm, hl⟩ := hpoint V hV
    refine ⟨hm.norm, ?_⟩
    unfold euclidLp at hl ⊢
    rw [eLpNorm_norm _ hm.aestronglyMeasurable]
    exact hl
  obtain ⟨hMn, hMb⟩ := CalBondStep.lp_compProd (zero_lt_one.trans_le hp) hU.norm hM0 hnorm
  have hUm := (memLp_norm_iff hU.aestronglyMeasurable).mp hMn
  have hUb : euclidLp (ν' ⊗ₘ K) p U ≤ M := by
    simpa only [euclidLp, eLpNorm_norm _ hUm.aestronglyMeasurable] using hMb
  rw [← hpair'] at hUm hUb
  have hmap : Measurable (fun z : Run s true => (z.v i.succ,z.v i.castSucc)) :=
    (CalScalarLong.measurable_level _).prodMk (CalScalarLong.measurable_level _)
  refine ⟨(memLp_map_measure_iff hU.aestronglyMeasurable hmap.aemeasurable).mp hUm, ?_⟩
  exact (CalBondStep.lp_map hmap hU).symm.trans_le hUb

end

end SigmaModel.CalScalarShort
