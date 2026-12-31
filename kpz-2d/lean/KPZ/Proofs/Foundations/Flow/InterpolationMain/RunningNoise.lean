module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeMoments
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.NoiseStep
import KPZ.Proofs.Foundations.Flow.InterpolationMain.IntegralComparison

/-!
# The running noise drift

Switch the covariance insertions in the one-step expansion to their actual
time by uniform moment estimates for the coefficients and tests.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k n : ℕ} {T : ℝ}

private theorem covariance_comparison {A : Type*} [MeasurableSpace A]
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {Y : ℝ → Ω → ℝ} (hY : TimeMoments P T Y)
    {π : (Fin n → Path) → A} (hπ : Measurable π)
    {J : ℝ → (Fin n → Path) → ℝ} (hmJ : Measurable (Function.uncurry J))
    {K : ℝ} (hK : 0 ≤ K) (hJ : ∀ r X, ‖J r X‖ ≤ K)
    {F : ℝ → A → ℝ} (hmF : Measurable (Function.uncurry F))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hF : ∀ r ∈ Icc 0 T, ∀ X, ‖F r X‖ ≤ B)
    (hDiff : ∀ q : TimeStep T, ∀ X, ‖F q.finish X - F q.start X‖ ≤ D * Real.sqrt q.length) :
    let f := fun r ω => Y r ω * testAt η d v ξ r Λ (fun X => F r (π X) * J r X) ω
    Integrable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod P) ∧
    (fun q : TimeStep T => (∫ ω, Y q.start ω * testAt η d v ξ q.start Λ
      (fun X => F q.start (π X) * ∫ r in q.start..q.finish, J r X) ω ∂P) -
      ∫ r in q.start..q.finish, ∫ ω, f r ω ∂P) =O[⊤] TimeStep.errorRate := by
  intro f
  let G (q : TimeStep T) (r : ℝ) (X : Fin n → Path) := F q.start (π X) * J r X
  let H (r : ℝ) (X : Fin n → Path) := F r (π X) * J r X
  have hmF₀ (r : ℝ) : Measurable (F r) := by
    change Measurable (Function.uncurry F ∘ Prod.mk r)
    exact hmF.comp measurable_prodMk_left
  have hmG (q : TimeStep T) : Measurable (Function.uncurry (G q)) :=
    (((hmF₀ q.start).comp hπ).comp measurable_snd).mul hmJ
  have hmH : Measurable (Function.uncurry H) :=
    (hmF.comp (measurable_fst.prodMk (hπ.comp measurable_snd))).mul hmJ
  have htI (p : AcrossStep T) : p.1.2 ∈ Icc 0 T :=
    ⟨p.1.1.start_nonneg.trans p.2.1.le, p.2.2.trans p.1.1.finish_le⟩
  have hsI (q : TimeStep T) : q.start ∈ Icc 0 T :=
    ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩
  refine ⟨running_test_integrable hξ hd hv hdl hT hw Λ hmH (mul_nonneg hB hK)
    (fun r hr X => by
      change ‖F r (π X) * J r X‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hF r hr _) (hJ r X) (norm_nonneg _) hB)
    hY.measurable hY.size, ?_⟩
  have hZ := hY.size_at hsI
  have hYₜ := hY.size_at htI
  have hYΔ : MomentBound P (fun (p : AcrossStep T) ω => Y p.1.1.start ω - Y p.1.2 ω)
      (fun p => ENNReal.ofReal (Real.sqrt p.1.1.length)) := by
    have h := (hY.increment_at (s := fun p : AcrossStep T => p.1.1.start)
      (t := fun p => p.1.2) (fun p => p.1.1.start_nonneg) (fun p => p.2.1.le)
      (fun p => (htI p).2)).mono_rate
      (b := fun p => ENNReal.ofReal (Real.sqrt p.1.1.length)) fun p =>
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_right p.2.2 _))
    simpa only [neg_sub] using h.neg
  have hb (p : AcrossStep T) (X : Fin n → Path) :
      ‖G p.1.1 p.1.2 X‖ ≤ B * K ∧ ‖H p.1.2 X‖ ≤ B * K := by
    dsimp only [G, H]
    rw [norm_mul, norm_mul]
    exact ⟨mul_le_mul (hF _ (hsI p.1.1) _) (hJ _ X) (norm_nonneg _) hB,
      mul_le_mul (hF _ (htI p) _) (hJ _ X) (norm_nonneg _) hB⟩
  have hGH (p : AcrossStep T) (X : Fin n → Path) :
      ‖G p.1.1 p.1.2 X - H p.1.2 X‖ ≤ D * K * Real.sqrt p.1.1.length := by
    dsimp only [G, H]
    rw [← sub_mul, norm_mul, norm_sub_rev]
    let q : TimeStep T := ⟨p.1.1.start, p.1.2, p.1.1.start_nonneg, p.2.1.le, (htI p).2⟩
    have hq : q.length ≤ p.1.1.length := sub_le_sub_right p.2.2 _
    have hh := (hDiff q (π X)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hD)
    exact (mul_le_mul hh (hJ _ X) (norm_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _))).trans_eq
      (by ring)
  refine (weighted_test_integral_comparison hξ hd hv hdl hT hw Λ
    (u := TimeStep.start) (fun q => ⟨le_rfl, q.ordered⟩) hmG hmH
    (mul_nonneg hB hK) (mul_nonneg hD hK) hb hGH (fun q => hY.slice q.start)
    hY.measurable hZ hYₜ hYΔ).congr_left fun q => ?_
  have e (X : Fin n → Path) : (∫ r in q.start..q.finish, G q r X) =
      F q.start (π X) * ∫ r in q.start..q.finish, J r X :=
    intervalIntegral.integral_const_mul _ _
  simp_rw [e]
  rfl

/-- The three covariance terms in the drift, including the killing multiplier. -/
@[expose] public noncomputable def runningNoiseDrift (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (μ : Fin k → Measure Path)
    (Λ : Measure (Fin n → Path)) (Φ : (Fin k → ℝ) → ℝ)
    (F : ℝ → (Fin n → Path) → ℝ) (E : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  let c := torusPotential η d v l
  let m := massVector η d v ξ μ t ω
  (E t ω * valueCoefficient Φ m) *
    testAt η d v ξ t Λ (fun X => F t X * tupleCovariance c t X) ω
  + ∑ a, (E t ω * gradientCoefficient Φ a m) * testAt η d v ξ t (appendLaw Λ (μ a))
      (fun X => F t (Fin.init X) * appendCovariance c t (Fin.init X) (X (Fin.last n))) ω
  + (∑ a, ∑ b, (E t ω * hessianCoefficient Φ a b m * testAt η d v ξ t Λ (F t) ω) *
      testAt η d v ξ t (pairLaw (μ a) (μ b)) (fun X => c (X 0 t - X 1 t)) ω) / 2

public theorem running_noise_step (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (μ : Fin k → Measure Path) [∀ a, IsProbabilityMeasure (μ a)]
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {Φ : (Fin k → ℝ) → ℝ} (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k))
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ j ≤ 3, ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    {F : ℝ → (Fin n → Path) → ℝ} (hmF : Measurable (Function.uncurry F))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hFb : ∀ t ∈ Icc 0 T, ∀ X, ‖F t X‖ ≤ B)
    (hDiff : ∀ q : TimeStep T, ∀ X, ‖F q.finish X - F q.start X‖ ≤ D * Real.sqrt q.length)
    {E : ℝ → Ω → ℝ} (hE : TimeMoments P T E)
    (hPast : ∀ q : TimeStep T, HasPastVersion P ξ q.start (E q.start)) :
    let V := fun t ω => valueCoefficient Φ (massVector η d v ξ μ t ω)
    let A := fun q : TimeStep T => fun t => testAt η d v ξ t Λ (F q.start)
    let L := runningNoiseDrift η d v ξ μ Λ Φ F E
    Integrable (Function.uncurry L) ((volume.restrict (Icc 0 T)).prod P) ∧
    (fun q => (∫ ω, E q.start ω *
        (V q.finish ω * A q q.finish ω - V q.start ω * A q q.start ω) ∂P) -
      ∫ r in q.start..q.finish, ∫ ω, L r ω ∂P) =O[⊤] TimeStep.errorRate := by
  intro V A L
  let c := torusPotential η d v l
  let M := massVector η d v ξ μ
  let AF (r : ℝ) := testAt η d v ξ r Λ (F r)
  let Y₀ (r : ℝ) (ω : Ω) := E r ω * V r ω
  let Y₁ (a : Fin k) (r : ℝ) (ω : Ω) := E r ω * gradientCoefficient Φ a (M r ω)
  let Y₂ (a b : Fin k) (r : ℝ) (ω : Ω) := E r ω * hessianCoefficient Φ a b (M r ω) * AF r ω
  let J₀ (r : ℝ) (X : Fin n → Path) := tupleCovariance c r X
  let J₁ (r : ℝ) (X : Fin (n + 1) → Path) := appendCovariance c r (Fin.init X) (X (Fin.last n))
  let J₂ (r : ℝ) (X : Fin 2 → Path) := c (X 0 r - X 1 r)
  let L₀ (r : ℝ) (ω : Ω) := Y₀ r ω * testAt η d v ξ r Λ (fun X => F r X * J₀ r X) ω
  let L₁ (a : Fin k) (r : ℝ) (ω : Ω) := Y₁ a r ω *
    testAt η d v ξ r (appendLaw Λ (μ a)) (fun X => F r (Fin.init X) * J₁ r X) ω
  let L₂ (a b : Fin k) (r : ℝ) (ω : Ω) := Y₂ a b r ω *
    testAt η d v ξ r (pairLaw (μ a) (μ b)) (J₂ r) ω
  have hAF : TimeMoments P T AF :=
    test_timeMoments hξ hd hv hdl hT hw Λ hmF hB hD hFb hDiff
  have hcoef {j : ℕ} (hj : j < 3) (w : Fin j → Fin k → ℝ) (hw' : ∀ i, ‖w i‖ ≤ 1) :=
    massCoefficient_timeMoments hξ hd hv hdl hT hw μ hf hC hg hj w hw'
  have hY₀ : TimeMoments P T Y₀ := hE.mul (hcoef (show 0 < 3 by decide)
    (fun i : Fin 0 => i.elim0) (fun i => i.elim0))
  have hY₁ (a : Fin k) : TimeMoments P T (Y₁ a) :=
    hE.mul (hcoef (show 1 < 3 by decide) (fun _ : Fin 1 => Pi.single a 1) (fun _ => by
      rw [Pi.norm_single, norm_one]))
  have hY₂ (a b : Fin k) : TimeMoments P T (Y₂ a b) :=
    (hE.mul (hcoef (show 2 < 3 by decide) ![Pi.single a 1, Pi.single b 1] (fun i => by
      fin_cases i <;> simp [Pi.norm_single]))).mul hAF
  have mJ₀ : Measurable (Function.uncurry J₀) :=
    measurable_tupleCovariance hc.measurable measurable_fst measurable_snd
  have mJ₁ : Measurable (Function.uncurry J₁) :=
    measurable_appendCovariance hc.measurable measurable_fst
      (measurable_init.comp measurable_snd) ((measurable_pi_apply _).comp measurable_snd)
  have mJ₂ : Measurable (Function.uncurry J₂) := by
    let x (i : Fin 2) (p : ℝ × (Fin 2 → Path)) := (p.2 i, p.1)
    have hx (i : Fin 2) : Measurable (x i) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst
    exact hc.measurable.comp ((continuous_eval.measurable.comp (hx 0)).sub
      (continuous_eval.measurable.comp (hx 1)))
  have hb₀ (r : ℝ) (X : Fin n → Path) : ‖J₀ r X‖ ≤ n ^ 2 * K :=
    (Real.norm_of_nonneg (tupleCovariance_bounds hK hb r X).1).trans_le
      (tupleCovariance_bounds hK hb r X).2
  have hb₁ (r : ℝ) (X : Fin (n + 1) → Path) : ‖J₁ r X‖ ≤ n * K :=
    (Real.norm_of_nonneg (appendCovariance_bounds hb r _ _).1).trans_le
      (appendCovariance_bounds hb r _ _).2
  have hb₂ (r : ℝ) (X : Fin 2 → Path) : ‖J₂ r X‖ ≤ K :=
    (Real.norm_of_nonneg (hb _).1).trans_le (hb _).2
  obtain ⟨i₀, e₀⟩ := covariance_comparison hξ hd hv hdl hT hw Λ hY₀ measurable_id mJ₀
    (mul_nonneg (sq_nonneg _) hK) hb₀ hmF hB hD hFb hDiff
  have h₁ (a : Fin k) := covariance_comparison hξ hd hv hdl hT hw (appendLaw Λ (μ a))
    (hY₁ a) measurable_init mJ₁ (mul_nonneg (Nat.cast_nonneg _) hK) hb₁ hmF hB hD hFb hDiff
  have h₂ (a b : Fin k) := covariance_comparison hξ hd hv hdl hT hw (pairLaw (μ a) (μ b))
    (hY₂ a b) (A := Unit) (π := fun _ => ()) measurable_const mJ₂ hK hb₂
    (F := fun _ _ => 1) measurable_const zero_le_one (D := 0) le_rfl
    (fun _ _ _ => norm_one.le) (fun _ _ => by simp)
  let R : Measure ℝ := volume.restrict (Icc 0 T)
  have i₁ (a : Fin k) : Integrable (Function.uncurry (L₁ a)) (R.prod P) := (h₁ a).1
  have i₂ (a b : Fin k) : Integrable (Function.uncurry (L₂ a b)) (R.prod P) := by
    simpa only [Function.uncurry, one_mul] using (h₂ a b).1
  have iL : Integrable (Function.uncurry L) (R.prod P) :=
    (i₀.add (integrable_finsetSum _ fun a _ => i₁ a)).add
      ((integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i₂ a b).div_const 2)
  refine ⟨iL, ?_⟩
  let S (q : TimeStep T) {m : ℕ} (X : Fin m → Path) := slabCovariance c q.start q.finish X
  let K₀ (q : TimeStep T) (ω : Ω) := Y₀ q.start ω *
    testAt η d v ξ q.start Λ (fun X => F q.start X * S q X) ω
  let K₁ (a : Fin k) (q : TimeStep T) (ω : Ω) := Y₁ a q.start ω *
    testAt η d v ξ q.start (appendLaw Λ (μ a)) (fun X =>
      F q.start (Fin.init X) * (S q X - S q (Fin.init X))) ω
  let K₂ (a b : Fin k) (q : TimeStep T) (ω : Ω) := Y₂ a b q.start ω *
    testAt η d v ξ q.start (pairLaw (μ a) (μ b)) (S q) ω
  have e₁ (a : Fin k) : (fun q => (∫ ω, K₁ a q ω ∂P) -
      ∫ r in q.start..q.finish, ∫ ω, L₁ a r ω ∂P) =O[⊤] TimeStep.errorRate := by
    refine (h₁ a).2.congr_left fun q => ?_
    have he (X : Fin (n + 1) → Path) : (∫ r in q.start..q.finish, J₁ r X) =
        S q X - S q (Fin.init X) := by
      have hh := slabCovariance_snoc hc.measurable hK hb (s := q.start) (t := q.finish)
        (Fin.init X) (X (Fin.last n))
      rw [Fin.snoc_init_self] at hh
      change slabAppendCovariance c q.start q.finish (Fin.init X) (X (Fin.last n)) = _
      change _ = slabCovariance c q.start q.finish X - slabCovariance c q.start q.finish (Fin.init X)
      rw [hh]
      ring
    simp_rw [he]
    rfl
  have e₂ (a b : Fin k) : (fun q => (∫ ω, K₂ a b q ω ∂P) -
      ∫ r in q.start..q.finish, ∫ ω, L₂ a b r ω ∂P) =O[⊤] TimeStep.errorRate := by
    simpa only [one_mul, K₂, L₂, J₂, S, slabCovariance_two] using (h₂ a b).2
  have hG (q : TimeStep T) : Measurable (F q.start) := by
    change Measurable (Function.uncurry F ∘ Prod.mk q.start)
    exact hmF.comp measurable_prodMk_left
  have hsI (q : TimeStep T) : q.start ∈ Icc 0 T :=
    ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩
  have hN := noise_step hξ hd hv hdl hT hc hK hb μ Λ hf hC hg hG hB (fun q => hFb _ (hsI q))
    (hE.size_at hsI) hPast
  have e₁' := IsBigO.sum (s := Finset.univ) fun a _ => e₁ a
  have e₂' := IsBigO.sum (s := Finset.univ) fun a _ => IsBigO.sum (s := Finset.univ) fun b _ => e₂ a b
  refine (((hN.add e₀).add e₁').add (e₂'.const_mul_left (1 / 2))).congr_left fun q => ?_
  let Q : Measure ℝ := volume.restrict (Ioc q.start q.finish)
  have hle : Q.prod P ≤ R.prod P := Measure.prod_mono
    (Measure.restrict_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc q.start_nonneg q.finish_le)) le_rfl) le_rfl
  have eL : ∀ᵐ r ∂Q, (∫ ω, L r ω ∂P) =
      (∫ ω, L₀ r ω ∂P) + (∑ a, ∫ ω, L₁ a r ω ∂P) +
      (∑ a, ∑ b, ∫ ω, L₂ a b r ω ∂P) / 2 := by
    have h₁' : ∀ᵐ r ∂Q, ∀ a, Integrable (L₁ a r) P :=
      ae_all_iff.2 fun a => ((i₁ a).mono_measure hle).prod_right_ae
    have h₂' : ∀ᵐ r ∂Q, ∀ a b, Integrable (L₂ a b r) P :=
      ae_all_iff.2 fun a => ae_all_iff.2 fun b => ((i₂ a b).mono_measure hle).prod_right_ae
    filter_upwards [(i₀.mono_measure hle).prod_right_ae, h₁', h₂'] with r hi₀ hi₁ hi₂
    have h₁i : Integrable (fun ω => ∑ a, L₁ a r ω) P :=
      integrable_finsetSum _ fun a _ => hi₁ a
    have h₂i : Integrable (fun ω => ∑ a, ∑ b, L₂ a b r ω) P :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi₂ a b
    change (∫ ω, L₀ r ω + (∑ a, L₁ a r ω) + (∑ a, ∑ b, L₂ a b r ω) / 2 ∂P) = _
    have hi₀' : Integrable (L₀ r) P := hi₀
    calc
      _ = (∫ ω, L₀ r ω + (∑ a, L₁ a r ω) ∂P) +
          ∫ ω, (∑ a, ∑ b, L₂ a b r ω) / 2 ∂P :=
        integral_add (hi₀'.add h₁i) (h₂i.div_const 2)
      _ = _ := by
        rw [integral_add hi₀' h₁i, integral_div, integral_finsetSum Finset.univ (fun a _ => hi₁ a),
          integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ fun b _ => hi₂ a b)]
        simp_rw [integral_finsetSum Finset.univ (fun b _ => hi₂ _ b)]
  have eInt : (∫ r in q.start..q.finish, ∫ ω, L r ω ∂P) =
      (∫ r in q.start..q.finish, ∫ ω, L₀ r ω ∂P) +
      (∑ a, ∫ r in q.start..q.finish, ∫ ω, L₁ a r ω ∂P) +
      (∑ a, ∑ b, ∫ r in q.start..q.finish, ∫ ω, L₂ a b r ω ∂P) / 2 := by
    let g₀ (r : ℝ) := ∫ ω, L₀ r ω ∂P
    let g₁ (r : ℝ) := ∑ a, ∫ ω, L₁ a r ω ∂P
    let g₂ (r : ℝ) := ∑ a, ∑ b, ∫ ω, L₂ a b r ω ∂P
    have hi₀ : Integrable g₀ Q := (i₀.mono_measure hle).integral_prod_left
    have hi₁ : Integrable g₁ Q :=
      integrable_finsetSum _ fun a _ => ((i₁ a).mono_measure hle).integral_prod_left
    have hi₂ : Integrable g₂ Q := integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => ((i₂ a b).mono_measure hle).integral_prod_left
    have h₁i : (∫ r, g₁ r ∂Q) = ∑ a, ∫ r, ∫ ω, L₁ a r ω ∂P ∂Q :=
      integral_finsetSum _ (fun a _ => ((i₁ a).mono_measure hle).integral_prod_left)
    have h₂i : (∫ r, g₂ r ∂Q) = ∑ a, ∑ b, ∫ r, ∫ ω, L₂ a b r ω ∂P ∂Q := calc
      _ = ∑ a, ∫ r, ∑ b, ∫ ω, L₂ a b r ω ∂P ∂Q :=
        integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
          ((i₂ a b).mono_measure hle).integral_prod_left)
      _ = _ := Finset.sum_congr rfl fun a _ =>
        integral_finsetSum _ (fun b _ => ((i₂ a b).mono_measure hle).integral_prod_left)
    simp_rw [intervalIntegral.integral_of_le q.ordered]
    calc
      _ = ∫ r, g₀ r + g₁ r + g₂ r / 2 ∂Q := integral_congr_ae eL
      _ = (∫ r, g₀ r + g₁ r ∂Q) + ∫ r, g₂ r / 2 ∂Q :=
        integral_add (hi₀.add hi₁) (hi₂.div_const 2)
      _ = _ := by
        rw [integral_add hi₀ hi₁, integral_div, h₁i, h₂i]
  simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  rw [eInt]
  change ((∫ ω, E q.start ω * (V q.finish ω * A q q.finish ω - V q.start ω * A q q.start ω) ∂P) -
      ((∫ ω, K₀ q ω ∂P) + (∑ a, ∫ ω, K₁ a q ω ∂P) + (∑ a, ∑ b, ∫ ω, K₂ a b q ω ∂P) / 2)) +
      ((∫ ω, K₀ q ω ∂P) - ∫ r in q.start..q.finish, ∫ ω, L₀ r ω ∂P) +
      ((∑ a, ∫ ω, K₁ a q ω ∂P) - ∑ a, ∫ r in q.start..q.finish, ∫ ω, L₁ a r ω ∂P) +
      (1 / 2) * ((∑ a, ∑ b, ∫ ω, K₂ a b q ω ∂P) -
        ∑ a, ∑ b, ∫ r in q.start..q.finish, ∫ ω, L₂ a b r ω ∂P) = _
  ring

end KPZ.Foundations.InterpolationMain
