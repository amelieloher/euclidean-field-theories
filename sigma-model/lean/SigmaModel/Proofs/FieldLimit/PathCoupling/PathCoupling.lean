module

public import SigmaModel.Proofs.FieldLimit.PathCoupling.Profiles
public import SigmaModel.Proofs.FieldLimit.PathCoupling.Grid
public import SigmaModel.Proofs.FieldLimit.PathCoupling.Scales

/-! FieldProfilePathCoupling, L8266–L8278, with the coupling of L8170–L8176. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldPathCoupling

private theorem coord_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {T : ℝ} {X : Ω → ProfilePath n k T} (hX : AEMeasurable X P)
    (i : Fin k × Fin n) (t : Icc (0 : ℝ) T) :
    AEMeasurable (fun o => X o t i) P :=
  ((EuclideanSpace.proj i).continuous.comp
    (continuous_eval_const t)).measurable.comp_aemeasurable hX

private theorem global_coords {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {T : ℝ}
    (P : Measure Ω) (X : Ω → ProfilePath n k T) (j : ℕ) (hj : T ≤ 2 ^ j)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ (i : Fin k × Fin n) (s t : Icc (0 : ℝ) T), (s : ℝ) ≤ t → (t : ℝ) - s ≤ 1 →
      eLpNorm (fun o => X o t i - X o s i) 32 P ≤
        ENNReal.ofReal (D * ((t : ℝ) - s) ^ (1 / 4 : ℝ))) :
    ∀ i s t, eLpNorm (fun o => X o t i - X o s i) 32 P ≤
      ENNReal.ofReal ((2 : ℝ) ^ j * D * dist s t ^ (1 / 4 : ℝ)) := by
  intro i
  let Z : Ω → C(Icc (0 : ℝ) T, ℝ) := fun o =>
    ⟨fun t => X o t i, (EuclideanSpace.proj i).continuous.comp (X o).continuous⟩
  exact extend_increment P j hj Z 32 (by norm_num) hD (h i)

private theorem spin_local {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k R : ℕ} [NeZero R] {T β r B : ℝ}
    {h : E2 → ℝ} {f : Fin k → E2 → ℝ} {q : ℝ≥0 → Ω → Config (Site R R) n}
    {X : Ω → ProfilePath n k T} (hX : AEMeasurable X P)
    (hval : ∀ o t i c, X o t (i, c) =
      fieldAnchoredValue β r B h (f i) (fun u => q u o) t c)
    (hf : ∀ i, Integrable (f i)) {D : ℝ}
    (h : ∀ i (s d : ℝ), 0 ≤ s → 0 < d → d ≤ 1 →
      eLpNorm (fun o => fieldSpinValue β r B (f i)
          (q (((s + d) * pointTime β r).toNNReal) o) -
        fieldSpinValue β r B (f i) (q ((s * pointTime β r).toNNReal) o)) 32 P ≤
          ENNReal.ofReal (D * d ^ (1 / 4 : ℝ))) :
    ∀ (i : Fin k × Fin n) (s t : Icc (0 : ℝ) T), (s : ℝ) ≤ t → (t : ℝ) - s ≤ 1 →
      eLpNorm (fun o => X o t i - X o s i) 32 P ≤
        ENNReal.ofReal (D * ((t : ℝ) - s) ^ (1 / 4 : ℝ)) := by
  intro i s t hst hd
  rcases hst.eq_or_lt with he | he
  · have he' : s = t := Subtype.ext he
    subst t
    simp
  · have heq : (s : ℝ) + ((t : ℝ) - s) = t := by ring
    have hb := h i.1 s ((t : ℝ) - s) s.2.1 (sub_pos.mpr he) hd
    rw [heq] at hb
    refine (eLpNorm_mono_ae ((coord_measurable hX i t).sub
      (coord_measurable hX i s)).aestronglyMeasurable ?_).trans hb
    refine ae_of_all _ fun o => ?_
    rw [Pi.sub_apply, show i = (i.1, i.2) by simp,
      hval o t i.1 i.2, hval o s i.1 i.2, ← PiLp.sub_apply,
      anchored_sub (hf i.1)]
    exact PiLp.norm_apply_le _ _

private theorem limit_local {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k : ℕ} {T : ℝ} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    {h : E2 → ℝ} {f : Fin k → E2 → ℝ} {Y : Ω → ProfilePath n k T}
    (hY : AEMeasurable Y P) (hv : IsLimitProfilePath P E W h f Y) {D : ℝ} (hD : 0 ≤ D)
    (hmoment : ∀ i (s : Icc (0 : ℝ) T) (d : ℝ), 0 ≤ d → (s : ℝ) + d ≤ T →
      eLpNorm (fun o => limitField E W h ((s : ℝ) + d) (f i) o -
        limitField E W h s (f i) o) 32 P ≤ ENNReal.ofReal (D * Real.sqrt d)) :
    ∀ (i : Fin k × Fin n) (s t : Icc (0 : ℝ) T), (s : ℝ) ≤ t → (t : ℝ) - s ≤ 1 →
      eLpNorm (fun o => Y o t i - Y o s i) 32 P ≤
        ENNReal.ofReal (D * ((t : ℝ) - s) ^ (1 / 4 : ℝ)) := by
  intro i s t hst hd
  rcases hst.eq_or_lt with he | he
  · have he' : s = t := Subtype.ext he
    subst t
    simp
  · have heq : (s : ℝ) + ((t : ℝ) - s) = t := by ring
    have hb := hmoment i.1 s ((t : ℝ) - s) (sub_nonneg.mpr he.le) (by rw [heq]; exact t.2.2)
    rw [heq] at hb
    have hcomp : eLpNorm (fun o => Y o t i - Y o s i) 32 P ≤
        eLpNorm (fun o => limitField E W h t (f i.1) o -
          limitField E W h s (f i.1) o) 32 P := by
      apply eLpNorm_mono_ae ((coord_measurable hY i t).sub
        (coord_measurable hY i s)).aestronglyMeasurable
      filter_upwards [hv t, hv s] with o ht hs
      rw [Pi.sub_apply, show i = (i.1, i.2) by simp, ht i.1 i.2, hs i.1 i.2, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le _ _
    refine hcomp.trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr he) hd (by norm_num)) hD

private theorem grid_error_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k N : ℕ} {T : ℝ} {Z : Ω → Amb n × ProfilePath n k T}
    (hZ : AEMeasurable Z P) (b : ℝ≥0∞)
    (h : ∀ i, (∫⁻ o, coordModulus N i (Z o).2 ^ 2 ∂P) ≤ b) :
    (∫⁻ p, gridError (N := N) p.2 ∂(P.map Z)) ≤ (k : ℝ≥0∞) * n * b := by
  rw [lintegral_map' (show AEMeasurable (fun p => gridError (N := N) p.2) (P.map Z) from
    (measurable_gridError.comp measurable_snd).aemeasurable) hZ]
  change (∫⁻ o, ∑ i : Fin k × Fin n, coordModulus N i (Z o).2 ^ 2 ∂P) ≤ _
  rw [lintegral_finsetSum' _ (fun i _ =>
    (show AEMeasurable (fun o => coordModulus N i (Z o).2 ^ 2) P from
      ((measurable_coordModulus N i).comp_aemeasurable
        (measurable_snd.comp_aemeasurable hZ)).pow_const 2))]
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  simp [Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private theorem repeated_profiles {k N : ℕ} {A K : ℝ} {f : Fin k → E2 → ℝ}
    (hf : IsFieldProfiles A K f) :
    IsFieldProfiles A K (fun j : Fin (k * (N + 1)) => f (finProdFinEquiv.symm j).1) :=
  ⟨Nat.mul_pos hf.1 (by omega), hf.2.1, fun j => hf.2.2.1 _,
    fun j => hf.2.2.2.1 _, fun j => hf.2.2.2.2 _⟩

private theorem grid_cost_nonneg {m K : ℝ} (hm : 1 ≤ m) (hK : 0 ≤ K) (J : ℕ) :
    0 ≤ fieldCouplingCost m (m ^ (1 / 32 : ℝ)) K J := by
  unfold fieldCouplingCost
  have := Real.log_nonneg (show 1 ≤ 2 * m by linarith)
  positivity

private theorem grid_error_budget {m m₀ K V C : ℝ} {k n N : ℕ}
    (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) (hN : m ^ (1 / 50 : ℝ) ≤ (N : ℝ))
    (hk : 1 ≤ k) (hC : 0 ≤ C) :
    (k : ℝ≥0∞) * n * ENNReal.ofReal (C * (V * K) ^ 2 * (N : ℝ) ^ (-(7 / 16 : ℝ))) ≤
      ENNReal.ofReal ((n : ℝ) * C * V ^ 2 *
        (K * (k : ℝ) ^ (5 / 4 : ℝ) * m₀ ^ (-(1 / 256 : ℝ))) ^ 2) := by
  have hm1 := hm₀.trans hm
  have hN' := grid_modulus_rate hm1 hN
  have hm' : m ^ (-(1 / 256 : ℝ)) ≤ m₀ ^ (-(1 / 256 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hm (by norm_num)
  have hk' : (k : ℝ) ≤ ((k : ℝ) ^ (5 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc
      _ = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
  rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (k : ℝ) * n * (C * (V * K) ^ 2 * (m₀ ^ (-(1 / 256 : ℝ))) ^ 2) := by
      gcongr
      exact hN'.trans (pow_le_pow_left₀ (by positivity) hm' 2)
    _ ≤ _ := by
      rw [show (K * (k : ℝ) ^ (5 / 4 : ℝ) * m₀ ^ (-(1 / 256 : ℝ))) ^ 2 =
        K ^ 2 * ((k : ℝ) ^ (5 / 4 : ℝ)) ^ 2 * (m₀ ^ (-(1 / 256 : ℝ))) ^ 2 by ring]
      calc
        _ = ((n : ℝ) * C * V ^ 2 * K ^ 2 * (m₀ ^ (-(1 / 256 : ℝ))) ^ 2) *
            k := by ring
        _ ≤ ((n : ℝ) * C * V ^ 2 * K ^ 2 * (m₀ ^ (-(1 / 256 : ℝ))) ^ 2) *
            ((k : ℝ) ^ (5 / 4 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hk' (by positivity)
        _ = _ := by ring

private theorem total_budget {c A V C rate : ℝ} {n : ℕ} (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hcost : c ≤ A * rate) :
    3 * (ENNReal.ofReal (c ^ 2) +
      ENNReal.ofReal ((n : ℝ) * C * V ^ 2 * rate ^ 2) +
      ENNReal.ofReal ((n : ℝ) * C * V ^ 2 * rate ^ 2)) ≤
        ENNReal.ofReal (( (Real.sqrt (3 * (A ^ 2 + 2 * n * C * V ^ 2)) + 1) * rate) ^ 2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hp : c ^ 2 ≤ (A * rate) ^ 2 := pow_le_pow_left₀ hc hcost 2
  have hs : 3 * (A ^ 2 + 2 * n * C * V ^ 2) ≤
      (Real.sqrt (3 * (A ^ 2 + 2 * n * C * V ^ 2)) + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 3 * (A ^ 2 + 2 * n * C * V ^ 2) by positivity),
      Real.sqrt_nonneg (3 * (A ^ 2 + 2 * n * C * V ^ 2))]
  calc
    _ ≤ 3 * ((A * rate) ^ 2 + n * C * V ^ 2 * rate ^ 2 +
        n * C * V ^ 2 * rate ^ 2) := by gcongr
    _ = (3 * (A ^ 2 + 2 * n * C * V ^ 2)) * rate ^ 2 := by ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

private theorem spin_grid_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k R N : ℕ} {T β r B : ℝ} (hT : 0 < T) (hN : 0 < N)
    {h : E2 → ℝ} {f : Fin k → E2 → ℝ} {q : ℝ≥0 → Ω → Config (Site R R) n}
    {X : Ω → ProfilePath n k T}
    (hm : AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P)
    (hX : ∀ o t i c, X o t (i, c) =
      fieldAnchoredValue β r B h (f i) (fun u => q u o) t c) :
    (P.map fun o => (anchorDir β r B h (fun t => q t o), X o)).map
      (fun p => (p.1, gridSample hT hN p.2)) =
      P.map (fun o => (anchorDir β r B h (fun u => q u o),
        fieldSpinSamples β r B h (fun j => f (finProdFinEquiv.symm j).1)
          (fun j => gridTime hT hN (finProdFinEquiv.symm j).2) (fun u => q u o))) := by
  have hg : Measurable (fun p : Amb n × ProfilePath n k T => (p.1, gridSample hT hN p.2)) :=
    measurable_fst.prodMk ((measurable_gridSample hT hN).comp measurable_snd)
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hm]
  congr 1
  funext o
  apply Prod.ext
  · rfl
  change gridSample hT hN (X o) = _
  ext i
  exact hX o _ _ _

private theorem limit_grid_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k N : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    {h : E2 → ℝ} {f : Fin k → E2 → ℝ} {Y : Ω → ProfilePath n k T}
    (hm : AEMeasurable (fun o => (E o, Y o)) P)
    (hY : IsLimitProfilePath P E W h f Y) :
    (P.map fun o => (E o, Y o)).map (fun p => (p.1, gridSample hT hN p.2)) =
      P.map (fun o => (E o, fieldLimitSamples E W h
        (fun j => f (finProdFinEquiv.symm j).1)
        (fun j => gridTime hT hN (finProdFinEquiv.symm j).2) o)) := by
  have hg : Measurable (fun p : Amb n × ProfilePath n k T => (p.1, gridSample hT hN p.2)) :=
    measurable_fst.prodMk ((measurable_gridSample hT hN).comp measurable_snd)
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hm]
  apply Measure.map_congr
  have he : ∀ᵐ o ∂P, ∀ j : Fin (N + 1), ∀ i c, Y o (gridTime hT hN j) (i, c) =
      limitField E W h (gridTime hT hN j) (f i) o c :=
    ae_all_iff.mpr fun j => hY (gridTime hT hN j)
  filter_upwards [he] with o ho
  apply Prod.ext
  · rfl
  change gridSample hT hN (Y o) = _
  ext i
  exact ho _ _ _

end SigmaModel.FieldPathCoupling

namespace SigmaModel

open FieldPathCoupling

theorem FieldProfilePathCoupling.proof : FieldProfilePathCoupling.Stmt := by
  intro coupling inc moments n hn a ha
  obtain ⟨L, hL, _, hcoup⟩ := coupling n hn
  obtain ⟨βc, hβc, hcoup⟩ := hcoup a ha
  obtain ⟨βi, hβi, hinc⟩ := inc n hn a ha
  refine ⟨max βc βi, lt_max_of_lt_left hβc, ?_⟩
  intro h hh T A hT hA
  obtain ⟨Cg, Mg, hCg, hMg, HG⟩ := hcoup h hh T A hT hA
  obtain ⟨Ci, Mi, hCi, hMi, HI⟩ := hinc (2 * A) (by positivity) 16 (by norm_num)
  obtain ⟨Cl, hCl, HL⟩ := moments n hn h hh T (2 * A) hT (by positivity) 16 (by norm_num)
  obtain ⟨D, hD, HBV⟩ := profiles_bv A hA
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt T (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨Cm, hCm, HM⟩ := modulus_moment hT
  let U := 6200 * Cg
  let D₀ := (Ci + Cl) * D
  let V := (2 : ℝ) ^ j * D₀
  let C := Real.sqrt (3 * (U ^ 2 + 2 * n * Cm * V ^ 2)) + 1
  let M := max Mg Mi
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hM : 1 ≤ M := hMg.trans (le_max_left _ _)
  refine ⟨C, M, by dsimp [C]; positivity, hM, ?_⟩
  intro β R _ r B hr Ω _ P _ q hq Ω' _ P' _ E W hd k K f hf X Y hX hY hXm hYm
  have hK : 0 < K := zero_lt_one.trans_le hf.2.1
  have hrG : IsFieldRange n a βc Mg β R r B :=
    ⟨(le_max_left _ _).trans hr.1, hr.2.1, hr.2.2.1,
      (le_max_left _ _).trans hr.2.2.2.1, (le_max_left _ _).trans hr.2.2.2.2.1,
      hr.2.2.2.2.2⟩
  have hrI : IsFieldRange n a βi Mi β R r B :=
    ⟨(le_max_right _ _).trans hr.1, hr.2.1, hr.2.2.1,
      (le_max_right _ _).trans hr.2.2.2.1, (le_max_right _ _).trans hr.2.2.2.2.1,
      hr.2.2.2.2.2⟩
  let m₀ := fieldMin r B
  let m := fieldSide L r B
  obtain ⟨hm₀, hmm⟩ := side_lower (by omega : 2 ≤ L) (hM.trans hr.2.2.2.1)
    (hM.trans hr.2.2.2.2.1)
  have hm : 1 ≤ m := hm₀.trans hmm
  let N := ⌈m ^ (1 / 50 : ℝ)⌉₊
  obtain ⟨hN, hNm, hJ⟩ := grid_count (k := k) hm
  classical
  choose v hv hsize using HBV hf
  have hXme := measurable_snd.comp_aemeasurable hXm
  have hYme := measurable_snd.comp_aemeasurable hYm
  have hXi := global_coords P X j hj.le (D := D₀ * K) (by positivity)
    (spin_local P hXme hX (fun i => (hv i).2.1) (D := D₀ * K) (by
      intro i s d hs hdp hdl
      have hi := HI β R r B hrI Ω P q hq (f i) (v i) s d (hv i) hs hdp hdl
      norm_num at hi
      refine hi.trans ((mul_le_mul_right (hsize i) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [D₀]
      nlinarith [mul_nonneg hCl.le (mul_nonneg hD.le
        (mul_nonneg hK.le (Real.rpow_nonneg hdp.le (1 / 4 : ℝ))))]))
  have hYi := global_coords P' Y j hj.le (D := D₀ * K) (by positivity)
    (limit_local P' hYme hY (by positivity : 0 ≤ D₀ * K) (by
      intro i s d hdp hdl
      have hi := (HL Ω' P' E W hd (f i) (hv i).2.2.1 (hv i).2.2.2.2.1 s s.2).1 d hdp hdl
      norm_num at hi
      have hnorm : eLpNorm (f i) 2 volume ≤ ENNReal.ofReal (D * K) := by
        refine le_trans ?_ (hsize i)
        unfold fieldBVSize
        exact le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le)
      refine hi.trans ((mul_le_mul_right hnorm _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [D₀]
      nlinarith [mul_nonneg hCi.le (mul_nonneg hD.le
        (mul_nonneg hK.le (Real.sqrt_nonneg d)))]))
  have hXi' : ∀ i s t, eLpNorm (fun o => X o t i - X o s i) 32 P ≤
      ENNReal.ofReal (V * K * dist s t ^ (1 / 4 : ℝ)) := by
    intro i s t
    simpa only [V, mul_assoc] using hXi i s t
  have hYi' : ∀ i s t, eLpNorm (fun o => Y o t i - Y o s i) 32 P' ≤
      ENNReal.ofReal (V * K * dist s t ^ (1 / 4 : ℝ)) := by
    intro i s t
    simpa only [V, mul_assoc] using hYi i s t
  let μ := P.map fun o => (anchorDir β r B h (fun t => q t o), X o)
  let ν := P'.map fun o => (E o, Y o)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  let rate := K * (k : ℝ) ^ (5 / 4 : ℝ) * m₀ ^ (-(1 / 256 : ℝ))
  let err := ENNReal.ofReal ((n : ℝ) * Cm * V ^ 2 * rate ^ 2)
  have hEx : (∫⁻ p, gridError (N := N) p.2 ∂μ) ≤ err :=
    (grid_error_law hXm _ (HM P X hXme (V * K) (by positivity) hXi' N hN)).trans
      (grid_error_budget hm₀ hmm hNm hf.1 hCm.le)
  have hEy : (∫⁻ p, gridError (N := N) p.2 ∂ν) ≤ err :=
    (grid_error_law hYm _ (HM P' Y hYme (V * K) (by positivity) hYi' N hN)).trans
      (grid_error_budget hm₀ hmm hNm hf.1 hCm.le)
  let c := Cg * fieldCouplingCost m (m ^ (1 / 32 : ℝ)) K (k * (N + 1))
  have hGrid : CoupledWithin (μ.map fun p => (p.1, gridSample hT hN p.2))
      (ν.map fun p => (p.1, gridSample hT hN p.2)) c := by
    dsimp [μ, ν]
    rw [spin_grid_law P hT hN hXm hX, limit_grid_law P' hT hN hYm hY]
    exact HG β R r B hrG Ω P q hq Ω' P' E W hd (k * (N + 1)) K
      (m ^ (1 / 32 : ℝ)) (fun i => f (finProdFinEquiv.symm i).1)
      (fun i => gridTime hT hN (finProdFinEquiv.symm i).2)
      (repeated_profiles hf) (fun i => (gridTime hT hN (finProdFinEquiv.symm i).2).2)
      (Real.one_le_rpow hm (by norm_num)) le_rfl
  have hc : 0 ≤ c := mul_nonneg hCg.le (grid_cost_nonneg hm hK.le _)
  have hcr : c ≤ U * rate := by
    calc
      c ≤ Cg * (6200 * K * (k : ℝ) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ))) :=
        mul_le_mul_of_nonneg_left (grid_cost_bound hm hK.le hf.1 hJ) hCg.le
      _ ≤ Cg * (6200 * K * (k : ℝ) ^ (5 / 4 : ℝ) * m₀ ^ (-(1 / 256 : ℝ))) := by
        have hpow : m ^ (-(1 / 256 : ℝ)) ≤ m₀ ^ (-(1 / 256 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hmm (by norm_num)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hCg.le
      _ = _ := by dsimp [U, rate]; ring
  have hfinal := lift_grid hT hN μ ν c (C * rate) err err hEx hEy hGrid
    (total_budget hc hCm.le hcr)
  simpa only [rate, mul_assoc] using hfinal

end SigmaModel
