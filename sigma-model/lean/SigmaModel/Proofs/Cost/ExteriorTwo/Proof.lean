module

public import SigmaModel.Statements.Cost.Exterior
public import SigmaModel.Proofs.Cost.ExteriorTwo.ExteriorSource
public import SigmaModel.Proofs.Cost.ExteriorTwo.Localisation
public import SigmaModel.Proofs.Cost.ExteriorTwo.FibreEnergy
public import SigmaModel.Proofs.Cost.ExteriorTwo.OuterAverage
public import SigmaModel.Proofs.Cost.ExteriorTwo.OuterHolder
public import SigmaModel.Proofs.Cost.ExteriorTwo.CutoffInput

/-! CostTwoExterior, L4827–L4865. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open FormCalc Bg CostExteriorTwo

private theorem exponent_bounds {p m : ℝ} (hp : 2 ≤ p) (hm : 1 < m) (hmp : m < p) :
    let s := ⌈4 * p⌉₊
    let q := 2 / (m⁻¹ - 2 / (s : ℝ))
    1 ≤ (s : ℝ) ∧ 2 ≤ q ∧ 2 / q + 2 / (s : ℝ) = m⁻¹ := by
  intro s q
  have hs : 4 * p ≤ (s : ℝ) := Nat.le_ceil _
  have hs₀ : 0 < (s : ℝ) := by linarith
  have hm₀ : 0 < m := by linarith
  have hd : 0 < m⁻¹ - 2 / (s : ℝ) := by
    rw [sub_pos, inv_eq_one_div, div_lt_div_iff₀ hs₀ hm₀]
    linarith
  have hdl : m⁻¹ - 2 / (s : ℝ) ≤ 1 := by
    apply (sub_le_self _ (by positivity)).trans
    exact inv_le_one_of_one_le₀ hm.le
  refine ⟨by linarith, ?_, ?_⟩
  · change (2 : ℝ) ≤ 2 / (m⁻¹ - 2 / (s : ℝ))
    apply (le_div_iff₀ hd).2
    linarith
  · dsimp [q]
    field_simp
    ring

private theorem sum_field_class {n R N u : ℕ} [NeZero R] {Q : Finset (Site R R)}
    {S : CellPairs R N u Q} {β q : ℝ} (F : ExteriorSource S n β q)
    (η : Config (Site R R) n)
    (hF : ∀ z, IsClass (boxCls β Q (F.field z) η) (boxArr Q (F.field z) η)) :
    IsClass (boxCls β Q (fun r I => ∑ z, F.field z r I) η)
      (boxArr Q (fun r I => ∑ z, F.field z r I) η) := by
  classical
  have hsum (r : Config Q n) : arr (boxArr Q (fun r I => ∑ z, F.field z r I) η r) =
      ∑ z, arr (boxArr Q (F.field z) η r) := by
    apply PiLp.ext
    intro I
    change _ = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Idx Q n 2 => ℝ) I)
      (∑ z, arr (boxArr Q (F.field z) η r))
    rw [map_sum]
    simp only [arr, boxArr, WithLp.ofLp_toLp, Finset.mul_sum]
    rfl
  apply (FieldClass.proof ℝ Q n 2 (condLaw β Q η)).1
  · simp_rw [hsum]
    exact memLp_finsetSum Finset.univ fun z _ => FormCalc.Subdivision.class_memLp (hF z)
  · exact Filter.Eventually.of_forall fun r => by
      rw [hsum r]
      exact Submodule.sum_mem _ (fun z _ => F.field_fibre z Q η r)

private theorem exterior_bound (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hTwo : TwoRotations.Stmt) {n R N L l : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hR : L ^ l ∣ R) {β : ℝ} (hβ : 0 < β) (B : ℕ → ℝ)
    (p₀ Cstar m q s : ℝ) (hp₀ : 0 ≤ p₀) (hC : 0 ≤ Cstar) (hm : 1 < m)
    (hq : 2 ≤ q) (hs : 1 ≤ s) (hs₀ : 0 < s) (hr : 2 / q + 2 / s = m⁻¹)
    (hBl : 1 ≤ B l) (hrem : ∀ i ≤ l, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hmom : ∀ i ≤ l, ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
        (ENNReal.ofReal s) (torusLaw β R R n) ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β)))
    (Q : Finset (Site R R)) (S : CellPairs R N (L ^ l) Q) (F : ExteriorSource S n β q)
    (r : ℝ) (hru : (L : ℝ) ^ l ≤ r) (v : Config (Site R R) n → ℝ)
    (hv : IsExteriorWeight (torusLaw β R R n) Q m v)
    (V : Config (Site R R) n → Idx (Site R R) n 2 → ℝ) (hV : Measurable V)
    (hE : (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η)
      ∂torusLaw β R R n) ≤ 1) :
    |costBoxPairing β Q v (fun η I => ∑ z : S.Pair, F.field z η I) V| ≤
      (Real.sqrt 85000 * pairBudgetConstant n L Cstar) * ((L : ℝ) ^ l) ^ 2 *
        (B l / β) * B l ^ Cstar *
        Real.sqrt (∑ z : S.Pair, (lpNorm (F.coeff z) (ENNReal.ofReal q)
          (torusLaw β R R n)) ^ 2) := by
  classical
  let ν := torusLaw β R R n
  let u : ℝ := (L : ℝ) ^ l
  let K := pairBudgetConstant n L Cstar * u ^ 2 * (B l / β) * B l ^ Cstar
  let b (z : S.Pair) := pairBudget S β F.matrix z
  let g (z : S.Pair) (η : Config (Site R R) n) := F.coeff z η ^ 2 * b z η ^ 2
  have hn' : 0 < n := by omega
  have hu : 0 < u := by dsimp [u]; positivity
  have hK : 0 ≤ K := by
    have h := pairBudgetConstant_nonneg hn hL Cstar
    have hb : 0 ≤ B l := by linarith
    dsimp [K]
    positivity
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn' β R R
  have hν := (TorusDisintegration.proof n hn' β R R).2 Q
  have hbudget (z : S.Pair) : eLpNorm (b z) (ENNReal.ofReal s) ν ≤ ENNReal.ofReal K :=
    pairBudget_moment hn hL S hR β hβ B p₀ Cstar s hp₀ hC hs hBl hrem hmom
      F.matrix F.skew F.unit z
  have hholder (z : S.Pair) := exterior_holder hm (by linarith : 0 < q) hs₀ hr hK
    v (F.coeff z) (b z) hv.measurable hv.nonneg hv.norm_le (F.coeff_Lp z)
    (show MemLp (b z) (ENNReal.ofReal s) ν from
      (hbudget z).trans_lt ENNReal.ofReal_lt_top) (hbudget z)
  have hg (z : S.Pair) : Integrable (g z) ν := (hholder z).1
  have hg₀ (z : S.Pair) (η) : 0 ≤ g z η := by dsimp [g]; positivity
  have hgi : ∀ᵐ η ∂ν, ∀ z : S.Pair,
      Integrable (fun x => g z (glue Q x η)) (condLaw β Q η) :=
    ae_all_iff.2 fun z => (CondLawFubini.proof n R R hn' β ν Q hν ℝ _ (hg z)).1
  let e (η : Config (Site R R) n) := hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η)
  have hrpos : 0 < r := hu.trans_le hru
  have he : AEMeasurable e ν := (CostFibreEnergyMeasurable.proof ℝ n 1 R R
    (by omega) β Q (fun _ => r / Real.sqrt β) (fun _ => by positivity) V hV).aemeasurable
  let U (η : Config (Site R R) n) (I : Idx (Site R R) n 2) := ∑ z : S.Pair, F.field z η I
  let f (η : Config (Site R R) n) := ⟪boxCls β Q U η, boxCls β Q V η⟫_ℝ
  have hpoint : ∀ᵐ η ∂ν, e η ≠ ⊤ →
      ENNReal.ofReal (‖f η‖ ^ 2) ≤ ENNReal.ofReal (85000 * ∑ z : S.Pair,
        ∫ x, g z (glue Q x η) ∂condLaw β Q η) * e η := by
    filter_upwards [hgi, F.field_class_ae hn' hq] with η hi hF
    intro hfin
    have hl := sum_localised_pair_bound hcut hrest (by omega : 2 ≤ n) hβ hu hru
      (show (0 : ℝ) ≤ 2500 by norm_num) Q η S.region S.region_subset S.χ
      (fun z σ l => pairCutoff_symm S.cutoff z.val σ l) S.χ_support S.χ_sq S.χ_diff
      F.field F.field_measurable hF F.field_class_region (sum_field_class F η hF)
      F.field_cutoff_one g hg₀ hi
      (fun z ξ U _ hUχ hUf hfin => ExteriorSource.local_dual hTwo hn' hL hβ F z ξ U hUχ hUf hfin)
      (boxCls β Q V η) hfin
    have heq : (2 * (2500 : ℝ) + 4 * (1 + 1 : ℕ) * u ^ 2 * (100 / u) ^ 2) = 85000 := by
      field_simp
      ring
    rw [Nat.cast_pow, heq] at hl
    exact hl
  have houter := average_weighted_localisation hn' β Q ν hν v hv.measurable hv.nonneg
    hv.bounded hv.exterior g hg hg₀ e he hE (show (0 : ℝ) ≤ 85000 by norm_num) f hpoint
  have hcosteq : costBoxPairing β Q v U V = ∫ η, Real.sqrt (v η) * f η ∂ν := by
    unfold costBoxPairing
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => congrArg (Real.sqrt (v η) * ·)
      (real_inner_comm _ _)
  rw [hcosteq]
  refine houter.trans ?_
  have hsum : (∑ z : S.Pair, ∫ η, v η * g z η ∂ν) ≤
      ∑ z : S.Pair, (lpNorm (F.coeff z) (ENNReal.ofReal q) ν) ^ 2 * K ^ 2 :=
    Finset.sum_le_sum fun z _ => (hholder z).2.2
  calc
    _ ≤ Real.sqrt (85000 * ∑ z : S.Pair,
        (lpNorm (F.coeff z) (ENNReal.ofReal q) ν) ^ 2 * K ^ 2) := by gcongr
    _ = _ := by
      rw [← Finset.sum_mul, Real.sqrt_mul (by norm_num : 0 ≤ (85000 : ℝ)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hK]
      dsimp [K, u]
      ring

theorem CostTwoExterior.proof_of (hrest : HodgeRestrict.Stmt)
    (hTwo : TwoRotations.Stmt) : CostTwoExterior.Stmt := by
  intro n L hn hL p p₀ Cstar m hp hp₀ hC hm hmp
  refine ⟨Real.sqrt 85000 * pairBudgetConstant n L Cstar,
    mul_nonneg (Real.sqrt_nonneg _) (pairBudgetConstant_nonneg hn hL Cstar), ?_⟩
  intro R l N _ hR hdiv β B hβ hBl hrem ν s hmom q u Q o E Y hdis P hsep
    A B' hA hB' hNA hNB a ha r hru v hv V hV hVc henergy U
  have hexp := exponent_bounds hp hm hmp
  change 1 ≤ (s : ℝ) ∧ 2 ≤ q ∧ 2 / q + 2 / (s : ℝ) = m⁻¹ at hexp
  let S : CellPairs R N u Q :=
    ⟨o, P, pow_pos (by omega) _, Nat.le_of_dvd (by omega) hdiv, hdis, hsep⟩
  have hreg (z : S.Pair) : S.region z = Y z.val.1 ∪ Y z.val.2 := by
    ext x
    simp [CellPairs.region, CellPairs.parts, CellPairs.index, CellPairs.Y, S, Y, Fin.exists_fin_two]
  let F : ExteriorSource S n β q :=
    ⟨![A, B'], by intro j; fin_cases j <;> assumption,
      by intro j; fin_cases j <;> assumption,
      fun z => a z.val, fun z => (ha _ z.property).1, fun z => (ha _ z.property).2.1,
      fun z => by simpa only [hreg z] using (ha _ z.property).2.2⟩
  have hU : U = fun η I => ∑ z : S.Pair, F.field z η I := by
    funext η I
    simp only [U, F, ExteriorSource.field, ExteriorSource.wedge, CellPairs.E, S, E,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    symm
    rw [Finset.univ_eq_attach]
    have hrot (T : Finset (Site R R)) (M : Matrix (Fin n) (Fin n) ℝ) :
        supportedRotation T M η = fun xi => if xi.1 ∈ T then rotField M η xi.1 xi.2 else 0 := by
      funext xi
      simp only [supportedRotation]
    simpa only [hrot, E] using
      (Finset.sum_attach P (fun z => a z η * wedgeArr
        (supportedRotation (E z.1) A η) (supportedRotation (E z.2) B' η) I))
  rw [hU]
  have hmoment (i : ℕ) (hi : i ≤ l) (a : Site R R) :
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
        (ENNReal.ofReal (s : ℝ)) ν ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β)) := by
    simpa using hmom i hi a
  have h := exterior_bound cutoffFamily_input hrest hTwo hn hL hdiv hβ B p₀ Cstar m q (s : ℝ)
    (by linarith) hC hm hexp.2.1 hexp.1 (by linarith [hexp.1]) hexp.2.2 hBl hrem hmoment
    Q S F r (by exact_mod_cast hru) v hv V hV henergy
  have he : (∑ z : S.Pair, (lpNorm (a z.val) (ENNReal.ofReal q) ν) ^ 2) =
      ∑ z ∈ P, (lpNorm (a z) (ENNReal.ofReal q) ν) ^ 2 := by
    change ∑ z ∈ P.attach, (lpNorm (a z.val) (ENNReal.ofReal q) ν) ^ 2 = _
    exact Finset.sum_attach P (fun z => (lpNorm (a z) (ENNReal.ofReal q) ν) ^ 2)
  rw [← he]
  simpa only [F, u, Nat.cast_pow] using h

end SigmaModel
