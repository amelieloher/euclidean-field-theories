module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import SigmaModel.Proofs.Tools.History.Jensen
public import Mathlib.MeasureTheory.Function.L2Space

/-! L3729–L3736: comparison of conditional variances using L² bounds. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-- The inner-product integral of two L² functions is integrable and satisfies Cauchy–Schwarz. -/
theorem integral_inner_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) μ ∧
      |∫ z, inner ℝ (f z) (g z) ∂μ| ≤
        (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have he : (fun z => inner ℝ (hf.toLp f z) (hg.toLp g z)) =ᵐ[μ]
      fun z => inner ℝ (f z) (g z) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
    rw [h₁,h₂]
  refine ⟨(L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def]
  simpa only [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_congr_ae hg.coeFn_toLp] using abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

/-- Subtracting a conditional mean costs at most twice the L² norm. -/
theorem conditional_center_memLp {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure S) [SFinite μ]
    (κ : Kernel S T) [IsMarkovKernel κ] {f : S × T → E}
    (hf : MemLp f 2 (μ ⊗ₘ κ)) :
    let F := fun z : S × T => f z - ∫ t, f (z.1,t) ∂κ z.1
    MemLp F 2 (μ ⊗ₘ κ) ∧ eLpNorm F 2 (μ ⊗ₘ κ) ≤ 2 * eLpNorm f 2 (μ ⊗ₘ κ) := by
  let F₀ := fun s => ∫ t, f (s,t) ∂κ s
  have hJ := Tools.compProd_jensen μ κ 2 (by norm_num) f
    (by simpa using hf)
  have hF₀ : MemLp F₀ 2 μ := by simpa [F₀] using hJ.2.1
  have hμ : Measure.map Prod.fst (μ ⊗ₘ κ) = μ := Measure.fst_compProd μ κ
  have hpres : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ := ⟨measurable_fst,hμ⟩
  have hmem := hF₀.comp_measurePreserving hpres
  have he : eLpNorm (F₀ ∘ Prod.fst) 2 (μ ⊗ₘ κ) = eLpNorm F₀ 2 μ := by
    rw [← eLpNorm_map_measure (by rw [hμ]; exact hF₀.aestronglyMeasurable)
      measurable_fst.aemeasurable, hμ]
  have hle : eLpNorm F₀ 2 μ ≤ eLpNorm f 2 (μ ⊗ₘ κ) := by simpa [F₀] using hJ.2.2
  dsimp only
  refine ⟨hf.sub hmem, ?_⟩
  change eLpNorm (f - F₀ ∘ Prod.fst) 2 (μ ⊗ₘ κ) ≤ _
  rw [two_mul]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add_right (he.trans_le hle) _)

/-- A covariance difference is controlled by the centred companion and the L²
remainder. The tests may depend jointly on the conditioning and sampled variables. -/
theorem conditional_variance_perturbation {S T E : Type}
    [MeasurableSpace S] [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure S) [SFinite μ] (κ : Kernel S T)
    [IsMarkovKernel κ] {G N : S × T → E} (hG : MemLp G 2 (μ ⊗ₘ κ))
    (hN : MemLp N 2 (μ ⊗ₘ κ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hNa : eLpNorm N 2 (μ ⊗ₘ κ) ≤ ENNReal.ofReal a)
    (hGb : eLpNorm G 2 (μ ⊗ₘ κ) ≤ ENNReal.ofReal b) :
    |(∫ s, spinContractedCovariance (κ s) (fun t => G (s,t)+N (s,t))
      (fun t => G (s,t)+N (s,t)) ∂μ) -
      (∫ s, spinContractedCovariance (κ s) (fun t => G (s,t)) (fun t => G (s,t)) ∂μ)| ≤
      8*b*a + 4*a^2 := by
  let ν := μ ⊗ₘ κ
  let G₀ := fun z : S × T => G z - ∫ t, G (z.1,t) ∂κ z.1
  let N₀ := fun z : S × T => N z - ∫ t, N (z.1,t) ∂κ z.1
  let F₀ := fun z : S × T => G₀ z + N₀ z
  obtain ⟨hG₀,hGnorm⟩ := conditional_center_memLp μ κ hG
  obtain ⟨hN₀,hNnorm⟩ := conditional_center_memLp μ κ hN
  have hF₀ : MemLp F₀ 2 ν := hG₀.add hN₀
  change MemLp G₀ 2 ν at hG₀
  change MemLp N₀ 2 ν at hN₀
  have hGN := integral_inner_bound hG₀ hN₀
  have hNN := integral_inner_bound hN₀ hN₀
  have hGG := (integral_inner_bound hG₀ hG₀).1
  have hFF := (integral_inner_bound hF₀ hF₀).1
  have hGnorm' : (eLpNorm G₀ 2 ν).toReal ≤ 2*b := by
    have h : eLpNorm G₀ 2 ν ≤ ENNReal.ofReal (2*b) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact hGnorm.trans (mul_le_mul_right hGb _)
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*b)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hNnorm' : (eLpNorm N₀ 2 ν).toReal ≤ 2*a := by
    have h : eLpNorm N₀ 2 ν ≤ ENNReal.ofReal (2*a) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact hNnorm.trans (mul_le_mul_right hNa _)
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*a)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hEqG : (∫ s, spinContractedCovariance (κ s) (fun t => G (s,t))
      (fun t => G (s,t)) ∂μ) = ∫ z, inner ℝ (G₀ z) (G₀ z) ∂ν :=
    (Measure.integral_compProd hGG).symm
  have hEqF : (∫ s, spinContractedCovariance (κ s) (fun t => G (s,t)+N (s,t))
      (fun t => G (s,t)+N (s,t)) ∂μ) = ∫ z, inner ℝ (F₀ z) (F₀ z) ∂ν := by
    rw [Measure.integral_compProd hFF]
    apply integral_congr_ae
    filter_upwards [(Tools.compProd_jensen μ κ 2 (by norm_num) G
        (by simpa using hG)).1,
      (Tools.compProd_jensen μ κ 2 (by norm_num) N (by simpa using hN)).1] with s hs ht
    have hsi := hs.integrable (by norm_num)
    have hti := ht.integrable (by norm_num)
    unfold spinContractedCovariance
    rw [integral_add hsi hti]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [F₀,G₀,N₀]
    congr 1 <;> abel
  rw [hEqG,hEqF]
  have he (z : S × T) : inner ℝ (F₀ z) (F₀ z) =
      inner ℝ (G₀ z) (G₀ z) + (2*inner ℝ (G₀ z) (N₀ z) + inner ℝ (N₀ z) (N₀ z)) := by
    simp only [F₀,inner_add_left,inner_add_right,real_inner_comm (N₀ z) (G₀ z)]
    ring
  simp_rw [he]
  have hGN₂ : Integrable (fun z => 2 * inner ℝ (G₀ z) (N₀ z)) ν := hGN.1.const_mul 2
  have hsum : Integrable (fun z => 2 * inner ℝ (G₀ z) (N₀ z) +
      inner ℝ (N₀ z) (N₀ z)) ν := hGN₂.add hNN.1
  rw [integral_add hGG hsum, integral_add hGN₂ hNN.1, integral_const_mul,
    add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hg := hGN.2.trans (mul_le_mul hGnorm' hNnorm' ENNReal.toReal_nonneg (by positivity))
  have hn := hNN.2.trans (mul_le_mul hNnorm' hNnorm' ENNReal.toReal_nonneg (by positivity))
  linarith only [hg,hn]

/-- The contracted covariance of a signed sum is the sum of the pair covariances. -/
theorem covariance_finset_sum {Ω E I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset I) (u : I → ℝ) (F : I → Ω → E)
    (h : ∀ x ∈ s, MemLp (F x) 2 μ) :
    spinContractedCovariance μ (fun z => ∑ x ∈ s, u x • F x z)
      (fun z => ∑ x ∈ s, u x • F x z) =
      ∑ x ∈ s, ∑ y ∈ s, u x * u y * spinContractedCovariance μ (F x) (F y) := by
  let G := fun x z => F x z - ∫ q, F x q ∂μ
  have hG (x : I) (hx : x ∈ s) : MemLp (G x) 2 μ := (h x hx).sub (memLp_const _)
  have hm : ∫ z, ∑ x ∈ s, u x • F x z ∂μ =
      ∑ x ∈ s, u x • ∫ z, F x z ∂μ := by
    rw [integral_finsetSum _ (f := fun x z => u x • F x z)
      (fun x hx => ((h x hx).integrable (by norm_num)).smul _)]
    simp only [integral_smul]
  have hc (z : Ω) : (∑ x ∈ s, u x • F x z) - (∫ z, ∑ x ∈ s, u x • F x z ∂μ) =
      ∑ x ∈ s, u x • G x z := by
    rw [hm]
    simp only [G,smul_sub,Finset.sum_sub_distrib]
  have hi (x : I) (hx : x ∈ s) (y : I) (hy : y ∈ s) :
      Integrable (fun z => u x*u y*inner ℝ (G x z) (G y z)) μ :=
    (integral_inner_bound (hG x hx) (hG y hy)).1.const_mul _
  unfold spinContractedCovariance
  simp_rw [hc]
  have he (z : Ω) : inner ℝ (∑ x ∈ s, u x • G x z) (∑ y ∈ s, u y • G y z) =
      ∑ x ∈ s, ∑ y ∈ s, u x*u y*inner ℝ (G x z) (G y z) := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [real_inner_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x hx => integrable_finsetSum _ (fun y hy => hi x hx y hy))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_finsetSum _ (fun y hy => hi x hx y hy)]
  exact Finset.sum_congr rfl (fun y _ => integral_const_mul _ _)

/-- Covariance is invariant under subtraction of constants on an individual fibre. -/
theorem covariance_sub_const {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) (a b : E) :
    spinContractedCovariance μ (fun z => f z-a) (fun z => g z-b) =
      spinContractedCovariance μ f g := by
  unfold spinContractedCovariance
  rw [integral_sub hf (integrable_const a), integral_sub hg (integrable_const b)]
  simp only [integral_const, probReal_univ, one_smul]
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1 <;> abel

/-- The squared L² norm of the conditional centred function is the averaged fibre variance. -/
theorem conditional_center_variance {S T E : Type} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure S) [SFinite μ]
    (κ : Kernel S T) [IsMarkovKernel κ] {F : S × T → E}
    (hF : MemLp F 2 (μ ⊗ₘ κ)) :
    let G := fun z : S × T => F z - ∫ q, F (z.1,q) ∂κ z.1
    (eLpNorm G 2 (μ ⊗ₘ κ)).toReal ^ 2 =
      ∫ s, spinContractedCovariance (κ s) (fun q => F (s,q)) (fun q => F (s,q)) ∂μ := by
  intro G
  have hG : MemLp G 2 (μ ⊗ₘ κ) := (conditional_center_memLp μ κ hF).1
  have h := (integral_inner_bound hG hG).1
  change _ = ∫ s, (∫ q, inner ℝ (G (s,q)) (G (s,q)) ∂κ s) ∂μ
  rw [← Measure.integral_compProd h]
  have he : inner ℝ (hG.toLp G) (hG.toLp G) = ∫ z, inner ℝ (G z) (G z) ∂μ ⊗ₘ κ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with z hz
    rw [hz]
  rw [← he, real_inner_self_eq_norm_sq, Lp.norm_def, eLpNorm_congr_ae hG.coeFn_toLp]

/-- If the companion variance is already bounded, the centred comparison only
needs that bound and the uncentred remainder norm. -/
theorem conditional_variance_perturbation_centered {S T E : Type}
    [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure S) [SFinite μ] (κ : Kernel S T) [IsMarkovKernel κ]
    {G N : S × T → E} (hG : MemLp G 2 (μ ⊗ₘ κ))
    (hN : MemLp N 2 (μ ⊗ₘ κ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hNa : eLpNorm N 2 (μ ⊗ₘ κ) ≤ ENNReal.ofReal a)
    (hGb : (∫ s, spinContractedCovariance (κ s) (fun t => G (s,t))
      (fun t => G (s,t)) ∂μ) ≤ b^2) :
    |(∫ s, spinContractedCovariance (κ s) (fun t => G (s,t)+N (s,t))
        (fun t => G (s,t)+N (s,t)) ∂μ) -
      (∫ s, spinContractedCovariance (κ s) (fun t => G (s,t))
        (fun t => G (s,t)) ∂μ)| ≤ 8*b*a + 4*a^2 := by
  let G₀ : S × T → E := fun z => G z - ∫ q, G (z.1,q) ∂κ z.1
  have hG₀ : MemLp G₀ 2 (μ ⊗ₘ κ) := (conditional_center_memLp μ κ hG).1
  have hnorm : eLpNorm G₀ 2 (μ ⊗ₘ κ) ≤ ENNReal.ofReal b := by
    have hh := conditional_center_variance μ κ hG
    change (eLpNorm G₀ 2 (μ ⊗ₘ κ)).toReal^2 = _ at hh
    have hb' : (eLpNorm G₀ 2 (μ ⊗ₘ κ)).toReal ≤ b := by
      nlinarith only [hh,hGb,ENNReal.toReal_nonneg (a := eLpNorm G₀ 2 (μ ⊗ₘ κ)),
        hb, sq_nonneg ((eLpNorm G₀ 2 (μ ⊗ₘ κ)).toReal-b)]
    rw [← ENNReal.ofReal_toReal hG₀.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hb'
  have h := conditional_variance_perturbation μ κ hG₀ hN ha hb hNa hnorm
  have hEq : ∀ᵐ s ∂μ,
      spinContractedCovariance (κ s) (fun t => G₀ (s,t)+N (s,t))
        (fun t => G₀ (s,t)+N (s,t)) =
      spinContractedCovariance (κ s) (fun t => G (s,t)+N (s,t))
        (fun t => G (s,t)+N (s,t)) ∧
      spinContractedCovariance (κ s) (fun t => G₀ (s,t)) (fun t => G₀ (s,t)) =
      spinContractedCovariance (κ s) (fun t => G (s,t)) (fun t => G (s,t)) := by
    filter_upwards [(Tools.compProd_jensen μ κ 2 (by norm_num) G (by simpa using hG)).1,
      (Tools.compProd_jensen μ κ 2 (by norm_num) N (by simpa using hN)).1] with s hs ht
    have hi := hs.integrable (by norm_num)
    have hj := ht.integrable (by norm_num)
    let v := ∫ q, G (s,q) ∂κ s
    have he : (fun t => G₀ (s,t)+N (s,t)) = fun t => (G (s,t)+N (s,t))-v := by
      funext t
      dsimp [G₀,v]
      abel
    rw [he]
    exact ⟨covariance_sub_const (κ s) (hi.add hj) (hi.add hj) v v,
      covariance_sub_const (κ s) hi hi v v⟩
  rw [integral_congr_ae (hEq.mono fun _ h => h.1),
    integral_congr_ae (hEq.mono fun _ h => h.2)] at h
  exact h

end SigmaModel.SpinSameAncestor
