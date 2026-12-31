module

public import SigmaModel.Proofs.Euclid.Heat.AverageJets
public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Spatial derivatives of the scalar heat flow, P2:L2616, L2635.
-/

public section

open MeasureTheory Finset Set
open scoped NNReal ENNReal

namespace SigmaModel.EuclidHeatTools

theorem integral_norm_pow_eq_lpNorm_pow {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] {μ : Measure Ω} {f : Ω → G} {q : ℕ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) :
    (∫ ξ, ‖f ξ‖^q ∂μ) = lpNorm f (q : ℝ≥0∞) μ ^ q := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul
    (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0), Real.rpow_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private noncomputable def jetSum {N : EuclidNoise ι d} (X : EuclidFlow N) (r : ℕ)
    (z : EuclidCoords ι d) (t : ℝ) (ξ : N.Ω) : ℝ :=
  1 + ∑ j ∈ range (r+1), ‖iteratedFDeriv ℝ j (fun y => X ξ y t) z‖

omit [DecidableEq ι] in
private theorem jetSum_pos {N : EuclidNoise ι d} (X : EuclidFlow N) (r : ℕ)
    (z : EuclidCoords ι d) (t : ℝ) (ξ : N.Ω) : 1 ≤ jetSum X r z t ξ :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)

omit [DecidableEq ι] in
private theorem jet_le_jetSum {N : EuclidNoise ι d} (X : EuclidFlow N) (r j : ℕ)
    (z : EuclidCoords ι d) (t : ℝ) (ξ : N.Ω) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (fun y => X ξ y t) z‖ ≤ jetSum X r z t ξ := by
  refine (single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (fun y => X ξ y t) z‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
  exact le_add_of_nonneg_left zero_le_one

omit [DecidableEq ι] in
private theorem one_add_value_le {N : EuclidNoise ι d} (X : EuclidFlow N) (r : ℕ)
    (z : EuclidCoords ι d) (t : ℝ) (ξ : N.Ω) :
    1 + ‖X ξ z t‖ ≤ jetSum X r z t ξ := by
  unfold jetSum
  apply add_le_add_right
  simpa only [norm_iteratedFDeriv_zero] using
    (single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (fun y => X ξ y t) z‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.zero_lt_succ r)))

private theorem lpNorm_one_add_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r q : ℕ} (hq : 0 < q)
    {F : ℕ → Ω → ℝ} (hF : ∀ j, MemLp (F j) (q : ℝ≥0∞) μ) :
    MemLp (fun ξ => 1 + ∑ j ∈ range (r+1), F j ξ) (q : ℝ≥0∞) μ ∧
      lpNorm (fun ξ => 1 + ∑ j ∈ range (r+1), F j ξ) (q : ℝ≥0∞) μ ≤
        1 + ∑ j ∈ range (r+1), lpNorm (F j) (q : ℝ≥0∞) μ := by
  have hFs : MemLp (fun ξ => ∑ j ∈ range (r+1), F j ξ) (q : ℝ≥0∞) μ :=
    memLp_finsetSum _ fun j _ => hF j
  have hq' : 1 ≤ (q : ℝ≥0∞) := by exact_mod_cast (Nat.succ_le_iff.mpr hq)
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) (q : ℝ≥0∞) μ := memLp_const 1
  refine ⟨h1.add hFs, ?_⟩
  refine (lpNorm_add_le h1 (g := fun ξ => ∑ j ∈ range (r+1), F j ξ) hq').trans ?_
  rw [lpNorm_const (by positivity : (q : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero μ)]
  simp only [Real.norm_eq_abs, abs_one, one_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, Real.one_rpow]
  have h := lpNorm_sum_le (s := range (r+1)) (fun j _ => hF j) hq'
  have he : (∑ j ∈ range (r+1), F j) = (fun ξ => ∑ j ∈ range (r+1), F j ξ) := by
    funext ξ
    exact Finset.sum_apply ξ _ _
  rw [he] at h
  exact add_le_add_right h 1

private theorem polynomial_sum_bound {r : ℕ} {C : ℕ → ℝ} {k : ℕ → ℕ}
    (hC : ∀ j, 0 ≤ C j) {v : ℝ} (hv : 1 ≤ v) :
    1 + ∑ j ∈ range (r+1), C j * v^k j ≤
      (1 + ∑ j ∈ range (r+1), C j) * v^(∑ j ∈ range (r+1), k j) := by
  rw [add_mul, one_mul, sum_mul]
  refine add_le_add (one_le_pow₀ hv) ?_
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hv (single_le_sum (fun _ _ => Nat.zero_le _) hj)) (hC j)

private theorem jetSum_moments (hr : EuclidFlowRegularity.Stmt)
    {γ b : ℝ} {W : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (r q : ℕ) (hq : 0 < q) (T : ℝ) (hT : 0 ≤ T) :
    letI := N.space
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z t, t ∈ Icc 0 T →
      MemLp (jetSum X r z t) (q : ℝ≥0∞) N.law ∧
      lpNorm (jetSum X r z t) (q : ℝ≥0∞) N.law ≤ C * (1+‖z‖)^k := by
  let _ := N.space
  have _ := hN.1
  have hreg j := (hr d γ b W N X hb hN hW hX).2 j (q : ℝ≥0)
    T (by exact_mod_cast (Nat.succ_le_iff.mpr hq)) hT
  choose C k hC hreg using hreg
  let K := ∑ j ∈ range (r+1), k j
  refine ⟨1 + ∑ j ∈ range (r+1), C j, K,
    add_nonneg zero_le_one (sum_nonneg fun j _ => hC j), fun z t ht => ?_⟩
  let F j ξ := ‖iteratedFDeriv ℝ j (fun y => X ξ y t) z‖
  have hF (j : ℕ) : MemLp (F j) (q : ℝ≥0∞) N.law := by
    simpa only [ENNReal.coe_natCast] using (hreg j z t ht).1
  obtain ⟨hm,hsum⟩ := lpNorm_one_add_sum (r := r) hq hF
  refine ⟨hm, hsum.trans ?_⟩
  calc
    _ ≤ 1 + ∑ j ∈ range (r+1), C j * (1+‖z‖)^k j := by
      apply add_le_add_right
      exact sum_le_sum fun j _ => by
        simpa only [F, euclidLp, ENNReal.coe_natCast, toReal_eLpNorm] using (hreg j z t ht).2
    _ ≤ _ := polynomial_sum_bound hC (le_add_of_nonneg_right (norm_nonneg z))

private theorem test_jet_measurable (hr : EuclidFlowRegularity.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f) {t : ℝ} (ht : 0 ≤ t) :
    letI := N.space
    ∀ r z, StronglyMeasurable (fun ξ =>
      iteratedFDeriv ℝ r (fun y => f (X ξ y t)) z) := by
  let _ := N.space
  apply stronglyMeasurable_jet_family
  · intro z
    exact hf.1.continuous.measurable.comp (hX.1.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  · intro ξ
    exact hf.1.comp ((hr d γ b W N X hb hN hW hX).1 ξ t ht)

omit [DecidableEq ι] in
private theorem test_jet_bound {f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N} {t : ℝ}
    (hs : ∀ ξ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun z => X ξ z t))
    (hf : Bg.HasPolynomialJets f) (r k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ C * (1+‖z‖)^k)
    (z : EuclidCoords ι d) (ξ : N.Ω) :
    ‖iteratedFDeriv ℝ r (fun y => f (X ξ y t)) z‖ ≤
      r.factorial * C * (jetSum X r z t ξ)^(r+k+1) := by
  let S := jetSum X r z t ξ
  have hS : 1 ≤ S := jetSum_pos X r z t ξ
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hout j (hj : j ≤ r) : ‖iteratedFDeriv ℝ j f (X ξ z t)‖ ≤ C * S^k :=
    (h j hj _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_add_value_le X r z t ξ) _) hC)
  have hin j (hj : 1 ≤ j) (hjr : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun y => X ξ y t) z‖ ≤ S^j :=
    (jet_le_jetSum X r j z t ξ hjr).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hS hj)
  calc
    _ ≤ r.factorial * (C*S^k) * S^r :=
      norm_iteratedFDeriv_comp_le hf.1 (hs ξ) (by simp) z hout hin
    _ = r.factorial * C * S^(r+k) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (Nat.le_succ _))
      (by positivity)

private theorem integrate_test_jet {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ}
    (hq : 0 < q) {S : Ω → ℝ} (hm : MemLp S (q : ℝ≥0∞) μ) (hs : ∀ ξ, 0 ≤ S ξ)
    {J : Ω → E} (hJ : StronglyMeasurable J) {A D : ℝ} (hA : 0 ≤ A) (_hD : 0 ≤ D)
    (hb : ∀ ξ, ‖J ξ‖ ≤ A * S ξ^q) (hLp : lpNorm S (q : ℝ≥0∞) μ ≤ D) :
    Integrable J μ ∧ (∫ ξ, ‖J ξ‖ ∂μ) ≤ A * D^q := by
  have hi : Integrable (fun ξ => S ξ^q) μ := by
    simpa only [Real.norm_of_nonneg (hs _)] using hm.integrable_norm_pow'
  have hJi := (hi.const_mul A).mono' hJ.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hJi, (integral_mono hJi.norm (hi.const_mul A) hb).trans ?_⟩
  rw [integral_const_mul]
  have he := integral_norm_pow_eq_lpNorm_pow hq hm.aestronglyMeasurable
  simp only [Real.norm_of_nonneg (hs _)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hLp q) hA

private theorem flow_test_jet_moments (hr : EuclidFlowRegularity.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f) (r : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    letI := N.space
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z t, t ∈ Icc 0 T →
      Integrable (fun ξ => iteratedFDeriv ℝ r (fun y => f (X ξ y t)) z) N.law ∧
      (∫ ξ, ‖iteratedFDeriv ℝ r (fun y => f (X ξ y t)) z‖ ∂N.law) ≤ C * (1+‖z‖)^k := by
  let _ := N.space
  have _ := hN.1
  have htemp : Function.HasTemperateGrowth f :=
    ⟨hf.1, fun j => by obtain ⟨C,k,_,h⟩ := hf.2 j; exact ⟨k,C,h⟩⟩
  obtain ⟨k,C,hC,hf'⟩ := htemp.norm_iteratedFDeriv_le_uniform r
  let q := r+k+1
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨D,l,hD,hMom⟩ := jetSum_moments hr hb hN hW hX r q hq T hT
  refine ⟨r.factorial * C * D^q, l*q, by positivity, fun z t ht => ?_⟩
  obtain ⟨hm,hL⟩ := hMom z t ht
  have hbound := test_jet_bound ((hr d γ b W N X hb hN hW hX).1 · t ht.1) hf r k hC hf' z
  have h := integrate_test_jet hq hm
    (fun ξ => zero_le_one.trans (jetSum_pos X r z t ξ))
    (test_jet_measurable hr hb hN hW hX hf ht.1 r z)
    (by positivity : 0 ≤ r.factorial * C)
    (by positivity : 0 ≤ D * (1+‖z‖)^l) hbound hL
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [mul_pow, ← pow_mul]
  ring

/-- Spatial polynomial jets of the scalar heat operator, uniform on compact time intervals. -/
theorem heat_spatial_regularity (hr : EuclidFlowRegularity.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f) :
    (∀ t, 0 ≤ t → Bg.HasPolynomialJets (euclidHeat N X f t)) ∧
    ∀ (r : ℕ) (T : ℝ), 0 ≤ T → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ z t, t ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ r (euclidHeat N X f t) z‖ ≤ C * (1+‖z‖)^k := by
  let _ := N.space
  have _ := hN.1
  have hS (t : ℝ) (ht : 0 ≤ t) :
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (euclidHeat N X f t) ∧
        ∀ r z, iteratedFDeriv ℝ r (euclidHeat N X f t) z =
          ∫ ξ, iteratedFDeriv ℝ r (fun y => f (X ξ y t)) z ∂N.law := by
    choose C k hC hm using fun r => flow_test_jet_moments hr hb hN hW hX hf r t ht
    apply smooth_integral_of_jet_bounds
      (F := fun y ξ => f (X ξ y t))
      (fun ξ => hf.1.comp ((hr d γ b W N X hb hN hW hX).1 ξ t ht))
      (test_jet_measurable hr hb hN hW hX hf ht)
      (fun r z => (hm r z t ⟨ht,le_rfl⟩).1)
    intro r x
    refine ⟨C r * (2+‖x‖)^k r, mul_nonneg (hC r) (by positivity), fun y hy => ?_⟩
    refine (hm r y t ⟨ht,le_rfl⟩).2.trans (mul_le_mul_of_nonneg_left ?_ (hC r))
    apply pow_le_pow_left₀ (by positivity)
    have h := norm_add_le (y-x) x
    rw [sub_add_cancel] at h
    linarith
  have hB (r : ℕ) (T : ℝ) (hT : 0 ≤ T) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z t, t ∈ Set.Icc 0 T →
      ‖iteratedFDeriv ℝ r (euclidHeat N X f t) z‖ ≤ C * (1+‖z‖)^k := by
    obtain ⟨C,k,hC,hM⟩ := flow_test_jet_moments hr hb hN hW hX hf r T hT
    refine ⟨C,k,hC,fun z t ht => ?_⟩
    rw [(hS t ht.1).2 r z]
    exact (norm_integral_le_integral_norm _).trans (hM z t ht).2
  refine ⟨fun t ht => ⟨(hS t ht).1, fun r => ?_⟩, hB⟩
  obtain ⟨C,k,hC,h⟩ := hB r t ht
  exact ⟨C,k,hC,fun z => h z t ⟨ht,le_rfl⟩⟩

end SigmaModel.EuclidHeatTools
