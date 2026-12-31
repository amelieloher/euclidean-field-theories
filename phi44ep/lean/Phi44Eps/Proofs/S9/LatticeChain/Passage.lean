module

public import Phi44Eps.Proofs.S9.LatticeChain.Truncation
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.LatticeChain.Varying
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The passage from finite sets to the lattice

Paper `paper/phi44eps.tex`, line 3001. Let the laws `ν_n` converge locally to `ν`, and let the kernels `κ_n(k)` converge locally to `κ(k)` for sources `k` of finite support, with a common bound
for the influence of the source. If `κ_n(h_ι)` is the law of the field given the observations `h` for `ν_n`, then `κ(h_ι)` is the law of the field given the observations for `ν`
(`integral_eq_of_limit`). All observations contain the same noise, so only the law of the field depends on `n`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {T Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ζ : T → Ω → ℝ} {ι : Site → T} {d : T → Site → ℝ} {s : Finset Site} {I : Finset T}
  {L : ℝ} {Ψ : Field × (T → ℝ) → ℝ} {νs : ℕ → Measure Field} {ν : Measure Field} [∀ n, IsProbabilityMeasure (νs n)] [IsProbabilityMeasure ν]
  {κs : ℕ → Kernel Field Field} {κ : Kernel Field Field} [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]

omit [MeasurableSpace Ω] in
private theorem abs_observed_sub_le (hd : ∀ t y, 0 ≤ d t y) (B : Finset Site) (φ φ' : Field) (ω : Ω) (t : T) :
    |observed B d ζ φ ω t - observed B d ζ φ' ω t| ≤ ∑ y ∈ B, d t y * |φ y - φ' y| := by
  rw [observed, observed, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hd t y)]

private theorem integrable_unit {u : Ω → ℝ} (hu : Measurable u) (h0 : ∀ ω, 0 ≤ u ω) (h1 : ∀ ω, u ω ≤ 1) : Integrable u P :=
  Integrable.of_bound hu.aestronglyMeasurable 1 (.of_forall fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩)

/-- A bound that holds for all `ω` passes to the mean over the noise. -/
private theorem abs_integral_sub_le_of {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P) {c : ℝ} (h : ∀ ω, |u ω - v ω| ≤ c) : |∫ ω, u ω ∂P - ∫ ω, v ω ∂P| ≤ c := by
  rw [← integral_sub hu hv]
  have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => u ω - v ω) (.of_forall h)
  simpa using h1

/-- The truncated means of a test function converge. -/
private theorem tendsto_test (hν : ConvergesLocally νs atTop ν) (hd : ∀ t y, 0 ≤ d t y) (hm : ∀ t, Measurable (ζ t)) (hL : 0 ≤ L) (hΨ : IsTest s I L Ψ) (B : Finset Site) :
    Tendsto (fun n => ∫ p, Ψ (p.1, observed B d ζ p.1 p.2) ∂(νs n).prod P) atTop (𝓝 (∫ p, Ψ (p.1, observed B d ζ p.1 p.2) ∂ν.prod P)) := by
  classical
  have hB := measurable_observed (d := d) hm B
  have hu : Measurable fun p : Field × Ω => Ψ (p.1, observed B d ζ p.1 p.2) := hΨ.measurable.comp (measurable_fst.prodMk hB)
  have hi (ρ : Measure Field) [IsProbabilityMeasure ρ] : Integrable (fun p : Field × Ω => Ψ (p.1, observed B d ζ p.1 p.2)) (ρ.prod P) :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (.of_forall fun p => abs_le.2 ⟨by linarith [hΨ.nonneg (p.1, observed B d ζ p.1 p.2)], hΨ.le_one _⟩)
  have hiω (φ : Field) : Integrable (fun ω => Ψ (φ, observed B d ζ φ ω)) P := integrable_unit (hu.comp measurable_prodMk_left) (fun _ => hΨ.nonneg _) fun _ => hΨ.le_one _
  simp only [integral_prod _ (hi _)]
  refine tendsto_integral_varying hν (f := fun _ φ => ∫ ω, Ψ (φ, observed B d ζ φ ω) ∂P) (s := s ∪ B) (l := fun y => L * (1 + ∑ t ∈ I, d t y))
    (fun _ φ => integral_nonneg fun _ => hΨ.nonneg _) (fun _ φ => ?_) (fun _ φ φ' => ?_) fun φ => tendsto_const_nhds
  · simpa using integral_mono (hiω φ) (integrable_const (1 : ℝ)) fun ω => hΨ.le_one _
  · refine abs_integral_sub_le_of (hiω φ) (hiω φ') fun ω => (hΨ.lip _ _).trans ?_
    have h1 : ∑ x ∈ s, |φ x - φ' x| ≤ ∑ x ∈ s ∪ B, |φ x - φ' x| := Finset.sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _
    have h2 : ∑ t ∈ I, |observed B d ζ φ ω t - observed B d ζ φ' ω t| ≤ ∑ y ∈ s ∪ B, (∑ t ∈ I, d t y) * |φ y - φ' y| := by
      refine (Finset.sum_le_sum fun t _ => (abs_observed_sub_le hd B φ φ' ω t).trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁ := s)) fun y _ _ =>
        mul_nonneg (hd t y) (abs_nonneg _))).trans_eq ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL).trans_eq ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- The truncated conditional means converge. -/
private theorem tendsto_kernelMean {q : Site → Site → ℝ≥0∞} (hq : ∀ x, ∑' w, q x w ≠ ⊤) (hν : ConvergesLocally νs atTop ν) (hd : ∀ t y, 0 ≤ d t y)
    (hm : ∀ t, Measurable (ζ t)) (hL : 0 ≤ L) (hΨ : IsTest s I L Ψ) (hκs : ∀ n, Influence s Set.univ q (κs n)) (C B : Finset Site)
    (hlim : ∀ k, ConvergesLocally (fun n => κs n (cutTo C k)) atTop (κ (cutTo C k))) :
    Tendsto (fun n => ∫ p, kernelMean (κs n) Ψ (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2) ∂(νs n).prod P) atTop
      (𝓝 (∫ p, kernelMean κ Ψ (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2) ∂ν.prod P)) := by
  have hB := measurable_observed (d := d) hm B
  have hι : Measurable fun (z : T → ℝ) (w : Site) => z (ι w) := Measurable.of_eval fun w => measurable_pi_apply _
  have hc : Measurable fun p : Field × Ω => (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2) := ((measurable_cutTo C).comp (hι.comp hB)).prodMk hB
  have hu (κ : Kernel Field Field) [IsMarkovKernel κ] : Measurable fun p : Field × Ω => kernelMean κ Ψ (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2) :=
    (measurable_kernelMean hΨ.measurable).comp hc
  have hi (κ : Kernel Field Field) [IsMarkovKernel κ] (ρ : Measure Field) [IsProbabilityMeasure ρ] :
      Integrable (fun p : Field × Ω => kernelMean κ Ψ (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2)) (ρ.prod P) :=
    Integrable.of_bound (hu κ).aestronglyMeasurable 1 (.of_forall fun p => abs_le.2 ⟨by linarith [kernelMean_nonneg (κ := κ) hΨ (cutTo C fun w => observed B d ζ p.1 p.2 (ι w), observed B d ζ p.1 p.2)], kernelMean_le_one hΨ _⟩)
  have hiω (κ : Kernel Field Field) [IsMarkovKernel κ] (φ : Field) : Integrable (fun ω => kernelMean κ Ψ (cutTo C fun w => observed B d ζ φ ω (ι w), observed B d ζ φ ω)) P :=
    integrable_unit ((hu κ).comp measurable_prodMk_left) (fun _ => kernelMean_nonneg hΨ _) fun _ => kernelMean_le_one hΨ _
  simp only [integral_prod _ (hi _ _)]
  have hqx (x w : Site) : q x w ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (hq x) w
  refine tendsto_integral_varying hν (f := fun n φ => ∫ ω, kernelMean (κs n) Ψ (cutTo C fun w => observed B d ζ φ ω (ι w), observed B d ζ φ ω) ∂P) (s := B)
    (l := fun y => L * (∑ t ∈ I, d t y + ∑ x ∈ s, ∑ w ∈ C, (q x w).toReal * d (ι w) y)) (fun _ φ => integral_nonneg fun _ => kernelMean_nonneg hΨ _) (fun n φ => ?_)
    (fun n φ φ' => ?_) fun φ => ?_
  · simpa using integral_mono (hiω (κs n) φ) (integrable_const (1 : ℝ)) fun ω => kernelMean_le_one hΨ _
  · refine abs_integral_sub_le_of (hiω _ φ) (hiω _ φ') fun ω => ?_
    have h1 := ofReal_abs_kernelMean_sub_le (hκs n) hL hΨ (Set.mem_univ (cutTo C fun w => observed B d ζ φ ω (ι w))) (Set.mem_univ (cutTo C fun w => observed B d ζ φ' ω (ι w)))
      (observed B d ζ φ ω) (observed B d ζ φ' ω)
    have h2 (x : Site) : ∑' w, q x w * ENNReal.ofReal |cutTo C (fun w => observed B d ζ φ ω (ι w)) w - cutTo C (fun w => observed B d ζ φ' ω (ι w)) w| =
        ENNReal.ofReal (∑ w ∈ C, (q x w).toReal * |observed B d ζ φ ω (ι w) - observed B d ζ φ' ω (ι w)|) := by
      rw [tsum_eq_sum (s := C) fun w hw => by simp [cutTo, hw], ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hqx x w)]
      simp only [cutTo, hw, ite_true]
    have h0 (x : Site) : 0 ≤ ∑ w ∈ C, (q x w).toReal * |observed B d ζ φ ω (ι w) - observed B d ζ φ' ω (ι w)| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have h0' : 0 ≤ ∑ t ∈ I, |observed B d ζ φ ω t - observed B d ζ φ' ω t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [h2] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _, ← ENNReal.ofReal_add h0' (Finset.sum_nonneg fun x _ => h0 x),
      ← ENNReal.ofReal_mul hL, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (add_nonneg h0' (Finset.sum_nonneg fun x _ => h0 x)))] at h1
    refine h1.trans ?_
    have h3 : ∑ t ∈ I, |observed B d ζ φ ω t - observed B d ζ φ' ω t| ≤ ∑ y ∈ B, (∑ t ∈ I, d t y) * |φ y - φ' y| := by
      refine (Finset.sum_le_sum fun t _ => abs_observed_sub_le hd B φ φ' ω t).trans_eq ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    have h4 : ∑ x ∈ s, ∑ w ∈ C, (q x w).toReal * |observed B d ζ φ ω (ι w) - observed B d ζ φ' ω (ι w)| ≤
        ∑ y ∈ B, (∑ x ∈ s, ∑ w ∈ C, (q x w).toReal * d (ι w) y) * |φ y - φ' y| := by
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (abs_observed_sub_le hd B φ φ' ω (ι w)) ENNReal.toReal_nonneg).trans_eq ?_
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (s := B)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    refine (mul_le_mul_of_nonneg_left (add_le_add h3 h4) hL).trans_eq ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hiω (κs n) φ).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => abs_le.2 ⟨by linarith [kernelMean_nonneg (κ := κs n) hΨ (cutTo C fun w => observed B d ζ φ ω (ι w), observed B d ζ φ ω)], kernelMean_le_one hΨ _⟩)
      (.of_forall fun ω => ?_)
    have hloc : GrowingSource.IsLocal fun φ' : Field => Ψ (φ', observed B d ζ φ ω) :=
      GrowingSource.isLocal_of_lipschitz (s := s) (l := fun _ => L) fun φ₁ φ₂ => (hΨ.lip (φ₁, _) (φ₂, _)).trans_eq (by simp [Finset.mul_sum])
    exact hloc.tendsto_integral (hlim _)

/-- **The passage to the limit.** -/
theorem integral_eq_of_limit {q : Site → Site → ℝ≥0∞} {G : Set Field} {K₀ K₁ M : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤) (hK₁ : K₁ ≠ ⊤) (hM : M ≠ ⊤) (hq : ∀ x, ∑' w, q x w ≠ ⊤)
    (hν : ConvergesLocally νs atTop ν) (hd : ∀ t y, 0 ≤ d t y) (hds : ∀ t, ∑' y, ENNReal.ofReal (d t y) ≤ M) (hm : ∀ t, Measurable (ζ t))
    (hζ : ∀ t, ∫⁻ ω, ENNReal.ofReal |ζ t ω| ∂P ≤ K₀) (hνs : ∀ n y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂νs n ≤ K₁) (hν1 : ∀ y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂ν ≤ K₁)
    (hκs : ∀ n, Influence s Set.univ q (κs n)) (hκ : Influence s G q κ) (hGC : ∀ C k, cutTo C k ∈ G)
    (hG : ∀ᵐ p ∂ν.prod P, (fun w => fullObs d ζ p.1 p.2 (ι w)) ∈ G) (hlim : ∀ C k, ConvergesLocally (fun n => κs n (cutTo C k)) atTop (κ (cutTo C k)))
    (hL : 0 ≤ L) (hΨ : IsTest s I L Ψ)
    (heq : ∀ n, ∫ p, Ψ (p.1, fullObs d ζ p.1 p.2) ∂(νs n).prod P = ∫ p, kernelMean (κs n) Ψ (fun w => fullObs d ζ p.1 p.2 (ι w), fullObs d ζ p.1 p.2) ∂(νs n).prod P) :
    ∫ p, Ψ (p.1, fullObs d ζ p.1 p.2) ∂ν.prod P = ∫ p, kernelMean κ Ψ (fun w => fullObs d ζ p.1 p.2 (ι w), fullObs d ζ p.1 p.2) ∂ν.prod P := by
  have hs (t : T) : ∑' y, ENNReal.ofReal (d t y) ≠ ⊤ := ((hds t).trans_lt hM.lt_top).ne
  have hK (ρ : Measure Field) [IsProbabilityMeasure ρ] (hρ : ∀ y, ∫⁻ φ, ENNReal.ofReal |φ y| ∂ρ ≤ K₁) (w : Site) :
      ∫⁻ p, ENNReal.ofReal |fullObs d ζ p.1 p.2 (ι w)| ∂ρ.prod P ≤ K₀ + K₁ * M := (lintegral_fullObs_le hd hm hρ hζ (ι w)).trans (by gcongr; exact hds _)
  have hK₂ : K₀ + K₁ * M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hK₀, ENNReal.mul_ne_top hK₁ hM⟩
  refine eq_of_forall_dist_le fun η hη => ?_
  rw [Real.dist_eq]
  have hη6 : 0 < η / 6 := by positivity
  obtain ⟨C, hC⟩ := exists_errB_le hs hK₁ hK₂ hq ι s I L (ENNReal.ofReal_pos.2 hη6)
  obtain ⟨B, hB, hA⟩ := (hC.and ((tendsto_errA hs hK₁ I L).eventually_lt_const (ENNReal.ofReal_pos.2 hη6))).exists
  have t1 := Metric.tendsto_atTop.1 (tendsto_test (P := P) hν hd hm hL hΨ B) (η / 6) hη6
  have t2 := Metric.tendsto_atTop.1 (tendsto_kernelMean (P := P) (ι := ι) (κ := κ) hq hν hd hm hL hΨ hκs C B (hlim C)) (η / 6) hη6
  obtain ⟨n₁, h1⟩ := t1
  obtain ⟨n₂, h2⟩ := t2
  let n := max n₁ n₂
  have a1 := h1 n (le_max_left _ _)
  have a2 := h2 n (le_max_right _ _)
  rw [Real.dist_eq] at a1 a2
  have toR {a : ℝ} {e : ℝ≥0∞} (h : ENNReal.ofReal |a| ≤ e) (he : e < ENNReal.ofReal (η / 6)) : |a| ≤ η / 6 := (ENNReal.ofReal_le_ofReal_iff hη6.le).1 (h.trans he.le)
  have b1 := toR (test_sub_le (P := P) hd hm hν1 hL hΨ B) hA
  have b2 := toR (test_sub_le (P := P) hd hm (hνs n) hL hΨ B) hA
  have b3 := toR (kernelMean_sub_le (P := P) hκ hd hm hν1 (hK ν hν1) hL hΨ C B (hGC C) hG) hB
  have b4 := toR (kernelMean_sub_le (P := P) (hκs n) hd hm (hνs n) (hK (νs n) (hνs n)) hL hΨ C B (fun _ => Set.mem_univ _) (.of_forall fun _ => Set.mem_univ _)) hB
  have e := heq n
  rw [abs_le] at b1 b2 b3 b4 ⊢
  rw [abs_lt] at a1 a2
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, a1.1, a1.2, a2.1, a2.2]

end Phi44Eps.Proofs.LatticeChain
