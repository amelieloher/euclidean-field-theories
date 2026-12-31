module

public import SigmaModel.Proofs.Stable.Collision.Operators
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Bounded-degree coefficient limits

The coefficient normalization, subsequence, and locally uniform evaluation used
in `RotorCollision.Stmt`, L6432–L6436. The locally uniform estimate adapts
`SigmaModel/Proofs/Bg/Complex/Roots/PolynomialLimit.lean` to general finite variables.
-/

public section

open Filter MvPolynomial Set Topology

namespace SigmaModel.RotorCollision

noncomputable section

variable {σ : Type*} [Fintype σ]

private def degreeIndices (σ : Type*) [Finite σ] (m : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le m).toFinset

private theorem mem_degreeIndices {m : ℕ} {a : σ →₀ ℕ} :
    a ∈ degreeIndices σ m ↔ Finsupp.degree a ≤ m :=
  Set.Finite.mem_toFinset _

private theorem support_subset_degreeIndices {p : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p.totalDegree ≤ m) : p.support ⊆ degreeIndices σ m :=
  fun _ ha => mem_degreeIndices.mpr ((le_totalDegree ha).trans hp)

private theorem sum_degreeIndices {M : Type*} [AddCommMonoid M] {m : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ m)
    (L : MvPolynomial σ ℝ →+ M) :
    L p = ∑ a ∈ degreeIndices σ m, L (monomial a (p.coeff a)) := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine Finset.sum_subset (support_subset_degreeIndices hp) fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, map_zero, map_zero]

theorem CoeffTendsto.linear {ι : Type*} {l : Filter ι}
    {p : ι → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} (h : CoeffTendsto p q l)
    {m : ℕ} (hp : ∀ i, (p i).totalDegree ≤ m) (hq : q.totalDegree ≤ m)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Tendsto (fun i => L (p i)) l (𝓝 (L q)) := by
  have he (a : σ →₀ ℕ) (r : ℝ) : L (monomial a r) = r * L (monomial a 1) := by
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have hs (P : MvPolynomial σ ℝ) (hP : P.totalDegree ≤ m) :
      L P = ∑ a ∈ degreeIndices σ m, P.coeff a * L (monomial a 1) := by
    have hsum := sum_degreeIndices hP L.toAddMonoidHom
    change L P = ∑ a ∈ degreeIndices σ m, L (monomial a (P.coeff a)) at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun a _ => he a _
  have heq : (fun i => L (p i)) = fun i =>
      ∑ a ∈ degreeIndices σ m, (p i).coeff a * L (monomial a 1) :=
    funext fun i => hs _ (hp i)
  rw [heq, hs q hq]
  exact tendsto_finsetSum _ fun a _ => (h a).mul_const _

private theorem aeval_degreeIndices {p : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p.totalDegree ≤ m) (z : σ → ℂ) :
    aeval z p = ∑ a ∈ degreeIndices σ m, (p.coeff a : ℂ) * ∏ j, z j ^ a j := by
  have h := sum_degreeIndices hp (aeval z).toRingHom.toAddMonoidHom
  change aeval z p = ∑ a ∈ degreeIndices σ m, aeval z (monomial a (p.coeff a)) at h
  simpa only [aeval_monomial, Complex.coe_algebraMap, Finsupp.prod_pow] using h

theorem CoeffTendsto.locallyUniformly {ι : Type*} {l : Filter ι}
    {p : ι → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} (h : CoeffTendsto p q l)
    {m : ℕ} (hp : ∀ i, (p i).totalDegree ≤ m) (hq : q.totalDegree ≤ m) :
    TendstoLocallyUniformly (fun i (z : σ → ℂ) => aeval z (p i)) (fun z => aeval z q) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hc (a : σ →₀ ℕ) : Continuous fun z : σ → ℂ => ∏ j, z j ^ a j :=
    continuous_finsetProd _ fun j _ => (continuous_apply j).pow (a j)
  choose M hM using fun a => hK.exists_bound_of_continuousOn (hc a).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht (a : σ →₀ ℕ) : Tendsto (fun i => (p i).coeff a - q.coeff a) l (𝓝 0) := by
    simpa only [sub_self] using (h a).sub_const (q.coeff a)
  have hb := tendsto_finsetSum (degreeIndices σ m) fun a _ => (ht a).norm.mul_const |M a|
  simp only [norm_zero, zero_mul, Finset.sum_const_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with i hi z hz
  refine lt_of_le_of_lt ?_ hi
  rw [dist_comm, dist_eq_norm, aeval_degreeIndices (hp i), aeval_degreeIndices hq,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((hM a z hz).trans (le_abs_self _)) (norm_nonneg _)

omit [Fintype σ] in
theorem normalize_coefficients {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (∀ a, |(c • p).coeff a| ≤ 1) ∧ ∃ a, |(c • p).coeff a| = 1 := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image p.support (fun a => |p.coeff a|)
    (support_nonempty.mpr hp)
  have hpos := abs_pos.mpr (mem_support_iff.mp ha)
  refine ⟨|p.coeff a|⁻¹, inv_pos.mpr hpos, ?_, a, ?_⟩
  · intro b
    by_cases hb : b ∈ p.support
    · rw [coeff_smul, smul_eq_mul, abs_mul, abs_inv, abs_abs, ← div_eq_inv_mul]
      exact (div_le_one hpos).mpr (hmax b hb)
    · simp [notMem_support_iff.mp hb]
  · rw [coeff_smul, smul_eq_mul, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ hpos.ne']

private theorem coeff_of_vector {m : ℕ} (b : degreeIndices σ m → ℝ)
    (a : degreeIndices σ m) :
    (∑ j : degreeIndices σ m, monomial j.val (b j)).coeff a.val = b a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    have hj' : j.val ≠ a.val := fun h => hj (Subtype.ext h)
    simp [coeff_monomial, hj']
  · simp

private theorem coeff_of_vector_outside {m : ℕ} (b : degreeIndices σ m → ℝ)
    {a : σ →₀ ℕ} (ha : a ∉ degreeIndices σ m) :
    (∑ j : degreeIndices σ m, monomial j.val (b j)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : j.val ≠ a := fun h => ha (h ▸ j.property)
  simp [coeff_monomial, hj]

theorem compact_coefficients {p : ℕ → MvPolynomial σ ℝ} {m : ℕ}
    (hp : ∀ n, (p n).totalDegree ≤ m) (hb : ∀ n a, |(p n).coeff a| ≤ 1)
    (hn : ∀ n, ∃ a, |(p n).coeff a| = 1) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc 0 1) :
    ∃ (q : MvPolynomial σ ℝ) (v : ℝ) (φ : ℕ → ℕ),
      q ≠ 0 ∧ StrictMono φ ∧ CoeffTendsto (p ∘ φ) q atTop ∧
        Tendsto (u ∘ φ) atTop (𝓝 v) := by
  classical
  let K := (univ.pi fun _ : degreeIndices σ m => Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  let f (n : ℕ) := ((fun a : degreeIndices σ m => (p n).coeff a.val), u n)
  have hf (n : ℕ) : f n ∈ K :=
    ⟨fun a _ => abs_le.mp (hb n a.val), hu n⟩
  obtain ⟨⟨b, v⟩, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hf
  let q : MvPolynomial σ ℝ := ∑ a : degreeIndices σ m, monomial a.val (b a)
  have hconv : CoeffTendsto (p ∘ φ) q atTop := by
    intro a
    by_cases ha : a ∈ degreeIndices σ m
    · rw [show q.coeff a = b ⟨a, ha⟩ from coeff_of_vector b ⟨a, ha⟩]
      have hfst := (continuous_fst.tendsto (b, v)).comp hlim
      exact tendsto_pi_nhds.mp hfst ⟨a, ha⟩
    · have hz (n : ℕ) : (p n).coeff a = 0 :=
        notMem_support_iff.mp (fun hs => ha (support_subset_degreeIndices (hp n) hs))
      simp only [Function.comp_apply, hz, q, coeff_of_vector_outside b ha]
      exact tendsto_const_nhds
  refine ⟨q, v, φ, ?_, hφ, hconv, (continuous_snd.tendsto (b, v)).comp hlim⟩
  intro hq
  have he : ∀ᶠ n in atTop, ∀ a : degreeIndices σ m, |(p (φ n)).coeff a.val| < 1 := by
    apply eventually_all.mpr
    intro a
    have ht := (hconv a.val).abs
    have hz : q.coeff a.val = 0 := by simp [hq]
    simp only [hz, abs_zero] at ht
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hne⟩ := he.exists
  obtain ⟨a, ha⟩ := hn (φ n)
  have hs : a ∈ (p (φ n)).support :=
    mem_support_iff.mpr (fun hz => by simp [hz] at ha)
  exact (ne_of_lt (hne ⟨a, support_subset_degreeIndices (hp _) hs⟩)) ha

end

end SigmaModel.RotorCollision
