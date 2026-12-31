module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
public import Mathlib.Topology.Basic
import Phi44.Proofs.S9.Flow.ReferenceGrid
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Simultaneous depth and mass limit of precision entries

At fixed positive mass the entries are continuous-symbol Riemann
sums. The uniform derivative estimates of Proposition 7.1 allow the
mass and stiffness to vary along the expanding tori (line 2934).
-/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem fixed_precision_limit {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    (ha : GaussianReference.alias.Stmt)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : Site) :
    ∃ l : ℝ, Tendsto (fun n => (refCov b m (N n) ν t)⁻¹
      (refZ4Reduce (N n) x) (refZ4Reduce (N n) y)) atTop (𝓝 l) := by
  let F (q : Fin 4 → ℝ) := (refSymbol b m ν t q)⁻¹ * Real.cos (momentumDot q (x - y))
  have hν0 : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hc₁ : Continuous (fun q => (refSymbol b m ν t q)⁻¹) := by
    have hh := Complex.continuous_re.comp (RefZ4Fourier.covarianceData b ho m hν0 ht).2.1
    simpa only [Function.comp_def, Complex.ofReal_re, Function.comp_apply] using hh
  have hc₂ : Continuous (fun q => momentumDot q (x - y)) := by unfold momentumDot; fun_prop
  have hF : Continuous F := hc₁.mul (Real.continuous_cos.comp hc₂)
  refine ⟨_, (criticalFlow_grid_limit hN hF.continuousOn).congr' ?_⟩
  filter_upwards [refZ4_eventually_coord x hN, refZ4_eventually_coord y hN] with n hx hy
  have he := RefZ4Fourier.invEntry ha hb ho (hEven n) m hν ht
    (refZ4Reduce (N n) x) (refZ4Reduce (N n) y)
  rw [refZ4_torusLift_reduce x hx, refZ4_torusLift_reduce y hy] at he
  have hRe := congrArg Complex.re he
  have hcast : (((N n : ℂ) ^ 4)⁻¹) = ((((N n : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast] at hRe
  have hh : ∀ q : Fin 4 → ℝ, (RefZ4Fourier.phase q (x - y)).re = Real.cos (momentumDot q (x - y)) :=
    fun _ => Complex.exp_ofReal_mul_I_re _
  simpa only [F, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, hh, div_eq_mul_inv, mul_comm] using hRe.symm

private theorem precision_lipschitz {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ)
    {C : ℝ} (x y : TorusSite N)
    (h : ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Ioc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun v => (refCov b m N v t)⁻¹ x y) ν ∧
      DifferentiableAt ℝ (fun s => (refCov b m N ν s)⁻¹ x y) t ∧
      |deriv (fun v => (refCov b m N v t)⁻¹ x y) ν| ≤ C ∧
      |deriv (fun s => (refCov b m N ν s)⁻¹ x y) t| ≤ C)
    {ν ν' t t' : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) :
    dist ((refCov b m N ν t)⁻¹ x y) ((refCov b m N ν' t')⁻¹ x y) ≤
      C * dist ν ν' + C * dist t t' := by
  have h₁ := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (h v hv t ht).1)
    (fun v hv => (Real.norm_eq_abs _).trans_le (h v hv t ht).2.2.1)
    (convex_Icc (1 / 2 : ℝ) 2) hν' hν
  have h₂ := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (h ν' hν' s hs).2.1)
    (fun s hs => (Real.norm_eq_abs _).trans_le (h ν' hν' s hs).2.2.2)
    (convex_Ioc (0 : ℝ) 1) ht' ht
  exact (dist_triangle _ ((refCov b m N ν' t)⁻¹ x y) _).trans
    (add_le_add (by simpa only [dist_eq_norm] using h₁) (by simpa only [dist_eq_norm] using h₂))

/-- The precision matrix converges entrywise at fixed level along
expanding tori, as the stiffness converges and the mass tends to zero. -/
public theorem criticalFlow_precisionEntries_limit {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    (ha : GaussianReference.alias.Stmt) (hRef : GaussianReference.Stmt)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Icc (1 / 2 : ℝ) 2)
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (htlim : Tendsto t atTop (𝓝 0)) (x y : Site) :
    ∃ l : ℝ, Tendsto (fun n => (refCov b m (N n) (ν n) (t n))⁻¹
      (refZ4Reduce (N n) x) (refZ4Reduce (N n) y)) atTop (𝓝 l) := by
  obtain ⟨c, hc, C, hC, hRef⟩ := hRef
  have hν₀ := isClosed_Icc.mem_of_tendsto hνlim (.of_forall hν)
  let A (n : ℕ) (v s : ℝ) := (refCov b m (N n) v s)⁻¹ (refZ4Reduce (N n) x) (refZ4Reduce (N n) y)
  have hLip (n : ℕ) {v v' s s' : ℝ} (hv : v ∈ Icc (1 / 2 : ℝ) 2) (hv' : v' ∈ Icc (1 / 2 : ℝ) 2)
      (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1) :
      dist (A n v s) (A n v' s') ≤ C * dist v v' + C * dist s s' := by
    apply precision_lipschitz m _ _ _ hv hv' hs hs'
    intro a ha s hs
    let i := refZ4Reduce (N n) x
    let j := refZ4Reduce (N n) y
    obtain ⟨_, hn, _, _, _, hd, _, _, _, hMass, _⟩ :=
      (hRef b hb ho).1 (N n) (hEven n) m a ha s hs
    have hdecay := hd i j
    have he : Real.exp (-c * torusDist i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.sqrt_nonneg _))
    have hu := mul_le_mul_of_nonneg_left he hC.le
    rw [mul_one] at hu
    refine ⟨hn i j, (hMass i j).differentiableAt, ?_, ?_⟩
    · linarith only [hdecay, hu, abs_nonneg ((refCov b m (N n) a s)⁻¹ i j),
        abs_nonneg (deriv (fun r => (refCov b m (N n) a r)⁻¹ i j) s)]
    · linarith only [hdecay, hu, abs_nonneg ((refCov b m (N n) a s)⁻¹ i j),
        abs_nonneg (deriv (fun r => (refCov b m (N n) r s)⁻¹ i j) a)]
  apply criticalFlow_limit_of_cutoffs
  intro ε hε
  let δ := min (1 / 2) (ε / (4 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨l, hl⟩ := fixed_precision_limit hb ho m ha hN hEven hν₀ hδ x y
  refine ⟨_, l, hl, ?_⟩
  filter_upwards [htlim.eventually_lt_const hδ, Metric.tendsto_nhds.mp hνlim δ hδ] with n hn hdist
  have hts : dist (t n) δ ≤ δ := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hn.le)]
    exact sub_le_self _ (ht n).1.le
  have hB : C * δ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
    field_simp [hC.ne']
  change dist (A n (ν n) (t n)) (A n ν₀ δ) < ε
  calc
    _ ≤ C * dist (ν n) ν₀ + C * dist (t n) δ :=
      hLip n (hν n) hν₀ (ht n) ⟨hδ, hδ1⟩
    _ ≤ C * δ + C * δ := add_le_add
      (mul_le_mul_of_nonneg_left hdist.le hC.le) (mul_le_mul_of_nonneg_left hts hC.le)
    _ < ε := by linarith only [hB, hε]

end Phi44.Proofs
