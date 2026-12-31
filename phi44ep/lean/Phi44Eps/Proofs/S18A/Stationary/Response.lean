module

public import Phi44Eps.Proofs.S18A.Stationary.Critical
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S18A.Stationary.Shape
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S9.Size.Observation
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# The means and the Laplace transforms converge

Paper `paper/phi44eps.tex`, lines 7785–7793 (Step 3). Along `crit ε` the numbers `⟨a, m_r(k)⟩` converge, for a source `k ∈ C_c(ℝ³)` in units of `r` and for functions `a` on the tori that are close in `ℓ¹` to functions in `C_c(ℝ³)`
(`exists_tendsto_mean`): the differences of `W_r` converge, and they determine the mean up to a small error. In the same way `W_{rℓ}(a)` converges (`exists_tendsto_logLaplace`).
-/

public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- A function that is close to convergent functions converges. -/
theorem exists_tendsto_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ} (h : ∀ η > (0 : ℝ), ∃ F : ι → ℝ, (∃ a, Tendsto F l (𝓝 a)) ∧ ∀ᶠ i in l, |f i - F i| ≤ η) :
    ∃ a, Tendsto f l (𝓝 a) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨F, ⟨a, ha⟩, hF⟩ := h (ε / 4) (by positivity)
  refine ⟨Metric.ball a (ε / 2), ?_, fun x hx y hy => ?_⟩
  · refine mem_map.2 ?_
    filter_upwards [hF, Metric.tendsto_nhds.1 ha (ε / 4) (by positivity)] with i h1 h2
    rw [Set.mem_preimage, Metric.mem_ball]
    refine (dist_triangle _ (F i) _).trans_lt ?_
    rw [Real.dist_eq]
    linarith only [h1, h2]
  · refine (dist_triangle_right _ _ a).trans_lt ?_
    linarith only [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]

/-- The natural unit `r^{(3+α)/2}`. -/
@[expose] noncomputable def rho (ε r : ℝ) : ℝ := r ^ ((3 + alphaExp ε) / 2)

theorem rho_pos (ε : ℝ) {r : ℝ} (hr : 0 < r) : 0 < rho ε r := Real.rpow_pos_of_pos hr _

theorem rho_mul_self (ε : ℝ) {r : ℝ} (hr : 0 < r) : rho ε r * rho ε r = r ^ 3 * r ^ alphaExp ε := by
  rw [rho, ← Real.rpow_add hr, ← Real.rpow_natCast r 3, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

theorem src_eq {ε r : ℝ} (hr : 0 < r) (n : ℕ) (q : Space → ℝ) (x : TorusSite n) : src ε r n q x = (rho ε r)⁻¹ * q (scaledSite r (torusRep x)) := by
  rw [src, unitSource, Real.rpow_neg hr.le, rho]

/-- The sizes of a source from `C_c(ℝ³)`. -/
theorem exists_src_bounds {q : Space → ℝ} (hq : IsCc q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε r : ℝ) (n : ℕ) [NeZero n], 1 ≤ r → ∑ x, |src ε r n q x| ≤ A * (r ^ 3 / rho ε r) ∧ ∀ x, |src ε r n q x| ≤ A * (rho ε r)⁻¹ := by
  obtain ⟨M, hM⟩ := hq.2.exists_bound_of_continuous hq.1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨T, hT⟩ := hq.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨B, hB, hs⟩ := exists_sum_exp_le one_pos
  have hd (u : Space) : |q u| ≤ M * Real.exp T * Real.exp (-(1 * ‖u‖)) := by
    by_cases hu : u ∈ tsupport q
    · have h1 := mem_closedBall_zero_iff.1 (hT hu)
      rw [mul_assoc, ← Real.exp_add]
      exact (hM u).trans (le_mul_of_one_le_right hM0 (Real.one_le_exp (by linarith only [h1])))
    · rw [image_eq_zero_of_notMem_tsupport hu, abs_zero]
      positivity
  refine ⟨M * Real.exp T * B + M + 1, by positivity, fun ε r n _ hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hρ := rho_pos ε hr0
  have habs (x : TorusSite n) : |src ε r n q x| = (rho ε r)⁻¹ * |q (scaledSite r (torusRep x))| := by rw [src_eq hr0, abs_mul, abs_of_pos (inv_pos.2 hρ)]
  constructor
  · have h1 : ∑ x : TorusSite n, (r ^ 3)⁻¹ * Real.exp (-(1 * ‖scaledSite r (torusRep x)‖)) ≤ B := by
      refine le_trans ?_ (hs r hr (univ.map ⟨torusRep (N := n), FiniteSet.torusRep_injective⟩))
      rw [sum_map]
      exact sum_le_sum fun x _ => le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
    calc ∑ x, |src ε r n q x| ≤ ∑ x : TorusSite n, M * Real.exp T * (r ^ 3 / rho ε r) * ((r ^ 3)⁻¹ * Real.exp (-(1 * ‖scaledSite r (torusRep x)‖))) := by
          refine sum_le_sum fun x _ => ?_
          rw [habs]
          refine (mul_le_mul_of_nonneg_left (hd _) (inv_pos.2 hρ).le).trans_eq ?_
          field_simp
      _ = M * Real.exp T * (r ^ 3 / rho ε r) * ∑ x : TorusSite n, (r ^ 3)⁻¹ * Real.exp (-(1 * ‖scaledSite r (torusRep x)‖)) := (mul_sum _ _ _).symm
      _ ≤ M * Real.exp T * (r ^ 3 / rho ε r) * B := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M * Real.exp T * B * (r ^ 3 / rho ε r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hM0]) (by positivity)
  · intro x
    rw [habs, mul_comm]
    refine mul_le_mul_of_nonneg_right ((hM _).trans ?_) (inv_pos.2 hρ).le
    have : 0 ≤ M * Real.exp T * B := by positivity
    linarith only [this]

/-- The basic conditions on the data, and the row sums of the correlations at the length `r ℓ`. -/
structure Rows (ε ℓ A : ℝ) (i : Data) : Prop where
  param : IsFerroParam i.1 (-i.2.2.1)
  one_le : 1 ≤ i.2.1
  row : ∀ x, ∑ z, pairMoment (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) x z ≤ A * i.2.1 ^ alphaExp ε

variable {ε ℓ A : ℝ}

theorem isFerromagnetic_torus (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {n : ℕ} [NeZero n] {lam R : ℝ} (hR : 0 < R) : IsFerromagnetic (torusMatrix n ε lam (torusCutKernel n ε R)) :=
  ObsEnergy.isFerromagnetic_torusMatrix_cut hε lam hR

theorem torus_pair_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {n : ℕ} [NeZero n] {lam R : ℝ} (hg : IsFerroParam g (-lam)) (hR : 0 < R) (x z : TorusSite n) :
    0 ≤ pairMoment (torusCutLaw n ε g lam R 0) x z := by
  have h := FiniteSet.torus_pairMoment_nonneg (ε := ε) (g := g) (lam := lam) hε hg (ENNReal.ofReal_pos.2 hR) x z
  rwa [ObsLaws.cutLawTop_ofReal hR] at h

theorem torus_mean_zero {g : ℝ≥0∞} {n : ℕ} [NeZero n] {lam R : ℝ} (hg : IsFerroParam g (-lam)) (x : TorusSite n) : fieldMean (torusCutLaw n ε g lam R 0) x = 0 :=
  ObsSize.fieldMean_eq_zero (by
    have h : (torusCutLaw n ε g lam R 0).map (fun φ => -φ) = torusCutLaw n ε g lam R (-0) := Sources.ferroLaw_map_neg hg.1 _ _ (0 : TorusField n)
    rwa [neg_zero] at h) x

/-- The product of the natural sizes. -/
theorem unit_cancel (ε : ℝ) {r : ℝ} (hr : 0 < r) (a b c : ℝ) : a * (r ^ 3 / rho ε r) * (b * r ^ alphaExp ε * (c * (rho ε r)⁻¹)) = a * b * c := by
  have h := rho_mul_self ε hr
  have hρ := (rho_pos ε hr).ne'
  field_simp
  rw [pow_two, h]
  ring

/-- The pairing of a function with the mean at a source. -/
@[expose] noncomputable def pairMean (ε : ℝ) (i : Data) (ℓ : ℝ) (a h : TorusField i.2.2.2) : ℝ := ∑ x, a x * fieldMean (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) h) x

/-- `a` is close in `ℓ¹` to functions in `C_c(ℝ³)`, in units of `r`. -/
@[expose] def Approximable (ε : ℝ) (a : (i : Data) → TorusField i.2.2.2) : Prop :=
  ∀ η > (0 : ℝ), ∃ q : Space → ℝ, IsCc q ∧ ∀ᶠ i in crit ε, ∑ x, |a i x - src ε i.2.1 i.2.2.2 q x| ≤ η * (i.2.1 ^ 3 / rho ε i.2.1)

/-- **The means converge.** -/
theorem exists_tendsto_mean (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hR : ∀ᶠ i in crit ε, Rows ε ℓ A i)
    (hW : ∀ q : Space → ℝ, IsCc q → ∃ w : ℝ, Tendsto (fun i : Data => logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) (src ε i.2.1 i.2.2.2 q)) (crit ε) (𝓝 w))
    {a : (i : Data) → TorusField i.2.2.2} (ha : Approximable ε a) {k : Space → ℝ} (hk : IsCc k) : ∃ w, Tendsto (fun i : Data => pairMean ε i ℓ (a i) (src ε i.2.1 i.2.2.2 k)) (crit ε) (𝓝 w) := by
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  obtain ⟨Ck, hCk, hk'⟩ := exists_src_bounds hk
  -- functions of compact support
  have step (q : Space → ℝ) (hq : IsCc q) : ∃ w, Tendsto (fun i : Data => pairMean ε i ℓ (src ε i.2.1 i.2.2.2 q) (src ε i.2.1 i.2.2.2 k)) (crit ε) (𝓝 w) := by
    obtain ⟨Cq, hCq, hq'⟩ := exists_src_bounds hq
    refine exists_tendsto_of_approx fun η hη => ?_
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ Cq * A * (t * Cq) ≤ η := by
      refine ⟨η / (Cq * A * Cq + 1), by positivity, ?_⟩
      rw [show Cq * A * (η / (Cq * A * Cq + 1) * Cq) = Cq * A * Cq * η / (Cq * A * Cq + 1) by ring, div_le_iff₀ (by positivity)]
      nlinarith only [hη]
    have hkt : IsCc fun u => k u + t * q u := ⟨hk.1.add (continuous_const.mul hq.1), hk.2.add hq.2.mul_left⟩
    obtain ⟨w₁, h1⟩ := hW _ hkt
    obtain ⟨w₂, h2⟩ := hW _ hk
    refine ⟨_, ⟨_, (h1.sub h2).div_const t⟩, ?_⟩
    filter_upwards [hR] with i hi
    have hr0 : 0 < i.2.1 := one_pos.trans_le hi.one_le
    have hRl : 0 < i.2.1 * ℓ := mul_pos hr0 hℓ0
    obtain ⟨g1, g2⟩ := hq' ε i.2.1 i.2.2.2 hi.one_le
    have e : src ε i.2.1 i.2.2.2 (fun u => k u + t * q u) = src ε i.2.1 i.2.2.2 k + t • src ε i.2.1 i.2.2.2 q := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, src_eq hr0]
      ring
    have h3 := abs_taylor_le hi.param (isFerromagnetic_torus hε (lam := i.2.2.1) hRl) (torus_pair_nonneg hε hi.param hRl) hi.row (by positivity) (src ε i.2.1 i.2.2.2 k) (src ε i.2.1 i.2.2.2 q)
      (by have := rho_pos ε hr0; positivity) g1 g2 ht0
    rw [e, abs_sub_comm]
    refine h3.trans (le_trans (le_of_eq ?_) ht)
    rw [← unit_cancel ε hr0 Cq A (t * Cq)]
    ring
  refine exists_tendsto_of_approx fun η hη => ?_
  obtain ⟨q, hq, h1⟩ := ha (η / (A * Ck + 1)) (by positivity)
  refine ⟨_, step q hq, ?_⟩
  filter_upwards [h1, hR] with i h1 hi
  have hr0 : 0 < i.2.1 := one_pos.trans_le hi.one_le
  have hRl : 0 < i.2.1 * ℓ := mul_pos hr0 hℓ0
  have hρ := rho_pos ε hr0
  have h2 (x : TorusSite i.2.2.2) : |fieldMean (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) (src ε i.2.1 i.2.2.2 k)) x| ≤ A * i.2.1 ^ alphaExp ε * (Ck * (rho ε i.2.1)⁻¹) := by
    have h3 := abs_mean_sub_le hi.param (isFerromagnetic_torus hε (lam := i.2.2.1) hRl) (torus_pair_nonneg hε hi.param hRl) hi.row (src ε i.2.1 i.2.2.2 k) 0 (B := Ck * (rho ε i.2.1)⁻¹) (by positivity)
      (fun x => by simpa using (hk' ε i.2.1 i.2.2.2 hi.one_le).2 x) x
    have h4 : fieldMean (ferroLaw i.1 (-i.2.2.1) (torusMatrix i.2.2.2 ε i.2.2.1 (torusCutKernel i.2.2.2 ε (i.2.1 * ℓ))) 0) x = 0 := torus_mean_zero hi.param x
    rwa [h4, sub_zero] at h3
  have h3 := abs_pair_le (c := fun x => a i x - src ε i.2.1 i.2.2.2 q x) (by positivity) h1 h2
  rw [unit_cancel ε hr0] at h3
  simp only [sub_mul, sum_sub_distrib] at h3
  refine h3.trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hη]

/-- **The Laplace transforms converge.** -/
theorem exists_tendsto_logLaplace (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hR : ∀ᶠ i in crit ε, Rows ε ℓ A i)
    (hW : ∀ q : Space → ℝ, IsCc q → ∃ w : ℝ, Tendsto (fun i : Data => logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) (src ε i.2.1 i.2.2.2 q)) (crit ε) (𝓝 w))
    {a : (i : Data) → TorusField i.2.2.2} (ha : Approximable ε a) {B : ℝ} (hB : 0 ≤ B) (hB' : ∀ᶠ i in crit ε, ∀ x, |a i x| ≤ B * (rho ε i.2.1)⁻¹) :
    ∃ w, Tendsto (fun i : Data => logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) (a i)) (crit ε) (𝓝 w) := by
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  refine exists_tendsto_of_approx fun η hη => ?_
  obtain ⟨q, hq, h1⟩ := ha (η / (A * B + 1)) (by positivity)
  -- the function `q`, cut off at the height `B`
  let p : Space → ℝ := fun u => max (-B) (min B (q u))
  have hp : IsCc p := by
    refine ⟨continuous_const.max (continuous_const.min hq.1), ?_⟩
    refine hq.2.comp_left (g := fun y => max (-B) (min B y)) ?_
    rw [min_eq_right hB, max_eq_right (neg_nonpos.2 hB)]
  have hpB (u : Space) : |p u| ≤ B := abs_le.2 ⟨le_max_left _ _, max_le (by linarith only [hB]) (min_le_left _ _)⟩
  refine ⟨_, hW p hp, ?_⟩
  filter_upwards [h1, hR, hB'] with i h1 hi h2
  have hr0 : 0 < i.2.1 := one_pos.trans_le hi.one_le
  have hRl : 0 < i.2.1 * ℓ := mul_pos hr0 hℓ0
  have hρ := rho_pos ε hr0
  have h3 : ∑ x, |a i x - src ε i.2.1 i.2.2.2 p x| ≤ η / (A * B + 1) * (i.2.1 ^ 3 / rho ε i.2.1) := by
    refine (sum_le_sum fun x _ => ?_).trans h1
    have h4 : |rho ε i.2.1 * a i x| ≤ B := by
      rw [abs_mul, abs_of_pos hρ]
      refine (mul_le_mul_of_nonneg_left (h2 x) hρ.le).trans_eq ?_
      field_simp
    have h5 : |rho ε i.2.1 * a i x - p (scaledSite i.2.1 (torusRep x))| ≤ |rho ε i.2.1 * a i x - q (scaledSite i.2.1 (torusRep x))| := by
      have h6 : rho ε i.2.1 * a i x = max (-B) (min B (rho ε i.2.1 * a i x)) := by rw [min_eq_right (abs_le.1 h4).2, max_eq_right (abs_le.1 h4).1]
      nth_rw 1 [h6]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl))) <;>
        simp only [sub_self, abs_zero, abs_nonneg]
    have e (f : Space → ℝ) : |a i x - src ε i.2.1 i.2.2.2 f x| = (rho ε i.2.1)⁻¹ * |rho ε i.2.1 * a i x - f (scaledSite i.2.1 (torusRep x))| := by
      rw [show a i x - src ε i.2.1 i.2.2.2 f x = (rho ε i.2.1)⁻¹ * (rho ε i.2.1 * a i x - f (scaledSite i.2.1 (torusRep x))) by rw [src_eq hr0, mul_sub, inv_mul_cancel_left₀ hρ.ne'],
        abs_mul, abs_of_pos (inv_pos.2 hρ)]
    rw [e, e]
    exact mul_le_mul_of_nonneg_left h5 (inv_pos.2 hρ).le
  have h4 := abs_logLaplace_sub_le hi.param (isFerromagnetic_torus hε (lam := i.2.2.1) hRl) (torus_pair_nonneg hε hi.param hRl) hi.row (torus_mean_zero hi.param) (by positivity) (a i) (src ε i.2.1 i.2.2.2 p)
    (B := B * (rho ε i.2.1)⁻¹) (by positivity) h3 h2 fun x => by
      rw [src_eq hr0, abs_mul, abs_of_pos (inv_pos.2 hρ), mul_comm]
      exact mul_le_mul_of_nonneg_right (hpB _) (inv_pos.2 hρ).le
  rw [unit_cancel ε hr0] at h4
  refine h4.trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hη]

end Phi44Eps.Proofs.FrozenLimit
