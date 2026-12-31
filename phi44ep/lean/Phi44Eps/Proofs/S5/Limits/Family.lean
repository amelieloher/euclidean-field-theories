module

public import Phi44Eps.Statements.S5.LimitStatements
public import Phi44Eps.Proofs.S5.Limits.Part
public import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Limits.Box
import Phi44Eps.Proofs.S5.Limits.Sums
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Local

/-!
# Lemma 5.8(ii): the argument for a family of laws

Paper `paper/phi44eps.tex`, lines 1043–1054. The proof is the same for the free states and for the laws on tori. `LimitFamily` lists the facts about the laws `μ i` that it uses: the bounds of Lemma 5.1, the
comparison with the free laws in a finite set `Λ`, the test (e.ferro.test) in `Λ`, and the comparison of all moments with those in `Λ`. They are proved for free states in `Lattice.lean` and for tori in
`Torus.lean`.

* `LimitFamily.tendsto_l1`: the covariances converge in `ℓ¹`.
* `LimitFamily.tendsto_spinMoment`: all moments converge.
* `LimitFamily.converges`: the conclusion of Lemma 5.8(ii).
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Limits

variable {ι : Type}

/-- The facts about the laws `μ i` with the parameters `(ε_i, g_i, λ_i, R_i)` that the proof of Lemma 5.8(ii) uses. Each holds eventually along `l`. -/
structure LimitFamily (l : Filter ι) (μ : ι → Measure Field) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞) : Prop where
  prob : ∀ᶠ i in l, IsProbabilityMeasure (μ i)
  site : ∀ᶠ i in l, ∀ (x : Site) (t : ℝ), Integrable (fun φ : Field => Real.exp (t * φ x)) (μ i) ∧
    ∫ φ, Real.exp (t * φ x) ∂μ i ≤ Real.exp (t ^ 2 * pairMoment (μ i) x x / 2)
  nonneg : ∀ᶠ i in l, ∀ x y, 0 ≤ pairMoment (μ i) x y
  diag : ∀ᶠ i in l, ∀ x, pairMoment (μ i) x x ≤ twoPoint (μ i) 0
  row : ∀ x, ∀ᶠ i in l, ∑' u, ENNReal.ofReal (pairMoment (μ i) x u) ≤ lawSusceptibility (μ i)
  below : ∀ Λ : Finset Site, ∀ᶠ i in l, ∀ (m : ℕ) (x : Fin m → Site),
    spinMoment (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) univ x ≤ spinMoment (μ i) univ x
  test : ∀ Λ : Finset Site, 0 ∈ Λ → ∀ᶠ i in l,
    exitWeight (gs i) (-lams i) (cutInteraction (εs i) (lams i) (Rs i)) Λ (fun x => Real.exp (0 * siteNorm x)) < 1 →
      lawSusceptibility (μ i) ≤ (1 - exitWeight (gs i) (-lams i) (cutInteraction (εs i) (lams i) (Rs i)) Λ (fun x => Real.exp (0 * siteNorm x)))⁻¹ *
        ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) x)
  compare : ∀ Λ : Finset Site, ∀ᶠ i in l, ∀ M : ℝ, (∀ y, pairMoment (μ i) y y ≤ M) → ∀ (m : ℕ) (x : Fin m → Site), (∀ j, x j ∈ Λ) →
    ENNReal.ofReal (spinMoment (μ i) univ x - spinMoment (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) univ x) ≤
      ∑ j, ENNReal.ofReal (momentConst m M) *
        ∑' u, ENNReal.ofReal (pairMoment (μ i) (x j) u) * ENNReal.ofReal (excess (cutInteraction (εs i) (lams i) (Rs i)) Λ u)

variable {l : Filter ι} {μ : ι → Measure Field} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-! ### The limit law -/

section Limit

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R)
include hε hgb hR

private theorem pair_nonneg (x y : Site) : 0 ≤ pairMoment (cutLawTop ε g lam R 0) x y :=
  Sources.pairMoment_freeState_nonneg hgb (isInteractionKernel_cutInteraction hε lam hR) x y

theorem tsum_pair_eq (x : Site) : ∑' u, ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) x u) = chiTop ε g lam R := by
  have h (u : Site) : pairMoment (cutLawTop ε g lam R 0) x u = twoPoint (cutLawTop ε g lam R 0) (u - x) :=
    Sources.pairMoment_freeState_eq hgb (isInteractionKernel_cutInteraction hε lam hR) x u
  simp only [h]
  exact (Equiv.subRight x).tsum_eq fun u => ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) u)

private theorem summable_pair (hχ : chiTop ε g lam R < ⊤) (x : Site) : Summable fun u => pairMoment (cutLawTop ε g lam R 0) x u := by
  have h := tsum_pair_eq hε hgb hR x
  exact (ENNReal.summable_toReal (h ▸ hχ.ne)).congr fun u => ENNReal.toReal_ofReal (pair_nonneg hε hgb hR x u)

/-- `∑_u G(x,u) excess(u)` tends to zero as `Λ ↑ ℤ³`, "by dominated convergence" (line 1047). -/
private theorem tendsto_excess_sum (hχ : chiTop ε g lam R < ⊤) (x : Site) :
    Tendsto (fun Λ : Finset Site => ∑' u, ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) x u) * ENNReal.ofReal (excess (cutInteraction ε lam R) Λ u))
      atTop (𝓝 0) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  have h0 := pair_nonneg hε hgb hR x
  refine (tendsto_tsum_ofReal_zero (f := fun (Λ : Finset Site) u => pairMoment (cutLawTop ε g lam R 0) x u * excess (cutInteraction ε lam R) Λ u)
    ((summable_pair hε hgb hR hχ x).mul_right (∑' z, cutInteraction ε lam R z - cutInteraction ε lam R 0))
    (.of_forall fun Λ u => mul_nonneg (h0 u) (excess_nonneg hJ Λ u)) (.of_forall fun Λ u => mul_le_mul_of_nonneg_left (excess_le hJ Λ u) (h0 u))
    fun u => ?_).congr fun Λ => tsum_congr fun u => ENNReal.ofReal_mul (h0 u)
  have h := (tendsto_excess hJ.2.2 u).const_mul (pairMoment (cutLawTop ε g lam R 0) x u)
  rwa [mul_zero] at h

private theorem tendsto_exitWeight (hχ : chiTop ε g lam R < ⊤) :
    Tendsto (fun Λ : Finset Site => exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (0 * siteNorm x))) atTop (𝓝 0) := by
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_excess_sum hε hgb hR hχ 0) (fun _ => zero_le) fun Λ => ?_
  rw [exitWeight_eq hJ]
  exact (sum_le_sum fun u _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ Λ 0 u)) _).trans (ENNReal.sum_le_tsum Λ)

end Limit

private theorem hasExpMoments_limit (h : ParamsConverge l εs gs lams Rs ε g lam R) : HasExpMoments (cutLawTop ε g lam R 0) :=
  (freeStateLimit g (-lam) _ h.2.1.2.1 (isInteractionKernel_cutInteraction h.2.1.1 lam h.2.1.2.2)).2.1

/-! ### The susceptibility and the covariance -/

namespace LimitFamily

section Main

variable (F : LimitFamily l μ εs gs lams Rs) (h : ParamsConverge l εs gs lams Rs ε g lam R)
include F h

/-- "The moments of `E^{(k)}` are at least those of `E^{(k)}_Λ`, so their lower limits are at least the moments of `E_R`." -/
theorem eventually_lt {m : ℕ} (x : Fin m → Site) {a : ℝ} (ha : a < spinMoment (cutLawTop ε g lam R 0) univ x) : ∀ᶠ i in l, a < spinMoment (μ i) univ x := by
  obtain ⟨Λ, hΛ⟩ := ((FreeInequalities.tendsto_spinMoment h.2.1.2.1 (isInteractionKernel_cutInteraction h.2.1.1 lam h.2.1.2.2) univ x).eventually_const_lt ha).exists
  filter_upwards [(tendsto_spinMoment_box h Λ x).eventually_const_lt hΛ, F.below Λ] with i h1 h2
  exact h1.trans_le (h2 m x)

/-- The upper limit of the susceptibilities (line 1045). -/
theorem eventually_susceptibility_le (hχ : chiTop ε g lam R < ⊤) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, lawSusceptibility (μ i) ≤ chiTop ε g lam R + ENNReal.ofReal η := by
  obtain ⟨hε, hgb, hR⟩ := h.2.1
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  have h1 := tendsto_exitWeight hε hgb hR hχ
  have hlt : chiTop ε g lam R < chiTop ε g lam R + ENNReal.ofReal η := ENNReal.lt_add_right hχ.ne (ENNReal.ofReal_pos.2 hη).ne'
  have h2 : Tendsto (fun Λ : Finset Site => (1 - exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (0 * siteNorm x)))⁻¹ * chiTop ε g lam R) atTop
      (𝓝 (chiTop ε g lam R)) := by
    have h3 := ENNReal.Tendsto.mul_const (b := chiTop ε g lam R) (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1 (.inl ENNReal.one_ne_top)).inv (.inr hχ.ne)
    rwa [tsub_zero, inv_one, one_mul] at h3
  obtain ⟨Λ, hΛ, hρ, h0⟩ := ((h2.eventually_lt_const hlt).and ((h1.eventually_lt_const one_pos).and (eventually_ge_atTop ({0} : Finset Site)))).exists
  have h0 : (0 : Site) ∈ Λ := h0 (mem_singleton_self _)
  -- the test in `Λ` along the family
  have htw (x : Site) : Tendsto (fun i => ENNReal.ofReal (twoPoint (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) x)) l
      (𝓝 (ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x))) := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_twoPoint_box h Λ x)
  have hρi : Tendsto (fun i => exitWeight (gs i) (-lams i) (cutInteraction (εs i) (lams i) (Rs i)) Λ (fun x => Real.exp (0 * siteNorm x))) l
      (𝓝 (exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (0 * siteNorm x)))) := by
    rw [exitWeight_eq hJ]
    have h3 := tendsto_finsetSum Λ fun u _ => ENNReal.Tendsto.mul (htw u) (.inr ENNReal.ofReal_ne_top)
      ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_excess_param (tendsto_kernel h) (tendsto_kernel_tsum h) Λ u)) (.inr ENNReal.ofReal_ne_top)
    simp only [excess_cut hε lam hR]
    refine h3.congr' ?_
    filter_upwards [h.1] with i hi
    rw [exitWeight_eq (isInteractionKernel_cutInteraction hi.1 _ hi.2.2)]
    simp only [excess_cut hi.1 (lams i) hi.2.2]
    rfl
  have hne : (1 - exitWeight g (-lam) (cutInteraction ε lam R) Λ (fun x => Real.exp (0 * siteNorm x)))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'
  have hSne : ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x) ≠ ⊤ := (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne
  have hlim := ENNReal.Tendsto.mul (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hρi (.inl ENNReal.one_ne_top)).inv (.inr hSne)
    (tendsto_finsetSum Λ fun x _ => htw x) (.inr hne)
  have hS : ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x) ≤ chiTop ε g lam R :=
    (sum_le_sum fun x _ => ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ Λ 0 x)).trans (ENNReal.sum_le_tsum Λ)
  filter_upwards [hlim.eventually_lt_const ((mul_le_mul_right hS _).trans_lt hΛ), hρi.eventually_lt_const hρ, F.test Λ h0] with i h4 h5 h6
  exact (h6 h5).trans h4.le

/-- The covariances converge in `ℓ¹`, from every site. -/
theorem tendsto_l1 (hχ : chiTop ε g lam R < ⊤) (x : Site) :
    Tendsto (fun i => ∑' u, ENNReal.ofReal |pairMoment (μ i) x u - pairMoment (cutLawTop ε g lam R 0) x u|) l (𝓝 0) := by
  obtain ⟨hε, hgb, hR⟩ := h.2.1
  have he := tsum_pair_eq hε hgb hR x
  refine tendsto_tsum_abs_sub (F.nonneg.mono fun i hi => hi x) (pair_nonneg hε hgb hR x) (he ▸ hχ) (fun u η hη => ?_) fun η hη => ?_
  · simp only [FreeInequalities.pairMoment_eq]
    exact (F.eventually_lt h ![x, u] (sub_lt_self _ hη)).mono fun _ hi => hi.le
  · filter_upwards [F.row x, F.eventually_susceptibility_le h hχ hη] with i h1 h2
    rw [he]
    exact h1.trans h2

theorem tendsto_pairMoment (hχ : chiTop ε g lam R < ⊤) (x y : Site) :
    Tendsto (fun i => pairMoment (μ i) x y) l (𝓝 (pairMoment (cutLawTop ε g lam R 0) x y)) :=
  tendsto_of_ofReal_abs (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (F.tendsto_l1 h hχ x) (fun _ => zero_le)
    fun i => ENNReal.le_tsum (f := fun u => ENNReal.ofReal |pairMoment (μ i) x u - pairMoment (cutLawTop ε g lam R 0) x u|) y)

theorem tendsto_susceptibility (hχ : chiTop ε g lam R < ⊤) : Tendsto (fun i => lawSusceptibility (μ i)) l (𝓝 (chiTop ε g lam R)) := by
  have h1 := F.tendsto_l1 h hχ 0
  have hle (a b : ι → Site → ℝ) (i : ι) : ∑' u, ENNReal.ofReal (a i u) ≤ ∑' u, ENNReal.ofReal (b i u) + ∑' u, ENNReal.ofReal |a i u - b i u| := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun u => (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [le_abs_self (a i u - b i u)]
  have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := chiTop ε g lam R)) h1 (.inl hχ.ne)
  have h3 := (tendsto_const_nhds (x := chiTop ε g lam R)).add h1
  rw [tsub_zero] at h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h3 (fun i => tsub_le_iff_right.2 ?_) fun i =>
    hle (fun i u => pairMoment (μ i) 0 u) (fun _ u => pairMoment (cutLawTop ε g lam R 0) 0 u) i
  have h4 := hle (fun _ u => pairMoment (cutLawTop ε g lam R 0) 0 u) (fun i u => pairMoment (μ i) 0 u) i
  simp only [abs_sub_comm (pairMoment (cutLawTop ε g lam R 0) 0 _)] at h4
  exact h4

/-- The second moments are eventually bounded by one number. -/
theorem eventually_diag_le (hχ : chiTop ε g lam R < ⊤) : ∀ᶠ i in l, ∀ y, pairMoment (μ i) y y ≤ twoPoint (cutLawTop ε g lam R 0) 0 + 1 := by
  filter_upwards [F.diag, (F.tendsto_pairMoment h hχ 0 0).eventually_le_const (lt_add_one _)] with i h1 h2 y
  exact (h1 y).trans h2

/-! ### All moments -/

/-- "By the convergence of the covariances in `ℓ¹`, the right side tends to zero uniformly in `k`" (line 1053): the sum over `u` for one site, at a fixed `Λ`. -/
private theorem eventually_excess_sum_lt (hχ : chiTop ε g lam R < ⊤) (Λ : Finset Site) (x : Site) {b : ℝ≥0∞}
    (hb : ∑' u, ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) x u) * ENNReal.ofReal (excess (cutInteraction ε lam R) Λ u) < b) :
    ∀ᶠ i in l, ∑' u, ENNReal.ofReal (pairMoment (μ i) x u) * ENNReal.ofReal (excess (cutInteraction (εs i) (lams i) (Rs i)) Λ u) < b := by
  obtain ⟨hε, hgb, hR⟩ := h.2.1
  set Q := ∑' u, ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) x u) * ENNReal.ofReal (excess (cutInteraction ε lam R) Λ u) with hQ
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, Q + ENNReal.ofReal δ * chiTop ε g lam R < b ∧ 0 < δ := by
    have h1 : Tendsto (fun δ : ℝ => Q + ENNReal.ofReal δ * chiTop ε g lam R) (𝓝[>] 0) (𝓝 (Q + ENNReal.ofReal 0 * chiTop ε g lam R)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (.inr hχ.ne))
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at h1
    exact ((h1.eventually_lt_const hb).and self_mem_nhdsWithin).exists
  set κ := ∑' z, cutInteraction ε 0 R z - cutInteraction ε 0 R 0 + 1 with hκ
  have h2 : Tendsto (fun i => (∑' u, ENNReal.ofReal |pairMoment (μ i) x u - pairMoment (cutLawTop ε g lam R 0) x u|) * ENNReal.ofReal κ +
      (Q + ENNReal.ofReal δ * chiTop ε g lam R)) l (𝓝 (0 * ENNReal.ofReal κ + (Q + ENNReal.ofReal δ * chiTop ε g lam R))) :=
    (ENNReal.Tendsto.mul_const (F.tendsto_l1 h hχ x) (.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
  rw [zero_mul, zero_add] at h2
  filter_upwards [h2.eventually_lt_const hδ, h.1, eventually_excess_le (tendsto_kernel h) (tendsto_kernel_tsum h) Λ hδ0,
    ((tendsto_kernel_tsum h).sub (tendsto_kernel h 0)).eventually_le_const (lt_add_one _)] with i h3 hi h4 h5
  refine lt_of_le_of_lt ?_ h3
  rw [hQ, ← tsum_pair_eq hε hgb hR x, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [excess_cut hi.1 (lams i) hi.2.2, excess_cut hε lam hR]
  have h6 : excess (cutInteraction (εs i) 0 (Rs i)) Λ u ≤ κ := (excess_le (isInteractionKernel_cutInteraction hi.1 0 hi.2.2) Λ u).trans h5
  have h7 : ENNReal.ofReal (pairMoment (μ i) x u) ≤
      ENNReal.ofReal |pairMoment (μ i) x u - pairMoment (cutLawTop ε g lam R 0) x u| + ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) x u) :=
    (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (pairMoment (μ i) x u - pairMoment (cutLawTop ε g lam R 0) x u)])).trans ENNReal.ofReal_add_le
  refine (mul_le_mul_left h7 _).trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h6) _) ?_
  rw [mul_comm (ENNReal.ofReal δ), ← mul_add]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (h4 u)).trans ENNReal.ofReal_add_le) _

/-- **All moments converge** (lines 1049–1053). -/
theorem tendsto_spinMoment (hχ : chiTop ε g lam R < ⊤) {m : ℕ} (x : Fin m → Site) :
    Tendsto (fun i => spinMoment (μ i) univ x) l (𝓝 (spinMoment (cutLawTop ε g lam R 0) univ x)) := by
  obtain ⟨hε, hgb, hR⟩ := h.2.1
  have hJ := isInteractionKernel_cutInteraction hε lam hR
  refine tendsto_order.2 ⟨fun a ha => F.eventually_lt h x ha, fun a ha => ?_⟩
  set M := twoPoint (cutLawTop ε g lam R 0) 0 + 1 with hMdef
  have hM : 0 ≤ M := add_nonneg (pair_nonneg hε hgb hR 0 0) zero_le_one
  set B := momentConst m M
  have hB : 0 ≤ B := momentConst_nonneg m hM
  set η := a - spinMoment (cutLawTop ε g lam R 0) univ x with hη
  have hη0 : 0 < η := sub_pos.2 ha
  have hden : 0 < 2 * (m * B + 1) := by positivity
  have hθ : 0 < ENNReal.ofReal (η / (2 * (m * B + 1))) := ENNReal.ofReal_pos.2 (div_pos hη0 hden)
  obtain ⟨Λ, hΛ, hxΛ⟩ := ((eventually_all.2 fun j => (tendsto_excess_sum hε hgb hR hχ (x j)).eventually_lt_const hθ).and (FreeInequalities.eventually_mem x)).exists
  have hbox : spinMoment (cutBoxLaw ε g lam R Λ) univ x < spinMoment (cutLawTop ε g lam R 0) univ x + η / 2 :=
    (((freeStateLimit g (-lam) _ hgb hJ).2.2.2.1 m x).2 Λ).trans_lt (lt_add_of_pos_right _ (half_pos hη0))
  filter_upwards [eventually_all.2 fun j => F.eventually_excess_sum_lt h hχ Λ (x j) (hΛ j), F.compare Λ, F.eventually_diag_le h hχ,
    (tendsto_spinMoment_box h Λ x).eventually_lt_const hbox] with i h1 h2 h3 h4
  have h5 : ENNReal.ofReal (spinMoment (μ i) univ x - spinMoment (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) univ x) ≤ ENNReal.ofReal (η / 2) := by
    refine (h2 M h3 m x hxΛ).trans ((sum_le_sum fun j _ => mul_le_mul_right (h1 j).le _).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ hden two_pos]
    nlinarith
  have h6 := (ENNReal.ofReal_le_ofReal_iff (half_pos hη0).le).1 h5
  linarith

/-! ### Convergence of the laws -/

private theorem hasUniformExpMoments (hχ : chiTop ε g lam R < ⊤) : HasUniformExpMoments μ l := by
  refine ⟨F.prob, fun s C => ?_⟩
  set M := twoPoint (cutLawTop ε g lam R 0) 0 + 1
  set n : ℝ := |C| * #s with hn
  refine ⟨1 + ∑ x ∈ s, (Real.exp (n ^ 2 * M / 2) + Real.exp ((-n) ^ 2 * M / 2)), ?_⟩
  filter_upwards [F.prob, F.site, F.eventually_diag_le h hχ] with i hP hE hd
  have hE' (x : Site) (t : ℝ) : ∫ φ, Real.exp (t * φ x) ∂μ i ≤ Real.exp (t ^ 2 * M / 2) := (hE x t).2.trans (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left (hd x) (sq_nonneg t)
    linarith))
  have i1 : ∀ x ∈ s, Integrable (fun φ : Field => Real.exp (n * φ x) + Real.exp (-n * φ x)) (μ i) := fun x _ => (hE x n).1.add (hE x (-n)).1
  have i2 : Integrable (fun φ : Field => 1 + ∑ x ∈ s, (Real.exp (n * φ x) + Real.exp (-n * φ x))) (μ i) :=
    (integrable_const 1).add (integrable_finsetSum _ i1)
  have i3 : Integrable (fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)) (μ i) :=
    i2.mono' (by fun_prop : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)).aestronglyMeasurable (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact FreeState.exp_sum_abs_le s C φ)
  refine ⟨i3, (integral_mono i3 i2 fun φ => FreeState.exp_sum_abs_le s C φ).trans ?_⟩
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ i1), integral_finsetSum _ i1]
  simp only [integral_const, probReal_univ, one_smul]
  refine add_le_add le_rfl (sum_le_sum fun x _ => ?_)
  rw [integral_add (hE x n).1 (hE x (-n)).1]
  exact add_le_add (hE' x n) (hE' x (-n))

/-- **The conclusion of Lemma 5.8(ii)** for the moments, the susceptibility and the covariance. -/
theorem converges (hχ : chiTop ε g lam R < ⊤) : ConvergesWithSusceptibility μ l (cutLawTop ε g lam R 0) := by
  refine ⟨fun s G hG hb => ?_, F.tendsto_susceptibility h hχ, F.tendsto_l1 h hχ 0⟩
  have hm := (Sources.continuous_restrictTo s).measurable
  have hI (ν : Measure Field) {G : (s → ℝ) → ℝ} (hG : Continuous G) : ∫ z, G z ∂ν.map (restrictTo s) = ∫ φ, G (restrictTo s φ) ∂ν :=
    integral_map hm.aemeasurable hG.aestronglyMeasurable
  have hint (ν : Measure Field) {G : (s → ℝ) → ℝ} (hG : Continuous G) : Integrable G (ν.map (restrictTo s)) ↔ Integrable (fun φ => G (restrictTo s φ)) ν :=
    integrable_map_measure hG.aestronglyMeasurable hm.aemeasurable
  have he (u : Finset s) (C : ℝ) (φ : Field) : Real.exp (C * ∑ x ∈ u, |restrictTo s φ x|) = Real.exp (C * ∑ x ∈ u.map (Function.Embedding.subtype _), |φ x|) := by
    simp only [sum_map]
    rfl
  have hc (u : Finset s) (C : ℝ) : Continuous fun z : s → ℝ => Real.exp (C * ∑ x ∈ u, |z x|) := by fun_prop
  obtain ⟨hU1, hU2⟩ := F.hasUniformExpMoments h hχ
  have hν := hasExpMoments_limit h
  have hνP := hν.1
  have key := convergenceFromMoments s ι l (fun i => (μ i).map (restrictTo s)) ((cutLawTop ε g lam R 0).map (restrictTo s))
    ⟨hU1.mono fun i hi => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hi, fun u C => ?_⟩
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hνP, fun u C => ?_⟩ (fun m x => ?_) G hG hb
  · simp only [hint _ hG, hI _ hG] at key
    exact key
  · obtain ⟨K, hK⟩ := hU2 (u.map (Function.Embedding.subtype _)) C
    refine ⟨K, hK.mono fun i hi => ?_⟩
    rw [hint _ (hc u C), hI _ (hc u C)]
    simp only [he]
    exact hi
  · rw [hint _ (hc u C)]
    simp only [he]
    exact hν.2 _ C
  · have hx : Continuous fun z : s → ℝ => ∏ j, z (x j) := by fun_prop
    have h1 := F.tendsto_spinMoment h hχ fun j => (x j : Site)
    have h2 (ν : Measure Field) : spinMoment (ν.map (restrictTo s)) univ x = spinMoment ν univ fun j => (x j : Site) := hI ν hx
    simp only [h2]
    exact h1

/-- The signed cumulants converge, being polynomials in the moments. -/
theorem tendsto_signedCumulant (hχ : chiTop ε g lam R < ⊤) {m : ℕ} (x : Fin m → Site) :
    Tendsto (fun i => signedCumulant (μ i) x) l (𝓝 (signedCumulant (cutLawTop ε g lam R 0) x)) := by
  unfold signedCumulant jointCumulant
  refine (tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun Q _ => ?_).const_mul _).const_mul _
  change Tendsto (fun i => spinMoment (μ i) Q x) l (𝓝 (spinMoment (cutLawTop ε g lam R 0) Q x))
  simp only [FreeInequalities.spinMoment_eq_fin _ Q x]
  exact F.tendsto_spinMoment h hχ _

end Main

end LimitFamily

end Phi44Eps.Proofs.Limits
