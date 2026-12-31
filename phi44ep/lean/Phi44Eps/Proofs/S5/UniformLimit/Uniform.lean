module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.UniformLimit.Susceptibility
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform limits of tori on compact sets of parameters

Paper `paper/phi44eps.tex`, line 1056: "The convergence in (ii) is uniform on compact subsets". Near a point `q₀` of the compact set `K` both the law on the torus and the free state at `q` are close to the
free state at `q₀`, by Lemma 5.8(ii) with the filter `𝓝[K] q₀ ×ˢ atTop` of pairs `(q, side)`. Finitely many such neighbourhoods cover `K`.

In the third part the rate in Lemma 5.8(ii) depends on `q₀`, and the neighbourhood of `q₀` on the accuracy `η`, so the cover for `η` does not give a rate before `η`. The cover for the accuracy `1` gives one
rate `c` with a uniform bound. Then the sums with the rate `c/2` tend to zero uniformly, by interpolation between the rates `0` and `c` (`cumulantDistance_half_le`).
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformLimit

/-! ### Triangle inequalities -/

private theorem ofReal_abs_sub_le (a b c : ℝ) : ENNReal.ofReal |a - b| ≤ ENNReal.ofReal |a - c| + ENNReal.ofReal |b - c| :=
  (ENNReal.ofReal_le_ofReal (abs_sub_comm b c ▸ abs_sub_le a c b)).trans ENNReal.ofReal_add_le

private theorem tsum_twoPoint_le (μ ν ρ : Measure Field) : ∑' x : Site, ENNReal.ofReal |twoPoint μ x - twoPoint ν x| ≤
    ∑' x : Site, ENNReal.ofReal |twoPoint μ x - twoPoint ρ x| + ∑' x : Site, ENNReal.ofReal |twoPoint ν x - twoPoint ρ x| := by
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => ofReal_abs_sub_le _ _ _

private theorem cumulantDistance_le (μ ν ρ : Measure Field) (n : ℕ) (c : ℝ) : cumulantDistance μ ν n c ≤ cumulantDistance μ ρ n c + cumulantDistance ν ρ n c := by
  simp only [cumulantDistance]
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => by rw [← add_mul]; gcongr; exact ofReal_abs_sub_le _ _ _

private theorem cumulantDistance_mono (μ ν : Measure Field) (n : ℕ) {c c' : ℝ} (h : c ≤ c') : cumulantDistance μ ν n c ≤ cumulantDistance μ ν n c' := by
  refine ENNReal.tsum_le_tsum fun x => ?_
  have h0 : 0 ≤ familyNorm x.1 := Real.iSup_nonneg fun i => norm_nonneg _
  gcongr

/-- The rate `c/2` between the rates `0` and `c`: the sum over `max_i |x_i| ≤ r` and the rest. -/
private theorem cumulantDistance_half_le (μ ν : Measure Field) (n : ℕ) {c : ℝ} (hc : 0 < c) (r : ℝ) : cumulantDistance μ ν n (c / 2) ≤
    ENNReal.ofReal (Real.exp (c / 2 * r)) * cumulantDistance μ ν n 0 + ENNReal.ofReal (Real.exp (-(c / 2 * r))) * cumulantDistance μ ν n c := by
  simp only [cumulantDistance]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (Real.exp (-(c / 2 * r)))), ← mul_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  gcongr
  rcases le_total (familyNorm x.1) r with h | h
  · have h1 : c / 2 * familyNorm x.1 ≤ c / 2 * r + 0 * familyNorm x.1 := by
      linarith only [mul_le_mul_of_nonneg_left h (half_pos hc).le]
    exact (Real.exp_le_exp.2 h1).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  · have h1 : c / 2 * familyNorm x.1 ≤ -(c / 2 * r) + c * familyNorm x.1 := by
      linarith only [mul_le_mul_of_nonneg_left h (half_pos hc).le]
    exact (Real.exp_le_exp.2 h1).trans (le_add_of_nonneg_left (Real.exp_nonneg _))

/-! ### Compactness -/

/-- A property of pairs `(q, side)` that holds near `(q₀, ∞)` holds on one neighbourhood of `q₀` in `K` for all large sides. -/
private theorem exists_nhds {K : Set (ℝ × ℝ≥0∞)} {q₀ : ℝ × ℝ≥0∞} {P : ℝ × ℝ≥0∞ → ℕ → Prop} (h : ∀ᶠ p in 𝓝[K] q₀ ×ˢ atTop, P p.1 p.2) :
    ∃ t ∈ 𝓝[K] q₀, ∀ᶠ m in atTop, ∀ q ∈ t, P q m := by
  obtain ⟨u, hu, v, hv, huv⟩ := eventually_prod_iff.1 h
  exact ⟨{p | u p}, hu, hv.mono fun m hm q hq => huv hq hm⟩

/-- The sides of the tori are the numbers `m + 1`. -/
private theorem side_of_eventually {K : Set (ℝ × ℝ≥0∞)} {P : ℝ × ℝ≥0∞ → (N : ℕ) → [NeZero N] → Prop} (h : ∀ᶠ m : ℕ in atTop, ∀ q ∈ K, P q (m + 1)) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ q ∈ K, P q N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨N₀ + 1, fun N _ hN q hq => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact hN₀ n (by omega) q hq

/-- A property of pairs `(q, side)` that holds near every point of a compact set for large sides holds from one side on for the whole set. -/
private theorem exists_side {K : Set (ℝ × ℝ≥0∞)} (hK : IsCompact K) {P : ℝ × ℝ≥0∞ → (N : ℕ) → [NeZero N] → Prop}
    (h : ∀ q ∈ K, ∀ᶠ p in 𝓝[K] q ×ˢ (atTop : Filter ℕ), P p.1 (p.2 + 1)) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ q ∈ K, P q N :=
  side_of_eventually <| hK.induction_on (p := fun s => ∀ᶠ m : ℕ in atTop, ∀ q ∈ s, P q (m + 1)) (by simp)
    (fun _ _ hst ht => ht.mono fun _ hm q hq => hm q (hst hq)) (fun _ _ hs ht => (hs.and ht).mono fun _ hm q hq => hq.elim (hm.1 q) (hm.2 q))
    fun q hq => exists_nhds (P := fun q m => P q (m + 1)) (h q hq)

end UniformLimit

open UniformLimit

/-- **Uniform convergence on compact sets of parameters** (line 1056). -/
theorem uniformTorusLimit : Phi44Eps.UniformTorusLimit.Stmt := by
  intro ε hε g K hK hq
  have hK1 (q : ℝ × ℝ≥0∞) : ∀ᶠ p : (ℝ × ℝ≥0∞) × ℕ in 𝓝[K] q ×ˢ atTop, p.1 ∈ K := tendsto_fst.eventually eventually_mem_nhdsWithin
  have hpar (q : ℝ × ℝ≥0∞) (hqK : q ∈ K) : ParamsConverge (𝓝[K] q ×ˢ (atTop : Filter ℕ)) (fun _ => ε) (fun _ => g) (fun p => p.1.1) (fun p => p.1.2) ε g q.1 q.2 :=
    paramsConverge_const (Q := Prod.fst) hε (tendsto_fst.mono_right nhdsWithin_le_nhds) ((hK1 q).mono fun p hp => ⟨(hq _ hp).1, (hq _ hp).2.1⟩)
      ⟨(hq q hqK).1, (hq q hqK).2.1⟩
  have hside (q : ℝ × ℝ≥0∞) : Tendsto (fun p : (ℝ × ℝ≥0∞) × ℕ => p.2 + 1) (𝓝[K] q ×ˢ atTop) atTop := (tendsto_add_atTop_nat 1).comp tendsto_snd
  -- Lemma 5.8(ii) near `q`, for the free states and for the tori
  have hlim (q : ℝ × ℝ≥0∞) (hqK : q ∈ K) := (freeLawLimitsParameters ε g q.1 q.2 (hq q hqK).2.2).1 _ _ _ _ _ _ (hpar q hqK)
  refine ⟨fun s F hF hFb η hη => ?_, fun η hη => ?_, fun hKt n hn => ?_⟩
  · refine exists_side hK (P := fun q N _ => |∫ φ, F (restrictTo s φ) ∂torusFieldLaw N ε g q.1 q.2 0 - ∫ φ, F (restrictTo s φ) ∂cutLawTop ε g q.1 q.2 0| ≤ η)
      (fun q hqK => ?_)
    obtain ⟨-, -, h1, h2⟩ := hlim q hqK
    have h3 := (((h2 (fun p => p.2 + 1) (hside q)).1 s F hF hFb).2.2.sub (h1.1 s F hF hFb).2.2).abs
    rw [sub_self, abs_zero] at h3
    exact (h3.eventually_le_const hη).mono fun p hp => hp
  · refine exists_side hK (P := fun q N _ =>
      ∑' x : Site, ENNReal.ofReal |twoPoint (torusFieldLaw N ε g q.1 q.2 0) x - twoPoint (cutLawTop ε g q.1 q.2 0) x| ≤ ENNReal.ofReal η)
      (fun q hqK => ?_)
    obtain ⟨-, -, h1, h2⟩ := hlim q hqK
    have h3 := (h2 (fun p => p.2 + 1) (hside q)).2.2.add h1.2.2
    rw [add_zero] at h3
    exact (h3.eventually_le_const (ENNReal.ofReal_pos.2 hη)).mono fun p hp => (tsum_twoPoint_le _ _ _).trans hp
  · have hloc (q : ℝ × ℝ≥0∞) (hqK : q ∈ K) : ∃ c > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ p in 𝓝[K] q ×ˢ (atTop : Filter ℕ),
        cumulantDistance (torusFieldLaw (p.2 + 1) ε g p.1.1 p.1.2 0) (cutLawTop ε g p.1.1 p.1.2 0) n c ≤ ENNReal.ofReal η := by
      obtain ⟨c, hc, h⟩ := (freeLawLimitsParameters ε g q.1 q.2 (hq q hqK).2.2).2 (hKt q hqK) n hn
      refine ⟨c, hc, fun η hη => ?_⟩
      obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ (hpar q hqK)
      have h3 := (h2 (fun p => p.2 + 1) (hside q)).add h1
      rw [add_zero] at h3
      exact (h3.eventually_le_const (ENNReal.ofReal_pos.2 hη)).mono fun p hp => (cumulantDistance_le _ _ _ n c).trans hp
    -- one rate for all of `K`, with the bound `1`
    obtain ⟨c, hc, H⟩ : ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ q ∈ K,
        cumulantDistance (torusFieldLaw (m + 1) ε g q.1 q.2 0) (cutLawTop ε g q.1 q.2 0) n c ≤ ENNReal.ofReal 1 := by
      refine hK.induction_on (p := fun s => ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ q ∈ s,
        cumulantDistance (torusFieldLaw (m + 1) ε g q.1 q.2 0) (cutLawTop ε g q.1 q.2 0) n c ≤ ENNReal.ofReal 1) ⟨1, one_pos, by simp⟩ ?_ ?_ fun q hqK => ?_
      · rintro s t hst ⟨c, hc, h⟩
        exact ⟨c, hc, h.mono fun m hm q hq => hm q (hst hq)⟩
      · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
        refine ⟨min c c', lt_min hc hc', ?_⟩
        filter_upwards [h, h'] with m h1 h2 q hq
        exact hq.elim (fun hq => (cumulantDistance_mono _ _ n (min_le_left c c')).trans (h1 q hq))
          fun hq => (cumulantDistance_mono _ _ n (min_le_right c c')).trans (h2 q hq)
      · obtain ⟨c, hc, h⟩ := hloc q hqK
        obtain ⟨t, ht, h1⟩ := exists_nhds (P := fun q m => cumulantDistance (torusFieldLaw (m + 1) ε g q.1 q.2 0) (cutLawTop ε g q.1 q.2 0) n c ≤ ENNReal.ofReal 1) (h 1 one_pos)
        exact ⟨t, ht, c, hc, h1⟩
    refine ⟨c / 2, half_pos hc, fun η hη => exists_side hK (P := fun q N _ =>
      cumulantDistance (torusFieldLaw N ε g q.1 q.2 0) (cutLawTop ε g q.1 q.2 0) n (c / 2) ≤ ENNReal.ofReal η) fun q hqK => ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, Real.exp (-(c / 2 * r)) = η / 2 := by
      refine ⟨-(2 / c * Real.log (η / 2)), ?_⟩
      rw [show -(c / 2 * -(2 / c * Real.log (η / 2))) = Real.log (η / 2) by field_simp, Real.exp_log (half_pos hη)]
    obtain ⟨c₁, hc₁, h1⟩ := hloc q hqK
    filter_upwards [h1 (η / 2 * (η / 2)) (by positivity), hK1 q, tendsto_snd.eventually H] with p h2 hpK h3
    refine (cumulantDistance_half_le _ _ n hc r).trans ?_
    have h4 := (cumulantDistance_mono _ _ n hc₁.le).trans h2
    refine (add_le_add (mul_le_mul_right h4 _) (mul_le_mul_right (h3 p.1 hpK) _)).trans (le_of_eq ?_)
    rw [hr, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (half_pos hη).le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have h5 : Real.exp (c / 2 * r) * (η / 2) = 1 := by rw [← hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, h5]
    ring

end Phi44Eps.Proofs
