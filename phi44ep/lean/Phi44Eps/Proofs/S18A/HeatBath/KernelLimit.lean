module

public import Phi44Eps.Proofs.S18A.HeatBath.LocalTerm
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S18A.HeatBath.Weighted
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The critical limit of `⟨v, I_t v⟩` for a fixed time

Paper `paper/phi44eps.tex`, lines 9398–9407. The error of a box tends to zero uniformly in the torus, so `I_t(x,y)` converges for fixed `x`, `y`, `t` (`exists_tendsto_torusDelay`). The rows
of `I_t` have uniformly small tails, so `⟨v, I_t v⟩` converges for the zero wave (`exists_tendsto_zeroWave`), and by dominated convergence for the periodisations of a function in
`ℓ¹(ℤ³)` (`exists_tendsto_periodize`).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.IsingResponse

open HeatBath

/-- A function that is uniformly close to convergent functions converges. -/
private theorem exists_tendsto_of_approx {ι : Type*} {l : Filter ι} {F : ι → ℝ} (h : ∀ δ : ℝ, 0 < δ → ∃ G : ι → ℝ, (∃ I, Tendsto G l (𝓝 I)) ∧ ∀ᶠ i in l, |F i - G i| ≤ δ) :
    ∃ I, Tendsto F l (𝓝 I) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨0, tendsto_bot⟩
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ => ?_⟩)
  obtain ⟨G, ⟨I, hI⟩, hG⟩ := h (δ / 5) (by positivity)
  have h1 : ∀ᶠ i in l, |F i - I| < 2 * (δ / 5) := by
    filter_upwards [hG, Metric.tendsto_nhds.1 hI (δ / 5) (by positivity)] with i h2 h3
    rw [Real.dist_eq] at h3
    have h4 := abs_sub_le (F i) (G i) I
    linarith
  refine ⟨{z | |z - I| < 2 * (δ / 5)}, h1, fun z hz z' hz' => ?_⟩
  rw [Real.dist_eq]
  have h4 := abs_sub_le z I z'
  rw [abs_sub_comm I z'] at h4
  simp only [Set.mem_ofPred_eq] at hz hz'
  linarith

variable {ε lam : ℝ}

/-! ### Uniform bounds -/

/-- The bound of the weighted rows, uniform for `b ≤ B`. -/
private noncomputable def rowBound (ε B t : ℝ) : ℝ := B * (t * Real.exp (t * B * bondWeight ε))

private theorem rowBound_nonneg {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) : 0 ≤ rowBound ε B t := by unfold rowBound; positivity

private theorem weighted_torusDelay_le {N : ℕ} [NeZero N] (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {B : ℝ} (hB : -lam ≤ B) {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) :
    ∑ y, torusWeight N x y * torusDelay N ε lam t x y ≤ rowBound ε B t := by
  have hb : 0 < -lam := neg_pos.2 hlam
  refine (weighted_delay_le isPairWeight_torus hb (Correlation.isFerromagnetic_torusMatrix hε lam) (weighted_bond_le hε lam) (bondWeight_nonneg ε) 0 ht x).trans ?_
  have := bondWeight_nonneg ε
  have hB0 : 0 ≤ B := hb.le.trans hB
  unfold rowBound
  gcongr

private theorem abs_torusDelay_le {N : ℕ} [NeZero N] (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {B : ℝ} (hB : -lam ≤ B) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite N) :
    |torusDelay N ε lam t x y| ≤ rowBound ε B t := by
  have h0 (z : TorusSite N) := torusDelay_nonneg hε hlam ht x z
  have hw (z : TorusSite N) := isPairWeight_torus.one_le x z
  rw [abs_of_nonneg (h0 y)]
  calc torusDelay N ε lam t x y ≤ torusWeight N x y * torusDelay N ε lam t x y := le_mul_of_one_le_left (h0 y) (hw y)
    _ ≤ ∑ z, torusWeight N x z * torusDelay N ε lam t x z :=
        Finset.single_le_sum (f := fun z => torusWeight N x z * torusDelay N ε lam t x z) (fun z _ => mul_nonneg (zero_le_one.trans (hw z)) (h0 z)) (Finset.mem_univ y)
    _ ≤ _ := weighted_torusDelay_le hε hlam hB ht x

/-- Numbers of the form `C/(n - a)` are small for large `n`. -/
private theorem exists_div_le (C a : ℝ) {δ : ℝ} (hδ : 0 < δ) (n₀ : ℕ) : ∃ n : ℕ, n₀ ≤ n ∧ a < n ∧ C / (n - a) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (a + |C| / δ)
  refine ⟨max m n₀, le_max_right _ _, ?_⟩
  have h1 : (m : ℝ) ≤ (max m n₀ : ℕ) := by exact_mod_cast le_max_left m n₀
  have h2 : |C| / δ < (max m n₀ : ℕ) - a := by linarith
  have h3 : 0 < ((max m n₀ : ℕ) : ℝ) - a := (by positivity : 0 ≤ |C| / δ).trans_lt h2
  refine ⟨sub_pos.1 h3, (div_le_iff₀ h3).2 ((le_abs_self C).trans ?_)⟩
  rw [mul_comm]
  exact (div_le_iff₀ hδ).1 h2.le

variable {l : Filter (ℝ × ℕ+)} {m : Finset Site → ℝ}

private theorem eventually_mass (H : HasLocalLimit l ε lam m) : ∀ᶠ q in l, q.1 < 0 ∧ -q.1 ≤ -lam + 1 := by
  filter_upwards [H.mass.eventually_lt_const H.neg, H.mass.eventually_const_lt (sub_one_lt lam)] with q h1 h2
  exact ⟨h1, by linarith⟩

/-! ### The limits -/

/-- **`I_t(x,y)` converges** (line 9407). -/
theorem exists_tendsto_torusDelay (H : HasLocalLimit l ε lam m) {t : ℝ} (ht : 0 ≤ t) (x y : Site) :
    ∃ I, Tendsto (fun q : ℝ × ℕ+ => torusDelay q.2 ε q.1 t (torusProj q.2 x) (torusProj q.2 y)) l (𝓝 I) := by
  refine exists_tendsto_of_approx fun δ hδ => ?_
  have hW := bondWeight_nonneg ε
  have hB : 0 < -lam + 1 := by linarith [H.neg]
  obtain ⟨n₀, hn₀⟩ := FiniteSet.exists_subset_box {x, y}
  obtain ⟨n, hn, hyn, hδn⟩ := exists_div_le (2 * (-lam + 1) * ((-lam + 1) * (bondWeight ε * (t * Real.exp (t * (-lam + 1) * bondWeight ε))))) (siteNorm y) hδ n₀
  have hsub : box n₀ ⊆ box n := Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega)
  have hx : x ∈ box n := hsub (hn₀ (by simp))
  have hy : y ∈ box n := hsub (hn₀ (by simp))
  refine ⟨_, tendsto_boxDelay H t (⟨x, hx⟩ : box n) ⟨y, hy⟩, ?_⟩
  filter_upwards [eventually_mass H, H.side.eventually_ge_atTop (2 * n + 1)] with q h1 h2
  refine (abs_torusDelay_sub_boxDelay_le H.range h1.1 ht h2 (⟨x, hx⟩ : box n) ⟨y, hy⟩ hyn).trans (le_trans ?_ hδn)
  have h3 : 0 < -q.1 := neg_pos.2 h1.1
  have h4 := h1.2
  have h5 : 0 ≤ (n : ℝ) - siteNorm y := (sub_pos.2 hyn).le
  gcongr

/-- **The zero wave.** -/
theorem exists_tendsto_zeroWave (H : HasLocalLimit l ε lam m) {t : ℝ} (ht : 0 ≤ t) :
    ∃ I, Tendsto (fun q : ℝ × ℕ+ => torusDelayForm q.2 ε q.1 (zeroWave q.2) t) l (𝓝 I) := by
  simp only [torusDelayForm_zeroWave]
  refine exists_tendsto_of_approx fun δ hδ => ?_
  obtain ⟨n, -, hn, hδn⟩ := exists_div_le (rowBound ε (-lam + 1) t) (siteNorm 0) hδ 0
  choose I hI using fun y => exists_tendsto_torusDelay H ht 0 y
  refine ⟨fun q => ∑ y ∈ box n, torusDelay q.2 ε q.1 t (torusProj q.2 0) (torusProj q.2 y), ⟨_, tendsto_finsetSum _ fun y _ => hI y⟩, ?_⟩
  filter_upwards [eventually_mass H, H.side.eventually_ge_atTop (2 * n + 1)] with q h1 h2
  have hcube (u : Site) (hu : u ∈ box n) : InTorusCube (q.2 : ℕ) u := FiniteSet.inTorusCube_of_mem_box h2 hu
  have hinj : Set.InjOn (torusProj (q.2 : ℕ)) (box n) := FiniteSet.embedsInTorus_of_cube hcube
  have h0 (z : TorusSite (q.2 : ℕ)) := torusDelay_nonneg H.range h1.1 ht 0 z
  have hw (z : TorusSite (q.2 : ℕ)) := isPairWeight_torus.one_le 0 z
  have hpos : 0 < (n : ℝ) - siteNorm 0 := sub_pos.2 hn
  classical
  rw [FiniteSet.torusProj_zero, ← Finset.sum_image (f := fun z => torusDelay q.2 ε q.1 t 0 z) hinj, ← Finset.sum_add_sum_compl ((box n).image (torusProj (q.2 : ℕ))), add_sub_cancel_left,
    abs_of_nonneg (Finset.sum_nonneg fun z _ => h0 z)]
  refine le_trans ((le_div_iff₀ hpos).2 ?_) hδn
  rw [Finset.sum_mul]
  calc ∑ z ∈ ((box n).image (torusProj (q.2 : ℕ)))ᶜ, torusDelay q.2 ε q.1 t 0 z * ((n : ℝ) - siteNorm 0)
      ≤ ∑ z ∈ ((box n).image (torusProj (q.2 : ℕ)))ᶜ, torusWeight q.2 0 z * torusDelay q.2 ε q.1 t 0 z := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (h0 z)
        have h3 := le_torusWeight (N := (q.2 : ℕ)) (n := n) 0 (z := z) fun hc => Finset.mem_compl.1 hz (Finset.mem_image.2 ⟨torusRep z, hc, torusProj_torusRep z⟩)
        rwa [FiniteSet.torusProj_zero] at h3
    _ ≤ ∑ z, torusWeight q.2 0 z * torusDelay q.2 ε q.1 t 0 z := Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (zero_le_one.trans (hw z)) (h0 z)
    _ ≤ _ := weighted_torusDelay_le H.range h1.1 h1.2 ht 0

private theorem torusDelayForm_periodize (N : ℕ) [NeZero N] {v : Field} (hv : Summable fun x => |v x|) (t : ℝ) :
    torusDelayForm N ε lam (periodize N v) t = ∑' x, v x * ∑' y, v y * torusDelay N ε lam t (torusProj N x) (torusProj N y) := by
  have h1 (φ : TorusField N) : ∑ y, periodize N v y * φ y = ∑' y, v y * φ (torusProj N y) := by
    have h := LocalLimits.fieldPairing_periodize N hv φ
    rwa [fieldPairing, tsum_fintype] at h
  have h2 : torusDelayForm N ε lam (periodize N v) t = ∑ x, periodize N v x * ∑ y, periodize N v y * torusDelay N ε lam t x y := by
    unfold torusDelayForm
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2]
  simp only [h1 fun y => torusDelay N ε lam t _ y]
  exact h1 fun x => ∑' y, v y * torusDelay N ε lam t x (torusProj N y)

/-- **A summable wave.** -/
theorem exists_tendsto_periodize (H : HasLocalLimit l ε lam m) {v : Field} (hv : Summable fun x => |v x|) {t : ℝ} (ht : 0 ≤ t) :
    ∃ I, Tendsto (fun q : ℝ × ℕ+ => torusDelayForm q.2 ε q.1 (periodize q.2 v) t) l (𝓝 I) := by
  simp only [torusDelayForm_periodize _ hv]
  choose I hI using fun x y => exists_tendsto_torusDelay H ht x y
  set C := rowBound ε (-lam + 1) t
  have hC : 0 ≤ C := rowBound_nonneg (by linarith [H.neg]) ht
  have hbd : ∀ᶠ q : ℝ × ℕ+ in l, ∀ x y : Site, ‖v y * torusDelay q.2 ε q.1 t (torusProj q.2 x) (torusProj q.2 y)‖ ≤ |v y| * C :=
    (eventually_mass H).mono fun q h1 x y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_torusDelay_le H.range h1.1 h1.2 ht _ _) (abs_nonneg _)
  have h1 (x : Site) := tendsto_tsum_of_dominated_convergence (hv.mul_right C) (fun y => (hI x y).const_mul (v y)) (hbd.mono fun q hq y => hq x y)
  refine ⟨_, tendsto_tsum_of_dominated_convergence (bound := fun x => |v x| * ∑' y, |v y| * C) (hv.mul_right _) (fun x => (h1 x).const_mul (v x)) (hbd.mono fun q hq x => ?_)⟩
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (hv.mul_right C).hasSum (hq x)) (abs_nonneg _)

end Phi44Eps.Proofs.IsingResponse
