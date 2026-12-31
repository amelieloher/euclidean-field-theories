module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Pair
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial moments of the two-point function

Paper `paper/phi44eps.tex`, Lemma 5.7, lines 990–1022, with the weight `(1 + δ|x|)^p` in place of `e^{s|x|}`. If `∑ G < ∞` and the interaction has a moment of order `p`, then
`∑_x G(x)(1+|x|)^p < ∞`. The number `ρ_Λ(1)` tends to zero as `Λ ↑ ℤ³`, by dominated convergence, and for fixed `Λ` the number `ρ_Λ(w)` tends to `ρ_Λ(1)` as `δ ↓ 0`. The sum that is
estimated must be finite; so the weight is first cut off at a height `K`, which keeps `w(x+y) ≤ w(x)w(y)`, and then `K → ∞`.

* `tsum_weight_le`: Lemma 5.7(i) for a general submultiplicative weight.
* `summable_twoPoint_mul_pow`: the polynomial moments.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Sources

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-- **Lemma 5.7(i)**, for a submultiplicative weight and a sum that is known to be finite. -/
theorem tsum_weight_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {Λ : Finset Site} (h0 : 0 ∈ Λ) {w : Site → ℝ≥0∞}
    (hw : ∀ v z, w (v + z) ≤ w v * w z) (hfin : ∑' y, ENNReal.ofReal (twoPoint (freeState g b J 0) y) * w y ≠ ⊤)
    (hρw : ∑ u ∈ Λ, ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) u) *
      ∑' v : Site, (open Classical in if v ∈ Λ then 0 else ENNReal.ofReal (J (u - v)) * w v) ≤ ENNReal.ofReal (3 / 4)) :
    ∑' y, ENNReal.ofReal (twoPoint (freeState g b J 0) y) * w y ≤ 4 * ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) x) * w x := by
  classical
  set G : Site → ℝ≥0∞ := fun y => ENNReal.ofReal (twoPoint (freeState g b J 0) y) with hG
  set S : Site → ℝ≥0∞ := fun y => ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) y) with hS
  set A := ∑' y, G y * w y with hA
  set B := ∑ x ∈ Λ, S x * w x with hB
  have hS0 : ∀ y ∉ Λ, S y = 0 := fun y hy => by
    have h1 : twoPoint (boxLaw g b J Λ 0) y = 0 := pairMoment_boxLaw_of_notMem g b J (Or.inr hy)
    rw [hS]
    simp only [h1, ENNReal.ofReal_zero]
  have hpt (y : Site) : G y * w y ≤ S y * w y +
      ∑ u ∈ Λ, S u * ∑' v : Site, (if v ∈ Λ then 0 else ENNReal.ofReal (J (u - v)) * w v) * (G (y - v) * w (y - v)) := by
    refine (mul_le_mul_left (twoPoint_le_cut hgb hJ h0 y) (w y)).trans ?_
    rw [add_mul, sum_mul]
    refine add_le_add le_rfl (sum_le_sum fun u _ => ?_)
    rw [mul_assoc, ← ENNReal.tsum_mul_right]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun v => ?_) _
    split_ifs with hv
    · simp
    · have h1 := hw v (y - v)
      rw [add_sub_cancel] at h1
      calc _ ≤ ENNReal.ofReal (J (u - v)) * G (y - v) * (w v * w (y - v)) := by gcongr
        _ = _ := by ring
  have hmain : A ≤ B + ENNReal.ofReal (3 / 4) * A := by
    calc A ≤ ∑' y, (S y * w y + ∑ u ∈ Λ, S u * ∑' v : Site, (if v ∈ Λ then 0 else ENNReal.ofReal (J (u - v)) * w v) * (G (y - v) * w (y - v))) :=
          ENNReal.tsum_le_tsum hpt
      _ = B + ∑ u ∈ Λ, S u * ∑' v : Site, (if v ∈ Λ then 0 else ENNReal.ofReal (J (u - v)) * w v) * A := by
          rw [ENNReal.tsum_add, tsum_eq_sum (s := Λ) fun y hy => by rw [hS0 y hy, zero_mul],
            Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          congr 1
          refine sum_congr rfl fun u _ => ?_
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
          congr 1
          refine tsum_congr fun v => ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact (Equiv.subRight v).tsum_eq fun y => G y * w y
      _ ≤ B + ENNReal.ofReal (3 / 4) * A := by
          simp only [ENNReal.tsum_mul_right, ← mul_assoc, ← sum_mul]
          gcongr
  by_cases hBt : B = ⊤
  · rw [hBt]
    simp
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hBt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩) hmain
  rw [ENNReal.toReal_add hBt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  rw [← ENNReal.toReal_le_toReal hfin (ENNReal.mul_ne_top (by simp) hBt), ENNReal.toReal_mul]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by simp
  rw [h4]
  linarith

theorem siteNorm_add_le (x y : Site) : siteNorm (x + y) ≤ siteNorm x + siteNorm y := by
  have h : siteToSpace (x + y) = siteToSpace x + siteToSpace y := by
    ext k
    simp [siteToSpace]
  rw [siteNorm, h]
  exact norm_add_le _ _

theorem pow_weight_add_le {δ : ℝ} (hδ : 0 ≤ δ) (p : ℕ) (x y : Site) :
    (1 + δ * siteNorm (x + y)) ^ p ≤ (1 + δ * siteNorm x) ^ p * (1 + δ * siteNorm y) ^ p := by
  have hx : 0 ≤ siteNorm x := norm_nonneg _
  have hy : 0 ≤ siteNorm y := norm_nonneg _
  have hxy : 0 ≤ siteNorm (x + y) := norm_nonneg _
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  nlinarith [mul_le_mul_of_nonneg_left (siteNorm_add_le x y) hδ, mul_nonneg (mul_nonneg hδ hx) (mul_nonneg hδ hy)]

theorem siteNorm_sub_comm (x y : Site) : siteNorm (x - y) = siteNorm (y - x) := by
  rw [siteNorm_eq, siteNorm_eq]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply, Int.cast_sub]
  ring

/-- The terms of the test, with the weight `(1 + δ|v|)^p`. -/
private noncomputable def testTerm (J : Site → ℝ) (p : ℕ) (Λ : Finset Site) (δ : ℝ) (u v : Site) : ℝ :=
  open Classical in if v ∈ Λ then 0 else |J (u - v)| * (1 + δ * siteNorm v) ^ p

private theorem testTerm_nonneg (p : ℕ) (Λ : Finset Site) {δ : ℝ} (hδ : 0 ≤ δ) (u v : Site) : 0 ≤ testTerm J p Λ δ u v := by
  have hv : 0 ≤ siteNorm v := norm_nonneg _
  unfold testTerm
  split_ifs <;> positivity

private theorem summable_testBound {p : ℕ} (hJm : Summable fun x : Site => |J x| * (1 + siteNorm x) ^ p) (u : Site) :
    Summable fun v : Site => |J (u - v)| * (1 + siteNorm v) ^ p := by
  have h1 : Summable fun v : Site => |J (u - v)| * (1 + siteNorm (u - v)) ^ p := (Equiv.subLeft u).summable_iff.2 hJm
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) (h1.mul_left ((1 + siteNorm u) ^ p))
  · have hv : 0 ≤ siteNorm v := norm_nonneg _
    positivity
  · have h2 := pow_weight_add_le zero_le_one p u (v - u)
    rw [add_sub_cancel, siteNorm_sub_comm v u] at h2
    simp only [one_mul] at h2
    calc _ ≤ |J (u - v)| * ((1 + siteNorm u) ^ p * (1 + siteNorm (u - v)) ^ p) := by gcongr
      _ = _ := by ring

private theorem testTerm_le (p : ℕ) (Λ : Finset Site) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (u v : Site) :
    testTerm J p Λ δ u v ≤ |J (u - v)| * (1 + siteNorm v) ^ p := by
  have hv : 0 ≤ siteNorm v := norm_nonneg _
  unfold testTerm
  split_ifs
  · positivity
  · gcongr
    exact mul_le_of_le_one_left hv hδ1

/-- The test holds for a large set and a small `δ`. -/
private theorem exists_test {G : Site → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hG : Summable G) {p : ℕ} (hJm : Summable fun x : Site => |J x| * (1 + siteNorm x) ^ p) :
    ∃ Λ : Finset Site, 0 ∈ Λ ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∑ u ∈ Λ, G u * ∑' v, testTerm J p Λ δ u v ≤ 3 / 4 := by
  classical
  have hJs : Summable fun x => |J x| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
    have hx : 0 ≤ siteNorm x := norm_nonneg _
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith))) hJm
  have hJu (u : Site) : Summable fun v => |J (u - v)| := (Equiv.subLeft u).summable_iff.2 hJs
  have hle0 (Λ : Finset Site) (u v : Site) : testTerm J p Λ 0 u v ≤ |J (u - v)| := by
    unfold testTerm
    split_ifs
    · exact abs_nonneg _
    · simp
  have hsum0 (Λ : Finset Site) (u : Site) : Summable (testTerm J p Λ 0 u) :=
    Summable.of_nonneg_of_le (testTerm_nonneg p Λ le_rfl u) (hle0 Λ u) (hJu u)
  -- the test with the weight one tends to zero
  have hT (u : Site) : Tendsto (fun Λ : Finset Site => ∑' v, testTerm J p Λ 0 u v) atTop (𝓝 0) := by
    suffices H : Tendsto (fun Λ : Finset Site => ∑' v, testTerm J p Λ 0 u v) atTop (𝓝 (∑' _ : Site, (0 : ℝ))) by rwa [tsum_zero] at H
    refine tendsto_tsum_of_dominated_convergence (hJu u) (fun v => ?_) (Eventually.of_forall fun Λ v => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {v}] with Λ hΛ
      simp [testTerm, hΛ (mem_singleton_self v)]
    · rw [Real.norm_of_nonneg (testTerm_nonneg p Λ le_rfl u v)]
      exact hle0 Λ u v
  have hR : Tendsto (fun Λ : Finset Site => ∑' u, if u ∈ Λ then G u * ∑' v, testTerm J p Λ 0 u v else 0) atTop (𝓝 0) := by
    suffices H : Tendsto (fun Λ : Finset Site => ∑' u, if u ∈ Λ then G u * ∑' v, testTerm J p Λ 0 u v else 0) atTop (𝓝 (∑' _ : Site, (0 : ℝ))) by
      rwa [tsum_zero] at H
    refine tendsto_tsum_of_dominated_convergence (hG.mul_right (∑' x, |J x|)) (fun u => ?_) (Eventually.of_forall fun Λ u => ?_)
    · have h1 := (hT u).const_mul (G u)
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop {u}] with Λ hΛ
      rw [ite_eq_left (hΛ (mem_singleton_self u))]
    · have h1 : 0 ≤ ∑' v, testTerm J p Λ 0 u v := tsum_nonneg (testTerm_nonneg p Λ le_rfl u)
      have h2 : ∑' v, testTerm J p Λ 0 u v ≤ ∑' x, |J x| := by
        rw [← (Equiv.subLeft u).tsum_eq fun x => |J x|]
        exact (hsum0 Λ u).tsum_le_tsum (hle0 Λ u) (hJu u)
      split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (hG0 u) h1)]
        exact mul_le_mul_of_nonneg_left h2 (hG0 u)
      · rw [norm_zero]
        exact mul_nonneg (hG0 u) (h1.trans h2)
  obtain ⟨Λ, hΛ1, hΛ0⟩ := ((hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop {0})).exists
  rw [tsum_eq_sum (s := Λ) fun u hu => ite_eq_right hu, sum_congr rfl fun u hu => ite_eq_left hu] at hΛ1
  refine ⟨Λ, hΛ0 (mem_singleton_self 0), ?_⟩
  have hδ : Tendsto (fun δ : ℝ => ∑ u ∈ Λ, G u * ∑' v, testTerm J p Λ δ u v) (𝓝[>] 0) (𝓝 (∑ u ∈ Λ, G u * ∑' v, testTerm J p Λ 0 u v)) := by
    refine tendsto_finsetSum _ fun u _ => Tendsto.const_mul _ ?_
    refine tendsto_tsum_of_dominated_convergence (summable_testBound hJm u) (fun v => ?_) ?_
    · have hc : Continuous fun δ : ℝ => testTerm J p Λ δ u v := by
        unfold testTerm
        split_ifs <;> fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ v
      rw [Real.norm_of_nonneg (testTerm_nonneg p Λ hδ.1.le u v)]
      exact testTerm_le p Λ hδ.1.le hδ.2 u v
  obtain ⟨δ, h1, h2⟩ := ((hδ.eventually_lt_const (hΛ1.trans (by norm_num : (1 / 2 : ℝ) < 3 / 4))).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨δ, h2.1, h2.2, h1.le⟩

/-- **Polynomial moments of the two-point function.** -/
theorem summable_twoPoint_mul_pow (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : ∑' x, ENNReal.ofReal (twoPoint (freeState g b J 0) x) < ⊤)
    {p : ℕ} (hJm : Summable fun x : Site => |J x| * (1 + siteNorm x) ^ p) :
    Summable fun x : Site => twoPoint (freeState g b J 0) x * (1 + siteNorm x) ^ p := by
  classical
  set G := twoPoint (freeState g b J 0) with hG
  have hG0 (x : Site) : 0 ≤ G x := pairMoment_freeState_nonneg hgb hJ 0 x
  have hGs : Summable G := (ENNReal.summable_toReal hχ.ne).congr fun x => ENNReal.toReal_ofReal (hG0 x)
  obtain ⟨Λ, h0, δ, hδ, hδ1, htest⟩ := exists_test hG0 hGs hJm
  let W (x : Site) : ℝ := (1 + δ * siteNorm x) ^ p
  have hn (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
  have hW1 (x : Site) : 1 ≤ W x := one_le_pow₀ (by have := mul_nonneg hδ.le (hn x); linarith)
  set B := ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) x) * ENNReal.ofReal (W x) with hB
  have hBt : B ≠ ⊤ := (ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  -- the bound for the weight that is cut off at the height `K`
  have hK (K : ℝ) (hK : 1 ≤ K) : ∑' y, ENNReal.ofReal (G y) * ENNReal.ofReal (min (W y) K) ≤ 4 * B := by
    have hm0 (x : Site) : 0 ≤ min (W x) K := le_min (zero_le_one.trans (hW1 x)) (zero_le_one.trans hK)
    refine (tsum_weight_le hgb hJ h0 (w := fun y => ENNReal.ofReal (min (W y) K)) (fun v z => ?_) ?_ ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (hm0 v)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : W (v + z) ≤ W v * W z := pow_weight_add_le hδ.le p v z
      have h2 : 1 ≤ min (W v) K := le_min (hW1 v) hK
      have h3 : 1 ≤ min (W z) K := le_min (hW1 z) hK
      rcases le_total (W v) K with hv | hv
      · rcases le_total (W z) K with hz | hz
        · rw [min_eq_left hv, min_eq_left hz]
          exact (min_le_left _ _).trans h1
        · rw [min_eq_right hz]
          exact (min_le_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans hK) h2)
      · rw [min_eq_right hv]
        exact (min_le_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hK) h3)
    · refine ((ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_right (W y) K)) _).trans_lt ?_).ne
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hχ ENNReal.ofReal_lt_top
    · refine le_trans ?_ (ENNReal.ofReal_le_ofReal htest)
      have hin (u : Site) : 0 ≤ ∑' v, testTerm J p Λ δ u v := tsum_nonneg (testTerm_nonneg p Λ hδ.le u)
      rw [ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (hG0 u) (hin u)]
      refine sum_le_sum fun u _ => ?_
      rw [ENNReal.ofReal_mul (hG0 u), ENNReal.ofReal_tsum_of_nonneg (testTerm_nonneg p Λ hδ.le u)
        (Summable.of_nonneg_of_le (testTerm_nonneg p Λ hδ.le u) (testTerm_le p Λ hδ.le hδ1 u) (summable_testBound hJm u))]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pairMoment_boxLaw_le hgb hJ Λ 0 u)) (ENNReal.tsum_le_tsum fun v => ?_)
      unfold testTerm
      split_ifs
      · simp
      · rw [ENNReal.ofReal_mul (abs_nonneg _)]
        gcongr
        · exact le_abs_self _
        · exact min_le_left _ _
    · exact mul_le_mul_right (sum_le_sum fun x _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_left (W x) K)) _) _
  have hfull : ∑' y, ENNReal.ofReal (G y * W y) ≤ 4 * B := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hle : ∀ y ∈ s, W y ≤ 1 + ∑ y ∈ s, W y := fun y hy =>
      (single_le_sum (f := W) (fun z _ => zero_le_one.trans (hW1 z)) hy).trans (by linarith)
    calc ∑ y ∈ s, ENNReal.ofReal (G y * W y) = ∑ y ∈ s, ENNReal.ofReal (G y) * ENNReal.ofReal (min (W y) (1 + ∑ y ∈ s, W y)) :=
          sum_congr rfl fun y hy => by rw [min_eq_left (hle y hy), ENNReal.ofReal_mul (hG0 y)]
      _ ≤ _ := ENNReal.sum_le_tsum s
      _ ≤ _ := hK _ (le_add_of_nonneg_right (sum_nonneg fun z _ => zero_le_one.trans (hW1 z)))
  have hsum : Summable fun y => G y * W y :=
    (ENNReal.summable_toReal (hfull.trans_lt (ENNReal.mul_lt_top (by simp) hBt.lt_top)).ne).congr fun y =>
      ENNReal.toReal_ofReal (mul_nonneg (hG0 y) (zero_le_one.trans (hW1 y)))
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hG0 y) (by have := hn y; positivity)) (fun y => ?_) (hsum.mul_left ((δ⁻¹) ^ p))
  have h1 : (1 + siteNorm y) ^ p ≤ δ⁻¹ ^ p * W y := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by have := hn y; positivity) ?_ p
    rw [mul_add, mul_one, inv_mul_cancel_left₀ hδ.ne']
    have := (one_le_inv₀ hδ).2 hδ1
    linarith
  calc G y * (1 + siteNorm y) ^ p ≤ G y * (δ⁻¹ ^ p * W y) := mul_le_mul_of_nonneg_left h1 (hG0 y)
    _ = _ := by ring

end Phi44Eps.Proofs.Sources
