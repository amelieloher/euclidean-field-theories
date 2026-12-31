module

public import KPZ.Proofs.Sec11.Disjoint.Chains
public import KPZ.Proofs.Sec11.Disjoint.Events
public import KPZ.Statements.Sec11.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Rounding two separated optimal paths to polynomially fine grids. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace KPZ.DisjointPaths

def mesh (k n : ℕ) : ℕ := (n + 1) ^ k

private theorem mesh_pos (k n : ℕ) : 0 < mesh k n := by simp [mesh]

private theorem mesh_inv_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => (1 : ℝ) / mesh k n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  refine (((tendsto_pow_atTop hk.ne').comp hn).inv_tendsto_atTop).congr fun n => ?_
  change (((n : ℝ) + 1) ^ k)⁻¹ = 1 / (mesh k n : ℝ)
  simp only [mesh, Nat.cast_pow, Nat.cast_add, Nat.cast_one, one_div]

private theorem approximation_error_tendsto {U C δ : ℝ} (hU : 0 ≤ U) {k : ℕ}
    (hk : C + 1 < (k : ℝ) * (δ / 6)) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) * (U * (n + 1)) ^ C * (2 / (mesh k n : ℝ)) ^ (δ / 6))
      atTop (𝓝 0) := by
  let e := C + 1 - (k : ℝ) * (δ / 6)
  have he : 0 < -e := by dsimp [e]; linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim := ((tendsto_rpow_neg_atTop he).comp hn).const_mul (U ^ C * (2 : ℝ) ^ (δ / 6))
  rw [neg_neg, mul_zero] at hlim
  refine hlim.congr fun n => ?_
  have hp : (0 : ℝ) < n + 1 := by positivity
  simp only [Function.comp_apply, mesh, Nat.cast_pow, Nat.cast_add, Nat.cast_one, e]
  rw [Real.mul_rpow hU hp.le, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hp.le _),
    ← Real.rpow_natCast ((n : ℝ) + 1) k, ← Real.rpow_mul hp.le,
    Real.rpow_sub hp, Real.rpow_add_one hp.ne']
  ring

private theorem norm_le_of_dist {x y : Plane} {a b : ℝ} (hx : ‖x‖ ≤ a) (hxy : dist x y ≤ b) :
    ‖y‖ ≤ a + b := by
  have ht := dist_triangle y x (0 : Plane)
  rw [dist_zero_right, dist_zero_right, dist_comm y x] at ht
  linarith only [ht, hx, hxy]

private theorem endpoint_error {x y p q : Plane} {a N : ℝ}
    (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) (hp : dist x p ≤ a) (hq : dist y q ≤ a)
    (ha : a ≤ 1 / 2) :
    |dist p q ^ 2 / 2 - dist x y ^ 2 / 2| ≤ (4 * N + 1) * a := by
  have hdiff : |dist p q - dist x y| ≤ 2 * a := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have h := dist_triangle4 x p q y
      rw [dist_comm q y] at h
      linarith only [h, hp, hq]
    · have h := dist_triangle4 p x y q
      rw [dist_comm p x] at h
      linarith only [h, hp, hq]
  have hb (x y : Plane) (hx : ‖x‖ ≤ N + a) (hy : ‖y‖ ≤ N + a) :
      dist x y ≤ 2 * (N + a) := by
    have h := dist_triangle x (0 : Plane) y
    rw [dist_zero_right, dist_comm 0 y, dist_zero_right] at h
    linarith only [h, hx, hy]
  have hsum : dist p q + dist x y ≤ 4 * N + 1 := by
    have h := hb p q (norm_le_of_dist hx hp) (norm_le_of_dist hy hq)
    have h' := dist_triangle x (0 : Plane) y
    rw [dist_zero_right, dist_comm 0 y, dist_zero_right] at h'
    linarith only [h, h', hx, hy, ha]
  rw [show dist p q ^ 2 / 2 - dist x y ^ 2 / 2 =
    (dist p q - dist x y) * (dist p q + dist x y) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
    abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ 2 * a * (4 * N + 1) := mul_le_mul hdiff hsum
        (add_nonneg dist_nonneg dist_nonneg) (by linarith only [hp, dist_nonneg (x := x) (y := p)])
    _ = _ := by ring

/-- Two paths of the localized event yield separated chains above a strictly lower threshold. -/
theorem eventually_rounded_pair {L : Landscape} {M ε z r U C δ : ℝ} {N k : ℕ}
    (hε : 0 < ε) (hr : r < z) (hU : 1 ≤ U) (hδ : 0 < δ)
    (hk : 0 < k) (hkC : C + 1 < (k : ℝ) * (δ / 6))
    (hmod : ∀ (M s t : ℝ) (hst : s < t), 1 ≤ M → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      1 / M ≤ t - s → ∀ x y x' y' : Plane, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖x'‖ ≤ M → ‖y'‖ ≤ M →
      ‖x - x'‖ + ‖y - y'‖ ≤ 1 →
      |landscapeValue L s t hst x y - landscapeValue L s t hst x' y'| ≤
        (U * M) ^ C * (‖x - x'‖ + ‖y - y'‖) ^ (δ / 6))
    (hloc : localized L M N (2 * ε) z) :
    ∀ᶠ n in atTop, ∃ p q : Chain N (mesh k n) n M ε, separated p q ∧
      r < chainValue (slices L n) (positions p) ∧ r < chainValue (slices L n) (positions q) := by
  classical
  obtain ⟨X, Y, hX, hY, hend, hbound, hsep, hgainX, hgainY⟩ := hloc
  have hround (Z : Path) (hZ : ∀ u ∈ Icc (0 : ℝ) 1, ‖Z u‖ ≤ N) (n i) :=
    grid_approx (mesh_pos k n) (hZ _ (time_mem n i))
  choose p hp using hround
  have hinv := mesh_inv_tendsto hk
  have htime : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr
      (fun n => (one_div ((n : ℝ) + 1)).symm)
  have hgeom (Z : Path) (hZ : ∀ u ∈ Icc (0 : ℝ) 1, ‖Z u‖ ≤ N)
      (hZends : ∀ u ∈ ({0, 1} : Set ℝ), ‖Z u‖ ≤ M) :
      ∀ᶠ n in atTop, ∃ q : Chain N (mesh k n) n M ε, ∀ i, q.1 i = p Z hZ n i := by
    obtain ⟨σ, hσ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (map_continuous Z).continuousOn)
      (ε / 32) (by positivity)
    filter_upwards [hinv.eventually_lt_const (show 0 < min (1 / 2 : ℝ) (ε / 64) by positivity),
      htime.eventually_lt_const hσ] with n hn hstep
    have he := hp Z hZ n
    have hhalf := hn.le.trans (min_le_left _ _)
    have hsmall := hn.le.trans (min_le_right _ _)
    refine ⟨⟨p Z hZ n, ⟨fun i => (norm_le_of_dist (hZ _ (time_mem n i)) (he i)).trans
      (add_le_add_right hhalf _), ?_, ?_, ?_⟩⟩, fun _ => rfl⟩
    · have hz := he 0
      rw [time_zero] at hz
      exact (norm_le_of_dist (hZends 0 (by simp)) hz).trans (add_le_add_right hhalf _)
    · have hz := he (Fin.last (n + 1))
      rw [time_last] at hz
      exact (norm_le_of_dist (hZends 1 (by simp)) hz).trans (add_le_add_right hhalf _)
    · intro i
      have hdt : dist (time n i.castSucc) (time n i.succ) < σ := by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((time_strictMono n).monotone
          (Fin.castSucc_lt_succ (i := i)).le)), time_step]
        exact hstep
      have H := hu (time n i.castSucc) (time_mem n _) (time n i.succ) (time_mem n _) hdt
      have ht := dist_triangle4 (point (p Z hZ n i.castSucc)) (Z (time n i.castSucc))
        (Z (time n i.succ)) (point (p Z hZ n i.succ))
      rw [dist_comm (point (p Z hZ n i.castSucc)) (Z (time n i.castSucc))] at ht
      linarith only [ht, H, he i.castSucc, he i.succ, hsmall]
  have hvalue (Z : Path) (hZ : ∀ u ∈ Icc (0 : ℝ) 1, ‖Z u‖ ≤ N)
      (hop : IsOptimalPath L 0 1 zero_lt_one Z)
      (hg : z ≤ landscapeGain L 0 1 zero_lt_one (Z 0) (Z 1)) :
      ∀ᶠ n in atTop, r < chainValue (slices L n) (fun i => point (p Z hZ n i)) := by
    have herr := (approximation_error_tendsto (zero_le_one.trans hU) hkC).add
      (hinv.const_mul (4 * (N : ℝ) + 1))
    rw [mul_zero, add_zero] at herr
    filter_upwards [hinv.eventually_lt_const (by norm_num : 0 < (1 / 2 : ℝ)),
      eventually_ge_atTop (N + 1), herr.eventually_lt_const (sub_pos.2 hr)] with n hn hN hsmall
    let x (i : Fin (n + 2)) := Z (time n i)
    let y (i : Fin (n + 2)) := point (p Z hZ n i)
    let d := (1 : ℝ) / mesh k n
    let b := (U * (n + 1 : ℝ)) ^ C * (2 / (mesh k n : ℝ)) ^ (δ / 6)
    have hd := hp Z hZ n
    have hnx (i) : ‖x i‖ ≤ n + (1 : ℝ) := (hZ _ (time_mem n i)).trans (by exact_mod_cast (show N ≤ n + 1 by omega))
    have hny (i) : ‖y i‖ ≤ n + (1 : ℝ) :=
      (norm_le_of_dist (hZ _ (time_mem n i)) (hd i)).trans (by
        have hN' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hN
        linarith only [hN', hn])
    have hterm (i : Fin (n + 1)) :
        |slices L n i (x i.castSucc, x i.succ) - slices L n i (y i.castSucc, y i.succ)| ≤ b := by
      have hd' (i) : ‖x i - y i‖ ≤ d := by simpa only [dist_eq_norm] using hd i
      have heq : (2 : ℝ) / mesh k n = 2 * d := by dsimp [d]; ring
      have hd2 : ‖x i.castSucc - y i.castSucc‖ + ‖x i.succ - y i.succ‖ ≤ 2 / (mesh k n : ℝ) := by
        rw [heq]
        linarith only [hd' i.castSucc, hd' i.succ]
      have h := hmod (n + 1) _ _ (time_strictMono n (Fin.castSucc_lt_succ (i := i)))
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
        (time_mem n _) (time_mem n _) (time_step n i).ge _ _ _ _
        (hnx _) (hnx _) (hny _) (hny _) (hd2.trans (by rw [heq]; linarith only [show d < 1 / 2 from hn]))
      apply h.trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd2 (div_nonneg hδ.le (by norm_num)))
        (Real.rpow_nonneg (by positivity) _)
    have hsum :
        (∑ i, slices L n i (x i.castSucc, x i.succ)) ≤
          (∑ i, slices L n i (y i.castSucc, y i.succ)) + (n + 1 : ℝ) * b := by
      rw [← show (∑ _i : Fin (n + 1), b) = (n + 1 : ℝ) * b by
        simp [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by linarith only [(abs_le.1 (hterm i)).2]
    have hend := endpoint_error (hZ _ (time_mem n 0)) (hZ _ (time_mem n (Fin.last (n + 1))))
      (hd 0) (hd (Fin.last (n + 1))) hn.le
    have hop' : chainValue (slices L n) x =
        landscapeGain L 0 1 zero_lt_one (Z 0) (Z 1) := optimal_chainValue hop n
    unfold chainValue at hop' ⊢
    have hs : ((n : ℝ) + 1) * b + (4 * (N : ℝ) + 1) * d < z - r := by
      simpa only [b, d, Nat.cast_add, Nat.cast_one, ← mul_assoc] using hsmall
    linarith only [hsum, (abs_le.1 hend).1, hop', hg, hs]
  let hx u hu := (hbound u hu).1
  let hy u hu := (hbound u hu).2
  filter_upwards [hgeom X hx (fun u hu => (hend u hu).1), hgeom Y hy (fun u hu => (hend u hu).2),
    hvalue X hx hX hgainX, hvalue Y hy hY hgainY, hinv.eventually_lt_const (show 0 < ε / 2 by positivity)]
      with n ⟨a, ha⟩ ⟨b, hb⟩ hav hbv hsmall
  have hea : positions a = fun i => point (p X hx n i) := funext fun i => congrArg point (ha i)
  have heb : positions b = fun i => point (p Y hy n i) := funext fun i => congrArg point (hb i)
  refine ⟨a, b, ?_, hea ▸ hav, heb ▸ hbv⟩
  intro i
  rw [hea, heb]
  have ht := dist_triangle4 (X (time n i)) (point (p X hx n i))
    (point (p Y hy n i)) (Y (time n i))
  rw [dist_comm (point (p Y hy n i)) (Y (time n i))] at ht
  linarith only [ht, hp X hx n i, hp Y hy n i, hsep _ (time_mem n i), hsmall]

end KPZ.DisjointPaths
