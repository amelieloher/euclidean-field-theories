module

public import KPZ.Proofs.Sec11.Window.Localization
import Mathlib.Topology.MetricSpace.Sequences

/-! # Attainment of cuts from grid composition and the gain bound -/

open Filter Set
open scoped Topology

namespace KPZ.WindowProof

/-- Bounded window gains localize the grid maximizers. A subsequential limit
attains the maximum at the prescribed real times in the closed window. -/
public theorem window_composition {L : Landscape} {a d α β U : ℝ} (hd : 0 < d) (hd8 : d ≤ 8)
    (hα : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hU : 1 ≤ U)
    (hG : ∀ s t : ℝ, ∀ hst : s < t, s ∈ Icc a (a+d) → t ∈ Icc a (a+d) →
      ∀ x y : Plane, |landscapeGain L s t hst x y| ≤
        U * (t-s) ^ β * (1 + ‖x‖ + ‖y‖) ^ α)
    (hL : ∀ s u t : ℝ, ∀ hsu : s < u, ∀ hut : u < t, ∀ x z y,
      landscapeValue L s u hsu x z + landscapeValue L u t hut z y ≤
        landscapeValue L s t (hsu.trans hut) x y)
    (hgrid : ∀ n i j k : ℕ, ∀ hij : timeGrid a d n i < timeGrid a d n j,
      ∀ hjk : timeGrid a d n j < timeGrid a d n k,
        HasMaxCompositionAt L (timeGrid a d n i) (timeGrid a d n j) (timeGrid a d n k) hij hjk)
    {s u t : ℝ} (hsu : s < u) (hut : u < t)
    (hs : s ∈ Icc a (a+d)) (hu : u ∈ Icc a (a+d)) (ht : t ∈ Icc a (a+d)) :
    HasMaxCompositionAt L s u t hsu hut := by
  intro x y
  refine ⟨fun p => hL s u t hsu hut x p y, ?_⟩
  let ss := fun n => timeGrid a d n (timeFloor a d s n)
  let uu := fun n => timeGrid a d n (timeFloor a d u n)
  let tt := fun n => timeGrid a d n (timeFloor a d t n)
  have hss : Tendsto ss atTop (𝓝 s) := timeFloor_tendsto hd hs.1
  have huu : Tendsto uu atTop (𝓝 u) := timeFloor_tendsto hd hu.1
  have htt : Tendsto tt atTop (𝓝 t) := timeFloor_tendsto hd ht.1
  let M := 1 + ‖x‖ + ‖y‖ + 2/(t-s)
  have hM : 1 ≤ M := by
    have := div_pos (by norm_num : 0 < (2 : ℝ)) (sub_pos.mpr (hsu.trans hut))
    linarith [norm_nonneg x, norm_nonneg y]
  have hx : ‖x‖ ≤ M := by
    have := div_pos (by norm_num : 0 < (2 : ℝ)) (sub_pos.mpr (hsu.trans hut))
    linarith [norm_nonneg y]
  have hy : ‖y‖ ≤ M := by
    have := div_pos (by norm_num : 0 < (2 : ℝ)) (sub_pos.mpr (hsu.trans hut))
    linarith [norm_nonneg x]
  have hMd : 1/M < t-s := by
    apply (div_lt_iff₀ (show 0 < M by linarith)).2
    have hh : 2/(t-s) ≤ M := by dsimp [M]; linarith [norm_nonneg x, norm_nonneg y]
    have he := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (hsu.trans hut).le)
    rw [mul_div_cancel₀ _ (sub_pos.mpr (hsu.trans hut)).ne'] at he
    linarith only [he]
  have he := (hss.eventually_lt huu hsu).and ((huu.eventually_lt htt hut).and
    ((htt.sub hss).eventually_const_lt hMd))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let S := fun n => ss (n+N)
  let A := fun n => uu (n+N)
  let T := fun n => tt (n+N)
  have hSA (n : ℕ) : S n < A n := (hN _ (by omega)).1
  have hAT (n : ℕ) : A n < T n := (hN _ (by omega)).2.1
  have hMT (n : ℕ) : 1/M ≤ T n-S n := (hN _ (by omega)).2.2.le
  have hSm (n : ℕ) : S n ∈ Icc a (a+d) := timeGrid_mem a d hd (timeFloor_le hd hs _)
  have hAm (n : ℕ) : A n ∈ Icc a (a+d) := timeGrid_mem a d hd (timeFloor_le hd hu _)
  have hTm (n : ℕ) : T n ∈ Icc a (a+d) := timeGrid_mem a d hd (timeFloor_le hd ht _)
  have hm (n : ℕ) := (hgrid (n+N) (timeFloor a d s (n+N)) (timeFloor a d u (n+N))
    (timeFloor a d t (n+N)) (hSA n) (hAT n) x y).2
  choose p hp using hm
  let R := M + 1000000*(U*M)^3
  have hbounded (n : ℕ) : p n ∈ Metric.closedBall (0 : Plane) R := by
    have hG' {r w : ℝ} (hrw : r < w) (hr : r ∈ Icc a (a+d)) (hw : w ∈ Icc a (a+d))
        (x y : Plane) := coarse_gain hd8 hα hβ hβ1 (by linarith : 0 ≤ U) hG hrw hr hw x y
    have hest := two_piece_displacement (hSA n) (hAT n) hU hM (hMT n)
      (by linarith [(hSm n).1, (hTm n).2]) hx hy (hp n).ge
      (hG' ((hSA n).trans (hAT n)) (hSm n) (hTm n) x y)
      (hG' (hSA n) (hSm n) (hAm n) x (p n))
      (hG' (hAT n) (hAm n) (hTm n) (p n) y)
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [R]
    linarith only [hx, hest, norm_nonneg (p n-y), (abs_le.mp (abs_norm_sub_norm_le x (p n))).1]
  obtain ⟨q, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Plane) R).tendsto_subseq hbounded
  have hsφ : Tendsto (fun n => S (φ n)) atTop (𝓝 s) :=
    hss.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have huφ : Tendsto (fun n => A (φ n)) atTop (𝓝 u) :=
    huu.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have htφ : Tendsto (fun n => T (φ n)) atTop (𝓝 t) :=
    htt.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  change Tendsto (fun n => p (φ n)) atTop (𝓝 q) at hlim
  have hterms := (orderedValue_tendsto L hsu hsφ huφ (tendsto_const_nhds (x := x)) hlim).add
    (orderedValue_tendsto L hut huφ htφ hlim (tendsto_const_nhds (x := y)))
  have htotal := orderedValue_tendsto L (hsu.trans hut) hsφ htφ
    (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := y))
  refine ⟨q, tendsto_nhds_unique hterms (htotal.congr fun n => ?_)⟩
  simpa only [orderedValue, dite_eq_left (hSA (φ n)), dite_eq_left (hAT (φ n)),
    dite_eq_left ((hSA (φ n)).trans (hAT (φ n)))] using (hp (φ n)).symm

end KPZ.WindowProof
