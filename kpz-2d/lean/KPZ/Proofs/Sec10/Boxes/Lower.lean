module

public import KPZ.Proofs.Sec10.Boxes.Pieces
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Boxes.Costs
import KPZ.Proofs.Sec10.Boxes.Join
import KPZ.Proofs.Sec10.Boxes.Point
import KPZ.Proofs.Sec10.Boxes.Scales
import KPZ.Proofs.Sec08.Chaining
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Real.Pi.Bounds

/-! The negative part on the finite integer grid, by the symmetric cuts of
Lemma 10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Boxes

private theorem sum_levels_le {J : ℕ} (f : ℕ → ℝ≥0∞) :
    (∑ j : Fin (2*J+1), f (pieceLevel J j.val)) ≤ (∑' j, f j) + ∑' j, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (pieceLevel J j)),
    show 2*J+1 = J+(J+1) by omega, Finset.sum_range_add]
  apply add_le_add
  · have hL : (∑ j ∈ Finset.range J, f (pieceLevel J j)) =
        ∑ j ∈ Finset.range J, f (j+1) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hh := Finset.mem_range.mp hj
      congr 1
      unfold pieceLevel
      omega
    rw [hL]
    calc
      _ ≤ (∑ j ∈ Finset.range J, f (j+1)) + f 0 := le_self_add
      _ = ∑ j ∈ Finset.range (J+1), f j := (Finset.sum_range_succ' f J).symm
      _ ≤ _ := ENNReal.sum_le_tsum _
  · have hh : ∀ j, pieceLevel J (J+j) = j := by intro j; simp [pieceLevel]
    simp_rw [hh]
    exact ENNReal.sum_le_tsum _

private theorem shrink_scale {t s m δ D A A' : ℝ} (ht : 0 < t) (hs : 0 < s) (hm : 0 ≤ m)
    (hδ : 0 < δ) (hD : 1 ≤ D) (hA : 0 < A) (hA' : 0 ≤ A')
    (hlen : s ≤ t / (2 : ℝ)^m) (hsize : A' ≤ D * (s/t)^δ * A) :
    A' ≤ D * (2 : ℝ)^(-(δ*m)) * A ∧ Real.sqrt (s*A') ≤ D * Real.sqrt (t*A) := by
  have he : s/t ≤ (2 : ℝ)^(-m) := by
    rw [Real.rpow_neg (by norm_num)]
    exact (div_le_iff₀ ht).2 (by simpa only [div_eq_mul_inv, mul_comm] using hlen)
  have he₁ := Real.rpow_le_rpow (by positivity : 0 ≤ s/t) he hδ.le
  rw [← Real.rpow_mul (by norm_num), show -m*δ = -(δ*m) by ring] at he₁
  have hsmall := hsize.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he₁ (zero_le_one.trans hD)) hA.le)
  have hpow : (2 : ℝ)^(-(δ*m)) ≤ 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [mul_nonneg hδ.le hm])
  have hsize' : A' ≤ D*A := hsmall.trans (by gcongr; exact (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hD)).trans_eq (mul_one D))
  have hs' : s ≤ t := hlen.trans (div_le_self ht.le (Real.one_le_rpow (by norm_num) hm))
  exact ⟨hsmall, calc
    Real.sqrt (s*A') ≤ Real.sqrt (D*(t*A)) := by
      apply Real.sqrt_le_sqrt
      exact (mul_le_mul hs' hsize' hA' ht.le).trans_eq (by ring)
    _ = Real.sqrt D * Real.sqrt (t*A) := by rw [Real.sqrt_mul (zero_le_one.trans hD)]
    _ ≤ D * Real.sqrt (t*A) := by
      gcongr
      calc
        Real.sqrt D ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt (by
          have hh := mul_nonneg (zero_le_one.trans hD) (sub_nonneg.mpr hD)
          nlinarith only [hh])
        _ = D := Real.sqrt_sq (zero_le_one.trans hD)⟩

private theorem lower_dom (η : Mollifier) {l : ℝ≥0∞} {Ωl : Type} [MeasurableSpace Ωl]
    {Pl : Measure Ωl} {ξl : NoiseSpace l → Ωl → ℝ} {d v t R γ : ℝ}
    {J n : ℕ} (ht : 16 ≤ t) (hR : 0 < R) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hnR : (n : ℝ) ≤ R)
    (r : Fin (2*J+2) → ℝ) (hr : ∀ j : Fin (2*J+1), r j.castSucc + 2 ≤ r j.succ)
    (hr₀ : r 0 = 0) (hr₁ : r (Fin.last (2*J+1)) = t)
    (hcut : ∀ i, r i = cutTime t J i.val)
    (hdt' : ∀ j : Fin (2*J+1), r j.succ - r j.castSucc ≤ t)
    (hjoin : ∀ i : (Fin 2 → Fin n) × (Fin 2 → Fin n),
      ∀ᵐ ω ∂Pl, ∀ xs : Fin (2*J) → Plane,
        let x := integerPoint n i.1
        let y := integerPoint n i.2
        let F := twoEndedHeight η d v ξl 0 t x y ω
        (∑ j : Fin (2*J+1), twoEndedHeight η d v ξl (r j.castSucc) (r j.succ)
            (cutPositions x y xs j.castSucc) (cutPositions x y xs j.succ) ω) +
          Real.log (bridgeCutDensity r x y xs) - (2*J : ℕ) / 6 +
          (F - Real.log (cutMass η d v ξl r x y ω).toReal) ≤ F) :
    let Δ (j : Fin (2*J+1)) := r j.succ - r j.castSucc
    let m := γ*t
    let S (ω : Ωl) := ∑' j, (levelPieces R J n j).sup fun u =>
      ENNReal.ofReal (max (γ * Δ u.1 - twoEndedHeight η d v ξl (r u.1.castSucc) (r u.1.succ) u.2.1 u.2.2 ω) 0)
    let ι := (Fin 2 → Fin n) × (Fin 2 → Fin n)
    let F (i : ι) := twoEndedHeight η d v ξl 0 t (integerPoint n i.1) (integerPoint n i.2)
    let Err (i : ι) (ω : Ωl) := |F i ω -
      Real.log (cutMass η d v ξl r (integerPoint n i.1) (integerPoint n i.2) ω).toReal|
    let V (ω : Ωl) := ⨆ i, Err i ω
    let cost := 96 * R^2 / t + ((2*J : ℕ) + 1 : ℝ) * Real.log (2*Real.pi*t) + (2*J : ℕ)/6
    let U (ω : Ωl) := ⨆ i : ι, max (m - F i ω) 0
    ∀ᵐ ω ∂Pl, ENNReal.ofReal (U ω) ≤
      S ω + S ω + (ENNReal.ofReal cost + ENNReal.ofReal (V ω)) := by
  intro Δ m S ι F Err V cost U
  classical
  have ht₀ : 0 < t := by linarith
  have hN : Nonempty ι := ⟨(fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩), fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩⟩
  have hcost : 0 ≤ cost := by
    dsimp [cost]
    have hl' : 0 ≤ Real.log (2*Real.pi*t) := Real.log_nonneg (by
      have hp' := mul_nonneg Real.pi_pos.le (show 0 ≤ t-16 by linarith)
      nlinarith only [Real.pi_gt_three, hp'])
    positivity
  have hdt (j : Fin (2*J+1)) : 2 ≤ cutTime t J (j.val+1) - cutTime t J j.val := by
    have hh := hr j
    rw [hcut j.castSucc, hcut j.succ] at hh
    change cutTime t J j.val + 2 ≤ cutTime t J (j.val+1) at hh
    linarith only [hh]
  have haej := ae_all_iff.2 hjoin
  filter_upwards [haej] with ω hω
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : ι => max (m - F i ω) 0)
  rw [← show max (m-F i ω) 0 = U ω from hi]
  let x := integerPoint n i.1
  let y := integerPoint n i.2
  let xs : Fin (2*J) → Plane := fun j => meshPosition R J x y (j.val+1)
  let H (j : Fin (2*J+1)) := twoEndedHeight η d v ξl (r j.castSucc) (r j.succ)
    (cutPositions x y xs j.castSucc) (cutPositions x y xs j.succ) ω
  let Z (j : Fin (2*J+1)) := max (γ * Δ j - H j) 0
  have hx (a : Fin 2) : 0 ≤ x a ∧ x a ≤ R :=
    ⟨Nat.cast_nonneg _, (by exact_mod_cast (i.1 a).isLt.le : ((i.1 a).val : ℝ) ≤ n).trans hnR⟩
  have hy (a : Fin 2) : 0 ≤ y a ∧ y a ≤ R :=
    ⟨Nat.cast_nonneg _, (by exact_mod_cast (i.2 a).isLt.le : ((i.2 a).val : ℝ) ≤ n).trans hnR⟩
  have henergy := mesh_energy ht₀ hR hJ x y hx hy hdt
  have hbridge := bridge_log_lower r hr hdt' (by rw [hr₀, hr₁]; linarith) x y xs
  have hsum : ∑ j, γ * Δ j = m := by
    rw [← Finset.mul_sum, sum_durations r, hr₀, hr₁, sub_zero]
  have hj := hω i xs
  change (∑ j, H j) + Real.log (bridgeCutDensity r x y xs) - _ +
    (F i ω - Real.log (cutMass η d v ξl r x y ω).toReal) ≤ F i ω at hj
  have hz : (∑ j, (γ * Δ j - H j)) ≤ ∑ j, Z j :=
    Finset.sum_le_sum fun j _ => le_max_left ..
  rw [Finset.sum_sub_distrib, hsum] at hz
  have hVle : Err i ω ≤ V ω := le_ciSup (Finite.bddAbove_range (fun i => Err i ω)) i
  have hV₀ : 0 ≤ V ω := (abs_nonneg _).trans hVle
  have hpos : 0 ≤ (∑ j, Z j) + cost + V ω :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right ..) hcost) hV₀
  have hlower : m-F i ω ≤ (∑ j, Z j) + cost + V ω := by
    have hneg : -(Err i ω) ≤ F i ω - Real.log (cutMass η d v ξl r x y ω).toReal := neg_abs_le _
    have henergy' : (∑ j : Fin (2*J+1), ‖cutPositions x y xs j.succ - cutPositions x y xs j.castSucc‖^2 /
        (2 * (r j.succ - r j.castSucc))) ≤ 96*R^2/t := by
      simp only [hcut]
      exact henergy
    dsimp only [cost]
    linarith only [hj, hbridge, henergy', hz, hneg, hVle]
  refine (ENNReal.ofReal_le_ofReal (max_le hlower hpos)).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right ..) hcost) hV₀,
    ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => le_max_right ..) hcost,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right ..), add_assoc]
  refine add_le_add ?_ le_rfl
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_levels_le (J := J) _)
  let u := (j, cutPositions x y xs j.castSucc, cutPositions x y xs j.succ)
  have hu : u ∈ levelPieces R J n (pieceLevel J j.val) := by
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Finset.mem_product.mpr ?_⟩
    dsimp only [u]
    rw [meshPosition_eq_cutPositions R hJ x y, meshPosition_eq_cutPositions R hJ x y]
    exact piece_mem_levelPoints hR hJ i.1 i.2 (fun a => (hx a).2) (fun a => (hy a).2)
      (by have := j.isLt; omega)
  exact Finset.le_sup (f := fun u => ENNReal.ofReal (max (γ * Δ u.1 -
    twoEndedHeight η d v ξl (r u.1.castSucc) (r u.1.succ) u.2.1 u.2.2 ω) 0)) hu

/-- Uniform lower bound on the enlarged grid, for durations at least sixteen. -/
public theorem lower_grid_norm (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ E : ℝ, 0 < E ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ t : ℝ, 16 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ growthRadius η d v P ξ t + 4 →
      eLpNorm (fun ω => ⨆ i : (Fin 2 → Fin n) × (Fin 2 → Fin n),
        max (velocity η d v P ξ * t - twoEndedHeight η d v ξl 0 t
            (integerPoint n i.1) (integerPoint n i.2) ω) 0)
          (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (E * twoEndedGrowthSize η d v P ξ t) := by
  obtain ⟨δ, D, hδ, hD, hscales⟩ := scale_bounds η Cw hw₁
  obtain ⟨K₀, hK₀, hpoint⟩ := point_norm η Cw hw₁
  obtain ⟨C, hC, hjoin⟩ := join_error_norm η Cw hw₁
  let α := max 4 δ⁻¹
  have hα4 : 4 ≤ α := le_max_left ..
  have hα : 1 ≤ α := by linarith
  have hδα : α⁻¹ ≤ δ := (inv_le_comm₀ (by linarith) hδ).2 (le_max_right ..)
  refine ⟨K₀ * D, one_le_mul_of_one_le_of_one_le hK₀ hD, fun p hp => ?_⟩
  let q := p + α^2
  have hq : 1 ≤ q := by dsimp [q]; linarith only [hp, sq_nonneg α]
  obtain ⟨Dq, hDq, hpointq⟩ := hpoint q hq
  let B := 1 + Dq * D + 2 * (20 + (16*(D+4))^2)^2
  have hB : 1 ≤ B := by dsimp [B]; linarith only [show 0 ≤ Dq*D by positivity, sq_nonneg (20+(16*(D+4))^2)]
  obtain ⟨Cch, hchain⟩ := chaining α B p hα hB hp
  let Kp := 2*p*(2 : ℝ)^(1/p)
  have hKp : 0 ≤ Kp := by dsimp [Kp]; positivity
  obtain ⟨Clog, hClog, hlogs⟩ := log_costs (D+4) C Kp (by linarith) hC hKp
  refine ⟨2 * max 1 Cch + 2400 + Clog * D, by positivity, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw t ht hperiod n hn hnR
  classical
  let A := twoEndedGrowthSize η d v P ξ t
  let ρ := growthRadius η d v P ξ t
  let R := ρ + 4
  let m := velocity η d v P ξ * t
  let e := ENNReal.ofReal p
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have ht₂ : 2 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hρ : 1 ≤ ρ := by
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul ht₂ hA (by norm_num : (0 : ℝ) ≤ 1) ht₀.le
    nlinarith only [hh]
  have hR : 0 < R := by dsimp [R]; linarith
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hw.d_le_one).trans
    (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ l from (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl))
  have hscale := hscales Ω P ξ hξ d v hw t ht₂
  have hnt : (n : ℝ) ≤ (D+4)*t := by
    change (n : ℝ) ≤ ρ + 4 at hnR
    nlinarith only [hnR, hscale.2.1, ht]
  obtain ⟨J, hJ, hdepth, hdepth'⟩ := exists_depth ht
  have hnJ : (n : ℝ) ≤ 16*(D+4)*(2 : ℝ)^J := by
    rw [pow_succ] at hdepth'
    calc
      _ ≤ (D+4)*t := hnt
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hdepth'.le (show 0 ≤ D+4 by linarith)
        linarith only [h]
  let r : Fin (2*J+2) → ℝ := fun i => cutTime t J i.val
  have hr₀ : r 0 = 0 := cutTime_zero t J
  have hr₁ : r (Fin.last (2*J+1)) = t := cutTime_last t J hJ
  let Δ (j : Fin (2*J+1)) := r j.succ - r j.castSucc
  have hdt (j : Fin (2*J+1)) : 2 ≤ Δ j := cut_spacing hJ hdepth (by have := j.isLt; omega)
  have hr (j : Fin (2*J+1)) : r j.castSucc + 2 ≤ r j.succ := by
    have hh := hdt j
    dsimp [Δ] at hh
    linarith only [hh]
  have hdur (j : Fin (2*J+1)) : Δ j ≤ t / (2 : ℝ)^pieceLevel J j.val :=
    (duration_bounds ht₀.le hJ (by have := j.isLt; omega)).2
  have hdt' (j : Fin (2*J+1)) : Δ j ≤ t :=
    (hdur j).trans (div_le_self ht₀.le (one_le_pow₀ (by norm_num)))
  let X (j : ℕ) (u : Fin (2*J+1) × Plane × Plane) (ω : Ωl) :=
    ENNReal.ofReal (max (velocity η d v P ξ * Δ u.1 -
      twoEndedHeight η d v ξl (r u.1.castSucc) (r u.1.succ) u.2.1 u.2.2 ω) 0)
  let S (ω : Ωl) := ∑' j, (levelPieces R J n j).sup fun u => X j u ω
  have hXm (j : ℕ) (u : Fin (2*J+1) × Plane × Plane) : Measurable (X j u) := by
    have h := (Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ωl Pl ξl hξl.toIsWhiteNoise
      _ _ (hr u.1)).2.1 u.2.1 u.2.2
    exact ((measurable_const.sub h).max measurable_const).ennreal_ofReal
  have hSn : eLpNorm S e Pl ≤ ENNReal.ofReal (max 1 Cch * A) := by
    apply (hchain A hA₀ Ωl Pl _ (levelPieces R J n) X (fun j u _ => (hXm j u).aemeasurable) ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hA₀.le))
    · intro j
      refine (levelPieces_bound (m := j) hnJ).trans ?_
      rw [← Real.rpow_natCast (2 : ℝ) (4*j), Nat.cast_mul, Nat.cast_ofNat]
      apply mul_le_mul (by dsimp [B]; linarith only [show 0 ≤ Dq*D by positivity])
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr))
        (by positivity) (zero_le_one.trans hB)
    · intro j u hu
      have he : pieceLevel J u.1.val = j := (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2
      have hΔ : 0 < Δ u.1 := by linarith only [hdt u.1]
      have hA' : 1 ≤ twoEndedGrowthSize η d v P ξ (Δ u.1) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have hd' := hdur u.1
      rw [he, ← Real.rpow_natCast] at hd'
      have hs := shrink_scale ht₀ hΔ (Nat.cast_nonneg j) hδ hD hA₀ (zero_le_one.trans hA') hd'
        (hscale.2.2.2 _ (hdt u.1) (hdt' u.1))
      have hper : K₀ * growthRadius η d v P ξ (Δ u.1) ≤ l.toReal := by
        refine (mul_le_mul_of_nonneg_left hs.2 (zero_le_one.trans hK₀)).trans ?_
        exact (mul_assoc _ _ _).symm.le.trans hperiod
      have ht' : r u.1.castSucc + Δ u.1 = r u.1.succ := by dsimp [Δ]; ring
      have hq' := hpointq l hl hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw (r u.1.castSucc) (Δ u.1)
        (hdt u.1) hper u.2.1 u.2.2
      rw [ht'] at hq'
      let F := fun ω => twoEndedHeight η d v ξl (r u.1.castSucc) (r u.1.succ) u.2.1 u.2.2 ω
      let g := fun ω => max (velocity η d v P ξ * Δ u.1 - F ω) 0
      have hg : Measurable g := (measurable_const.sub ((Foundations.twoEndedConvex η d v l hw.d_pos
        hw.v_pos.le hdl Ωl Pl ξl hξl.toIsWhiteNoise _ _ (hr u.1)).2.1 u.2.1 u.2.2)).max measurable_const
      change eLpNorm (ENNReal.ofReal ∘ g) _ _ ≤ _
      rw [eLpNorm_ofReal g (ae_of_all _ fun _ => le_max_right ..)]
      have hmono : eLpNorm g (ENNReal.ofReal q) Pl ≤
          eLpNorm (fun ω => F ω - velocity η d v P ξ * Δ u.1) (ENNReal.ofReal q) Pl := by
        apply eLpNorm_mono hg.aestronglyMeasurable
        intro ω
        rw [Real.norm_of_nonneg (le_max_right ..), Real.norm_eq_abs, abs_sub_comm]
        exact max_le (le_abs_self _) (abs_nonneg _)
      refine (hmono.trans hq').trans (ENNReal.ofReal_le_ofReal ?_)
      have hdecay : (2 : ℝ)^(-(δ*(j : ℝ))) ≤ (2 : ℝ)^(-((j : ℝ)/α)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [div_eq_mul_inv]
        linarith only [mul_le_mul_of_nonneg_right hδα (Nat.cast_nonneg j)]
      calc
        _ ≤ Dq * (D * (2 : ℝ)^(-(δ*(j : ℝ))) * A) := mul_le_mul_of_nonneg_left hs.1 hDq.le
        _ ≤ _ := by
          rw [show Dq * (D * (2 : ℝ)^(-(δ*(j : ℝ))) * A) =
            (Dq*D) * (2 : ℝ)^(-(δ*(j : ℝ))) * A by ring]
          gcongr
          dsimp [B]
          linarith only [sq_nonneg (20+(16*(D+4))^2)]
  let ι := (Fin 2 → Fin n) × (Fin 2 → Fin n)
  have hcard : Fintype.card ι = n^4 := by
    simp [ι, Fintype.card_prod]
    ring
  have hnn : 0 < n^4 := pow_pos (Nat.zero_lt_of_lt hn) _
  let a' : Fin (n^4) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let ends (i : ι) := (integerPoint n i.1, integerPoint n i.2)
  let F (i : ι) := twoEndedHeight η d v ξl 0 t (ends i).1 (ends i).2
  let Err (i : ι) (ω : Ωl) := |F i ω - Real.log (cutMass η d v ξl r (ends i).1 (ends i).2 ω).toReal|
  let V (ω : Ωl) := ⨆ i, Err i ω
  have hV : eLpNorm V e Pl ≤ ENNReal.ofReal ((Kp + Real.log ((n : ℝ)^4*C*(2*J : ℕ))) * (2*J : ℕ)) := by
    have hh := hjoin d v hw l hl hdl Ωl Pl ξl hξl (2*J) (by omega) r hr
      (n^4) hnn (ends ∘ a') p hp
    simp only [hr₀, hr₁, Function.comp_apply, Nat.cast_pow] at hh
    have he (ω : Ωl) : (⨆ i : Fin (n^4), Err (a' i) ω) = V ω :=
      a'.surjective.iSup_comp (fun i => Err i ω)
    simpa only [Kp, F, Err, e, he] using hh
  let cost := 96 * R^2 / t + ((2*J : ℕ) + 1 : ℝ) * Real.log (2*Real.pi*t) + (2*J : ℕ)/6
  have hcost : 0 ≤ cost := by
    dsimp [cost]
    have hl' : 0 ≤ Real.log (2*Real.pi*t) := Real.log_nonneg (by
      have hp' := mul_nonneg Real.pi_pos.le (show 0 ≤ t-16 by linarith)
      nlinarith only [Real.pi_gt_three, hp'])
    positivity
  let U (ω : Ωl) := ⨆ i : ι, max (m - F i ω) 0
  have hU : Measurable U := Measurable.iSup fun i =>
    (measurable_const.sub ((Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ωl Pl ξl hξl.toIsWhiteNoise
      0 t (by linarith)).2.1 (ends i).1 (ends i).2)).max measurable_const
  have hnonempty : Nonempty ι := ⟨(fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩), fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩⟩
  have hUn : ∀ ω, 0 ≤ U ω := fun ω => (le_max_right ..).trans
    (le_ciSup (Finite.bddAbove_range (fun i : ι => max (m - F i ω) 0)) hnonempty.some)
  have haej := ae_all_iff.2 (fun i : ι =>
    (cutsJoins_partIdentity η d v l hw.d_pos hw.v_pos hdl Ωl Pl ξl hξl (2*J) (by omega) r hr (ends i).1 (ends i).2).2.2.2)
  have hdom : ∀ᵐ ω ∂Pl, ENNReal.ofReal (U ω) ≤
      S ω + S ω + (ENNReal.ofReal cost + ENNReal.ofReal (V ω)) := by
    apply lower_dom η ht hR hJ hn hnR r hr hr₀ hr₁ (fun _ => rfl) hdt'
    intro i
    filter_upwards [haej] with ω hω xs
    simpa only [hr₀, hr₁] using hω i xs
  have he₁ : (1 : ℝ≥0∞) ≤ e := by simpa only [e, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have he₀ : e ≠ 0 := (zero_lt_one.trans_le he₁).ne'
  have hv₀ (ω : Ωl) : 0 ≤ V ω :=
    (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun i => Err i ω)) hnonempty.some)
  change eLpNorm U e Pl ≤ _
  rw [← eLpNorm_ofReal U (ae_of_all _ hUn)]
  have hedom := eLpNorm_mono_enorm_ae (p := e) (g := fun ω =>
    S ω + S ω + (ENNReal.ofReal cost + ENNReal.ofReal (V ω)))
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    (by simpa only [enorm_eq_self] using hdom)
  refine hedom.trans ((eLpNorm_add_le he₁).trans ?_)
  have hcn : eLpNorm (fun _ : Ωl => ENNReal.ofReal cost) e Pl = ENNReal.ofReal cost := by
    rw [eLpNorm_const _ he₀ (IsProbabilityMeasure.ne_zero Pl)]
    simp
  have hnormc := (eLpNorm_add_le (f := fun _ : Ωl => ENNReal.ofReal cost)
    (g := ENNReal.ofReal ∘ V) (μ := Pl) he₁)
  rw [hcn, eLpNorm_ofReal V (ae_of_all _ hv₀)] at hnormc
  have hcomb := add_le_add ((eLpNorm_add_le (f := S) (g := S) (μ := Pl) he₁).trans (add_le_add hSn hSn))
    (hnormc.trans (add_le_add le_rfl hV))
  refine hcomb.trans ?_
  have hbound := hlogs ht hn hJ hnt hdepth
  have henergy : 96 * R^2 / t ≤ 2400 * A := by
    have hρ' : ρ ^ 2 = t * A := Real.sq_sqrt (mul_nonneg ht₀.le hA₀.le)
    have hR' : R ≤ 5*ρ := by dsimp [R]; linarith only [hρ]
    apply (div_le_iff₀ ht₀).2
    have hh := pow_le_pow_left₀ hR.le hR' 2
    nlinarith only [hh, hρ']
  simp_rw [← ENNReal.ofReal_add (by positivity : 0 ≤ max 1 Cch * A) (by positivity : 0 ≤ max 1 Cch * A)]
  have herror : 0 ≤ (Kp + Real.log ((n : ℝ)^4*C*(2*J : ℕ))) * (2*J : ℕ) := by
    apply mul_nonneg (add_nonneg hKp (Real.log_nonneg _)) (Nat.cast_nonneg _)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ (2*J : ℕ) := by exact_mod_cast (show 1 ≤ 2*J by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') hC) hk'
  rw [← ENNReal.ofReal_add hcost herror,
    ← ENNReal.ofReal_add (by positivity) (add_nonneg hcost herror)]
  apply ENNReal.ofReal_le_ofReal
  have htime := mul_le_mul_of_nonneg_left hscale.1 hClog.le
  dsimp only [cost, m] at *
  linarith only [henergy, hbound, htime]

end KPZ.Boxes
