module

public import SigmaModel.Statements.Spin.Chart
import SigmaModel.Proofs.Spin.ChartTail.Geometry
import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# SpinChartTail

Paper 1, L3327–L3337 and L5198–L5210. A centered Gaussian coordinate tail
controls both the chart radius and the internal bonds of the window.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace SigmaModel

private theorem centered_coordinate_tail {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (K t : ℝ) (hP : P.PosSemidef) (hK : 0 < K)
    (ht : 0 ≤ t) (hdiag : ∀ i, P i i ≤ K) :
    Bg.gaussianCoords m P {z | ∃ i, t ≤ |z i - m i|} ≤
      ENNReal.ofReal ((Fintype.card I : ℝ) * 2 * Real.exp (-(t ^ 2) / (2 * K))) := by
  let E : Set (I → ℝ) := {z | ∃ i, t ≤ |z i - m i|}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ i, {z : I → ℝ | t ≤ |z i - m i|} by ext z; simp [E]]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (by fun_prop)
  have hT : Measurable (fun z : I → ℝ => m + z) := measurable_const.add measurable_id
  change Bg.gaussianCoords m P E ≤ _
  rw [← Bg.Homotopy.gaussian_coords_translate m P, Measure.map_apply hT hE]
  rw [Bg.gaussianCoords, Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (hE.preimage hT)]
  rw [mul_comm (Fintype.card I : ℝ) 2]
  simpa [E, Pi.add_apply, add_sub_cancel_left] using
    (Bg.GaussianCoordinateTail.proof P K t hP hK ht hdiag)

private theorem bounded_tilt {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) (hW : Measurable W)
    (hb : ∀ z, |W z - W 0| ≤ 1) (E : Set (I → ℝ)) (hE : MeasurableSet E) :
    spinChartLaw P m W E ≤ ENNReal.ofReal (Real.exp 2) * Bg.gaussianCoords m P E := by
  let ν := Bg.gaussianCoords m P
  let ρ (z : I → ℝ) := Real.exp (-W z)
  let l := Real.exp (-W 0 - 1)
  let u := Real.exp (-W 0 + 1)
  have hl (z) : l ≤ ρ z := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb z)).2])
  have hu (z) : ρ z ≤ u := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb z)).1])
  have hi : Integrable ρ ν :=
    (integrable_const u).mono' hW.neg.exp.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hu z)
  have hZ : l ≤ ∫ z, ρ z ∂ν := by simpa using integral_mono (integrable_const l) hi hl
  have hd (z) : ρ z / (∫ y, ρ y ∂ν) ≤ Real.exp 2 := by
    refine (div_le_iff₀ ((Real.exp_pos _).trans_le hZ)).2 ?_
    calc
      ρ z ≤ u := hu z
      _ = Real.exp 2 * l := by
        dsimp [u, l]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)
  rw [spinChartLaw, tilted_apply' _ _ hE]
  change (∫⁻ z in E, ENNReal.ofReal (ρ z / ∫ y, ρ y ∂ν) ∂ν) ≤ _
  exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hd z)).trans_eq
    (by rw [lintegral_const, Measure.restrict_apply_univ])

private theorem chart_scales (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b →
      1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      1 ≤ σ ∧ M ≤ σ ∧ σ ≤ 4 * Real.log b ∧ 0 ≤ spinNoise b ∧
        spinNoise b * σ ^ 20 ≤ 1 / 4 := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 : ℕ) (1 / 2) (by norm_num)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      x ^ (20 : ℕ) * Real.exp (-(1 / 2) * x) < (1 / 4) / (4 : ℝ) ^ 20 := by
    simpa only [Real.rpow_natCast] using
      hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 4) / 4 ^ 20 by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  let a := max 1 (max T (2 * M))
  have ha : 1 ≤ a := le_max_left _ _
  have haT : T ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have haM : 2 * M ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hb₀ : 1 < Real.exp a := Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨Real.exp a, hb₀, fun b σ hb hlow hupp => ?_⟩
  have hbpos : 0 < b := (zero_lt_one.trans hb₀).trans_le hb
  have hlog : a ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hb
  have hlog₁ : 1 ≤ Real.log b := ha.trans hlog
  have hg : spinNoise b = Real.exp (-(1 / 2) * Real.log b) := by
    rw [spinNoise, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hbpos, ← Real.exp_neg]
    congr 1
    ring
  have hσ : σ ≤ 4 * Real.log b := by linarith
  refine ⟨by linarith, by linarith [haM.trans hlog], hσ, by rw [hg]; positivity, ?_⟩
  rw [hg]
  calc
    _ ≤ Real.exp (-(1 / 2) * Real.log b) * (4 * Real.log b) ^ 20 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hσ _) (Real.exp_nonneg _)
    _ = (Real.log b ^ 20 * Real.exp (-(1 / 2) * Real.log b)) * 4 ^ 20 := by
      rw [mul_pow]
      ring
    _ ≤ 1 / 4 := by
      exact (le_div_iff₀ (by positivity)).mp (hT _ (haT.trans hlog)).le

private theorem coordinate_norm_le {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hz : ∀ j, |z j| ≤ r) :
    ‖(WithLp.toLp 2 z : Amb n)‖ ≤ (n : ℝ) * r := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) hr)]
  apply Real.sqrt_le_sqrt
  calc
    ∑ j, ‖z j‖ ^ 2 ≤ ∑ _ : Fin n, r ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) (hz j) _
    _ = (n : ℝ) * r ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hn' (by norm_num)) (sq_nonneg _)
    _ = ((n : ℝ) * r) ^ 2 := by ring

private theorem absorb_volume (c σ : ℝ) (hc : 0 < c) :
    σ ^ 20 * Real.exp (-(2 * c) * σ ^ 4) ≤
      (120 / c ^ 5) * Real.exp (-c * σ ^ 4) := by
  have hh := Real.pow_div_factorial_le_exp (c * σ ^ 4)
    (mul_nonneg hc.le (by positivity)) 5
  have hp : σ ^ 20 ≤ (120 / c ^ 5) * Real.exp (c * σ ^ 4) := by
    norm_num [mul_pow, ← pow_mul] at hh
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc 5)]
    have hm := (div_le_iff₀ (show (0 : ℝ) < 120 by norm_num)).1 hh
    linarith only [hm]
  rw [show -(2 * c) * σ ^ 4 = c * σ ^ 4 * (-1) + -c * σ ^ 4 by ring, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ (120 / c ^ 5 * Real.exp (c * σ ^ 4)) * Real.exp (c * σ ^ 4 * (-1)) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ = 120 / c ^ 5 := by
      rw [mul_assoc, ← Real.exp_add, show c * σ ^ 4 + c * σ ^ 4 * (-1) = 0 by ring,
        Real.exp_zero, mul_one]

private theorem window_good {X : Type} {S : Finset Lattice} {n : ℕ} (hn : 1 ≤ n)
    (ι : S → X) (e : Sph n) (b σ K : ℝ) (hσ : 1 ≤ σ) (hK : 0 < K)
    (hsize : 2 * (n : ℝ) * K ≤ σ) (hlog : σ ≤ 4 * Real.log b)
    (hg : 0 ≤ spinNoise b) (hscale : spinNoise b * σ ^ 20 ≤ 1 / 4)
    (m z : X × Fin n → ℝ)
    (hm : ∀ x j, |m (x, j)| ≤ K * σ ^ 12)
    (hb : ∀ d ∈ spinBonds S,
      ‖(WithLp.toLp 2 fun j => m (ι d.2, j) - m (ι d.1, j) : Amb n)‖ ≤
        Real.log b ^ 2 / 3)
    (hz : ∀ i, |z i - m i| ≤ σ ^ 2 / (192 * (n : ℝ))) :
    (∀ x, ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖ ≤ σ ^ 18) ∧
      spinGood b 1 (fun y => spinChartReadAmbient e (spinNoise b) σ z (ι y)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let V (v : X × Fin n → ℝ) (x : X) : Amb n := WithLp.toLp 2 fun j => v (x, j)
  let u := z - m
  have hδ (x : X) : ‖V u x‖ ≤ σ ^ 2 / 192 := by
    refine (coordinate_norm_le hn _ (by positivity) (fun j => hz (x, j))).trans_eq ?_
    field_simp
  have hmean (x : X) : ‖V m x‖ ≤ σ ^ 18 / 2 := by
    refine (coordinate_norm_le hn _ (by positivity) (hm x)).trans ?_
    calc
      (n : ℝ) * (K * σ ^ 12) = ((2 * (n : ℝ) * K) * σ ^ 12) / 2 := by ring
      _ ≤ (σ * σ ^ 12) / 2 := by gcongr
      _ = σ ^ 13 / 2 := by ring
      _ ≤ σ ^ 18 / 2 := div_le_div_of_nonneg_right
        (pow_le_pow_right₀ hσ (by norm_num)) (by norm_num)
  have hsplit (x : X) : V z x = V m x + V u x := by
    dsimp only [V]
    rw [← WithLp.toLp_add]
    congr 1
    funext j
    change z (x, j) = m (x, j) + (z (x, j) - m (x, j))
    ring
  have hR (x : X) : ‖V z x‖ ≤ σ ^ 18 := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (hmean x) (hδ x)).trans ?_)
    have hp : σ ^ 2 ≤ σ ^ 18 := pow_le_pow_right₀ hσ (by norm_num)
    linarith [sq_nonneg σ]
  refine ⟨hR, ?_⟩
  intro d hd
  have hbd : ‖V m (ι d.2) - V m (ι d.1)‖ ≤ Real.log b ^ 2 / 3 := by
    dsimp only [V]
    rw [← WithLp.toLp_sub]
    exact hb d hd
  have hdiff : ‖V z (ι d.2) - V z (ι d.1)‖ ≤ Real.log b ^ 2 / 2 := by
    rw [hsplit, hsplit, add_sub_add_comm]
    have hfluct := (norm_sub_le (V u (ι d.2)) (V u (ι d.1))).trans
      (add_le_add (hδ _) (hδ _))
    refine (norm_add_le _ _).trans ((add_le_add hbd hfluct).trans ?_)
    have hsquare : σ ^ 2 ≤ (4 * Real.log b) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog _
    nlinarith only [hsquare]
  calc
    _ ≤ 2 * (spinNoise b * ‖V z (ι d.2) - V z (ι d.1)‖) :=
      SpinChartTail.read_chord e _ _ hg hσ hscale z (ι d.2) (ι d.1) (hR _) (hR _)
    _ ≤ 2 * (spinNoise b * (Real.log b ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hg) (by norm_num)
    _ = _ := by ring

private theorem bad_measurable {X : Type} [Fintype X] {S : Finset Lattice} {n : ℕ}
    (ι : S → X) (e : Sph n) (b σ : ℝ) (hσ : 0 < σ) (hg : 0 ≤ spinNoise b)
    (hscale : spinNoise b * σ ^ 20 ≤ 1 / 4) :
    MeasurableSet {z : X × Fin n → ℝ |
      (∃ x : X, ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖ > σ ^ 18) ∨
      ¬ spinGood b 1 (fun y => spinChartReadAmbient e (spinNoise b) σ z (ι y))} := by
  let E (x : X) := {z : X × Fin n → ℝ | σ ^ 18 < ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖}
  let G (d : S × S) := {z : X × Fin n → ℝ |
    ‖(spinChartReadAmbient e (spinNoise b) σ z (ι d.2) : Amb n) -
      spinChartReadAmbient e (spinNoise b) σ z (ι d.1)‖ ≤ 1 * spinNoise b * Real.log b ^ 2}
  have hE (x : X) : MeasurableSet (E x) := by
    have hc : Continuous (fun z : X × Fin n → ℝ =>
        (WithLp.toLp 2 fun j => z (x, j) : Amb n)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply (x, j))
    exact measurableSet_lt measurable_const hc.norm.measurable
  have hG (d : S × S) : MeasurableSet (G d) :=
    measurableSet_le ((SpinChartTail.continuous_read e _ σ hg hσ hscale (ι d.2)).sub
      (SpinChartTail.continuous_read e _ σ hg hσ hscale (ι d.1))).norm.measurable measurable_const
  rw [show {z : X × Fin n → ℝ |
      (∃ x : X, ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖ > σ ^ 18) ∨
      ¬ spinGood b 1 (fun y => spinChartReadAmbient e (spinNoise b) σ z (ι y))} =
      (⋃ x, E x) ∪ (⋂ d : S × S, ⋂ (_ : d ∈ spinBonds S), G d)ᶜ by
        ext z
        simp [E, G, spinGood]]
  exact (MeasurableSet.iUnion hE).union
    (MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ => hG d).compl

theorem SpinChartTail.proof : SpinChartTail.Stmt := by
  intro n hn _ K _ hK
  have hn₁ : 1 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let d := 192 * (n : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let c := (2 * (d ^ 2 * (2 * K)))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let C₀ := (K * n * 2) * (120 / c ^ 5)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let C := Real.exp 2 * C₀
  obtain ⟨b₀, hb₀, hscales⟩ := chart_scales (2 * n * K)
  refine ⟨C, c, b₀, mul_pos (Real.exp_pos _) hC₀, hc, hb₀, ?_⟩
  intro b σ hb hlow hupp o S X _ _ ι e P m W hcard hP hm hbond hW hWbound bad
  obtain ⟨hσ, hsize, hlog, hg, hscale⟩ := hscales b σ hb hlow hupp
  have hmeas : MeasurableSet bad := bad_measurable ι e b σ (by linarith) hg hscale
  let t := σ ^ 2 / d
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) hd.le
  let E : Set (X × Fin n → ℝ) := {z | ∃ i, t ≤ |z i - m i|}
  have hsub : bad ⊆ E := by
    intro z hz
    by_contra he
    have hcoord (i : X × Fin n) : |z i - m i| ≤ t :=
      (lt_of_not_ge fun hi => he ⟨i, hi⟩).le
    have hw := window_good hn₁ ι e b σ K hσ hK hsize hlog hg hscale
      m z (fun x j => (hm x j).2) hbond hcoord
    change (∃ x : X, σ ^ 18 < ‖(WithLp.toLp 2 fun j => z (x, j) : Amb n)‖) ∨
      ¬ spinGood b 1 (fun y => spinChartReadAmbient e (spinNoise b) σ z (ι y)) at hz
    rcases hz with ⟨x, hx⟩ | hz
    · exact (not_lt_of_ge (hw.1 x)) hx
    · exact hz hw.2
  have hcard' : (Fintype.card (X × Fin n) : ℝ) ≤ K * σ ^ 20 * n := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg n)
  have hexp : -(t ^ 2) / (2 * K) = -(2 * c) * σ ^ 4 := by
    dsimp only [t, c]
    field_simp [hd.ne', hK.ne']
  have htail : Bg.gaussianCoords m P bad ≤ ENNReal.ofReal (C₀ * Real.exp (-c * σ ^ 4)) := calc
    _ ≤ Bg.gaussianCoords m P E := measure_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card (X × Fin n) : ℝ) * 2 * Real.exp (-(2 * c) * σ ^ 4)) := by
      rw [← hexp]
      exact centered_coordinate_tail P m K t hP.posSemidef hK ht (fun i => (hm i.1 i.2).1)
    _ ≤ ENNReal.ofReal ((K * σ ^ 20 * n) * 2 * Real.exp (-(2 * c) * σ ^ 4)) :=
      ENNReal.ofReal_le_ofReal (by gcongr)
    _ = ENNReal.ofReal ((K * n * 2) * (σ ^ 20 * Real.exp (-(2 * c) * σ ^ 4))) := by
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (by simpa only [C₀, mul_assoc] using
        mul_le_mul_of_nonneg_left (absorb_volume c σ hc) (show 0 ≤ K * n * 2 by positivity))
  refine ⟨hmeas, htail.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · dsimp only [C]
    have h₂ : 1 ≤ Real.exp 2 := (Real.one_lt_exp_iff.mpr (by norm_num)).le
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC₀.le h₂) (Real.exp_nonneg _)
  · calc
      _ ≤ ENNReal.ofReal (Real.exp 2) * Bg.gaussianCoords m P bad :=
        bounded_tilt P m W hW hWbound bad hmeas
      _ ≤ ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (C₀ * Real.exp (-c * σ ^ 4)) :=
        mul_le_mul' le_rfl htail
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc]

end SigmaModel
