module

public import KPZ.Statements.Sec09b.Local
public import KPZ.Statements.Sec09b.Tilt
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Sec09b.Local.Slice
import KPZ.Proofs.Sec09b.Local.Energy
import KPZ.Proofs.Sec09b.Local.Averages
import KPZ.Proofs.Sec09b.Local.Confinement
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! Lemma 9.22. Uniform choices of the grid
parameters and the final averaged slab-effect estimate. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open IntervalLocal

private theorem fixed_trial_parameter {B C c M : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : 0 < c) (hM : 2 ≤ M) (hlarge : 4 * (16 * B + 4 * C) / c ≤ M ^ 2) :
    Real.exp (-(B * (2 * M + 4) ^ 2)) / 2 ≤
      Real.exp (-(B * (2 * M + 4) ^ 2)) - 2 * (C * Real.exp (-(c * (M ^ 2 / 2) ^ 2))) := by
  have hMsq : 1 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 2)]
  have hs : (2 * M + 4) ^ 2 ≤ 16 * M ^ 2 := by
    have hh := sq_le_sq' (show -(4 * M) ≤ 2 * M + 4 by linarith only [hM])
      (show 2 * M + 4 ≤ 4 * M by linarith only [hM])
    nlinarith only [hh]
  have hnum := (div_le_iff₀ hc).1 hlarge
  have hnum' := mul_le_mul_of_nonneg_right hnum (show 0 ≤ M ^ 2 by positivity)
  have he : B * (2 * M + 4) ^ 2 + 4 * C ≤ c * (M ^ 2 / 2) ^ 2 := by
    nlinarith only [hnum', mul_le_mul_of_nonneg_left hs hB,
      mul_le_mul_of_nonneg_left hMsq (show 0 ≤ 4 * C by positivity)]
  have h := mul_le_mul_of_nonneg_right
    (show 4 * C ≤ Real.exp (4 * C) by linarith only [Real.add_one_le_exp (4 * C)])
    (Real.exp_pos (-(c * (M ^ 2 / 2) ^ 2))).le
  rw [← Real.exp_add] at h
  have h' := h.trans (Real.exp_le_exp.mpr
    (show 4 * C + -(c * (M ^ 2 / 2) ^ 2) ≤ -(B * (2 * M + 4) ^ 2) by linarith only [he]))
  linarith only [h']

private theorem sum_estimate {n : ℕ} {e v w : ℕ → ℝ} {C₄ D C₂ u A : ℝ}
    (hu : 0 < u) (hA : 0 < A)
    (he : ∀ j ∈ Finset.range n, e j ≤
      2 * C₂ ^ 2 + 8 * (1 + 4 * v j / (u * A) ^ 2 + 4 * (u * A) ^ 2 * w j))
    (hv : ∑ j ∈ Finset.range n, v j ≤ n * (C₄ * A ^ 4))
    (hw : ∑ j ∈ Finset.range n, w j ≤ n * (D / u ^ 4)) :
    ∑ j ∈ Finset.range n, e j ≤
      n * (2 * C₂ ^ 2 + 8 + 32 * (C₄ + D) / u ^ 2 * A ^ 2) := by
  let S := Finset.range n
  have ht (j : ℕ) : 2 * C₂ ^ 2 + 8 * (1 + 4 * v j / (u * A) ^ 2 + 4 * (u * A) ^ 2 * w j) =
      (2 * C₂ ^ 2 + 8) + (32 / (u * A) ^ 2) * v j + (32 * (u * A) ^ 2) * w j := by ring
  calc
    _ ≤ ∑ j ∈ S, ((2 * C₂ ^ 2 + 8) + (32 / (u * A) ^ 2) * v j + (32 * (u * A) ^ 2) * w j) :=
      Finset.sum_le_sum fun j hj => (he j hj).trans_eq (ht j)
    _ = n * (2 * C₂ ^ 2 + 8) + (32 / (u * A) ^ 2) * (∑ j ∈ S, v j) +
        (32 * (u * A) ^ 2) * (∑ j ∈ S, w j) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [S, Finset.card_range]
    _ ≤ n * (2 * C₂ ^ 2 + 8) + (32 / (u * A) ^ 2) * (n * (C₄ * A ^ 4)) +
        (32 * (u * A) ^ 2) * (n * (D / u ^ 4)) :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hv (by positivity)) _)
        (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = _ := by field_simp; ring

/-- Lemma 9.22 from the tilt, high-value, and lower-growth estimates. -/
public theorem intervalEffectLocal_of (h1 : IntervalTilt.Stmt) (h2 : MeanAndHighValues.Stmt)
    (h3 : SizeGrows.Stmt) : IntervalEffectLocal.Stmt := by
  classical
  intro η C₀ hC₀ ε hε
  obtain ⟨Ctail, ctail, hctail, Cp, htilt⟩ := h1 η C₀ hC₀
  obtain ⟨B, T₀, hB, hhigh⟩ := h2 η C₀ hC₀
  obtain ⟨δ, c₀, _, hδ, _, hc₀, _, hgrow⟩ := h3 η C₀ hC₀
  obtain ⟨Cpath, cpath, hCpath, hcpath, hpaths⟩ := sampledPathTails
  let C := max Ctail 0
  let C₁ := max (Cp 1) 0
  let C₂ := max (Cp 2) 0
  let C₄ := max (Cp 4) 0
  let D := 2 * (5 * C₁ + 3 + 3 * C / ctail + C)
  let A₀ := 2 * C₂ ^ 2 + 8
  have hC : 0 ≤ C := le_max_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hC₄ : 0 ≤ C₄ := le_max_right _ _
  have hD : 0 ≤ D := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt
    (max 2 (max (4 * (16 * B + 4 * Cpath) / cpath) (64 * (C₄ + D) / ε)))
  let u : ℝ := m
  have hu₂ : 2 ≤ u := (le_max_left _ _).trans hm.le
  have hu : 0 < u := by linarith
  let M := u ^ 4
  have hMu : u ≤ M := by
    calc
      u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hM : 2 ≤ M := hu₂.trans hMu
  have htrialLarge : 4 * (16 * B + 4 * Cpath) / cpath ≤ M ^ 2 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm.le).trans
      (hMu.trans (by nlinarith only [hM, sq_nonneg (M - 2)]))
  have hεsmall : 32 * (C₄ + D) / u ^ 2 ≤ ε / 2 := by
    have h := (((le_max_right _ _).trans (le_max_right _ _)).trans hm.le :
      64 * (C₄ + D) / ε ≤ u)
    have hh := (div_le_iff₀ hε).1 h
    apply (div_le_iff₀ (by positivity)).2
    have hu' : u ≤ u ^ 2 := by nlinarith only [hu₂, sq_nonneg (u - 2)]
    nlinarith only [hh, mul_le_mul_of_nonneg_right hu' hε.le]
  let κ := Real.exp (-(B * (2 * M + 4) ^ 2)) / 2
  have hκ : 0 < κ := by positivity
  have htrialNum := fixed_trial_parameter hB.le hCpath.le hcpath hM htrialLarge
  let N := ⌈6 * M ^ 2⌉
  have hN : 6 * M ^ 2 ≤ (N : ℝ) := Int.le_ceil _
  let N₀ : ℕ := (Finset.Icc (-N) N).card ^ 2
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * M ^ 2 + 1) (8 * N₀ / κ ^ 2))
  have hKr : 2 * M ^ 2 + 1 ≤ (K : ℝ) := (le_max_left _ _).trans hK.le
  have hK₀ : 0 < K := by exact_mod_cast (show 0 < (K : ℝ) by nlinarith only [hKr, sq_nonneg M])
  have hKc : (N₀ : ℝ) / K ≤ κ ^ 2 / 8 := by
    have h := (div_le_iff₀ (show 0 < κ ^ 2 by positivity)).1
      ((le_max_right (2 * M ^ 2 + 1) (8 * N₀ / κ ^ 2)).trans hK.le)
    apply (div_le_iff₀ (by exact_mod_cast hK₀)).2
    linarith only [h]
  let L₀ := max 1 (max (1 / κ) (Real.sqrt (2 * A₀ / ε)))
  have htend : Tendsto (fun s : ℝ => c₀ * (s / 2) ^ δ) atTop atTop :=
    ((tendsto_rpow_atTop hδ).comp (tendsto_id.atTop_div_const (by norm_num))).const_mul_atTop hc₀
  obtain ⟨S, hS⟩ := (eventually_atTop.1 (htend.eventually_ge_atTop L₀))
  refine ⟨K, max 4 (max T₀ S), ?_⟩
  intro Ω mΩ P _ ξ hξ d v hwin s hs n hn
  dsimp only
  let A := twoEndedGrowthSize η d v P ξ s
  let r := growthRadius η d v P ξ s
  let γ := velocity η d v P ξ * s
  let t : ℝ := n * s
  let F := twoEndedHeight η d v ξ 0 t 0 0
  let V (j : ℕ) := intervalTilt η d v ξ (velocity η d v P ξ) t (j * s) ((j + 1) * s)
  let Q (j : ℕ) := sampledLaw η d v P ξ (endsRemovedSet t (j * s) ((j + 1) * s))
    0 t (Kernel.const Ω (Measure.dirac (0, 0)))
  let High (j : ℕ) : ℝ≥0∞ := Q j {q | γ + (M / 3) * A <
    twoEndedHeight η d v ξ (j * s) ((j + 1) * s) (q.2 (j * s)) (q.2 ((j + 1) * s)) q.1}
  let Move (j : ℕ) : ℝ≥0∞ := Q j {q | ∃ z ∈ Icc (j * s) ((j + 1) * s),
    M ^ 2 * r < ‖q.2 z - q.2 (j * s)‖}
  have hs₄ : 4 ≤ s := (le_max_left _ _).trans hs
  have hsT : T₀ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hsS : S ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs₂ : 2 ≤ s := by linarith
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hA₂ : 1 ≤ twoEndedGrowthSize η d v P ξ 2 := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hbase := (hgrow Ω P ξ hξ d v hwin 2 s le_rfl hs₂).1
  have hA₀ : L₀ ≤ A :=
    (hS s hsS).trans (((le_div_iff₀ (zero_lt_one.trans_le hA₂)).1 hbase).trans'
      (le_mul_of_one_le_right (by positivity : 0 ≤ c₀ * (s / 2) ^ δ) hA₂))
  have hκA : 2 / κ ≤ Real.exp (2 * A) := by
    have h := ((le_max_left (1 / κ) _).trans (le_max_right 1 _)).trans hA₀
    rw [show 2 / κ = 2 * (1 / κ) by ring]
    linarith only [Real.add_one_le_exp (2 * A), h]
  have hAenergy : A₀ ≤ ε / 2 * A ^ 2 := by
    have hh := ((le_max_right (1 / κ) (Real.sqrt (2 * A₀ / ε))).trans (le_max_right 1 _)).trans hA₀
    have hsq := sq_le_sq' (by linarith only [Real.sqrt_nonneg (2 * A₀ / ε), hA]) hh
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * A₀ / ε)] at hsq
    have hb := (div_le_iff₀ hε).1 (show 2 * A₀ / ε ≤ A ^ 2 from hsq)
    nlinarith only [hb]
  obtain ⟨hmom, htail⟩ := htilt Ω P ξ hξ d v hwin s hs₄ n hn
  obtain ⟨_, hV₁, hv₁⟩ := hmom 1 le_rfl
  obtain ⟨hrem, hV₂, _⟩ := hmom 2 (by norm_num)
  obtain ⟨_, hV₄, hv₄⟩ := hmom 4 (by norm_num)
  have hVint (j : ℕ) (hj : j < n) : Integrable (V j) P :=
    (hV₁ j hj).integrable (by simp)
  have hVL2 (j : ℕ) (hj : j < n) : MemLp (V j) 2 P := by simpa only [ENNReal.ofReal_ofNat] using hV₂ j hj
  have hVL4 (j : ℕ) (hj : j < n) : MemLp (V j) 4 P := by simpa only [ENNReal.ofReal_ofNat] using hV₄ j hj
  have hFs : MemLp F 2 P := by
    have hnt : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have htt : 0 + 2 ≤ t := by
      have hh := mul_le_mul_of_nonneg_right hnt (show 0 ≤ s by linarith)
      dsimp only [t]
      linarith only [hh, hs₂]
    exact Foundations.twoEndedIntegrable η d v ⊤ hwin.d_pos hwin.v_pos.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 t htt 0 0 2 (by simp)
  have htrial (j : ℕ) (o x y : Plane) (hx : ‖x - o‖ ≤ r) (hy : ‖y - x‖ ≤ M ^ 2 * r) :
      κ ≤ P.real {ω | ENNReal.ofReal (Real.exp (γ + (2 * M + 2) * A)) <
        restrictedMass η d v ξ (Icc (j * s + 1) ((j + 1) * s - 1)) (j * s) ((j + 1) * s)
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o (2 * M ^ 2 * r)) ω} := by
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    have he : b - a = s := by dsimp only [a, b]; ring
    have hab : a + 2 ≤ b := by linarith only [he, hs₂]
    have hpath := (hpaths η d v ⊤ hwin.d_pos hwin.v_pos le_top Ω P ξ hξ a b hab x y).2
      (M ^ 2 / 2) (by positivity)
    have hHigh := (hhigh Ω P ξ hξ d v hwin s hs₂).2 hsT (2 * M + 3) (by linarith only [hM])
    have hTrial := disk_trial (a := a) (b := b) (γ := velocity η d v P ξ) (M := M)
      (B := B) (c := cpath) hξ hwin.d_pos hwin.v_pos hab hM hCpath.le
      (by rw [he]; exact hx) (by rw [he]; exact hy) (by simpa only [neg_mul] using hpath)
      (by rw [he]; simpa only [show 1 + (2 * M + 3) = 2 * M + 4 by ring] using hHigh)
    dsimp only at hTrial
    rw [he] at hTrial
    exact htrialNum.trans hTrial
  have hSlice (j : ℕ) (hj : j < n) := slice_approximation hξ hwin hs₄ hj hM hκ hK₀ hN hKr hKc
    (Bclip := u * A) (htrial j) hκA (hVint j hj)
  choose c g L T h using hSlice
  let c' (j : ℕ) := if hj : j < n then c j hj else fun _ _ => (0 : Plane)
  let g' (j : ℕ) := if hj : j < n then g j hj else fun _ => (0 : ℝ)
  let L' (j : ℕ) := if hj : j < n then L j hj else fun _ => (0 : ℝ≥0∞)
  let T' (j : ℕ) := if hj : j < n then T j hj else fun _ => (0 : ℝ≥0∞)
  let E (j : ℕ) := {ω | L' j ω / T' j ω < 1 / 2}
  let w (j : ℕ) := ∫ ω, |V j ω| ∂P
  let v₄ (j : ℕ) := ∫ ω, V j ω ^ 4 ∂P
  have hmNoise : Measurable (noiseConfig ξ) :=
    Measurable.of_eval fun z => hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)
  have hclip (j : ℕ) (hj : j < n) := clipped_integral_bound (γ := γ) (V := V j)
    (h j hj).2.2.1 (h j hj).2.2.2.1 ((h j hj).2.1.comp hmNoise)
    (show 0 < u * A by positivity) (hVL2 j hj) (hVL4 j hj)
    (h j hj).2.2.2.2.2.2.1
  refine ⟨c', g', fun j hj => ?_, ?_⟩
  · simp only [c', g', dite_eq_left hj]
    exact ⟨(h j hj).1, (h j hj).2.1, (h j hj).2.2.2.2.1,
      (h j hj).2.2.2.2.2.1, (hclip j hj).1⟩
  have hw j (_ : j ∈ Finset.range n) : 0 ≤ w j := integral_nonneg fun _ => abs_nonneg _
  have hwSum : ∑ j ∈ Finset.range n, w j ≤ n * (C₁ * A) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_max_left (Cp 1) 0) hAp.le) (Nat.cast_nonneg n)
    exact (by simpa only [Real.rpow_one] using hv₁ : _ ≤ n * (Cp 1 * A)).trans h
  have hvSum : ∑ j ∈ Finset.range n, v₄ j ≤ n * (C₄ * A ^ 4) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_max_left (Cp 4) 0) (by positivity : 0 ≤ A ^ 4)) (Nat.cast_nonneg n)
    have he (x : ℝ) : |x| ^ (4 : ℝ) = x ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
      ring
    exact (by simpa only [he, Real.rpow_ofNat] using hv₄ :
      _ ≤ n * (Cp 4 * A ^ 4)).trans h
  have hHi : ∑ j ∈ Finset.range n, High j ≤
      ENNReal.ofReal (n * (C * Real.exp (-(ctail * (M / 3))))) :=
    (htail (M / 3) (by linarith only [hM])).1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Nat.cast_nonneg n)))
  have hMov : ∑ j ∈ Finset.range n, Move j ≤
      ENNReal.ofReal (n * (C * (1 + M ^ 2) ^ (-(1 / 2 : ℝ)))) :=
    (htail (M ^ 2) (by positivity)).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Nat.cast_nonneg n)))
  have hE j (hj : j ∈ Finset.range n) :
      P (E j) ≤ 2 * (ENNReal.ofReal (5 * w j / (M * A) + Real.exp (-(M * A) / 3)) + High j + Move j) := by
    have hj' := Finset.mem_range.1 hj
    simpa only [E, L', T', dite_eq_left hj'] using (h j hj').2.2.2.2.2.2.2
  have hEsum : ∑ j ∈ Finset.range n, P.real (E j) ≤ n * (D / u ^ 4) :=
    average_loss n hA (by positivity : 0 < M) hC hctail hw hwSum hHi hMov hE
  let e (j : ℕ) := ∫ ω, (slabEffect P ξ (j * s) ((j + 1) * s) F ω -
    slabEffect P ξ (j * s) ((j + 1) * s) (g' j ∘ noiseConfig ξ) ω) ^ 2 ∂P
  have henergy j (hj : j ∈ Finset.range n) :
      e j ≤ 2 * C₂ ^ 2 + 8 * (1 + 4 * v₄ j / (u * A) ^ 2 + 4 * (u * A) ^ 2 * P.real (E j)) := by
    have hj' := Finset.mem_range.1 hj
    have hc := hclip j hj'
    have hrem' : eLpNorm (slabEffect P ξ (j * s) ((j + 1) * s) F -
        slabEffect P ξ (j * s) ((j + 1) * s) (V j)) 2 P ≤ ENNReal.ofReal C₂ := by
      have h := hrem j hj'
      rw [ENNReal.ofReal_ofNat] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact (slab_center_bound hC₂ hFs (hVL2 j hj') (by simpa only [g', dite_eq_left hj'] using hc.1)
      hrem').trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (by simpa only [E, L', T', g', dite_eq_left hj'] using hc.2) (by norm_num)) _)
  change ∑ j ∈ Finset.range n, e j ≤ n * (ε * A ^ 2)
  refine (sum_estimate hu hAp henergy hvSum hEsum).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  have hh := mul_le_mul_of_nonneg_right hεsmall (sq_nonneg A)
  change A₀ + 32 * (C₄ + D) / u ^ 2 * A ^ 2 ≤ _
  linarith only [hh, hAenergy]

end KPZ
