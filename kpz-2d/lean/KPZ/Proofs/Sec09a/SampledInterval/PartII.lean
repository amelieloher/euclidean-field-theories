module

import KPZ.Proofs.Common.SquareIndex
public import KPZ.Proofs.Sec09a.SampledInterval.CutDefect
import KPZ.Proofs.Sec09a.SampledInterval.Average
import KPZ.Proofs.Foundations.Entropy.Lattice
import KPZ.Proofs.Foundations.Information.ChainRule
import KPZ.Proofs.Foundations.Information.Entropy
import KPZ.Proofs.Foundations.Information.Map
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Function.Floor

/-!
# A sampled interval, information bound

Lemma 9.5(ii), in the proof of Lemma 9.5. A growing noise slab bounds the join
of the crossing slab and the conditioning slab. The conditional information
then telescopes, with the entropy of the displacement controlling the cost
of passing between the two endpoints.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace KPZ

open SampledIntervalProof

private abbrev Lattice := Fin 2 → ℤ

private theorem sq_floor_sub_le (x y : ℝ) :
    (((⌊y⌋ : ℤ) - ⌊x⌋ : ℤ) : ℝ) ^ 2 ≤ 2 + 2 * (y - x) ^ 2 := by
  push_cast
  let e := ((⌊y⌋ : ℤ) : ℝ) - y - (((⌊x⌋ : ℤ) : ℝ) - x)
  have he : |e| ≤ 1 := abs_le.2 ⟨by linarith [Int.floor_le x, Int.lt_floor_add_one y],
    by linarith [Int.floor_le y, Int.lt_floor_add_one x]⟩
  have he2 : e ^ 2 ≤ 1 := by
    have H := sq_le_sq' (abs_le.1 he).1 (abs_le.1 he).2
    simpa only [one_pow] using H
  have H := sq_nonneg (e - (y - x))
  rw [show ((⌊y⌋ : ℤ) : ℝ) - ((⌊x⌋ : ℤ) : ℝ) = e + (y - x) by dsimp only [e]; ring]
  nlinarith only [H, he2]

private theorem index_displacement_bound (i : ℕ) (x y : Plane) :
    (∑ j, ((squareIndex (i : ℤ) y j - squareIndex (i : ℤ) x j : ℤ) : ℝ) ^ 2) ≤
      4 + 2 * ((4 : ℝ) ^ i)⁻¹ * ‖y - x‖ ^ 2 := by
  let scale := (2 : ℝ) ^ (-(i : ℤ))
  have hs : scale ^ 2 = ((4 : ℝ) ^ i)⁻¹ := by
    dsimp only [scale]
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    _ ≤ ∑ j : Fin 2, (2 + 2 * (scale * y j - scale * x j) ^ 2) :=
      Finset.sum_le_sum fun j _ => sq_floor_sub_le _ _
    _ = _ := by
      simp only [← mul_sub, mul_pow, hs, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
      ring

private theorem displacement_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {x y : α → Plane} (hx : Measurable x) (hy : Measurable y)
    (hxi : Integrable (fun p => ‖x p‖ ^ 2) μ) (hyi : Integrable (fun p => ‖y p‖ ^ 2) μ) :
    Integrable (fun p => ‖y p - x p‖ ^ 2) μ := by
  refine ((hyi.const_mul 2).add (hxi.const_mul 2)).mono'
    ((hy.sub hx).norm.pow_const 2).aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y p - x p‖), Pi.add_apply]
  have H := norm_sub_le (y p) (x p)
  have H' := mul_le_mul H H (norm_nonneg _) (by positivity : 0 ≤ ‖y p‖ + ‖x p‖)
  nlinarith only [H', sq_nonneg (‖y p‖ - ‖x p‖)]

private theorem entropy_displacement {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {x y : α → Plane} (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun p => ‖y p - x p‖ ^ 2) μ) (i : ℕ) {C : ℝ}
    (hC : ∀ (Z : α → Lattice), Measurable Z →
      Integrable (fun ω => ∑ j, ((Z ω j : ℝ)) ^ 2) μ →
      discreteEntropy μ Z ≤ ENNReal.ofReal (C + Real.log
        (1 + ∫ ω, (∑ j, ((Z ω j : ℝ)) ^ 2) ∂μ))) :
    discreteEntropy μ (fun p => squareIndex (i : ℤ) (y p) - squareIndex (i : ℤ) (x p)) ≤
      ENNReal.ofReal (C + Real.log (5 + 2 * ((4 : ℝ) ^ i)⁻¹ * (∫ p, ‖y p - x p‖ ^ 2 ∂μ))) := by
  let Z (p : α) := squareIndex (i : ℤ) (y p) - squareIndex (i : ℤ) (x p)
  have hZ : Measurable Z :=
    ((KPZ.measurable_dyadic_squareIndex i).comp hy).sub
      ((KPZ.measurable_dyadic_squareIndex i).comp hx)
  let f (p : α) := ∑ j, ((Z p j : ℝ)) ^ 2
  have hfn (p : α) : 0 ≤ f p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfm : Measurable f := Finset.measurable_sum _ fun j _ =>
    ((Measurable.of_discrete : Measurable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply j).comp hZ)).pow_const 2
  have hU : Integrable (fun p => 4 + 2 * ((4 : ℝ) ^ i)⁻¹ * ‖y p - x p‖ ^ 2) μ :=
    (integrable_const 4).add (hi.const_mul _)
  have hb (p : α) : f p ≤ 4 + 2 * ((4 : ℝ) ^ i)⁻¹ * ‖y p - x p‖ ^ 2 :=
    index_displacement_bound i (x p) (y p)
  have hf : Integrable f μ := hU.mono_nonneg hfm.aestronglyMeasurable (Eventually.of_forall hfn)
    (Eventually.of_forall hb)
  refine (hC Z hZ hf).trans (ENNReal.ofReal_le_ofReal (add_le_add_right
    (Real.log_le_log (by linarith [integral_nonneg (show 0 ≤ f from hfn) (μ := μ)]) ?_) C))
  have H := integral_mono hf hU hb
  rw [integral_add (integrable_const _) (show Integrable (fun p =>
    2 * ((4 : ℝ) ^ i)⁻¹ * ‖y p - x p‖ ^ 2) μ from hi.const_mul _), integral_const,
    integral_const_mul] at H
  simp only [probReal_univ, one_smul] at H
  linarith only [H]

private theorem info_map {α β γ : Type} [mα : MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {X : α → β} (hX : Measurable X) (g : β → γ)
    {A G : MeasurableSpace α} (hA : A ≤ mα) (hG : G ≤ mα) :
    condMutualInfo μ (fun p => g (X p)) A G ≤ condMutualInfo μ X A G :=
  @condMutualInfoMapLe α mα μ _ β Unit γ _ _ _ _ _ _ _ _ _ X (fun _ => ())
    (fun z => g z.1) hX A G hA hG measurable_const

private theorem crossing_info_step {α : Type} [mα : MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {U V D : α → Lattice} (hU : Measurable U) (hV : Measurable V)
    (hD : Measurable D) {R : Lattice → Lattice → Lattice} (hR : ∀ x, R (V x) (D x) = U x)
    {G G' A : MeasurableSpace α} (hG' : G' ≤ mα) (hG : G ≤ G') (hA : A ≤ G') :
    condMutualInfo μ (fun p => (U p, V p)) A G + condMutualInfo μ U G ⊥ ≤
      condMutualInfo μ V G' ⊥ + discreteEntropy μ D := by
  let W (p : α) := (U p, V p)
  have hG₀ := hG.trans hG'
  have hA₀ := hA.trans hG'
  have hmono : condMutualInfo μ W (G ⊔ A) ⊥ ≤ condMutualInfo μ W G' ⊥ := by
    have H := condMutualInfo_sup_eq_add (μ := μ) (hU.prodMk hV)
      (sup_le hG₀ hA₀) hG' (bot_le : ⊥ ≤ mα)
    rw [sup_eq_right.mpr (sup_le hG hA)] at H
    exact le_self_add.trans_eq H.symm
  have hl := info_map (mα := mα) (μ := μ) (hU.prodMk hV) Prod.fst hG₀ (bot_le : ⊥ ≤ mα)
  have hr := info_map (mα := mα) (μ := μ) (hV.prodMk hD) (fun z => (R z.1 z.2, z.1)) hG'
    (bot_le : ⊥ ≤ mα)
  simp only [hR] at hr
  have hchain := (@condMutualInfoChainRule α mα μ _ Lattice Lattice _ _ _ _ _ _ V D hV hD G' G' ⊥
    hG' hG' bot_le).2
  have hent := @condMutualInfoLeEntropy α mα μ _ Lattice _ _ _ D hD G' (⊥ ⊔ MeasurableSpace.comap V inferInstance)
    hG' (sup_le bot_le hV.comap_le)
  calc
    _ ≤ condMutualInfo μ W A G + condMutualInfo μ W G ⊥ := add_le_add_right hl _
    _ = condMutualInfo μ W (G ⊔ A) ⊥ := by
      rw [condMutualInfo_sup_eq_add (hU.prodMk hV) hG₀ hA₀ (bot_le : ⊥ ≤ mα), sup_bot_eq,
        add_comm]
    _ ≤ condMutualInfo μ W G' ⊥ := hmono
    _ ≤ _ := hr.trans (hchain.trans_le (add_le_add_right hent _))

private theorem path_noise_mono {α : Type}
    {ξ : NoiseSpace ⊤ → α → ℝ} {S T : Set (ℝ × Plane)} (h : S ⊆ T) :
    pathNoiseSigma ξ S ≤ pathNoiseSigma ξ T :=
  MeasurableSpace.comap_mono (Foundations.Regional.noiseSigma_mono h)

private theorem average_information {a n s : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (I : ℕ → ℝ≥0∞) (J M : ℕ → ℝ) {B C scale e : ℝ} (hscale : 0 ≤ scale) (he₁ : |e| ≤ 1)
    (hJ : ∀ k ∈ Finset.Ico a (a + n + s), 0 ≤ J k ∧ J k ≤ B)
    (hM : ∀ k ∈ Finset.Ico a (a + n), 0 ≤ M k)
    (he : ∀ k ∈ Finset.Ico a (a + n), I k ≠ ⊤)
    (hstep : ∀ k ∈ Finset.Ico a (a + n), (I k).toReal ≤
      e * (J (k + s) - J k) + (C + Real.log (1 + scale * M k))) :
    (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), I k ≤
      ENNReal.ofReal ((s : ℝ) / n * B + C + Real.log (1 + scale * runAverage a n M)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ k ∈ Finset.Ico a (a + n), e * (J (k + s) - J k) ≤ (s : ℝ) * B := by
    rw [← Finset.mul_sum, sum_run_shift J a n s hs]
    have hbound (b : ℕ) (hb : b = a ∨ b = a + n) :
        0 ≤ ∑ k ∈ Finset.Ico b (b + s), J k ∧
          ∑ k ∈ Finset.Ico b (b + s), J k ≤ (s : ℝ) * B := by
      have hh (k : ℕ) (hk : k ∈ Finset.Ico b (b + s)) := hJ k (by
        rw [Finset.mem_Ico] at hk ⊢
        rcases hb with rfl | rfl <;> omega)
      refine ⟨Finset.sum_nonneg fun k hk => (hh k hk).1, ?_⟩
      rw [← sum_run_const b s B]
      exact Finset.sum_le_sum fun k hk => (hh k hk).2
    have h₁ := hbound a (Or.inl rfl)
    have h₂ := hbound (a + n) (Or.inr rfl)
    calc
      _ ≤ |e * ((∑ k ∈ Finset.Ico (a + n) (a + n + s), J k) -
          ∑ k ∈ Finset.Ico a (a + s), J k)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_right he₁ (abs_nonneg _)).trans
        rw [one_mul]
        exact abs_le.2 ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₂.2, h₁.1]⟩
  have hlog := runAverage_log_le a n hn (f := fun k => 1 + scale * M k)
    (fun k hk => by have := mul_nonneg hscale (hM k hk); linarith)
  have hlin : runAverage a n (fun k => 1 + scale * M k) = 1 + scale * runAverage a n M := by
    simp only [runAverage, Finset.sum_add_distrib, sum_run_const, ← Finset.mul_sum, mul_one]
    rw [mul_add, inv_mul_cancel₀ hnR]
    ring
  have H := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ n))
  simp only [Finset.sum_add_distrib, sum_run_const, mul_add, inv_mul_cancel_left₀ hnR] at H
  have H' := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ n))
  rw [hlin] at hlog
  have ht : ∑ k ∈ Finset.Ico a (a + n), I k ≠ ⊤ := ENNReal.sum_ne_top.2 he
  rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp [hn.ne']) ht)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum he]
  rw [div_eq_mul_inv, mul_right_comm (s : ℝ), mul_comm ((s : ℝ) * B)]
  rw [runAverage] at hlog
  linarith only [H, H', hlog]

private theorem real_info_step {I J J' E : ℝ≥0∞} {C : ℝ}
    (h : I + J ≤ J' + E) (hJ' : J' ≠ ⊤) (hE : E ≤ ENNReal.ofReal C) (hC : 0 ≤ C) :
    I ≠ ⊤ ∧ I.toReal ≤ J'.toReal - J.toReal + C := by
  have het := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have ht := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hJ', het⟩) h
  obtain ⟨hi, hj⟩ := ENNReal.add_ne_top.1 ht
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hJ', het⟩) h
  rw [ENNReal.toReal_add hi hj, ENNReal.toReal_add hJ' het] at H
  have He := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_ofReal hC] at He
  exact ⟨hi, by linarith only [H, He]⟩

public theorem sampledInterval_partII_of
    (h6 : SampledPathTails.Stmt) : SampledInterval.partII.Stmt := by
  obtain ⟨J, hJ, h6⟩ := sampled_position_moment h6
  obtain ⟨C₀, hEnt⟩ := entropyLatticeLe
  let L := max 5 (2 * J)
  let Cpos := max C₀ 0 + Real.log L
  let Cdisp := max C₀ 0 + Real.log 5
  have hL : 5 ≤ L := le_max_left _ _
  have hCpos : 0 ≤ Cpos := add_nonneg (le_max_right _ _) (Real.log_nonneg (by linarith))
  have hCdisp : 0 ≤ Cdisp := add_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num))
  intro η Cw _hCw
  refine ⟨Cpos + Cdisp + 16, by linarith, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hrun s _hs4 hs i hcond
  obtain ⟨hn, hsn, hcuts⟩ := cut_run_bounds hrun hs
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from hrun.1.trans' (by norm_num))
  let μ := heightSampledLaw η d v P ξ N
  have hfst : μ.map Prod.fst = P := heightSampledLaw_map_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN
  have hp : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun ν : Measure Ω => ν univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] using H⟩
  let scale := ((4 : ℝ) ^ i)⁻¹
  have hscale : 0 ≤ scale := by unfold scale; positivity
  let A := twoEndedGrowthSize η d v P ξ N
  have hA : 0 ≤ A := by unfold A twoEndedGrowthSize; positivity
  let B := Cpos + Real.log (2 + scale * N * A)
  have heval (k : ℕ) : Measurable fun p : Ω × Path => p.2 k :=
    (ContinuousMap.measurable_eval _).comp measurable_snd
  let U (k : ℕ) (p : Ω × Path) := squareIndex (i : ℤ) (p.2 k)
  have hU (k : ℕ) : Measurable (U k) := (KPZ.measurable_dyadic_squareIndex i).comp (heval k)
  let D (k : ℕ) (p : Ω × Path) := U (k + s) p - U k p
  let M (k : ℕ) := ∫ p : Ω × Path, ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2 ∂μ
  have hM (k : ℕ) : 0 ≤ M k := integral_nonneg fun p => sq_nonneg ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖
  have hrange (k : ℕ) (hk : k ∈ Finset.Ico a (a + n + s)) : k ≤ N := by
    have hlast : a + n - 1 ∈ Finset.Ico a (a + n) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hh := (hcuts _ hlast).2
    rw [Finset.mem_Ico] at hk
    omega
  have hpos (k : ℕ) (hk : k ≤ N) := h6 η P ξ hξ d v hw.d_pos hw.v_pos N hN k
    (show (k : ℝ) ∈ Icc 0 (N : ℝ) from ⟨by positivity, by exact_mod_cast hk⟩)
  have hi (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      Integrable (fun p : Ω × Path => ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2) μ := by
    have hh := (hcuts k hk).2
    exact displacement_integrable (heval k) (heval (k + s))
      (hpos k (by omega)).1 (hpos (k + s) (by omega)).1
  have hE (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      discreteEntropy μ (D k) ≤ ENNReal.ofReal (Cdisp + Real.log (1 + scale * M k)) := by
    refine (entropy_displacement (heval k) (heval (k + s)) (hi k hk) i (hEnt _ μ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    change C₀ + Real.log (5 + 2 * scale * M k) ≤ _
    have hq := mul_nonneg hscale (hM k)
    have H : Real.log (5 + 2 * scale * M k) ≤ Real.log (5 * (1 + scale * M k)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at H
    dsimp only [Cdisp]
    linarith only [H, le_max_left C₀ 0]
  have hEntU (k : ℕ) (hk : k ∈ Finset.Ico a (a + n + s)) :
      discreteEntropy μ (U k) ≤ ENNReal.ofReal B := by
    have hp := hpos k (hrange k hk)
    have H := entropy_displacement (measurable_const (a := (0 : Plane))) (heval k)
      (by simpa only [sub_zero] using hp.1) i (hEnt _ μ)
    have hz : squareIndex (i : ℤ) (0 : Plane) = 0 := by
      funext j
      simp only [squareIndex, PiLp.zero_apply, mul_zero, Int.floor_zero, Pi.zero_apply]
    simp only [hz, sub_zero] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    have H₁ : 2 * scale * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂μ) ≤ L * (scale * N * A) := calc
      _ ≤ 2 * scale * (J * ((N : ℝ) * A)) :=
        mul_le_mul_of_nonneg_left hp.2 (by positivity)
      _ = (2 * J) * (scale * N * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have H₂ := Real.log_le_log (show 0 < 5 + 2 * scale * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂μ) by
      have hh := integral_nonneg (fun p : Ω × Path => sq_nonneg ‖p.2 k‖) (μ := μ)
      positivity) (show 5 + 2 * scale * (∫ p : Ω × Path, ‖p.2 k‖ ^ 2 ∂μ) ≤
        L * (2 + scale * N * A) by linarith only [H₁, hL])
    rw [Real.log_mul (by linarith) (by positivity)] at H₂
    dsimp only [B, Cpos]
    linarith only [H₂, le_max_left C₀ 0]
  let slab (k : ℕ) := pathNoiseSigma ξ (timeSlab k ((k + s : ℕ) : ℝ))
  let G₁ (k : ℕ) := pathNoiseSigma ξ (timeSlab 0 k)
  let G₂ (k : ℕ) := pathNoiseSigma ξ (timeSlab k N)
  have hG (x y : ℝ) : pathNoiseSigma ξ (timeSlab x y) ≤ (inferInstance : MeasurableSpace (Ω × Path)) :=
    (MeasurableSpace.comap_mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)).trans
      measurable_fst.comap_le
  let I₁ (k : ℕ) := condMutualInfo μ (fun p => (U k p, U (k + s) p)) (slab k) (G₁ k)
  let I₂ (k : ℕ) := condMutualInfo μ (fun p => (U k p, U (k + s) p)) (slab k) (G₂ (k + s))
  let J₁ (k : ℕ) := condMutualInfo μ (U k) (G₁ k) ⊥
  let J₂ (k : ℕ) := condMutualInfo μ (U k) (G₂ k) ⊥
  have hB : 0 ≤ B := add_nonneg hCpos (Real.log_nonneg (by
    have H : 0 ≤ scale * N * A := by positivity
    linarith))
  have hJ' (G : ℕ → MeasurableSpace (Ω × Path)) (hG' : ∀ k, G k ≤ (inferInstance : MeasurableSpace (Ω × Path)))
      (k : ℕ) (hk : k ∈ Finset.Ico a (a + n + s)) :
      condMutualInfo μ (U k) (G k) ⊥ ≠ ⊤ ∧
        (condMutualInfo μ (U k) (G k) ⊥).toReal ≤ B := by
    have H := (condMutualInfoLeEntropy _ μ Lattice (U k) (hU k) (G k) ⊥ (hG' k) bot_le).trans
      (hEntU k hk)
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top H, by
      simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H⟩
  have hJ₁ := hJ' G₁ (fun k => hG 0 k)
  have hJ₂ := hJ' G₂ (fun k => hG k N)
  have hsteps (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      (I₁ k ≠ ⊤ ∧ (I₁ k).toReal ≤ (J₁ (k + s)).toReal - (J₁ k).toReal +
        (Cdisp + Real.log (1 + scale * M k))) ∧
      (I₂ k ≠ ⊤ ∧ (I₂ k).toReal ≤ (J₂ k).toReal - (J₂ (k + s)).toReal +
        (Cdisp + Real.log (1 + scale * M k))) := by
    have hk₁ : k ∈ Finset.Ico a (a + n + s) := by rw [Finset.mem_Ico] at hk ⊢; omega
    have hk₂ : k + s ∈ Finset.Ico a (a + n + s) := by rw [Finset.mem_Ico] at hk ⊢; omega
    have ht : (k : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k s
    have hsub {w x y z : ℝ} (h₁ : w ≤ x) (h₂ : y ≤ z) :
        timeSlab x y ⊆ timeSlab w z := by
      unfold timeSlab
      exact prod_mono (Icc_subset_Icc h₁ h₂) subset_rfl
    have hD : Measurable (D k) := (hU (k + s)).sub (hU k)
    have hE₀ : 0 ≤ Cdisp + Real.log (1 + scale * M k) :=
      add_nonneg hCdisp (Real.log_nonneg (by have := mul_nonneg hscale (hM k); linarith))
    constructor
    · have H : I₁ k + J₁ k ≤ J₁ (k + s) + discreteEntropy μ (D k) :=
        crossing_info_step (hU k) (hU (k + s)) hD
          (R := fun u e => u - e) (fun _ => sub_sub_cancel _ _)
          (hG 0 _) (path_noise_mono (hsub le_rfl ht)) (path_noise_mono (hsub (by positivity) le_rfl))
      exact real_info_step H (hJ₁ _ hk₂).1 (hE k hk) hE₀
    · have H := crossing_info_step (μ := μ) (hU (k + s)) (hU k) hD
        (R := fun u e => e + u) (fun _ => sub_add_cancel _ _)
        (hG k N) (path_noise_mono (hsub ht le_rfl)) (path_noise_mono (hsub le_rfl (show ((k + s : ℕ) : ℝ) ≤ N by
          exact_mod_cast hrange (k + s) hk₂)))
      have H' := info_map (μ := μ) ((hU (k + s)).prodMk (hU k)) Prod.swap
        (hG k ((k + s : ℕ) : ℝ)) (hG ((k + s : ℕ) : ℝ) N)
      exact real_info_step ((add_le_add_left H' (J₂ (k + s))).trans H)
        (hJ₂ _ hk₁).1 (hE k hk) hE₀
  have hratio : (s : ℝ) / n ≤ 1 := (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hsn)
  have hscale' : (s : ℝ) / n * Real.log (2 + scale * N * A) ≤ 16 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    exact hcond.trans (by exact_mod_cast hrun.2.1)
  have hconst : (s : ℝ) / n * B + Cdisp ≤ Cpos + Cdisp + 16 := by
    have H := mul_le_of_le_one_left hCpos hratio
    dsimp only [B]
    rw [mul_add]
    linarith only [H, hscale']
  have f₁ := average_information hn hsn I₁ (fun k => (J₁ k).toReal) M hscale
    (e := 1) (by norm_num)
    (fun k hk => ⟨ENNReal.toReal_nonneg, (hJ₁ k hk).2⟩) (fun k _ => hM k)
    (fun k hk => (hsteps k hk).1.1) (fun k hk => by simpa only [one_mul] using (hsteps k hk).1.2)
  have f₂ := average_information hn hsn I₂ (fun k => (J₂ k).toReal) M hscale
    (e := -1) (by norm_num)
    (fun k hk => ⟨ENNReal.toReal_nonneg, (hJ₂ k hk).2⟩) (fun k _ => hM k)
    (fun k hk => (hsteps k hk).2.1) (fun k hk => by
      simpa only [neg_one_mul, neg_sub] using (hsteps k hk).2.2)
  exact ⟨hi, f₁.trans (ENNReal.ofReal_le_ofReal (add_le_add_left hconst _)),
    f₂.trans (ENNReal.ofReal_le_ofReal (add_le_add_left hconst _))⟩

end KPZ
