module

public import SigmaModel.Proofs.Stable.Cumulants.LabelPolynomial
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RotorCoordinateCumulants

The coordinate cumulant bound at L6547–L6553. One real perturbation variable
per label suffices for coefficient extraction on a ball of dimension at most
twice the degree bound.
-/

public section

open Finset MeasureTheory
open scoped BigOperators NNReal

namespace SigmaModel

open RotorCumulantSources

noncomputable section

private def coordRadius (m : ℕ) : ℝ := 1 / (8 * ((2 * m : ℕ) + 1 : ℝ))

private theorem coordRadius_pos (m : ℕ) : 0 < coordRadius m := by
  unfold coordRadius
  positivity

private def axis (d : ℕ) : Amb (d + 1) := PiLp.single 2 0 (1 / 2 : ℝ)

private def variation {V : Type} [DecidableEq V] {d N : ℕ}
    (a : Fin N → V × Fin (d + 1)) (z : Fin N → ℝ) (x : V) : Amb (d + 1) :=
  ∑ i, if (a i).1 = x then PiLp.single 2 (a i).2 (z i) else 0

private def perturbed {V : Type} [DecidableEq V] {d N : ℕ}
    (a : Fin N → V × Fin (d + 1)) (z : Fin N → ℝ)
    (u : V × Fin (d + 1)) : ℝ :=
  (axis d + variation a z u.1) u.2

private theorem variation_small {V : Type} [DecidableEq V] {d N m : ℕ}
    (a : Fin N → V × Fin (d + 1)) (z : Fin N → ℝ) (hN : N ≤ 2 * m)
    (hz : z ∈ Metric.ball 0 (coordRadius m)) (x : V) :
    ‖variation a z x‖ ≤ 1 / 8 := by
  have hz' : ‖z‖ < coordRadius m := by simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold variation
  refine (norm_sum_le _ _).trans (sum_le_sum (g := fun _ => coordRadius m) ?_ |>.trans ?_)
  · intro i _
    split_ifs
    · rw [PiLp.norm_single]
      exact ((norm_le_pi_norm z i).trans hz'.le)
    · simpa only [norm_zero] using (coordRadius_pos m).le
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, coordRadius]
    have hcast : (N : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hN
    have hd : (0 : ℝ) < 8 * ((2 * m : ℕ) + 1 : ℝ) := by positivity
    rw [mul_one_div, div_le_iff₀ hd]
    linarith

private theorem perturbed_directions {V : Type} [DecidableEq V] {d N m : ℕ}
    (a : Fin N → V × Fin (d + 1)) (z : Fin N → ℝ) (hN : N ≤ 2 * m)
    (hz : z ∈ Metric.ball 0 (coordRadius m)) (S : Finset V) :
    RotorDirections S (perturbed a z) := by
  intro x _
  let p := variation a z x
  have hp : ‖p‖ ≤ 1 / 8 := variation_small a z hN hz x
  have h0 : 3 / 8 ≤ perturbed a z (x, 0) := by
    have h := neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le p 0).trans hp)
    change 3 / 8 ≤ (axis d + p) 0
    simp only [PiLp.add_apply, axis, PiLp.single_apply, ite_true]
    linarith
  have hn : ‖axis d + p‖ ≤ 5 / 8 := by
    have haxis : ‖axis d‖ = 1 / 2 := by simp [axis, PiLp.norm_single]
    have h := norm_add_le (axis d) p
    linarith
  have htail : (∑ i : Fin d, p i.succ ^ 2) ≤ (1 / 8 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at h
    linarith [sq_nonneg (p 0)]
  refine ⟨by linarith, ?_, ?_⟩
  · have h (i : Fin d) : perturbed a z (x, i.succ) = p i.succ := by
      simp [perturbed, p, axis, PiLp.add_apply, Fin.succ_ne_zero]
    simp_rw [h]
    exact htail.trans_lt (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide))
  · change (∑ i, (axis d + p) i ^ 2) < 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_lt (by norm_num)

private theorem coord_variation_eval {V : Type} [DecidableEq V] {d N : ℕ}
    (a : Fin N → V × Fin (d + 1)) (z : Fin N → ℝ) (x : V) (j : Fin (d + 1)) :
    variation a z x j = ∑ i, if (a i).1 = x ∧ (a i).2 = j then z i else 0 := by
  classical
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) => ℝ) j) (variation a z x) = _
  rw [variation, map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : (a i).1 = x
  · rw [ite_eq_left hx]
    change (PiLp.single 2 (a i).2 (z i) : Amb (d + 1)) j = _
    rw [PiLp.single_apply]
    by_cases hj : (a i).2 = j
    · subst j
      simp [hx]
    · simp [hx, hj, Ne.symm hj]
  · simp [hx]

private theorem shifted_source {V : Type} [DecidableEq V] {d N : ℕ}
    (a : Fin N → V × Fin (d + 1)) (z : Fin N → ℝ) (S : Finset V) (q : Config V (d + 1)) :
    rotorDirectionalSource S (perturbed a z) q =
      rotorDirectionalSource S (fun u => axis d u.2) q +
        ∑ i, if (a i).1 ∈ S then
          (z i : ℂ) * (phase (a i).2 * ((q (a i).1 : Amb (d + 1)) (a i).2 : ℂ))
        else 0 := by
  classical
  simp only [directionalSource_eq_sum, perturbed, PiLp.add_apply, Complex.ofReal_add,
    mul_add, add_mul, sum_add_distrib, coord_variation_eval, Complex.ofReal_sum, mul_sum, sum_mul]
  congr 1
  simp_rw [sum_comm (s := (univ : Finset (Fin (d + 1)))) (t := (univ : Finset (Fin N)))]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero, mul_ite, ite_mul, mul_zero, zero_mul]
  by_cases hi : (a i).1 ∈ S
  · rw [ite_eq_left hi, sum_eq_single_of_mem (a i).1 hi]
    · rw [sum_eq_single_of_mem (a i).2 (mem_univ _)]
      · simp
        ring
      · intro j _ hj
        simp [Ne.symm hj]
    · intro x _ hx
      exact sum_eq_zero fun j _ => by simp [Ne.symm hx]
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun x hx => sum_eq_zero fun j _ => ?_
    have hne : (a i).1 ≠ x := fun he => hi (he.symm ▸ hx)
    simp [hne]

private theorem norm_signed_cumulant
    (hlin : Bg.JointCumulantLinearCombination.Stmt.{0,0,0,0})
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} [Nonempty (Fin N)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Fin N → Ω → ℂ)
    (a : Fin N → Fin (d + 1)) (hF : ∀ j, ∀ p : ℝ≥0, MemLp (F j) p μ) :
    ‖Bg.jointCumulant μ (fun j x => phase (a j) * F j x)‖ = ‖Bg.jointCumulant μ F‖ := by
  have h := hlin μ (fun j (_ : Unit) => F j) (fun j _ => phase (a j))
    inferInstance (fun j _ => hF j)
  have he : Bg.jointCumulant μ (fun j x => phase (a j) * F j x) =
      (∏ j, phase (a j)) * Bg.jointCumulant μ F := by simpa using h
  rw [he, norm_mul, norm_prod]
  simp [norm_phase]

/-- Extract the labelled coordinate cumulants with a constant uniform in the dimension. -/
theorem RotorCoordinateCumulants.proof : RotorCoordinateCumulants.Stmt := by
  classical
  intro hlin hnorm m C _ hC hdir
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ N, 0 < L N ∧ ∀ p : MvPolynomial (Fin N) ℂ, ∀ B : ℝ,
      p.totalDegree ≤ 2 * m → 0 ≤ B →
        (∀ z ∈ Metric.ball (0 : Fin N → ℝ) (coordRadius m),
          ‖MvPolynomial.eval (fun j => (z j : ℂ)) p‖ ≤ B) →
        ∀ e, ‖p.coeff e‖ ≤ L N * B := by
    choose L hL using fun N => hnorm N (2 * m) (Metric.ball 0 (coordRadius m))
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self (coordRadius_pos m)⟩
    exact ⟨L, hL⟩
  let bigL := ∑ N ∈ range (2 * m + 1), L N
  have hbig (N : ℕ) (hN : N ≤ 2 * m) : L N ≤ bigL :=
    single_le_sum (fun j _ => (hL j).1.le) (mem_range.mpr (by omega))
  have hbigpos : 0 < bigL := (hL 0).1.trans_le (hbig 0 (Nat.zero_le _))
  refine ⟨bigL * C, mul_pos hbigpos hC, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ d =>
    intro V _ _ g hg A B hab ha hb k l hk hkm hl hlm a b
    let N := k + l
    have hN : N ≤ 2 * m := by dsimp [N]; omega
    let _ : Nonempty (Fin N) := ⟨⟨0, by dsimp [N]; omega⟩⟩
    let _ := g.isProbabilityMeasure_law (Nat.succ_pos d)
    let _ : CompactSpace (Sph (d + 1)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let sites : Fin N → V × Fin (d + 1) :=
      Fin.addCases (fun i => ((a i).1.val, (a i).2)) (fun i => ((b i).1.val, (b i).2))
    let side : Fin N → Bool := Fin.addCases (fun _ : Fin k => true) (fun _ : Fin l => false)
    let base (j : Fin N) := rotorDirectionalSource (if side j then A else B) (fun u => axis d u.2)
    let F (j : Fin N) (q : Config V (d + 1)) : ℂ :=
      ((q (sites j).1 : Amb (d + 1)) (sites j).2 : ℂ)
    let Y (j : Fin N) (q : Config V (d + 1)) := phase (sites j).2 * F j q
    let T := ∑ x ∈ A, ∑ y ∈ B, g.correlation (d + 1) x y
    let D := C / ((d + 1 : ℕ) : ℝ) * T
    have hFA (i : Fin N) : (sites i).1 ∈ A ↔ side i = true := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [sites, side]
      · have hnA : (b j).1.val ∉ A :=
          fun h => disjoint_left.mp hab h (b j).1.property
        simp [sites, side, hnA]
    have hFB (i : Fin N) : (sites i).1 ∈ B ↔ side i = false := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hnB : (a j).1.val ∉ B :=
          fun h => disjoint_left.mp hab (a j).1.property h
        simp [sites, side, hnB]
      · simp [sites, side]
    have hF (j : Fin N) : Continuous (F j) := continuous_coordinate (sites j).1 (sites j).2
    have hmF (j : Fin N) (p : ℝ≥0) : MemLp (F j) p (g.law (d + 1)) :=
      MemLp.of_bound (hF j).aestronglyMeasurable 1
        (ae_of_all _ (norm_coordinate_le_one (sites j).1 (sites j).2))
    have hmY (j : Fin N) (p : ℝ≥0) : MemLp (Y j) p (g.law (d + 1)) :=
      (continuous_const.mul (hF j)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmBase (j : Fin N) (p : ℝ≥0) : MemLp (base j) p (g.law (d + 1)) :=
      (continuous_directionalSource _ _).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hbound (z : Fin N → ℝ) (hz : z ∈ Metric.ball 0 (coordRadius m)) :
        ‖Bg.jointCumulant (g.law (d + 1))
          (Fin.addCases (fun _ : Fin k => rotorDirectionalSource A (perturbed sites z))
            (fun _ : Fin l => rotorDirectionalSource B (perturbed sites z)))‖ ≤ D :=
      hdir d (by omega) V g hg A B hab ha hb _ (perturbed_directions sites z hN hz _) k l
        hk hkm hl hlm
    have hD : 0 ≤ D := (norm_nonneg _).trans (hbound 0 (Metric.mem_ball_self (coordRadius_pos m)))
    let P := labelPolynomial (g.law (d + 1)) side base Y
    have hP (z : Fin N → ℝ) (hz : z ∈ Metric.ball 0 (coordRadius m)) :
        ‖MvPolynomial.eval (fun j => (z j : ℂ)) P‖ ≤ D := by
      rw [labelPolynomial_eval hlin _ _ _ _ hmBase hmY]
      have he :
          (fun j q => base j q + ∑ i, if side j = side i then (z i : ℂ) * Y i q else 0) =
            Fin.addCases (fun _ : Fin k => rotorDirectionalSource A (perturbed sites z))
              (fun _ : Fin l => rotorDirectionalSource B (perturbed sites z)) := by
        funext j q
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · have hj : side (Fin.castAdd l j) = true := by simp [side]
          have ha' (i : Fin N) : (true = side i) ↔ (sites i).1 ∈ A :=
            eq_comm.trans (hFA i).symm
          simpa only [base, hj, ite_true, Fin.addCases_left, ha', Y, F] using
            (shifted_source sites z A q).symm
        · have hj : side (Fin.natAdd k j) = false := by simp [side]
          have hb' (i : Fin N) : (false = side i) ↔ (sites i).1 ∈ B :=
            eq_comm.trans (hFB i).symm
          simpa only [base, hj, Bool.false_eq_true, ite_false, Fin.addCases_right, hb', Y, F] using
            (shifted_source sites z B q).symm
      rw [he]
      exact hbound z hz
    have hpdeg : P.totalDegree ≤ 2 * m :=
      (labelPolynomial_degree (g.law (d + 1)) side base Y).trans hN
    have hcoeff := (hL N).2 P D hpdeg hD hP (squarefree N)
    have hY := (norm_cumulant_le_squarefree_coeff (g.law (d + 1)) side base Y).trans hcoeff
    rw [norm_signed_cumulant hlin (g.law (d + 1)) F (fun j => (sites j).2) hmF] at hY
    have hFid : F = Fin.addCases
        (fun i q => ((q (a i).1 : Amb (d + 1)) (a i).2 : ℂ))
        (fun i q => ((q (b i).1 : Amb (d + 1)) (b i).2 : ℂ)) := by
      funext i q
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [F, sites]
    rw [hFid] at hY
    refine hY.trans ((mul_le_mul_of_nonneg_right (hbig N hN) hD).trans_eq ?_)
    unfold D
    ring

end

end SigmaModel
