module

public import SigmaModel.Statements.Drift.MapRegularity
public import SigmaModel.Statements.Stiff.ClockSteps
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Stiff.RatioEstimate.Lift
public import SigmaModel.Proofs.Stiff.RatioEstimate.Tensors
import SigmaModel.Proofs.Stiff.RatioEstimate.Grid
import SigmaModel.Proofs.Stiff.RatioEstimate.Jets
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Steps of `ReferenceRatioEstimate`

P2:L2995--L3014. The order-zero Schur difference cancels exactly, the two corrections are
differences of finite maps at different inputs, and the rest is the period error.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.Pred

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction

/-- The finite Schur form of a folded plane kernel is the folded coarse form. -/
theorem schur_fold {φ : ℝ → ℝ} {L s : ℕ} [NeZero L] [NeZero s] {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|)
    {C : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ L).IsCovariance κ C) :
    let Q := driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L * s) (L * s))
      (Periods.square s s)
    (1 - Q * (planeFold (L * s) (convKer κ) + Qᵀ * Q)⁻¹ * Qᵀ : Matrix (Site s s) (Site s s) ℝ) =
      planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) := by
  intro Q
  obtain ⟨h1, _, h3⟩ := DriftMapFold.fold_summable_step hg hκ hC
    (Periods.square (L * s) (L * s)) (Periods.square s s) (isCoarse_of_side (φ := φ) rfl)
  have e : planeFold (L * s) (convKer κ) =
      foldKernel (Periods.square (L * s) (L * s)).lift (Periods.square (L * s) (L * s)).proj
        (convKer κ) := rfl
  rw [e, ← h1]
  exact h3

/-- The degree-two map at a folded scalar input. -/
theorem finite_map_fold {d : ℕ} {φ : ℝ → ℝ} {L s : ℕ} [NeZero L] [NeZero s] {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|)
    {C : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hN : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (T : DriftTensors d (Site (L * s) (L * s))) (hK : T.K = planeFold (L * s) (convKer κ))
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, T.G I w = A w)
    (t : ℝ) (I : Fin 2 → Site s s) (w : Fin 2 → Amb d) :
    let Q := driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L * s) (L * s))
      (Periods.square s s)
    driftFiniteMap Q T t 2 I w =
      planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) (I 0) (I 1) * inner ℝ (w 0) (w 1) +
      t * (driftFiniteCorrections Q T 2).1 I w +
      t ^ 2 * (driftFiniteCorrections Q T 2).2 I w := by
  intro Q
  refine finite_map_two Q T t _ ?_ (LiftChartBounds.fold_conv_symmetric _ hN) ?_ hF hG I w
  · have e : Matrix.of T.K = planeFold (L * s) (convKer κ) := hK
    rw [e]
    exact schur_fold hg hκ hC
  · intro y
    rw [average_row_sum hg]
    exact one_ne_zero

theorem mix_zero {d : ℕ} {X : Type} (A B : DriftTensors d X) : A.mix B 0 = A := by
  cases A
  simp [DriftTensors.mix]

theorem mix_one {d : ℕ} {X : Type} (A B : DriftTensors d X) : A.mix B 1 = B := by
  cases B
  simp [DriftTensors.mix]

/-- The difference estimate of a line bound, at one entry. -/
theorem line_difference {d m : ℕ} {X : Type} {dist : X → X → ℝ} {c C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) {δ' : ℝ≥0∞} (hle : δ' ≤ ENNReal.ofReal δ)
    {D : ℝ → Fin 2 → DriftTensor d X m} (hD : DriftCorrectionLineBound dist c C δ' D)
    (p : Fin 2) (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    |D 1 p I w - D 0 p I w| ≤
      C * δ * Real.exp (-(c * ⨆ a, ⨆ b, dist (I a) (I b))) := by
  have h := (hD p).2.2
  refine entry_le_of_norm (mul_nonneg hC hδ) (h.trans ?_) I w hw
  rw [ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hle _

/-- The uniform bound of a line bound, at the first endpoint. -/
theorem line_value {d m : ℕ} {X : Type} {dist : X → X → ℝ} {c C : ℝ} (hC : 0 ≤ C)
    {δ' : ℝ≥0∞} {D : ℝ → Fin 2 → DriftTensor d X m}
    (hD : DriftCorrectionLineBound dist c C δ' D)
    (p : Fin 2) (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    |D 0 p I w| ≤ C * Real.exp (-(c * ⨆ a, ⨆ b, dist (I a) (I b))) := by
  have h := (hD p).2.1 0 (by omega) 0 (by simp)
  simp only [pow_zero, mul_one, iteratedDeriv_zero] at h
  exact entry_le_of_norm hC h I w hw

/-- The input distance of the two finite inputs of the finite-map estimate. -/
theorem input_distance {d R : ℕ} [NeZero R] {h h₁ e₂ e₄ e₆ : ℝ} (hh : 0 < h) (hh₁ : 0 < h₁)
    (he₂ : 0 ≤ e₂) (he₄ : 0 ≤ e₄) (he₆ : 0 ≤ e₆) {κ κs : Lattice → ℝ}
    (hκ : Summable fun x => |κ x| * Real.exp (h * latticeSize x))
    (hκs : Summable fun x => |κs x| * Real.exp (h * latticeSize x))
    (heκ : ∀ x, κ (-x) = κ x) (heκs : ∀ x, κs (-x) = κs x)
    (hstrip : driftStripNorm (fun y => κ y - κs y) h ≤ ENNReal.ofReal e₂)
    (A A' : DriftTensors d (Site R R)) (hA : A.K = planeFold R (convKer κ))
    (hA' : A'.K = planeFold R (convKer κs))
    (h4 : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (A.entry 4 - A'.entry 4) ≤
      ENNReal.ofReal e₄)
    (h6 : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (A.entry 6 - A'.entry 6) ≤
      ENNReal.ofReal e₆) :
    ∑ j ∈ ({2, 4, 6} : Finset ℕ), driftTensorNorm (Periods.square R R).dist
        (min (h / 2) (h₁ / 2) / 2) (A.entry j - A'.entry j) ≤
      ENNReal.ofReal (e₂ * latticeExpSum (3 * h / 8) + e₄ + e₆) := by
  have hρ : 0 ≤ min (h / 2) (h₁ / 2) / 2 := by
    have := lt_min (half_pos hh) (half_pos hh₁)
    positivity
  have hρh : min (h / 2) (h₁ / 2) / 2 ≤ 3 * h / 8 := by
    have := min_le_left (h / 2) (h₁ / 2)
    linarith
  have hρh₁ : min (h / 2) (h₁ / 2) / 2 ≤ h₁ := by
    have := min_le_right (h / 2) (h₁ / 2)
    linarith
  have hS : 0 < latticeExpSum (3 * h / 8) := latticeExpSum_pos (by positivity)
  have hdiff : Summable fun x => |κ x - κs x| * Real.exp (h * latticeSize x) := by
    refine (hκ.add hκs).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have hentry (x : Lattice) :
      |κ x - κs x| ≤ e₂ * Real.exp (-(3 * h / 4) * latticeSize x) :=
    strip_entry_decay hh he₂ (by positivity) (by linarith) hdiff
      (fun x => by rw [heκ, heκs]) hstrip x
  have hfold (x y : Site R R) :
      |A.K x y - A'.K x y| ≤ e₂ * latticeExpSum (3 * h / 8) *
        Real.exp (-(3 * h / 8) * (Periods.square R R).dist x y) := by
    have h' := planeFold_entry_le (R := R) (show (0 : ℝ) < 3 * h / 4 by positivity) he₂ hentry x y
    rw [planeFold_sub (summable_abs_of_weighted hh.le hκ) (summable_abs_of_weighted hh.le hκs),
      ← hA, ← hA'] at h'
    have e : 3 * h / 4 / 2 = 3 * h / 8 := by ring
    rwa [e] at h'
  have h2 : driftTensorNorm (Periods.square R R).dist (min (h / 2) (h₁ / 2) / 2)
      (A.entry 2 - A'.entry 2) ≤ ENNReal.ofReal (e₂ * latticeExpSum (3 * h / 8)) := by
    let Δ : DriftTensors d (Site R R) := ⟨fun x y => A.K x y - A'.K x y, 0, 0⟩
    have e : A.entry 2 - A'.entry 2 = Δ.entry 2 := by
      funext I w
      exact (sub_mul _ _ _).symm
    rw [e]
    refine scalar_entry_norm_le (fun x => ?_) (Tools.dist_symm _) (Tools.dist_nonneg _) hρ hρh
      (mul_nonneg he₂ hS.le) hfold
    refine le_antisymm ?_ (Tools.dist_nonneg _ _ _)
    exact (square_dist_le_siteDist x x).trans_eq (by simp [siteDist])
  have h4' := (norm_dist_le_siteDist (by omega : 0 < 4) hρ hρh₁ (A.entry 4 - A'.entry 4)).trans h4
  have h6' := (norm_dist_le_siteDist (by omega : 0 < 6) hρ hρh₁ (A.entry 6 - A'.entry 6)).trans h6
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ENNReal.ofReal_add (by positivity) he₆, ENNReal.ofReal_add (mul_nonneg he₂ hS.le) he₄,
    add_assoc]
  exact add_le_add h2 (add_le_add h4' h6')

/-- Collecting the four errors at one displacement. -/
theorem collect_errors {X N Ns P fA fV c₁U c₁V c₂U c₂V t a cR cP σ n m Creg CR CP S
    e₂ e₄ e₆ : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hσa : σ ≤ a) (hσR : σ ≤ cR / 2) (hσP : σ ≤ cP / 2)
    (hcR : 0 < cR) (hcP : 0 < cP) (hn : 0 ≤ n) (hnm : n ≤ 2 * m)
    (hCreg : 0 ≤ Creg) (hCR : 0 ≤ CR) (hCP : 0 ≤ CP) (hS : 0 ≤ S)
    (he₂ : 0 ≤ e₂) (he₄ : 0 ≤ e₄) (he₆ : 0 ≤ e₆)
    (hA : fA = N + t * c₁U + t ^ 2 * c₂U) (hV : fV = Ns + t * c₁V + t ^ 2 * c₂V)
    (hreg : |X - fA| ≤ Creg * t ^ (11 / 4 : ℝ) * Real.exp (-a * n))
    (hper : |fV - P| ≤ CP * (2 * t ^ 3) * Real.exp (-(cP * m)))
    (h₁ : |c₁V - c₁U| ≤ CR * (e₂ * S + e₄) * Real.exp (-(cR * m)))
    (h₂ : |c₂V - c₂U| ≤ CR * (e₂ * S + e₄ + e₆) * Real.exp (-(cR * m))) :
    |X - (P + N - Ns)| ≤ (Creg + CR * (2 * S + 2) + 2 * CP) *
      (t * e₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ)) * Real.exp (-σ * n) := by
  have h114 : t ^ (11 / 4 : ℝ) ≤ t ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have h3 : t ^ 3 ≤ t ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have h52 : 0 ≤ t ^ (5 / 2 : ℝ) := (Real.rpow_pos_of_pos ht _).le
  have hea : Real.exp (-a * n) ≤ Real.exp (-σ * n) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hσa hn])
  have hem (c : ℝ) (hc : 0 < c) (hσc : σ ≤ c / 2) :
      Real.exp (-(c * m)) ≤ Real.exp (-σ * n) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hσc hn, mul_le_mul_of_nonneg_left hnm hc.le]
  set E := t * e₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ) with hE
  set W := Real.exp (-σ * n)
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have p₁ : 0 ≤ t * e₂ := mul_nonneg ht.le he₂
  have p₂ : 0 ≤ t * e₄ := mul_nonneg ht.le he₄
  have p₃ : 0 ≤ t ^ 2 * e₆ := mul_nonneg (sq_nonneg _) he₆
  have t2 : t ^ 2 ≤ t := by nlinarith
  have T1 : |X - fA| ≤ Creg * E * W := by
    refine hreg.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCreg) hea
      (Real.exp_pos _).le (mul_nonneg hCreg (by linarith)))
    linarith
  have T2 : |fV - P| ≤ 2 * CP * E * W := by
    have q : CP * (2 * t ^ 3) ≤ 2 * CP * E := by
      have : t ^ 3 ≤ E := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hCP]
    exact hper.trans (mul_le_mul q (hem cP hcP hσP) (Real.exp_pos _).le
      (mul_nonneg (by positivity) (by linarith)))
  have T3 : |t * (c₁U - c₁V) + t ^ 2 * (c₂U - c₂V)| ≤ CR * (2 * S + 2) * E * W := by
    have q₁ : 0 ≤ e₂ * S + e₄ := by positivity
    have q₂ : 0 ≤ e₂ * S + e₄ + e₆ := by positivity
    have b₁ := h₁.trans (mul_le_mul_of_nonneg_left (hem cR hcR hσR) (mul_nonneg hCR q₁))
    have b₂ := h₂.trans (mul_le_mul_of_nonneg_left (hem cR hcR hσR) (mul_nonneg hCR q₂))
    rw [abs_sub_comm] at b₁ b₂
    have q : t * (e₂ * S + e₄) + t ^ 2 * (e₂ * S + e₄ + e₆) ≤ (2 * S + 2) * E := by
      have r₁ := mul_le_mul_of_nonneg_right t2 q₁
      have e1 : t ^ 2 * (e₂ * S + e₄ + e₆) = t ^ 2 * (e₂ * S + e₄) + t ^ 2 * e₆ := by ring
      have e2 : (2 * S + 2) * E = 2 * S * (t * e₂) + 2 * (t * e₄) + 2 * (t ^ 2 * e₆) +
          (2 * S + 2) * t ^ (5 / 2 : ℝ) + 2 * (t * e₂) + 2 * S * (t * e₄) +
          2 * S * (t ^ 2 * e₆) := by rw [hE]; ring
      have e3 : t * (e₂ * S + e₄) = S * (t * e₂) + t * e₄ := by ring
      have := mul_nonneg hS p₁
      have := mul_nonneg hS p₂
      have := mul_nonneg hS p₃
      have := mul_nonneg (show (0 : ℝ) ≤ 2 * S + 2 by positivity) h52
      linarith
    calc _ ≤ |t * (c₁U - c₁V)| + |t ^ 2 * (c₂U - c₂V)| := abs_add_le _ _
      _ = t * |c₁U - c₁V| + t ^ 2 * |c₂U - c₂V| := by
          rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (sq_nonneg t)]
      _ ≤ t * (CR * (e₂ * S + e₄) * W) + t ^ 2 * (CR * (e₂ * S + e₄ + e₆) * W) :=
          add_le_add (mul_le_mul_of_nonneg_left b₁ ht.le)
            (mul_le_mul_of_nonneg_left b₂ (sq_nonneg _))
      _ = CR * (t * (e₂ * S + e₄) + t ^ 2 * (e₂ * S + e₄ + e₆)) * W := by ring
      _ ≤ CR * ((2 * S + 2) * E) * W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q hCR) hW
      _ = _ := by ring
  have key : X - (P + N - Ns) = (X - fA) + (t * (c₁U - c₁V) + t ^ 2 * (c₂U - c₂V)) +
      (fV - P) := by rw [hA, hV]; ring
  rw [key]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add T1 T3) T2).trans_eq ?_
  ring

/-- From the decay of the discrepancy and the affine coefficient of the prediction to the
bound of the lifted kernel. -/
theorem lift_conclusion {s : ℕ} [NeZero s] {W : Lattice → ℝ}
    {Kp : Matrix (Site s s) (Site s s) ℝ} {r h σ M E Ca : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hCa : 0 ≤ Ca) (hh : 0 < h) (hσ : 4 * h ≤ σ)
    (hD : ∀ z, |(Kp - planeFold s (convKer W)) 0 z| ≤ M * E * Real.exp (-σ * siteDist 0 z))
    (hW : Summable fun y : Lattice => (y 0 : ℝ) ^ 2 * W y)
    (haff : |driftAffine W - r| ≤ Ca * E) :
    driftStripNorm (referenceLift s W Kp - W) h +
        ENNReal.ofReal |driftAffine (referenceLift s W Kp) - r| ≤
      ENNReal.ofReal
        ((M * (latticeExpSum (σ - 2 * h) + 4 / σ ^ 2 * latticeExpSum (σ / 2)) + Ca) * E) := by
  obtain ⟨hstrip, hmom, haffl⟩ := shortestLift_bounds (mul_nonneg hM hE) hh hσ hD
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have h1 : 0 < latticeExpSum (σ - 2 * h) := latticeExpSum_pos (by linarith)
  have h2 : 0 < latticeExpSum (σ / 2) := latticeExpSum_pos (half_pos hσ0)
  have e : referenceLift s W Kp - W =
      fun y => shortestLift s (Kp - planeFold s (convKer W)) 0 y := by
    funext y
    simp [referenceLift]
  have hsum : driftAffine (referenceLift s W Kp) = driftAffine W +
      driftAffine (fun y => shortestLift s (Kp - planeFold s (convKer W)) 0 y) :=
    driftAffine_add hW hmom
  rw [e, hsum]
  have h3 : |driftAffine W +
      driftAffine (fun y => shortestLift s (Kp - planeFold s (convKer W)) 0 y) - r| ≤
      Ca * E + M * E * (4 / σ ^ 2 * latticeExpSum (σ / 2)) := by
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add haff haffl)
  refine (add_le_add hstrip (ENNReal.ofReal_le_ofReal h3)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SigmaModel.ReferenceRatioEstimate
