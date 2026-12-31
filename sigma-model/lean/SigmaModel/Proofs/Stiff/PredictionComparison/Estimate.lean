module

public import SigmaModel.Proofs.Stiff.PredictionComparison.Sums
public import SigmaModel.Defs.Stiff.Comparison
import SigmaModel.Proofs.Stiff.PredictionComparison.Blocks
import SigmaModel.Proofs.Pred.Supremum.EdgeSums
import SigmaModel.Proofs.Pred.Divergence.Strip
import SigmaModel.Proofs.Pred.Distance.CutGeometry
import SigmaModel.Proofs.Pred.Distance.AxisGeometry
import SigmaModel.Proofs.Pred.Prediction.Average
import SigmaModel.Proofs.Pred.Prediction.Geometry
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Bounds for the edge source and the weighted estimate, for `GridPredictionComparison`
P2:L2906–2910, L2926–2928. -/

public section

namespace SigmaModel.GridPredictionComparison

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.PredSup

variable {g : Grid}

/-- Rows of an exponentially decaying kernel have a common absolute bound. -/
theorem row_exp {K : Lattice → Lattice → ℝ} {a B : ℝ} (ha : 0 < a)
    (h : ∀ x y, |K x y| ≤ B * Real.exp (-a * stepNorm (x - y))) :
    ∃ r : ℝ, RowMass K r := by
  have hs := summable_step_exp ha
  refine ⟨B * ∑' x : Lattice, Real.exp (-a * stepNorm x), fun x => ?_⟩
  have ht := translated_neg_sum hs x
  have hm := ht.1.mul_left B
  have hr := hm.of_nonneg_of_le (fun y => abs_nonneg (K x y)) (h x)
  refine ⟨hr, (hr.tsum_le_tsum (h x) hm).trans_eq ?_⟩
  rw [tsum_mul_left, ht.2]

/-- The same for an edge matrix. -/
theorem edge_row_exp {J : Edge → Edge → ℝ} {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (h : ∀ e f, |J e f| ≤ M * Real.exp (-a * stepNorm (e.1 - f.1))) :
    RowMass J (2 * (M * ∑' x : Lattice, Real.exp (-a * stepNorm x))) := by
  intro e
  have hs := summable_step_exp ha
  have ht := translated_neg_sum hs e.1
  have hm := edge_sum_le (fun f => M * Real.exp (-a * stepNorm (e.1 - f.1)))
    (fun f => mul_nonneg hM (Real.exp_pos _).le)
    (R := M * ∑' y : Lattice, Real.exp (-a * stepNorm y))
    (fun _ => ⟨ht.1.mul_left _, by rw [tsum_mul_left, ht.2]⟩)
  have hr := hm.1.of_nonneg_of_le (fun f => abs_nonneg (J e f)) (h e)
  exact ⟨hr, (hr.tsum_le_tsum (h e) hm.1).trans hm.2⟩

/-- The strip weight at a bond, in terms of the block `Y`, P2:L2907–2908. -/
private theorem strip_at (hg : g.Legal) {α E : ℝ} (hα : 0 ≤ α) (hE : 0 ≤ E) (x Y : Lattice) :
    stripWeight g.L α E ((Periods.square g.fine g.fine).proj x) ≤
      (1 + E) * Real.exp (α * (stepNorm (g.liftIndex x - Y) + 1)) *
        Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) := by
  set X := (Periods.square g.fine g.fine).proj x with hX
  set u := cutDistance ((Periods.square g.coarse g.coarse).proj Y) with hu
  set d := stepNorm (g.liftIndex x - Y) with hd
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by have := hg.2.1; omega)
  have h1 := SigmaModel.Pred.Distance.cutDistance_lower g hg X
  have h2 : u ≤ cutDistance (g.index X) + d := by
    have h := SigmaModel.CutDiv.cutDistance_le
      ((Periods.square g.coarse g.coarse).proj Y) (g.index X)
    have hdist : siteDist ((Periods.square g.coarse g.coarse).proj Y) (g.index X) ≤ d := by
      rw [hX, ← SigmaModel.Pred.Prediction.liftIndex_proj, hd]
      exact SigmaModel.CutDiv.proj_distance g.coarse Y (g.liftIndex x)
    omega
  have h2' : (u : ℝ) - d - 1 ≤ cutDistance (g.index X) - 1 := by
    have : (u : ℝ) ≤ cutDistance (g.index X) + d := by exact_mod_cast h2
    linarith
  have h3 : (g.L : ℝ) * ((u : ℝ) - d - 1) ≤ cutDistance X :=
    (mul_le_mul_of_nonneg_left h2' hL0.le).trans h1
  have hw : stripWeight g.L α E X ≤ (1 + E) * Real.exp (-α * cutDistance X / g.L) := by
    unfold stripWeight
    rw [add_mul, one_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hE
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_div]
    exact neg_le_neg (div_le_self (mul_nonneg hα (Nat.cast_nonneg _)) hL1)
  refine hw.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have h4 : α * ((u : ℝ) - d - 1) ≤ α * cutDistance X / g.L := by
    rw [le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left h3 hα
    linarith
  have h5 : α * u / g.L ≤ α * u := div_le_self (mul_nonneg hα (Nat.cast_nonneg _)) hL1
  have e1 : -α * cutDistance X / g.L = -(α * cutDistance X / g.L) := by ring
  have e2 : -α * u / g.L = -(α * u / g.L) := by ring
  rw [e1, e2]
  linarith

/-- The distance to the lower-left corner and the distance of blocks, P2:L2926. -/
theorem corner (hg : g.Legal) (x Y : Lattice) :
    (stepNorm (x - blockStart g Y) : ℝ) / g.L ≤ 2 * stepNorm (g.liftIndex x - Y) + 4 ∧
      (stepNorm (g.liftIndex x - Y) : ℝ) ≤ stepNorm (x - blockStart g Y) / g.L + 2 := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
  have hz : g.liftIndex (blockStart g Y) = Y := by
    funext j
    change g.liftAxis (blockStart g Y j) = Y j
    rw [blockStart_apply g hg]
    apply liftAxis_eq g hg _ _ le_rfl
    have := le_wid g (Y j)
    omega
  constructor
  · have h (j : Fin 2) := (SigmaModel.Pred.Distance.liftAxis_bounds g hg (x j)
      (blockStart g Y j)).2
    have hj (j : Fin 2) : g.liftAxis (blockStart g Y j) = Y j := congrFun hz j
    have hh : (stepNorm (x - blockStart g Y) : ℤ) ≤
        ((g.L : ℤ) + 1) * (stepNorm (g.liftIndex x - Y) + 2) := by
      have h0 := h 0
      have h1 := h 1
      rw [hj] at h0 h1
      simp only [stepNorm, Grid.liftIndex, Pi.sub_apply, Nat.cast_add, Int.natCast_natAbs]
      linarith
    have hh' : (stepNorm (x - blockStart g Y) : ℝ) ≤
        ((g.L : ℝ) + 1) * (stepNorm (g.liftIndex x - Y) + 2) := by exact_mod_cast hh
    rw [div_le_iff₀ hL0]
    refine hh'.trans ?_
    have := mul_le_mul_of_nonneg_right (show (g.L : ℝ) + 1 ≤ 2 * g.L by linarith)
      (show (0 : ℝ) ≤ stepNorm (g.liftIndex x - Y) + 2 by positivity)
    linarith
  · have h := SigmaModel.Pred.Prediction.liftIndex_distance g hg x (blockStart g Y)
    rw [hz] at h
    have e : (stepNorm (x - blockStart g Y) : ℝ) / g.L + 2 =
        (stepNorm (x - blockStart g Y) + 2 * g.L) / g.L := by field_simp
    rw [e, le_div_iff₀ hL0, mul_comm]
    exact h

/-- The edge source of the change of the kernel, P2:L2906–2909. -/
theorem edge_source (hg : g.Legal) {α cK A E Cd a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hαa : α ≤ a / 2) (hα1 : α ≤ 1) (hcK : 0 < cK) (hCd : 0 ≤ Cd)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hrate : a / g.L ≤ cK / 8) (J : Edge → Edge → ℝ)
    (hJ : ∀ e f, |J e f| ≤ Cd * A / g.L *
      stripWeight g.L α E ((Periods.square g.fine g.fine).proj e.1) *
      Real.exp (-cK * stepNorm (e.1 - f.1) / 4))
    (u : Lattice → ℝ) (Y : Lattice)
    (hu : ∀ e, |grad u e| ≤ B / g.L * Real.exp (-a * stepNorm (g.liftIndex e.1 - Y)))
    (e : Edge) :
    |action J (grad u) e| ≤
      Cd * A * (1 + E) * B * Real.exp (2 * a) *
          (2 * ∑' x : Lattice, Real.exp (-(cK / 8) * stepNorm x)) * Real.exp 1 /
          (g.L : ℝ) ^ 2 *
        Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) *
        Real.exp (-(a / 2) * stepNorm (g.liftIndex e.1 - Y)) := by
  set Eu := Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L)
    with hEu
  set SK := ∑' x : Lattice, Real.exp (-(cK / 8) * stepNorm x) with hSK
  have hSK0 : 0 ≤ SK := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hEu0 : 0 ≤ Eu := (Real.exp_pos _).le
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  set d := stepNorm (g.liftIndex e.1 - Y) with hd
  set M := Cd * A / g.L * ((1 + E) * Real.exp (α * (d + 1)) * Eu) *
    (B / g.L * Real.exp (2 * a) * Real.exp (-a * d)) with hMdef
  have hM : 0 ≤ M := by positivity
  have hterm (f : Edge) :
      |J e f * grad u f| ≤ M * Real.exp (-(cK / 8) * stepNorm (e.1 - f.1)) := by
    set m := stepNorm (e.1 - f.1) with hm
    have hsw := strip_at hg hα hE e.1 Y
    rw [← hd, ← hEu] at hsw
    have hdist : (d : ℝ) ≤ stepNorm (g.liftIndex f.1 - Y) + m / g.L + 2 := by
      have h1 := SigmaModel.Pred.Prediction.liftIndex_distance g hg e.1 f.1
      have h2 : d ≤ stepNorm (g.liftIndex e.1 - g.liftIndex f.1) +
          stepNorm (g.liftIndex f.1 - Y) := by
        have h := ObsLoads.stepNorm_add_le (g.liftIndex e.1 - g.liftIndex f.1)
          (g.liftIndex f.1 - Y)
        rwa [sub_add_sub_cancel] at h
      have h2' : (d : ℝ) ≤ stepNorm (g.liftIndex e.1 - g.liftIndex f.1) +
          stepNorm (g.liftIndex f.1 - Y) := by exact_mod_cast h2
      have h3 : (stepNorm (g.liftIndex e.1 - g.liftIndex f.1) : ℝ) ≤ m / g.L + 2 := by
        have e' : (m : ℝ) / g.L + 2 = (m + 2 * g.L) / g.L := by field_simp
        rw [e', le_div_iff₀ hL0, mul_comm]
        exact h1
      linarith
    have hg' : |grad u f| ≤ B / g.L * Real.exp (2 * a) * Real.exp (-a * d) *
        Real.exp (cK / 8 * m) := by
      refine (hu f).trans ?_
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      have h1 := mul_le_mul_of_nonneg_left hdist ha.le
      have h2 := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) m)
      have e' : a * ((stepNorm (g.liftIndex f.1 - Y) : ℝ) + m / g.L + 2) =
          a * stepNorm (g.liftIndex f.1 - Y) + a / g.L * m + 2 * a := by ring
      rw [e'] at h1
      linarith
    have hJ' : |J e f| ≤ Cd * A / g.L * ((1 + E) * Real.exp (α * (d + 1)) * Eu) *
        Real.exp (-(cK / 4) * m) := by
      refine (hJ e f).trans ?_
      have e' : -cK * (m : ℝ) / 4 = -(cK / 4) * m := by ring
      rw [← hm, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsw (by positivity))
        (Real.exp_pos _).le
    rw [abs_mul]
    refine (mul_le_mul hJ' hg' (abs_nonneg _) (by positivity)).trans_eq ?_
    have e' : Real.exp (-(cK / 8) * m) =
        Real.exp (-(cK / 4) * m) * Real.exp (cK / 8 * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e', hMdef]
    ring
  have hs := summable_step_exp (show 0 < cK / 8 by positivity)
  have ht := translated_neg_sum hs e.1
  have hm := edge_sum_le (fun f => M * Real.exp (-(cK / 8) * stepNorm (e.1 - f.1)))
    (fun f => mul_nonneg hM (Real.exp_pos _).le) (R := M * SK)
    (fun _ => ⟨ht.1.mul_left _, by rw [tsum_mul_left, ht.2]⟩)
  have hsabs := hm.1.of_nonneg_of_le (fun f => abs_nonneg _) hterm
  have h1 : |action J (grad u) e| ≤ 2 * (M * SK) := by
    have hsn : Summable (fun f => ‖J e f * grad u f‖) := by
      simpa only [Real.norm_eq_abs] using hsabs
    have h := norm_tsum_le_tsum_norm hsn
    simp only [Real.norm_eq_abs] at h
    exact h.trans ((hsabs.tsum_le_tsum hterm hm.1).trans hm.2)
  refine h1.trans ?_
  have hexp : Real.exp (α * (d + 1)) * Real.exp (-a * d) ≤
      Real.exp 1 * Real.exp (-(a / 2) * d) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : α * d ≤ a / 2 * d := mul_le_mul_of_nonneg_right hαa (Nat.cast_nonneg _)
    nlinarith only [h1, hα1]
  set c0 := Cd * A * (1 + E) * B * Real.exp (2 * a) * (2 * SK) / (g.L : ℝ) ^ 2 * Eu with hc0d
  have hc0 : 0 ≤ c0 := by positivity
  have e1 : 2 * (M * SK) = c0 * (Real.exp (α * (d + 1)) * Real.exp (-a * d)) := by
    rw [hMdef, hc0d]
    ring
  have e2 : Cd * A * (1 + E) * B * Real.exp (2 * a) * (2 * SK) * Real.exp 1 / (g.L : ℝ) ^ 2 *
      Eu * Real.exp (-(a / 2) * d) = c0 * (Real.exp 1 * Real.exp (-(a / 2) * d)) := by
    rw [hc0d]
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hexp hc0

/-- The pointwise estimate applied to a site source decaying from the lower-left corner of
`Y` and an edge source decaying from the block `Y`, P2:L2926–2928. -/
theorem weighted_estimate (hg : g.Legal) {a rate Cs amax S F V Eu : ℝ} (ha : 0 < a)
    (hr0 : 0 < rate) (hr2 : rate ≤ a / 32) (hr1 : rate ≤ amax) (hr3 : rate ≤ 1)
    (hCs : 0 ≤ Cs) (hS : 0 ≤ S) (hF : 0 ≤ F) (hV : 0 ≤ V) (hEu : 0 ≤ Eu) (Y : Lattice)
    (hsum : ∀ z : Lattice,
      Summable (fun x : Lattice => Real.exp (-(a / 32) * stepNorm (x - z) / g.L)) ∧
      (∑' x : Lattice, Real.exp (-(a / 32) * stepNorm (x - z) / g.L)) ≤ S * (g.L : ℝ) ^ 2)
    (u f : Lattice → ℝ) (v : Edge → ℝ)
    (hsup : ∀ (z : Lattice) (H a' f₂ fSup v₂ vSup : ℝ), 0 ≤ H → 0 ≤ a' → a' ≤ amax →
      0 ≤ f₂ → 0 ≤ fSup → 0 ≤ v₂ → 0 ≤ vSup →
      WeightedData id (weight g.L a' z H) f f₂ fSup →
      WeightedData Prod.fst (weight g.L a' z H) v v₂ vSup →
      ∀ x, |weight g.L a' z H x * u x| ≤
        Cs * (g.L * f₂ + v₂ + (g.L : ℝ) ^ 2 * fSup + g.L * vSup))
    (hf : ∀ y, |f y| ≤ F / (g.L : ℝ) ^ 3 * Eu *
      Real.exp (-(a / 16) * stepNorm (y - blockStart g Y) / g.L))
    (hv : ∀ e, |v e| ≤ V / (g.L : ℝ) ^ 2 * Eu *
      Real.exp (-(a / 2) * stepNorm (g.liftIndex e.1 - Y)))
    (x : Lattice) :
    |u x| ≤ Cs * ((F + V * Real.exp (4 + a)) * (Real.sqrt (2 * S) + 1)) * Real.exp 2 / g.L *
      Eu * Real.exp (-rate * stepNorm (g.liftIndex x - Y)) := by
  set V₁ := V * Real.exp (4 + a) with hV₁def
  set T := Real.sqrt (2 * S) with hTdef
  have hV₁ : 0 ≤ V₁ := mul_nonneg hV (Real.exp_pos _).le
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hL0 : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  set z₀ := blockStart g Y with hz₀
  set H := rate * stepNorm (x - z₀) / g.L with hH
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  set χ := weight g.L rate z₀ H with hχ
  have hχle (y : Lattice) : χ y ≤ Real.exp (rate * stepNorm (y - z₀) / g.L) :=
    Real.exp_le_exp.2 (min_le_right _ _)
  have hχ0 (y : Lattice) : 0 ≤ χ y := (Real.exp_pos _).le
  let prof (y : Lattice) := Real.exp (-(a / 32) * stepNorm (y - z₀) / g.L)
  have hprof1 (y : Lattice) : prof y ≤ 1 := by
    apply Real.exp_le_one_iff.2
    rw [neg_mul, neg_div]
    exact neg_nonpos.2 (by positivity)
  obtain ⟨hps, hpl⟩ := hsum z₀
  have hpl' : (∑' y, prof y) ≤ (T * g.L) ^ 2 := by
    refine hpl.trans ?_
    rw [mul_pow, hTdef, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hfd : WeightedData id χ f (F / (g.L : ℝ) ^ 3 * Eu * (T * g.L))
      (F / (g.L : ℝ) ^ 3 * Eu) := by
    refine data_of_decay (p := prof) (by positivity)
      (fun _ => (Real.exp_pos _).le) hprof1 hps hpl' (fun y => ?_) (by positivity)
    change |χ y * f y| ≤ _
    rw [abs_mul, abs_of_nonneg (hχ0 y)]
    refine (mul_le_mul (hχle y) (hf y) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_right hr2
      (show (0 : ℝ) ≤ stepNorm (y - z₀) / g.L by positivity)
    simp only [mul_div_assoc]
    linarith
  let profE (e : Edge) := prof e.1
  have hedge := edge_sum_le profE (fun _ => (Real.exp_pos _).le)
    (R := ∑' y, prof y) (fun _ => ⟨hps, le_rfl⟩)
  have hpE : (∑' e, profE e) ≤ (T * g.L) ^ 2 := by
    refine hedge.2.trans ?_
    rw [mul_pow, hTdef, Real.sq_sqrt (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left hpl (by norm_num)
  have hvd : WeightedData Prod.fst χ v (V₁ / (g.L : ℝ) ^ 2 * Eu * (T * g.L))
      (V₁ / (g.L : ℝ) ^ 2 * Eu) := by
    refine data_of_decay (p := profE) (by positivity)
      (fun _ => (Real.exp_pos _).le) (fun e => hprof1 e.1) hedge.1 hpE (fun e => ?_)
      (by positivity)
    rw [abs_mul, abs_of_nonneg (hχ0 e.1)]
    refine (mul_le_mul (hχle e.1) (hv e) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    set d := stepNorm (g.liftIndex e.1 - Y) with hd
    set m := (stepNorm (e.1 - z₀) : ℝ) / g.L with hm
    have hm0 : 0 ≤ m := by rw [hm]; positivity
    have hc1 := (corner hg e.1 Y).1
    rw [← hz₀, ← hd, ← hm] at hc1
    have hexp : Real.exp (rate * m) * Real.exp (-(a / 2) * d) ≤
        Real.exp (4 + a) * Real.exp (-(a / 32) * m) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h4 := mul_le_mul_of_nonneg_right hr2 hm0
      have h5 : 0 ≤ a * (d : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ a / 16 by positivity)
      nlinarith only [h4, h5, h6, ha]
    have e1 : rate * (stepNorm (e.1 - z₀) : ℝ) / g.L = rate * m := by
      rw [hm, mul_div_assoc]
    have e2 : profE e = Real.exp (-(a / 32) * m) := by
      dsimp only [profE, prof]
      rw [hm, mul_div_assoc]
    rw [e1, e2]
    have e3 : Real.exp (rate * m) * (V / (g.L : ℝ) ^ 2 * Eu * Real.exp (-(a / 2) * d)) =
        V / (g.L : ℝ) ^ 2 * Eu * (Real.exp (rate * m) * Real.exp (-(a / 2) * d)) := by ring
    have e4 : V₁ / (g.L : ℝ) ^ 2 * Eu * Real.exp (-(a / 32) * m) =
        V / (g.L : ℝ) ^ 2 * Eu * (Real.exp (4 + a) * Real.exp (-(a / 32) * m)) := by
      rw [hV₁def]
      ring
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hx := hsup z₀ H rate (F / (g.L : ℝ) ^ 3 * Eu * (T * g.L))
    (F / (g.L : ℝ) ^ 3 * Eu) (V₁ / (g.L : ℝ) ^ 2 * Eu * (T * g.L))
    (V₁ / (g.L : ℝ) ^ 2 * Eu) hH0 hr0.le hr1 (by positivity) (by positivity)
    (by positivity) (by positivity) hfd hvd x
  have hχx : χ x = Real.exp H := by
    rw [hχ]
    unfold weight
    rw [← hH, min_self]
  have hM : (g.L : ℝ) * (F / (g.L : ℝ) ^ 3 * Eu * (T * g.L)) +
      V₁ / (g.L : ℝ) ^ 2 * Eu * (T * g.L) + (g.L : ℝ) ^ 2 * (F / (g.L : ℝ) ^ 3 * Eu) +
      (g.L : ℝ) * (V₁ / (g.L : ℝ) ^ 2 * Eu) = (F + V₁) * (T + 1) / g.L * Eu := by
    field_simp
    ring
  rw [← hχ, hχx, hM, abs_mul, abs_of_pos (Real.exp_pos _)] at hx
  have hd := (corner hg x Y).2
  rw [← hz₀] at hd
  set d := stepNorm (g.liftIndex x - Y) with hd'
  have hHd : -H ≤ 2 + -rate * d := by
    have h1 := mul_le_mul_of_nonneg_left hd hr0.le
    have e : H = rate * ((stepNorm (x - z₀) : ℝ) / g.L) := by rw [hH, mul_div_assoc]
    rw [e]
    linarith
  have h1 : |u x| ≤ Cs * ((F + V₁) * (T + 1) / g.L * Eu) * Real.exp (-H) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hx
  have h0 : 0 ≤ (F + V₁) * (T + 1) / g.L * Eu :=
    mul_nonneg (div_nonneg (mul_nonneg (add_nonneg hF hV₁) (by positivity)) hL0.le) hEu
  refine h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hHd)
    (mul_nonneg hCs h0)).trans_eq ?_)
  rw [Real.exp_add]
  ring

end SigmaModel.GridPredictionComparison
