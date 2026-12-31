module

public import SigmaModel.Proofs.Step.Taylor.EnergyFormal
public import SigmaModel.Proofs.Tools.GramNorm.Evaluation
public import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra
public import SigmaModel.Proofs.Step.WindowRetained.PolynomialEval

/-! Absolute evaluation of formal energy rows for ModelTaylor (L1934, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical FormalContraction LowExpansionAux

private theorem out_letter_eval {n : ℕ} (φ : Leg Lattice Lattice → Amb n) (x y : Lattice) :
    (letter (.out x) (.out y)).eval φ = inner ℝ (φ (.out x)) (φ (.out y)) := by
  unfold letter
  rw [WindowRetained.eval_polynomial]
  simp [letterPoly, letterEval]

/-- Evaluation of a scalar product of two summable rows. -/
theorem dotSeries_eval {n : ℕ} (φ : Leg Lattice Lattice → Amb n) {R : ℝ}
    (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) (f g : Lattice → ℝ)
    (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|) :
    (dotSeries f g).HasEval φ ∧
      (dotSeries f g).eval φ = inner ℝ (∑' x, f x • φ (.out x))
        (∑' y, g y • φ (.out y)) := by
  let ω : Leg Lattice Lattice → ℝ := fun _ => R
  let F : Lattice × Lattice → Gram Lattice Lattice :=
    fun p => (f p.1 * g p.2) • letter (.out p.1) (.out p.2)
  let b := fun p : Lattice × Lattice => (|f p.1| * |g p.2|) * R ^ 2
  have hF (p : Lattice × Lattice) : (F p).NormLe ω (b p) := by
    simpa [F, b, ω, abs_mul, pow_two] using Tools.normLe_smul
      (norm_out_letter (fun _ => zero_le_one.trans hR) p.1 p.2 :
        (letter (.out p.1) (.out p.2)).NormLe ω (ω (.out p.1) * ω (.out p.2)))
      (f p.1 * g p.2)
  have hb : Summable b := (hf.mul_of_nonneg hg (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)).mul_right _
  obtain ⟨hE, _, he⟩ := Tools.gramEval_gramSum (fun _ => zero_lt_one.trans_le hR)
    hF hb φ hφ
  let A := fun x => f x • φ (.out x)
  let B := fun y => g y • φ (.out y)
  have hA : Summable (fun x => ‖A x‖) := (hf.mul_right R).of_nonneg_of_le
    (fun _ => _root_.norm_nonneg _) (fun x => by
      rw [show ‖A x‖ = |f x| * ‖φ (.out x)‖ by simp [A, _root_.norm_smul, Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_left (hφ _) (abs_nonneg _))
  have hB : Summable (fun y => ‖B y‖) := (hg.mul_right R).of_nonneg_of_le
    (fun _ => _root_.norm_nonneg _) (fun y => by
      rw [show ‖B y‖ = |g y| * ‖φ (.out y)‖ by simp [B, _root_.norm_smul, Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_left (hφ _) (abs_nonneg _))
  have hs : Summable (fun p : Lattice × Lattice => inner ℝ (A p.1) (B p.2)) := by
    apply Summable.of_abs
    exact (hA.mul_of_nonneg hB (fun _ => _root_.norm_nonneg _)
      (fun _ => _root_.norm_nonneg _)).of_nonneg_of_le
      (fun _ => abs_nonneg _) (fun p => abs_real_inner_le_norm _ _)
  refine ⟨hE, he.trans ?_⟩
  calc
    _ = ∑' p : Lattice × Lattice, inner ℝ (A p.1) (B p.2) := by
      apply tsum_congr
      intro p
      have h := (hasEval_smul (f p.1 * g p.2) (Tools.normLe_eval
        (norm_out_letter (ω := ω) (fun _ => zero_le_one.trans hR) p.1 p.2) φ hφ).1).2
      rw [show (F p).eval φ = _ by exact h, out_letter_eval]
      simp only [A, B, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = ∑' x, ∑' y, inner ℝ (A x) (B y) := hs.tsum_prod
    _ = ∑' x, inner ℝ (A x) (∑' y, B y) := by
      apply tsum_congr
      intro x
      exact ((innerSL ℝ (A x)).map_tsum hB.of_norm).symm
    _ = inner ℝ (∑' x, A x) (∑' y, B y) := by
      calc
        _ = ∑' x, inner ℝ (∑' y, B y) (A x) := tsum_congr fun x => real_inner_comm _ _
        _ = inner ℝ (∑' y, B y) (∑' x, A x) :=
          ((innerSL ℝ (∑' y, B y)).map_tsum hA.of_norm).symm
        _ = _ := real_inner_comm _ _

/-- Evaluation of the normal row in L1934. -/
theorem normalRow_eval {n : ℕ} (φ : Leg Lattice Lattice → Amb n) {R : ℝ}
    (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) (I : FormalInput Lattice Lattice)
    (r : RowOf Lattice) (hr : Summable fun x => |I.rows' r x|) :
    (normalRow I r).HasEval φ ∧
      (normalRow I r).eval φ = (-1 / 2 : ℝ) * ∑' x, I.rows' r x * ‖φ (.out x)‖ ^ 2 := by
  let ω : Leg Lattice Lattice → ℝ := fun _ => R
  let b := fun x => |I.rows' r x| * (1 / 2 * R ^ 2)
  have hF (x : Lattice) :
      (I.rows' r x • (-(1/2 : ℝ) • letter (.out x) (.out x))).NormLe ω (b x) := by
    simpa [b, ω, pow_two] using Tools.normLe_smul
      (Tools.normLe_smul (norm_out_letter (ω := ω) (fun _ => zero_le_one.trans hR) x x)
        (-(1/2 : ℝ))) (I.rows' r x)
  obtain ⟨hE, _, he⟩ := Tools.gramEval_gramSum (fun _ => zero_lt_one.trans_le hR)
    hF (hr.mul_right _) φ hφ
  refine ⟨hE, he.trans ?_⟩
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  have hl := (Tools.normLe_eval
    (norm_out_letter (ω := ω) (fun _ => zero_le_one.trans hR) x x) φ hφ).1
  rw [(hasEval_smul _ (hasEval_smul _ hl).1).2, (hasEval_smul _ hl).2, out_letter_eval,
    real_inner_self_eq_norm_sq]
  ring

/-- All rows contributing to the energy at an origin. -/
@[expose] noncomputable def originRows (I : FormalInput Lattice Lattice) (Y : Lattice) :
    Finset (RowOf Lattice) :=
  Finset.univ.image (fun p : Fin 2 × Fin 2 × Bool =>
    (p.1, (if p.2.2 then Y else Y - I.coarse.step p.2.1, p.2.1)))

theorem bondWeight_zero_of_not_mem (I : FormalInput Lattice Lattice) (Y : Lattice)
    (r : RowOf Lattice) (hr : r ∉ originRows I Y) : I.bondWeight Y r = 0 := by
  obtain ⟨i, x, μ⟩ := r
  have hx : x ≠ Y := fun h => hr (Finset.mem_image.mpr
    ⟨(i, μ, true), Finset.mem_univ _, by simp [h]⟩)
  have ht : I.coarse.tip (x, μ) ≠ Y := fun h => hr (Finset.mem_image.mpr
    ⟨(i, μ, false), Finset.mem_univ _, by simp [← h, Periods.tip]⟩)
  simp [FormalInput.bondWeight, coarseEndWeight, hx, ht]

private theorem energy_eval_two {n : ℕ} (φ : Leg Lattice Lattice → Amb n) {R : ℝ}
    (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) (I : FormalInput Lattice Lattice)
    (hr : ∀ r, Summable fun x => |I.rows' r x|)
    (hm : ∀ r, ∑' x, I.rows' r x = 0) :
    (I.energyCoef 2).HasEval φ ∧
      (I.energyCoef 2).eval φ = (1 / 2 : ℝ) * ∑ r ∈ originRows I 0,
        I.bondWeight 0 r * ‖∑' x, I.rows' r x • φ (.out x)‖ ^ 2 := by
  let F : RowOf Lattice → Gram Lattice Lattice := fun r =>
    I.bondWeight 0 r • dotSeries (I.rows' r) (I.rows' r)
  have hF : I.energyCoef 2 = (1/2 : ℝ) • gramSum F := ExactMatch.energy_two I hm
  have hfin : gramSum F = ∑ r ∈ originRows I 0, F r :=
    gramSum_finset F (originRows I 0) (fun r h => by
      change I.bondWeight 0 r • _ = 0
      rw [bondWeight_zero_of_not_mem I 0 r h, zero_smul])
  rw [hF, hfin]
  have hterm (r : RowOf Lattice) : (F r).HasEval φ ∧
      (F r).eval φ = I.bondWeight 0 r * ‖∑' x, I.rows' r x • φ (.out x)‖ ^ 2 := by
    obtain ⟨h, he⟩ := dotSeries_eval φ hR hφ (I.rows' r) (I.rows' r) (hr r) (hr r)
    obtain ⟨hs, hv⟩ := hasEval_smul (I.bondWeight 0 r) h
    exact ⟨hs, by rw [show (F r).eval φ = _ from hv, he, real_inner_self_eq_norm_sq]⟩
  obtain ⟨hs, he⟩ := hasEval_sum (originRows I 0) F (fun r _ => (hterm r).1)
  obtain ⟨ha, hv⟩ := hasEval_smul (1 / 2) hs
  refine ⟨ha, hv.trans ?_⟩
  rw [he]
  apply congrArg (fun a : ℝ => (1/2 : ℝ) * a)
  exact Finset.sum_congr rfl fun r _ => (hterm r).2

private theorem energy_eval_four {n : ℕ} (φ : Leg Lattice Lattice → Amb n) {R : ℝ}
    (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) (I : FormalInput Lattice Lattice)
    (hr : ∀ r, Summable fun x => |I.rows' r x|)
    (hm : ∀ r, ∑' x, I.rows' r x = 0) :
    (I.energyCoef 4).HasEval φ ∧
      (I.energyCoef 4).eval φ = (1 / 2 : ℝ) * ∑ r ∈ originRows I 0,
        I.bondWeight 0 r * ((-1 / 2 : ℝ) * ∑' x, I.rows' r x * ‖φ (.out x)‖ ^ 2)^2 := by
  let F : RowOf Lattice → Gram Lattice Lattice := fun r =>
    I.bondWeight 0 r • (normalRow I r)^2
  have hF : I.energyCoef 4 = (1/2 : ℝ) • gramSum F := energy_four I hm
  have hfin : gramSum F = ∑ r ∈ originRows I 0, F r :=
    gramSum_finset F (originRows I 0) (fun r h => by
      change I.bondWeight 0 r • _ = 0
      rw [bondWeight_zero_of_not_mem I 0 r h, zero_smul])
  rw [hF, hfin]
  have hterm (r : RowOf Lattice) : (F r).HasEval φ ∧
      (F r).eval φ =
        I.bondWeight 0 r * ((-1 / 2 : ℝ) * ∑' x, I.rows' r x * ‖φ (.out x)‖ ^ 2)^2 := by
    obtain ⟨h, he⟩ := normalRow_eval φ hR hφ I r (hr r)
    have hsq : ((normalRow I r)^2).HasEval φ := by rw [pow_two]; exact hasEval_mul h h
    obtain ⟨hs, hv⟩ := hasEval_smul (I.bondWeight 0 r) hsq
    refine ⟨hs, ?_⟩
    rw [show (F r).eval φ = _ from hv, pow_two, gramEval_mul h h, he, pow_two]
  obtain ⟨hs, he⟩ := hasEval_sum (originRows I 0) F (fun r _ => (hterm r).1)
  obtain ⟨ha, hv⟩ := hasEval_smul (1 / 2) hs
  refine ⟨ha, hv.trans ?_⟩
  rw [he]
  apply congrArg (fun a : ℝ => (1/2 : ℝ) * a)
  exact Finset.sum_congr rfl fun r _ => (hterm r).2

/-- The first two nonzero energy coefficients are evaluated by ordinary row operations. -/
theorem energy_eval {n : ℕ} (φ : Leg Lattice Lattice → Amb n) {R : ℝ}
    (hR : 1 ≤ R) (hφ : ∀ l, ‖φ l‖ ≤ R) (I : FormalInput Lattice Lattice)
    (hr : ∀ r, Summable fun x => |I.rows' r x|)
    (hm : ∀ r, ∑' x, I.rows' r x = 0) :
    (I.energyCoef 2).HasEval φ ∧
      (I.energyCoef 2).eval φ = (1 / 2 : ℝ) * ∑ r ∈ originRows I 0,
        I.bondWeight 0 r * ‖∑' x, I.rows' r x • φ (.out x)‖ ^ 2 ∧
    (I.energyCoef 4).HasEval φ ∧
      (I.energyCoef 4).eval φ = (1 / 2 : ℝ) * ∑ r ∈ originRows I 0,
        I.bondWeight 0 r * ((-1 / 2 : ℝ) * ∑' x, I.rows' r x * ‖φ (.out x)‖ ^ 2)^2 := by
  exact ⟨(energy_eval_two φ hR hφ I hr hm).1, (energy_eval_two φ hR hφ I hr hm).2,
    (energy_eval_four φ hR hφ I hr hm)⟩

end SigmaModel.ModelTaylorAux



