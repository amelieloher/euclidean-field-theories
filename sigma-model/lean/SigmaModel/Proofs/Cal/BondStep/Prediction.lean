module

public import SigmaModel.Proofs.Cal.BondStep.PathLp
public import SigmaModel.Proofs.Compact.Force.Prediction
public import SigmaModel.Proofs.Stiff.Taylor.Geometry

/-!
# Signed prediction bounds for CalBondStep, P2:L4840–4850.
Both row estimates use the same coarse bond norm. The constant is uniform in the block size.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalBondStep

open Compact Stiff Bg

private theorem sum_lp {Ω I F : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (a : I → ℝ) (f : I → Ω → F) (hm : ∀ i, MemLp (f i) (p : ℝ≥0∞) μ) :
    MemLp (fun z => ∑ i, a i • f i z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∑ i, a i • f i z) ≤ ∑ i, |a i| * euclidLp μ p (f i) := by
  let F' (i : I) : Ω → F := a i • f i
  have hF (i : I) := (hm i).const_smul (a i)
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => hF i), ?_⟩
  have h₁ : (fun z => ∑ i, a i • f i z) = ∑ i, F' i := by
    funext z
    exact (Finset.sum_apply z Finset.univ F').symm
  rw [h₁]
  simp only [euclidLp, toReal_eLpNorm]
  exact (lpNorm_sum_le (fun i _ => hF i) (by exact_mod_cast hp)).trans_eq
    (Finset.sum_congr rfl fun i _ => by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs])

private theorem signed_sum {Ω : Type*} [MeasurableSpace Ω] {R n : ℕ} [NeZero R]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) (V : Ω → Config (Site R R) n)
    {d : ℝ} (hd : 0 ≤ d)
    (hpath : ∀ x y, MemLp (fun z => (V z y : Amb n) - V z x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => (V z y : Amb n) - V z x) ≤ (siteDist x y : ℝ) * d)
    (x : Site R R) (a : Site R R → ℝ) (c C : ℝ)
    (ha : ∀ y, |a y| ≤ C * Real.exp (-c * siteDist x y))
    {M : ℝ} (hM : ∑ y, (1 + (siteDist x y : ℝ)) * Real.exp (-c * siteDist x y) ≤ M)
    (hC : 0 ≤ C) :
    MemLp (fun z => ∑ y, a y • ((V z y : Amb n) - V z x)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∑ y, a y • ((V z y : Amb n) - V z x)) ≤ C * M * d := by
  have h := sum_lp hp a (fun y z => (V z y : Amb n) - V z x) (fun y => (hpath x y).1)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ y, (C*d) * ((1 + (siteDist x y : ℝ)) * Real.exp (-c * siteDist x y)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have h0 := mul_le_mul (ha y) (hpath x y).2 ENNReal.toReal_nonneg
        (mul_nonneg hC (Real.exp_pos _).le)
      refine h0.trans ?_
      nlinarith [mul_nonneg (mul_nonneg hC hd) (Real.exp_pos (-c * siteDist x y)).le]
    _ ≤ C * M * d := by
      rw [← Finset.mul_sum, mul_right_comm C M d]
      exact mul_le_mul_of_nonneg_left hM (mul_nonneg hC hd)

private theorem norm_lp {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → E} {g : Ω → F} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hg : MemLp g (p : ℝ≥0∞) μ)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ C * ‖g z‖) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ C * euclidLp μ p g := by
  have hm := hg.norm.const_smul C
  have h' : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖(C • (fun z => ‖g z‖)) z‖ :=
    h.mono fun z hz => by simpa [Real.norm_eq_abs, abs_of_nonneg hC] using hz
  refine ⟨hm.mono hf h', ?_⟩
  have hb := ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_ae hf h')
  simp only [toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm,
    Real.norm_eq_abs, abs_of_nonneg hC, lpNorm_norm hg.aestronglyMeasurable] at hb
  simpa only [euclidLp, toReal_eLpNorm] using hb

theorem prediction_lp {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : Grid), 0 < g.L → ∀ φ K,
      g.PredictionBound φ K a B → (∀ x, ∑ Y, g.P φ K x Y = 1) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0), 1 ≤ p →
      ∀ {n : ℕ} (V : Ω → Config g.Y n), Measurable V →
      (∀ᵐ z ∂μ, ∀ x, 3/4 ≤ ‖g.predict φ K (V z) x‖) →
      ∀ d : ℝ, 0 ≤ d →
      (∀ e : Bond g.coarse, MemLp (fun z => chord (V z) e) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => chord (V z) e) ≤ d) →
      (∀ x, euclidLp μ p (fun z => g.T φ K (V z) x - (V z (g.index x) : Amb n)) ≤ A*d) ∧
      ∀ e : Bond g.fine, euclidLp μ p (fun z => g.T φ K (V z) e.1 - g.T φ K (V z) e.tip) ≤
        A / g.L * d := by
  obtain ⟨M, hM, hm⟩ := CompactForce.radial_moment a ha 1
  refine ⟨3*B*M, by positivity, ?_⟩
  intro g hL φ K hP hrow Ω _ μ p hp n V hV hn d hd hb
  have hp' : ∀ x y, MemLp (fun z => (V z y : Amb n) - V z x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => (V z y : Amb n) - V z x) ≤ (siteDist x y : ℝ) * d := by
    apply path_lp hp (fun z y => (V z y : Amb n))
    · intro x j
      have hm : Measurable
          (fun z => (V z x : Amb n) - (V z (x + step g.coarse g.coarse j) : Amb n)) :=
        (continuous_subtype_val.measurable.comp ((measurable_pi_apply x).comp hV)).sub
          (continuous_subtype_val.measurable.comp ((measurable_pi_apply _).comp hV))
      exact (hb (x,j)).1.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => le_rfl)
    · intro x j
      have hm : Measurable
          (fun z => (V z x : Amb n) - (V z (x + step g.coarse g.coarse j) : Amb n)) :=
        (continuous_subtype_val.measurable.comp ((measurable_pi_apply x).comp hV)).sub
          (continuous_subtype_val.measurable.comp ((measurable_pi_apply _).comp hV))
      simpa only [chord, Bond.tip, euclidLp, toReal_eLpNorm,
        lpNorm_norm hm.aestronglyMeasurable] using (hb (x,j)).2
  have hmeas (x : g.X) : Measurable (fun z => g.T φ K (V z) x) := by
    unfold Grid.T Grid.predict hat
    fun_prop
  constructor
  · intro x
    have he (z : Ω) : g.predict φ K (V z) x - (V z (g.index x) : Amb n) =
        ∑ Y, g.P φ K x Y • ((V z Y : Amb n) - (V z (g.index x) : Amb n)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul, Grid.predict]
    have h := signed_sum hp V hd hp' (g.index x) (fun Y => g.P φ K x Y) a B
      (fun Y => (le_add_of_nonneg_right (by positivity)).trans (hP x Y 0))
      (by simpa using hm g.coarse (g.index x)) hB.le
    have hparent : Measurable (fun z => (V z (g.index x) : Amb n)) :=
      continuous_subtype_val.measurable.comp ((measurable_pi_apply _).comp hV)
    have hnorm := norm_lp (C := 2) (by norm_num)
      ((hmeas x).sub hparent).aestronglyMeasurable h.1 (by
        filter_upwards [hn] with z hz
        rw [← he]
        exact ConditionalTaylor.norm_hat_sub_unit
          (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hz x))) (by simp))
    refine hnorm.2.trans ((mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hB.le hM.le) hd]
  · intro e
    let x := e.1
    let y := e.tip
    let P := g.P φ K
    let f : Ω → Amb n := fun z => ∑ Y, (P y Y - P x Y) •
      ((V z Y : Amb n) - (V z (g.index x) : Amb n))
    have he (z : Ω) : g.predict φ K (V z) y - g.predict φ K (V z) x = f z := by
      simp only [f, smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, P, hrow,
        one_smul, sub_self, Grid.predict, sub_zero]
    have hL' : 0 < (g.L : ℝ) := by exact_mod_cast hL
    have h := signed_sum hp V hd hp' (g.index x) (fun Y => P y Y - P x Y) a (B/g.L)
      (fun Y => by
        rw [div_mul_eq_mul_div, le_div_iff₀ hL', mul_comm]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hP x Y e.2))
      (by simpa using hm g.coarse (g.index x)) (by positivity)
    have hnorm := norm_lp (C := 3) (by norm_num)
      ((hmeas e.1).sub (hmeas e.tip)).aestronglyMeasurable h.1 (by
        filter_upwards [hn] with z hz
        change ‖g.T φ K (V z) x - g.T φ K (V z) y‖ ≤ 3 * ‖f z‖
        rw [← he, norm_sub_rev]
        exact ConditionalTaylor.norm_hat_sub_hat (hz y)
          (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hz x))))
    refine hnorm.2.trans ((mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans_eq ?_)
    ring

end SigmaModel.CalBondStep

