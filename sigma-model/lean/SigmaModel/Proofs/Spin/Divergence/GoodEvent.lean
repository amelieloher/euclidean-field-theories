module

public import SigmaModel.Proofs.Spin.Divergence.HistoryTail
public import SigmaModel.Proofs.Spin.Output.OutputScales
public import SigmaModel.Proofs.Spin.Prediction.Tail
public import SigmaModel.Proofs.Spin.Divergence.ChartField

/-!
# The true good event of the transfer

L3360–L3371. Uniform spatial chords and the central parent chord ensure
that all input coordinates lie on the cutoff plateau.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg

/-- A union bound over a prescribed window works for any measured family of
spin configurations, including a restriction of a joint history. -/
theorem bad_window_le {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {S : Finset Lattice}
    (μ : Measure Ω) (q : Ω → Config S n) (b : ℝ) (hb : 0 < b)
    (hl : 1 ≤ Real.log b) (E : ℝ≥0∞)
    (h : ∀ e ∈ spinBonds S, μ {p | Real.log b / 3 <
      Real.sqrt b * ‖(q p e.2 : Amb n) - q p e.1‖} ≤ E) :
    μ {p | ¬ spinGood b 3 (q p)} ≤ (spinBonds S).card * E := by
  classical
  have he : {p | ¬ spinGood b 3 (q p)} ⊆
      ⋃ e ∈ spinBonds S, {p : Ω | Real.log b / 3 <
        Real.sqrt b * ‖(q p e.2 : Amb n) - q p e.1‖} := by
    intro p hp
    unfold spinGood at hp
    push Not at hp
    obtain ⟨e,he,hp⟩ := hp
    have hg := Real.sqrt_pos.mpr hb
    have hh := mul_lt_mul_of_pos_left hp hg
    rw [spinNoise, show Real.sqrt b * (3 * (Real.sqrt b)⁻¹ * Real.log b ^ 2) =
      3 * Real.log b ^ 2 by field_simp] at hh
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he, (by nlinarith : Real.log b/3 ≤
      3*Real.log b^2).trans_lt hh⟩⟩
  exact (measure_mono he).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])))

theorem restricted_bond_tail {Ω G : Type} [MeasurableSpace Ω] [AddCommGroup G]
    {n : ℕ} (T : Periods G) (S : Finset Lattice) (μ : Measure Ω)
    (q : Ω → Config G n) (b : ℝ) (E : ℝ≥0∞)
    (h : ∀ e : EdgeOf G, μ {p | Real.log b / 3 <
      Real.sqrt b * ‖T.diff (q p) e‖} ≤ E) :
    ∀ e ∈ spinBonds S, μ {p | Real.log b / 3 <
      Real.sqrt b * ‖(spinRestrict T S (q p) e.2 : Amb n) -
        spinRestrict T S (q p) e.1‖} ≤ E := by
  intro e he
  obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp he
  have hproj : T.proj e.2.1 = T.proj e.1.1 + T.step j := by
    rw [hj, map_add]
    rfl
  convert h (T.proj e.1.1,j) using 1
  congr 1
  ext p
  simp only [spinRestrict, Periods.diff, Periods.tip, hproj]

theorem cutoff_one_of_small {X G : Type} [Fintype X] {n : ℕ}
    (D : ChartTransfer X G n) (q : Config G n)
    (h : ∀ x, ‖(q (D.label x) : Amb n) - (D.pole : Amb n)‖ ≤ D.noise * D.σ^16) :
    D.cutoff (D.coords (ambientConfig q)) = 1 := by
  obtain ⟨_,_,hc⟩ := RescaledCutoff.proof 0
  unfold ChartTransfer.cutoff
  apply Finset.prod_eq_one
  intro x _
  apply (hc 1 2 (by norm_num)).2.2.1
  apply (div_le_iff₀ (pow_pos (by linarith [D.sigma_ge] : 0 < D.σ) _)).2
  rw [one_mul, D.coords_site, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr D.noise_pos.le)]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ D.noise_pos).2
  exact (SpinOutput.project_le_chord D.pole (q (D.label x))).trans
    ((h x).trans_eq (mul_comm _ _))

theorem height_of_small_chord {n : ℕ} (e v : Sph n)
    (h : ‖(v : Amb n) - (e : Amb n)‖ ≤ 1/2) :
    0 < inner ℝ (e : Amb n) (v : Amb n) := by
  have hh := norm_sub_sq_real (v : Amb n) (e : Amb n)
  simp only [show ‖(v : Amb n)‖ = 1 by simp, show ‖(e : Amb n)‖ = 1 by simp,
    one_pow] at hh
  rw [real_inner_comm (e : Amb n) (v : Amb n)] at hh
  nlinarith [norm_nonneg ((v : Amb n) - (e : Amb n))]

theorem cutoff_deriv_zero_of_one {X G : Type} [Fintype X] {n : ℕ}
    (D : ChartTransfer X G n) (z : X × Fin n → ℝ) (h : D.cutoff z = 1) :
    fderiv ℝ D.cutoff z = 0 := by
  have hmax : IsLocalMax D.cutoff z := by
    filter_upwards with w
    exact (D.cutoff_le_one w).trans_eq h.symm
  exact hmax.fderiv_eq_zero

theorem input_cutoff_plateau {X G : Type} [Fintype X] [AddCommGroup G] {n : ℕ}
    (D : ChartTransfer X G n) (T : Periods G) (o : Lattice) (R : ℕ)
    (q : Config G n) (b : ℝ) (hb : 0 < b)
    (hnoise : D.noise = spinNoise b)
    (hlift : ∀ x, ∃ y ∈ spinWindow o R, D.label x = T.proj y)
    (hgood : spinGood b 3 (spinRestrict T (spinWindow o R) q))
    (hparent : ‖(q (T.proj o) : Amb n) - (D.pole : Amb n)‖ ≤
      spinNoise b * Real.log b / 3)
    (hscale : 2 * (R : ℝ) * (3 * Real.log b ^ 2) + Real.log b / 3 ≤ D.σ^16) :
    (∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) ∧
      D.cutoff (D.coords (ambientConfig q)) = 1 := by
  have hnear (x : X) : ‖(q (D.label x) : Amb n) - (D.pole : Amb n)‖ ≤
      D.noise * D.σ^16 := by
    obtain ⟨y,hy,he⟩ := hlift x
    have hq := SpinOutput.output_chord (spinRestrict T (spinWindow o R) q) hgood
      ⟨y,hy⟩
    rw [hnoise, he]
    calc
      _ ≤ ‖(q (T.proj y) : Amb n) - q (T.proj o)‖ +
          ‖(q (T.proj o) : Amb n) - (D.pole : Amb n)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (R : ℝ) * (3 * spinNoise b * Real.log b^2) +
          spinNoise b * Real.log b / 3 := add_le_add hq hparent
      _ = spinNoise b * (2 * (R : ℝ) * (3 * Real.log b^2) + Real.log b/3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (SpinPredictionBounds.noise_pos hb).le
  refine ⟨fun x => height_of_small_chord _ _ ((hnear x).trans ?_), cutoff_one_of_small D q hnear⟩
  calc
    D.noise * D.σ^16 ≤ D.noise * (2 * D.σ^20) := by
      apply mul_le_mul_of_nonneg_left _ D.noise_pos.le
      exact (pow_le_pow_right₀ (by linarith [D.sigma_ge]) (show 16 ≤ 20 by decide)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    _ ≤ _ := D.small

end SigmaModel.SpinDivergence
