module

public import SigmaModel.Proofs.Spin.ErrorFields.HarmonicDerivative
public import SigmaModel.Proofs.Spin.ErrorFields.Readout
public import SigmaModel.Proofs.Spin.ErrorFields.Weights

/-!
# The affine envelope of a projected chart source (L3574).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open Bg SpinContraction SpinLinearBounds LiftFlatScore SpinGrouped
open scoped RealInnerProductSpace ENNReal

/-- Chord from the fixed chart pole, with its unscaled coordinate norm. -/
theorem chart_chord_from_pole {n : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {X : Type} (e : Sph n) (g σ : ℝ), 0 ≤ g → 0 < σ →
      g*(2*σ^20) ≤ 1/2 → ∀ (z : X × Fin n → ℝ) (x : X),
      ‖(spinChartReadAmbient e g σ z x : Amb n) - e‖ ≤
        C*g*∑ j : Fin n, |z (x,j)| := by
  obtain ⟨C,hC,h⟩ := chart_chord_le (n := n)
  refine ⟨C,hC,?_⟩
  intro X e g σ hg hσ hsmall z x
  let v : Amb n := WithLp.toLp 2 (fun j => z (x,j))
  have h0 : (spinChartPoint e g σ (spinChartProject e
      (fun j : Unit × Fin n => (0 : Amb n) j.2) ()) : Amb n) = e := by
    rw [chartPoint_eq_clipped_graph e hσ (by
      rw [abs_of_nonneg hg]
      exact hsmall.trans_lt (by norm_num))]
    have hz : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 := by ext j; rfl
    simp [spinChartProject, spinGraphChart, spinChartClip, spinProj, hz]
  have hch := h e g σ hσ (by rwa [abs_of_nonneg hg]) v 0
  change ‖(spinChartPoint e g σ (spinChartProject e (fun j : Unit × Fin n => v j.2) ()) :
    Amb n) - _‖ ≤ _ at hch
  dsimp only at hch
  rw [h0, sub_zero, abs_of_nonneg hg] at hch
  have hnorm : ‖v‖ ≤ ∑ j : Fin n, |z (x,j)| := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff).2
    refine ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
    simpa [v, Real.norm_eq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun j : Fin n => |z (x,j)|) (fun _ _ => abs_nonneg _))
  exact hch.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hC hg))

/-- The projected scalar source has derivative envelope with one factor of noise
from the chart differential and one factor from the fixed-pole chord. -/
theorem projected_chart_source {S X : Type} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] {n l : ℕ}
    (hn : 3 ≤ n) (hl : 1 ≤ l) (e : Sph n) (ι : S → X)
    (g σ : ℝ) (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g*(2*σ^20) ≤ 1/2)
    (F : (S → Amb n) → Tensor n l) (hF : SpinCOne F)
    (row w : S → ℝ) (hw : ∀ y, 0 ≤ w y)
    (R C D B V : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (_hB : 0 ≤ B) (hV : 0 ≤ V)
    (hr : ∑ y, |row y| ≤ R) (hmass : ∑ y, row y = 1)
    (hrow : ∀ y, |row y| ≤ D*w y)
    (hproj : ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ R →
      |inner ℝ (fderiv ℝ (selectedHarmonic l) v u) (harmonic l e)| ≤
        C * ‖v-e‖ * ‖u‖)
    (hrem : ∀ q : Config S n, ∀ y, spinSiteDeriv (F-spinLinear l row) q y ≤
      ENNReal.ofReal (g*w y))
    (hch : ∀ z : X × Fin n → ℝ, ∀ x : X,
      ‖(spinChartReadAmbient e g σ z x : Amb n)-e‖ ≤ B*g*∑ j : Fin n, |z (x,j)|)
    (hv : ∀ (z v : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ V* |g| * ‖siteVector x v‖) :
    let f := fun z => inner ℝ (F (fun y => spinChartReadAmbient e g σ z (ι y)))
      (harmonic l e)
    let a := fun i : X × Fin n => V*g^2 * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), w y
    let b := fun i : X × Fin n =>
      C*D*B * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), |row y|
    ContDiff ℝ 1 f ∧ ∀ z i, |coordDeriv i f z| ≤ a i * (1 + ∑ j, b j * |z j|) := by
  intro f a b
  let proj := fun v => inner ℝ (F v) (harmonic l e)
  let Q := fun z : X × Fin n → ℝ => fun y : S => spinChartReadAmbient e g σ z (ι y)
  let m := fun (q : Config S n) y => g*w y + C * |row y| * ∑ x, |row x| * ‖(q x : Amb n)-e‖
  have hprojC : SpinCOne proj := by
    simpa [proj] using project_cOne F hF 0 (harmonic l e)
  have hd (q : Config S n) (y : S) : spinSiteDeriv proj q y ≤ ENNReal.ofReal (m q y) :=
    projected_site_bound hC hproj hn hl row hr hmass F hF q e y _ (mul_nonneg hg (hw y))
      (hrem q y)
  obtain ⟨hf,hh⟩ := variable_source_derivative e g σ hg hσ hsmall ι proj hprojC m
    (fun q y => add_nonneg (mul_nonneg hg (hw y)) (by positivity)) hd V hV hv
  refine ⟨hf, fun z i => (hh z i).trans ?_⟩
  have hsum : ∑ x, |row x| * ‖(Q z x : Amb n)-e‖ ≤
      B*g * ∑ j : X × Fin n, (∑ y ∈ Finset.univ.filter (fun y => ι y = j.1), |row y|) * |z j| := by
    calc
      _ ≤ ∑ x, |row x| * (B*g*∑ j : Fin n, |z (ι x,j)|) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hch z (ι x)) (abs_nonneg _)
      _ = _ := by
        have he (j : Fin n) : ∑ x : S, |row x| * |z (ι x,j)| =
            ∑ y : X, (∑ x ∈ Finset.univ.filter (fun x => ι x = y), |row x|) * |z (y,j)| := by
          simp only [Finset.sum_filter, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_eq_single (ι x)]
          · simp
          · intro y _ hy
            simp [Ne.symm hy]
          · simp
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← he]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
        ring
  have hfactor : ∑ j, b j * |z j| =
      C*D*B*∑ j : X × Fin n, (∑ y ∈ Finset.univ.filter
        (fun y => ι y = j.1), |row y|) * |z j| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    ring
  have hm' (y : S) : m (Q z) y ≤ g*w y*(1+∑ j, b j* |z j|) := by
    dsimp [m]
    rw [hfactor]
    calc
      _ ≤ g*w y + C*(D*w y)*(B*g*∑ j : X × Fin n,
          (∑ t ∈ Finset.univ.filter (fun t => ι t = j.1), |row t|) * |z j|) :=
        add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (hrow y) hC)
          hsum (Finset.sum_nonneg fun _ _ => by positivity)
          (mul_nonneg hC (mul_nonneg hD (hw y))))
      _ = _ := by ring
  change V*g*∑ y ∈ Finset.univ.filter (fun y => ι y=i.1), m (Q z) y ≤ _
  calc
    _ ≤ V*g*∑ y ∈ Finset.univ.filter (fun y => ι y=i.1), g*w y*(1+∑ j, b j* |z j|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hm' y) (mul_nonneg hV hg)
    _ = _ := by
      dsimp [a]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

end SigmaModel.SpinErrorFieldsBounds

