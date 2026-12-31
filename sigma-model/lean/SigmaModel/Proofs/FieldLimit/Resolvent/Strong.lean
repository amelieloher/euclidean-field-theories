module

public import SigmaModel.Proofs.FieldLimit.Resolvent.Energy
public import SigmaModel.Proofs.FieldLimit.Resolvent.Shifted
public import SigmaModel.Proofs.FieldLimit.Resolvent.Laplacian

/-! # FieldStrong (L8155–L8164) -/

public section

open scoped NNReal

namespace SigmaModel

open Bg.Spectrum

namespace FieldResolvent

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private theorem lap_add {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) :
    fieldLap (f + fieldLap f) = fieldLap f + fieldLap (fieldLap f) := by
  have hLap : ContDiff ℝ 2 (fieldLap f) := by
    unfold fieldLap
    rw [InnerProductSpace.laplacianWithin_univ]
    exact (contDiff_laplacian (m := 2) hf).neg
  funext x
  unfold fieldLap at *
  simp only [InnerProductSpace.laplacianWithin_univ] at *
  have h₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [Pi.add_apply, Pi.neg_apply, h₂.contDiffAt.laplacian_add hLap.contDiffAt]
  simp [add_comm]

private theorem correction (hP : IsFormCalculus G P) {T : ℝ} (hT : 0 < T)
    {x a : E} (ha : IsGenerator G x a) (y : E) {A : ℝ}
    (hb : ‖P (fieldDualSymbol T) (T • a - y)‖ ≤ A) :
    ∃ d : F, WithLp.toLp 2 (P (resolventSymbol T) (x + y) - x, d) ∈ G ∧
      ‖P (resolventSymbol T) (x + y) - x‖ ^ 2 + T * ‖d‖ ^ 2 ≤ A ^ 2 := by
  have he : P (resolventSymbol T) (y - T • a) =
      P (resolventSymbol T) (x + y) - x := by
    calc
      _ = P (resolventSymbol T) ((x + y) - (x + T • a)) := by congr 1; abel
      _ = _ := by rw [map_sub, generator_shifted_resolvent hP hT ha]
  obtain ⟨d, hd, henergy⟩ :=
    FieldResolventEnergy.proof E F G P hP T hT (y - T • a)
  rw [he] at hd henergy
  refine ⟨d, hd, henergy.trans_le ?_⟩
  rw [show y - T • a = -(T • a - y) by abel, map_neg, norm_neg]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end FieldResolvent

theorem FieldStrong.proof : FieldStrong.Stmt := by
  intro E _ _ _ F _ _ _ G P hP T hT Y f A B _ hB hf h₁ h₂
  obtain ⟨a, ha, hb⟩ := h₁
  obtain ⟨b, hc, hd⟩ := h₂
  let g := f + fieldLap f
  have hfirst := FieldResolvent.correction hP hT ha (Y (fieldLap f)) hb
  have hsecond := FieldResolvent.correction hP hT hc (Y (fieldLap g)) hd
  change (∃ d : F, WithLp.toLp 2 (fieldResolventTest P T Y f - Y f, d) ∈ G ∧
      ‖fieldResolventTest P T Y f - Y f‖ ^ 2 + T * ‖d‖ ^ 2 ≤ A ^ 2) ∧
    ∃ a : E, IsGenerator G (fieldResolventTest P T Y f) a ∧
      ‖T • a - fieldResolventTest P T Y (fieldLap f)‖ ≤ B
  constructor
  · simpa only [fieldResolventTest, map_add] using hfirst
  · obtain ⟨c, hgen, hres⟩ := shifted_resolvent_generator hP hT (Y g)
    refine ⟨c, hgen, ?_⟩
    have he : T • c - fieldResolventTest P T Y (fieldLap f) =
        Y g - fieldResolventTest P T Y g := by
      rw [hres, fieldResolventTest, fieldResolventTest]
      have hsum : g + fieldLap g = g + (fieldLap f + fieldLap (fieldLap f)) := by
        rw [show fieldLap g = fieldLap f + fieldLap (fieldLap f) from
          FieldResolvent.lap_add hf]
      rw [hsum, Y.map_add g, map_add (P (resolventSymbol T))]
      abel
    rw [he, norm_sub_rev]
    obtain ⟨d, _, hbound⟩ := hsecond
    have hnorm : ‖fieldResolventTest P T Y g - Y g‖ ^ 2 ≤ B ^ 2 := by
      have hnonneg : 0 ≤ T * ‖d‖ ^ 2 := by positivity
      change ‖P (resolventSymbol T) (Y g + Y (fieldLap g)) - Y g‖ ^ 2 +
        T * ‖d‖ ^ 2 ≤ B ^ 2 at hbound
      rw [fieldResolventTest, Y.map_add g]
      exact (le_add_of_nonneg_right hnonneg).trans hbound
    nlinarith [norm_nonneg (fieldResolventTest P T Y g - Y g)]

end SigmaModel
