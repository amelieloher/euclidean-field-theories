module

public import SigmaModel.Proofs.FieldLocal.Local.Closed
public import SigmaModel.Proofs.FieldLocal.Local.SchwartzMultiplication
public import SigmaModel.Statements.FieldLocal.Versions
public import SigmaModel.Proofs.Field.Laws.SpinPaths
public import SigmaModel.Proofs.Field.Anchor.Nonzero

/-!
# `FieldLocalSpinPaths` (L487–L494, L8309–L8313)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

/-- Integrals of vector functions with real components have real components. -/
private theorem integral_components_im_eq_zero {n : ℕ}
    (F : E2 → EuclideanSpace ℂ (Fin n)) (c : Fin n) (h : ∀ x, (F x c).im = 0) :
    ((∫ x, F x) c).im = 0 := by
  by_cases hF : Integrable F
  · let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
      Complex.imCLM.comp
        ((EuclideanSpace.proj c : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ)
    have := L.integral_comp_comm hF
    have h0 : (fun x => L (F x)) = fun _ => 0 := funext h
    rw [h0, integral_zero] at this
    exact this.symm
  · rw [integral_undef hF]; simp

end FieldLocalProof

open FieldLocalProof

theorem FieldLocalSpinPaths.proof : FieldLocalSpinPaths.Stmt := by
  classical
  intro n hn h hh T ε hT hε χ hχ β R _ r B hR hrem Ω _ P _ q hq
  obtain ⟨hA, hAd, hne⟩ := FieldAnchorNonzero.proof n hn h hh β R r B hR hrem Ω P q hq
  have hs (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => (χ j x).re) :=
    Complex.reCLM.contDiff.comp ((χ j).smooth ⊤)
  have hc (j : ℕ) : HasCompactSupport (fun x => (χ j x).re) :=
    (hχ.compactSupport j).comp_left (g := Complex.re) (by simp)
  choose X hX hXc using fun j =>
    (FieldSpinPaths.proof n R β r B h hh T Ω P q hq).1 ε hε.le _ (hs j) (hc j)
  have hmem (o : Ω) :
      (∀ i j : ℕ, i < j → ∀ (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)),
        (X i o t).toDistr g = (X j o t).toDistr (SchwartzMap.smulLeftCLM ℂ (χ i) g)) ∧
      ∀ j (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)), (∀ x, (g x).im = 0) →
        ∀ c, ((X j o t).toDistr g c).im = 0 := by
    constructor
    · intro i j hij t g
      rw [hXc i o t g, hXc j o t]
      congr 1
      funext x
      congr 1
      rw [smul_apply]
      by_cases hx : x ∈ tsupport (χ i)
      · have : ((χ i x).re : ℂ) = χ i x := Complex.ext rfl (by simp [hχ.isReal i x])
        beta_reduce
        rw [hχ.oneOnSupport i j hij hx, this]; simp; ring
      · beta_reduce
        rw [image_eq_zero_of_notMem_tsupport hx]; simp
    · intro j t g hg c
      rw [hXc j o t g]
      apply integral_components_im_eq_zero
      intro x
      have : g x = ((g x).re : ℂ) := Complex.ext rfl (by simp [hg x])
      rw [this]
      simp [toC]
  let e : Amb n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1
  have he : e ∈ Metric.sphere (0 : Amb n) 1 := by simp [e]
  let V : Ω → Amb n := fun o =>
    if anchor β r B h (fun t => q t o) = 0 then e else anchorDir β r B h (fun t => q t o)
  have hV (o : Ω) : V o ∈ Metric.sphere (0 : Amb n) 1 := by
    by_cases ho : anchor β r B h (fun t => q t o) = 0
    · simp only [V, ite_eq_left ho]; exact he
    · simp only [V, ite_eq_right ho, mem_sphere_zero_iff_norm, anchorDir, norm_smul, norm_inv,
        norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ho)
  have hVm : Measurable V :=
    Measurable.ite (hA (measurableSet_singleton 0)) measurable_const hAd
  refine ⟨fun o => ⟨V o, hV o⟩, fun o => ⟨fun j => X j o, hmem o⟩,
    hVm.subtype_mk.prodMk ((measurable_iff _).mpr hX), hne, ?_, fun o j => hXc j o⟩
  filter_upwards [hne] with o ho
  exact ite_eq_right ho

end SigmaModel
