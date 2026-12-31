module

public import YMFlow.M456.Proofs.QuadTransfer.Energy
public import YMFlow.M456.Proofs.QuadTransfer.Rho3
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc10

/-!
# l.quadtransfer: the residual at a level of the flow

At a level `m` of the flow, `μ_m = e^{-H_m}·Haar`. For a smooth `Φ` and a smooth `f`, Bochner's formula gives the
divergence `g` of `∂Φ` with `E g² ≤ B⁺` and `E(g - α(f - Ef))² ≤ α² Var f - 2α E⟨∂f, ∂Φ⟩ + B⁺`
(`residual_bound`). The plaquette variable `F = ρ(U(p))` is a word sum (`plaqRho_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem cmp_gradField {L : ℕ+} {Φ : Field (Torus L) (SU N) → ℝ} (hΦ : HS.IsSmooth Φ)
    (U : Field (Torus L) (SU N)) (a : HS.VecIdx (Link (Torus L)) N) : cmp (gradField Φ U) a = vD Φ a U :=
  cmp_grad hΦ U a

/-- `⟨∂f, ∂Φ⟩ = Σ_c R_c f R_c Φ`. -/
theorem gradPair_gradField {L : ℕ+} {f Φ : Field (Torus L) (SU N) → ℝ} (hf : HS.IsSmooth f)
    (hΦ : HS.IsSmooth Φ) (U : Field (Torus L) (SU N)) :
    HS.gradPair f U (gradField Φ U) = ∑ c, vD f c U * vD Φ c U := by
  rw [gradPair_eq hf]
  exact Finset.sum_congr rfl fun c _ => by rw [cmp_gradField hΦ]; rfl

/-- **The residual at a level.** -/
theorem residual_bound (hB : _root_.YMFlow.M2.HSForm.Bochner N) (hS : _root_.YMFlow.M2.HSSquare.Stmt N)
    (Fl : Flow K) (m : ℕ) (hm : Fl.Def m) (hH : HS.IsSmooth (Fl.energyAt m hm))
    {Φ : Field (Torus (Fl.side m)) (SU N) → ℝ} (hΦ : HS.IsSmooth Φ) (α : ℝ)
    {f : Field (Torus (Fl.side m)) (SU N) → ℝ} (hf : HS.IsSmooth f) :
    ∃ g : Field (Torus (Fl.side m)) (SU N) → ℝ, IsDivergence (Fl.law m hm) (gradField Φ) g ∧
      ∫ U, g U ^ 2 ∂(Fl.law m hm) ≤
        max (∫ U, bochnerInt (Fl.energyAt m hm) (gradField Φ) U ∂(Fl.law m hm)) 0 ∧
      ∫ U, (g U - α * (f U - ∫ V, f V ∂(Fl.law m hm))) ^ 2 ∂(Fl.law m hm) ≤
        α ^ 2 * ∫ U, (f U - ∫ V, f V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm) -
          2 * α * ∫ U, ∑ c, vD f c U * vD Φ c U ∂(Fl.law m hm) +
          max (∫ U, bochnerInt (Fl.energyAt m hm) (gradField Φ) U ∂(Fl.law m hm)) 0 := by
  haveI : IsProbabilityMeasure (Fl.law m hm) := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hμ : Fl.law m hm = (HS.haar (Link (Torus (Fl.side m))) N).withDensity
      (fun U => ENNReal.ofReal (Real.exp (-(Fl.energyAt m hm) U))) :=
    (YMFlow.Lib.Misc.isEnergy_energyAt Fl m hm).2
  have hX : ∀ a : HS.VecIdx (Link (Torus (Fl.side m))) N,
      HS.IsSmooth (fun U => inner ℝ (gradField Φ U a.1) (lieBasis N a.2)) := fun a => by
    have : (fun U => inner ℝ (gradField Φ U a.1) (lieBasis N a.2)) = vD Φ a :=
      funext fun U => cmp_gradField hΦ U a
    rw [this]
    exact isSmooth_vD hΦ a
  have hfc : Continuous f := YMFlow.Lib.Haar.IsSmooth.continuous hf
  have hαf : MemLp (fun U => α * f U) 2 (Fl.law m hm) := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hfc.continuousOn
    refine MemLp.of_bound (hfc.const_mul α).aestronglyMeasurable (|α| * C)
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC U (Set.mem_univ _)) (abs_nonneg _)
  obtain ⟨g, hg, hg2, hres⟩ := energy_bound hB hS hH hμ hX (fun U => α * f U) hαf
  refine ⟨g, hg, hg2, ?_⟩
  have hint : Integrable f (Fl.law m hm) := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hfc.continuousOn
    exact Integrable.of_bound hfc.aestronglyMeasurable C (Filter.Eventually.of_forall fun U =>
      hC U (Set.mem_univ _))
  have e1 : ∫ U, (g U - α * (f U - ∫ V, f V ∂(Fl.law m hm))) ^ 2 ∂(Fl.law m hm) =
      ∫ U, (g U - (α * f U - ∫ V, α * f V ∂(Fl.law m hm))) ^ 2 ∂(Fl.law m hm) := by
    rw [integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  have e2 : ∫ U, (α * f U - ∫ V, α * f V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm) =
      α ^ 2 * ∫ U, (f U - ∫ V, f V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm) := by
    have hc : ∫ V, α * f V ∂(Fl.law m hm) = α * ∫ V, f V ∂(Fl.law m hm) := integral_const_mul α _
    calc ∫ U, (α * f U - ∫ V, α * f V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm)
        = ∫ U, α ^ 2 * (f U - ∫ V, f V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [hc]; ring)
      _ = _ := integral_const_mul _ _
  have e3 : ∫ U, α * f U * g U ∂(Fl.law m hm) = α * ∫ U, ∑ c, vD f c U * vD Φ c U ∂(Fl.law m hm) := by
    have h := hg.2.2 f hf
    simp only [gradPair_gradField hf hΦ] at h
    rw [h, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  rw [e1]
  refine hres.trans (le_of_eq ?_)
  rw [e2, e3]
  ring

end YMFlow.M456.Proofs.QuadTransfer
