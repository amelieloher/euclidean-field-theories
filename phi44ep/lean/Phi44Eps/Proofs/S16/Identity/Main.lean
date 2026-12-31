module

public import Phi44Eps.Statements.S16.Identity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Noise
import Phi44Eps.Proofs.S16.Identity.Pointwise
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Form
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The two-scale identity

Paper `paper/phi44eps.tex`, Proposition 16.4 (line 6311). All terms are integrals of products of two square integrable functions of the pair `(h_ρ,η)`, so they converge; the identity is
the mean over `h_ρ` of the identity for `h_ρ = k` (`identity_at`). The term `I_mob` is bounded with `θ⁻¹ D_{ρ,R} ≤ 2(s₀/ρ)^α Σ_ρ ≤ 2(s₀/ρ)^α Σ_R` and the inequality of Cauchy and Schwarz.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace TwoScale

open ObsForm ObsResponse

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- A function `f k η` that agrees for every `k` almost everywhere with an integrable function of the pair. -/
theorem tower_of {ρ : ℝ} {ν : Kernel M.Fld M.Fld} [IsMarkovKernel ν] (hν : ∀ k, ν k = M.etaLaw (.ofReal ρ) k) (hP : IsProbabilityMeasure (M.obsLaw ρ R h)) {f : M.Fld → M.Fld → ℝ} {g : M.Fld × M.Fld → ℝ}
    (hg : Integrable g (M.obsLaw ρ R h ⊗ₘ ν)) (hfg : ∀ k, f k =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => g (k, η)) :
    M.TowerIntegrable ρ R h f ∧ M.towerMean ρ R h f = ∫ p, g p ∂(M.obsLaw ρ R h ⊗ₘ ν) := by
  obtain ⟨h1, h2, h3⟩ := tower hg
  have e (k : M.Fld) : ∫ η, f k η ∂M.etaLaw (.ofReal ρ) k = ∫ η, g (k, η) ∂ν k := by rw [hν, integral_congr_ae (hfg k)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · filter_upwards [h1] with k hk
    rw [hν] at hk
    exact hk.congr (hfg k).symm
  · simpa only [e] using h2
  · simpa only [ObsModel.towerMean, e] using h3

private theorem integrable_form {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] {μ : Measure Ω} {V W : Ω → X → ℝ} (hV : ∀ x, MemLp (fun p => V p x) 2 μ) (hW : ∀ x, MemLp (fun p => W p x) 2 μ)
    (S : Matrix X X ℝ) : Integrable (fun p => V p ⬝ᵥ (S *ᵥ W p)) μ :=
  integrable_finsetSum _ fun x _ => (hV x).integrable_mul (memLp_finsetSum _ fun y _ => (hW y).const_mul (S x y))

/-- `|⟨a, D b⟩| ≤ ⟨a, D a⟩^{1/2} ⟨b, D b⟩^{1/2}`. -/
private theorem abs_form_le {X : Type*} [Fintype X] {D : Matrix X X ℝ} (hD : D.PosDef) (a b : X → ℝ) : |a ⬝ᵥ (D *ᵥ b)| ≤ √(a ⬝ᵥ (D *ᵥ a)) * √(b ⬝ᵥ (D *ᵥ b)) := by
  have h := discrim_le_zero (a := a ⬝ᵥ (D *ᵥ a)) (b := 2 * (a ⬝ᵥ (D *ᵥ b))) (c := b ⬝ᵥ (D *ᵥ b)) fun t => by
    have h1 := Forced.quad_nonneg hD (t • a + b)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, Forced.quad_symm hD b a] at h1
    linarith only [h1]
  rw [discrim] at h
  rw [← Real.sqrt_mul (Forced.quad_nonneg hD a)]
  exact Real.abs_le_sqrt (by linarith only [h])

private theorem form_le {A B : M.Mat} (hAB : A ≤ B) (a : M.Fld) : a ⬝ᵥ (A *ᵥ a) ≤ a ⬝ᵥ (B *ᵥ a) := by
  have h1 := (Matrix.le_iff.1 hAB).dotProduct_mulVec_nonneg a
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  exact sub_nonneg.1 h1

private theorem window_posDef (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 0 < ρ) (hρR : .ofReal ρ < R) : (M.window ρ R).PosDef :=
  ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hρ hρR

/-- `|θ⁻¹⟨a, D_{ρ,R} b⟩| ≤ 2(s₀/ρ)^α ⟨a,Σ_ρ a⟩^{1/2} ⟨b,Σ_R b⟩^{1/2}` (line 6355). -/
private theorem abs_mob_le (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hρR : .ofReal ρ < R) (a b : M.Fld) :
    |M.θ⁻¹ * (a ⬝ᵥ (M.window ρ R *ᵥ b))| ≤ 2 * (M.s₀ / ρ) ^ M.α * (√(a ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ a)) * √(b ⬝ᵥ (M.mobility R *ᵥ b))) := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hθ := θ_pos hM
  have hq : 0 ≤ (M.s₀ / ρ) ^ M.α := Real.rpow_nonneg (div_pos h0 hρ0).le _
  obtain ⟨-, h2, h3⟩ := obsMobilityForm M hM ρ R (by linarith) hρR.le
  have hd : 0 ≤ 2 * M.d ρ := by
    rw [Mobility.d_eq h0 hρ0]
    positivity
  have a1 : a ⬝ᵥ (M.window ρ R *ᵥ a) ≤ 2 * M.d ρ * (a ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ a)) := by simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using form_le h3 a
  have b1 : b ⬝ᵥ (M.window ρ R *ᵥ b) ≤ 2 * M.d ρ * (b ⬝ᵥ (M.mobility R *ᵥ b)) := by
    have c1 : b ⬝ᵥ (M.window ρ R *ᵥ b) ≤ 2 * M.d ρ * (b ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ b)) := by simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using form_le h3 b
    have c2 : 2 * (b ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ b)) ≤ 2 * (b ⬝ᵥ (M.mobility R *ᵥ b)) := by simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using form_le h2 b
    exact c1.trans (mul_le_mul_of_nonneg_left (by linarith only [c2]) hd)
  rw [abs_mul, abs_of_pos (inv_pos.2 hθ), inv_mul_le_iff₀ hθ]
  calc |a ⬝ᵥ (M.window ρ R *ᵥ b)| ≤ √(a ⬝ᵥ (M.window ρ R *ᵥ a)) * √(b ⬝ᵥ (M.window ρ R *ᵥ b)) := abs_form_le (window_posDef hM hρ0 hρR) a b
    _ ≤ √(2 * M.d ρ * (a ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ a))) * √(2 * M.d ρ * (b ⬝ᵥ (M.mobility R *ᵥ b))) := by gcongr
    _ = √(2 * M.d ρ) * √(2 * M.d ρ) * (√(a ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ a)) * √(b ⬝ᵥ (M.mobility R *ᵥ b))) := by
        rw [Real.sqrt_mul hd, Real.sqrt_mul hd]
        ring
    _ = _ := by
        rw [Real.mul_self_sqrt hd, Mobility.d_eq h0 hρ0]
        ring

/-- The law of `h_ρ` and the laws of `η` given `h_ρ`. -/
theorem exists_kernel (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hρR : .ofReal ρ < R) :
    IsProbabilityMeasure (M.obsLaw ρ R h) ∧ ∃ ν : Kernel M.Fld M.Fld, IsMarkovKernel ν ∧ (∀ k, ν k = M.etaLaw (.ofReal ρ) k) ∧ M.etaLaw R h = ν ∘ₘ M.obsLaw ρ R h := by
  obtain ⟨ν, h1, h2, h3⟩ := exists_etaKernel hM (ρ := ρ) (by linarith [hM.s₀_pos])
  exact ⟨ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 ρ R h, ν, h1, h2, h3 R h hb.chain hρR.le⟩

end TwoScale

open TwoScale ObsForm ObsResponse

/-- **Proposition 16.4, Two-scale identity** (`Phi44Eps.TwoScaleIdentity.Stmt`, line 6311). -/
theorem twoScaleIdentity : Phi44Eps.TwoScaleIdentity.Stmt := by
  intro M hM R h hR ρ hρ hρR κ κ' hκ hκ' b v hv
  have hb := hR.base
  have hρ' : M.s₀ < ρ := by linarith [hM.s₀_pos]
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := exists_kernel hM hb hρ hρR
  obtain ⟨Y, W, hY, hW, eY, eW⟩ := exists_joint hM hρ hκ' hv.measurable hν hv.integrable
  have hU := slow_hasGradient hM hb hκ b
  have hg (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => M.slowGrad R h κ b p.2 x) 2 (M.obsLaw ρ R h ⊗ₘ ν) := memLp_snd (hmix ▸ memLp_gradient hM hU x)
  have hv' (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => v p.1 x) 2 (M.obsLaw ρ R h ⊗ₘ ν) := by
    have hm : Measurable fun k => v k x := (measurable_pi_apply x).comp hv.measurable
    refine memLp_fst (f := fun k => v k x) ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hv.integrable.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun k => ?_)))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun z => v k z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)
  have hZ := (memLp_hatNoise hM hb (by linarith [hM.s₀_pos]) hρR hν (measurable_slowGrad R h κ b) (memLp_gradient hM hU)).1
  intro fluxTerm respTerm crossTerm energyTerm
  -- the terms as integrals for the law of the pair
  obtain ⟨t1, -⟩ := tower_of hν hP (f := fluxTerm) (integrable_form hv' hg (M.mobility R)) fun k => .rfl
  obtain ⟨t2, -⟩ := tower_of hν hP (f := fun k η => M.slowGrad (.ofReal ρ) k κ' (v k) η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad R h κ b η)) (integrable_form hW hg (M.mobility (.ofReal ρ))) fun k => by
    filter_upwards [eW k] with η h1
    rw [h1]
  obtain ⟨t3, e3⟩ := tower_of hν hP (f := fun k η => M.slowGrad (.ofReal ρ) k κ' (v k) η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad (.ofReal ρ) k κ' (v k) η)) (integrable_form hW hW (M.mobility (.ofReal ρ))) fun k => by
    filter_upwards [eW k] with η h1
    rw [h1]
  obtain ⟨t4, -⟩ := tower_of hν hP (f := M.noiseIntegrand ρ R h κ' v (M.slowGrad R h κ b)) (hY.integrable_mul hZ) fun k => by
    filter_upwards [eY k] with η h1
    rw [ObsModel.noiseIntegrand, h1]
    rfl
  obtain ⟨t5, e5⟩ := tower_of hν hP (f := M.mobIntegrand ρ R h κ κ' v b) ((integrable_form hW hg (M.window ρ R)).const_mul M.θ⁻¹) fun k => by
    filter_upwards [eW k] with η h1
    rw [ObsModel.mobIntegrand, h1]
  obtain ⟨t6, -⟩ := tower_of hν hP (f := fun k η => b ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad (.ofReal ρ) k κ' (v k) η)) (integrable_form (V := fun _ => b) (fun x => memLp_const _) hW (M.mobility (.ofReal ρ))) fun k => by
    filter_upwards [eW k] with η h1
    rw [h1]
  have hresp : Integrable respTerm (M.obsLaw ρ R h) := by
    refine (t6.2.const_mul κ'⁻¹).congr (.of_forall fun k => ?_)
    have hbk := MeanDeriv.isBase_ofReal hM hρ' k
    have h1 := ((slowPartForm M hM _ k hbk κ' hκ' (v k)).2.2.2.1 b).1
    change κ'⁻¹ * M.energy (.ofReal ρ) k (fun _ => b) (M.slowGrad (.ofReal ρ) k κ' (v k)) = M.response (.ofReal ρ) k κ' (v k) b
    rw [← h1, inv_mul_cancel_left₀ hκ'.ne', response_symm hM hbk hκ']
  refine ⟨t1, hresp, t2.2, t3.2, t4, t5, ?_, ?_⟩
  · -- the mean over `h_ρ` of the identity for `h_ρ = k`
    have key : ∀ᵐ k ∂M.obsLaw ρ R h, ∫ η, fluxTerm k η ∂M.etaLaw (.ofReal ρ) k = κ * respTerm k + (1 - κ / κ') * crossTerm k + ∫ η, M.mobIntegrand ρ R h κ κ' v b k η ∂M.etaLaw (.ofReal ρ) k -
        ∫ η, M.noiseIntegrand ρ R h κ' v (M.slowGrad R h κ b) k η ∂M.etaLaw (.ofReal ρ) k := by
      filter_upwards [((obsOrderFreezing M hM R h hR ρ hρ hρR.le).2 _ _ hU).1, t1.1, t2.1, t5.1, t4.1] with k h1 h2 h3 h4 h5
      exact identity_at hM hb hρ' hρR hκ' b (v k) k h1 h2 h3 h4 h5
    have i1 : Integrable (fun k => κ * respTerm k) (M.obsLaw ρ R h) := hresp.const_mul κ
    have i2 : Integrable (fun k => (1 - κ / κ') * crossTerm k) (M.obsLaw ρ R h) := t2.2.const_mul (1 - κ / κ')
    have i12 : Integrable (fun k => κ * respTerm k + (1 - κ / κ') * crossTerm k) (M.obsLaw ρ R h) := i1.add i2
    have i123 : Integrable (fun k => κ * respTerm k + (1 - κ / κ') * crossTerm k + ∫ η, M.mobIntegrand ρ R h κ κ' v b k η ∂M.etaLaw (.ofReal ρ) k) (M.obsLaw ρ R h) := i12.add t5.2
    rw [ObsModel.towerMean, integral_congr_ae key, integral_sub i123 t4.2, integral_add i12 t5.2, integral_add i1 i2, integral_const_mul, integral_const_mul]
    rfl
  · -- the bound of the mobility term
    have hn1 (p : M.Fld × M.Fld) : 0 ≤ W p ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ W p) := Forced.quad_nonneg (mobility_posDef hM (MeanDeriv.isBase_ofReal hM hρ' 0)) _
    have hn2 (p : M.Fld × M.Fld) : 0 ≤ M.slowGrad R h κ b p.2 ⬝ᵥ (M.mobility R *ᵥ M.slowGrad R h κ b p.2) := Forced.quad_nonneg (mobility_posDef hM hb) _
    have hroot {f : M.Fld × M.Fld → ℝ} (h0 : ∀ p, 0 ≤ f p) (hf : Integrable f (M.obsLaw ρ R h ⊗ₘ ν)) : MemLp (fun p => √(f p)) 2 (M.obsLaw ρ R h ⊗ₘ ν) := by
      refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 ?_
      simpa only [Real.sq_sqrt (h0 _)] using hf
    have j1 := integrable_form hW hW (M.mobility (.ofReal ρ))
    have j2 := integrable_form hg hg (M.mobility R)
    have m1 := hroot hn1 j1
    have m2 := hroot hn2 j2
    have e1 : ∫ k, energyTerm k ∂M.obsLaw ρ R h = ∫ p, W p ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ W p) ∂(M.obsLaw ρ R h ⊗ₘ ν) := e3
    have e2 : M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) = ∫ p, M.slowGrad R h κ b p.2 ⬝ᵥ (M.mobility R *ᵥ M.slowGrad R h κ b p.2) ∂(M.obsLaw ρ R h ⊗ₘ ν) := by
      have h1 := (gradientUnique M hM R h hb _ _ _ _ hU hU).2.2.1
      rw [hmix] at h1
      rw [ObsModel.energy, ← (tower j2).2.2, integral_mean h1, ← hmix]
    have hq : 0 ≤ 2 * (M.s₀ / ρ) ^ M.α := mul_nonneg zero_le_two (Real.rpow_nonneg (div_pos hM.s₀_pos (hM.s₀_pos.trans hρ')).le _)
    have h3 := (le_abs_self _).trans (abs_integral_mul_le m1 m2)
    simp only [Real.sq_sqrt (hn1 _), Real.sq_sqrt (hn2 _)] at h3
    rw [ObsModel.mobTerm, e5, e1, e2, mul_assoc]
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((integrable_form hW hg (M.window ρ R)).const_mul M.θ⁻¹).abs ((m1.integrable_mul m2).const_mul (2 * (M.s₀ / ρ) ^ M.α)) fun p => ?_).trans ?_)
    · exact abs_mob_le hM hρ hρR (W p) _
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h3 hq

end Phi44Eps.Proofs
