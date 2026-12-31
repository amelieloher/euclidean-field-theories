module

public import Phi44Eps.Proofs.S9.LinearEquation.Amplitude
public import Phi44Eps.Statements.S9.Transfer
public import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Values of a function of the source at integrals of unit tests

Paper `paper/phi44eps.tex`, lines 3246 and 3270. In units of `r`, the directions are integrals `∫ a_i(b) (q_{i,b})^r db` of unit tests `q_{i,b}` at `b`. A functional of the source and of the directions is bounded by a function `G` of the centres
(`IsBoundedBy`), if its value at such directions is at most `∫ ∏|a_i(b_i)| G(b) (1+max_i [f]_{b_i})^{40ℓ} db`. By `JetSeriesIntegral.Stmt`, applied to the tests after an orthogonal transformation, the values of `T_r` in situation (a) are bounded in this
sense by the integrand of the norm (`twoLawValue_bounded`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

variable {l : ℕ} {ε : ℝ}

/-- `f^r` for functions on `ℝ³`. -/
@[expose] noncomputable def scaled (ε r : ℝ) (f : Space → ℝ) : Space → ℝ := pointSource ε r (fun x => x) f

/-- Directions `v_i = ∫ a_i(b) (q_{i,b})^r db`: the weights are bounded by an exponential, the `q_{i,b}` are unit tests at `b`. -/
structure IsFamily (a : Fin l → Space → ℝ) (q : Fin l → Space → Space → ℝ) : Prop where
  decay : ∃ A c : ℝ, 0 < c ∧ ∀ i b, |a i b| ≤ A * Real.exp (-(c * ‖b‖))
  measurable_weight : ∀ i, Measurable (a i)
  test : ∀ i b, IsUnitTest b (q i b)
  measurable_test : ∀ i, Measurable (Function.uncurry (q i))

/-- The directions of a family in units of `r`. -/
@[expose] noncomputable def direction (ε r : ℝ) (a : Fin l → Space → ℝ) (q : Fin l → Space → Space → ℝ) : Fin l → Space → ℝ := fun i x => ∫ b, a i b * scaled ε r (q i b) x

/-- The functional `Φ` of the source and of `ℓ` directions is bounded, in units of `r`, by the function `G` of the centres. -/
@[expose] def IsBoundedBy (ε r : ℝ) (Φ : (Space → ℝ) → (Fin l → Space → ℝ) → ℝ) (G : (Fin l → Space) → ℝ≥0∞) : Prop :=
  ∀ f, IsC2Source f → ∀ a q, IsFamily a q → ENNReal.ofReal |Φ (scaled ε r f) (direction ε r a q)| ≤ ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal |a i (b i)|) * (G b * amp f b)

/-! ### Units -/

theorem lawSource_scaled {N : Fin 2 → ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (i : Fin 2) {r : ℝ} (hN : 0 < N i) (hr : 0 < r) (f : Space → ℝ) :
    lawSource ε N O i (scaled ε r f) = unitSource ε (N i * r) (f ∘ O i) := by
  funext x
  simp only [lawSource, unitSource, scaled, pointSource, Function.comp_apply, scaledSite, map_smul, smul_smul]
  rw [Real.mul_rpow hN.le hr.le, mul_inv, mul_comm r⁻¹]
  ring

theorem lawSource_direction {N : Fin 2 → ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (i : Fin 2) {r : ℝ} (hN : 0 < N i) (hr : 0 < r) (a : Fin l → Space → ℝ) (q : Fin l → Space → Space → ℝ) (j : Fin l) :
    lawSource ε N O i (direction ε r a q j) = fun x => ∫ b, a j b * unitSource ε (N i * r) (q j b ∘ O i) x := by
  funext x
  rw [lawSource, unitSource, Function.comp_apply, direction, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  rw [← lawSource_scaled O i hN hr, lawSource, unitSource, Function.comp_apply]
  ring

/-! ### One jet, composed with an orthogonal transformation -/

private theorem jet_smul {T : SourceJet} {h : Field} (hT : Transfer.IsLinearAt T l h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) (c : ℝ) : T l h (fun i => c • q i) = c ^ l * T l h q := by
  rw [← (Transfer.jetSeries_eq_of_linear hT hq).2, ← (Transfer.jetSeries_eq_of_linear hT fun i => (hq i).subset (Function.support_const_smul_subset c _)).2, jetSeries, jetSeries, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [jetTerm, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

/-- `JetSeriesIntegral.Stmt` for tests that are composed with an orthogonal transformation `O`: `9⁻¹ q_{Ob} ∘ O` is a unit test at `b`. -/
theorem jetSeries_rotate (H : JetSeriesIntegral.Stmt) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {M : ℝ} (hM : 1 ≤ M) (O : Space ≃ₗᵢ[ℝ] Space) {T : SourceJet} (hl : 1 ≤ l) (hT : ∀ h, IsSource h → Transfer.IsLinearAt T l h)
    (hfin : jetNorm ε M T l < ⊤) {f : Space → ℝ} (hf : IsC2Source f) {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ} (haq : IsFamily a q) :
    Summable (jetTerm T (unitSource ε M (f ∘ O)) fun i x => ∫ b, a i b * unitSource ε M (q i b ∘ O) x) ∧
    Integrable (fun b : Fin l → Space => (∏ i, a i (b i)) * T l (unitSource ε M (f ∘ O)) fun i => unitSource ε M (q i (b i) ∘ O)) ∧
    jetSeries T (unitSource ε M (f ∘ O)) (fun i x => ∫ b, a i b * unitSource ε M (q i b ∘ O) x) =
      ∫ b : Fin l → Space, (∏ i, a i (b i)) * T l (unitSource ε M (f ∘ O)) fun i => unitSource ε M (q i (b i) ∘ O) := by
  obtain ⟨A, c, hc, hab⟩ := haq.decay
  have hs : IsSource (unitSource ε M (f ∘ O)) := Transfer.isSource_unitSource hM (source_rotate O hf)
  let a' : Fin l → Space → ℝ := fun i b => 9 * a i (O b)
  let q' : Fin l → Space → Space → ℝ := fun i b z => 9⁻¹ * q i (O b) (O z)
  have hmul (i : Fin l) (b : Space) (x : Site) : a' i b * unitSource ε M (q' i b) x = a i (O b) * unitSource ε M (q i (O b) ∘ O) x := by
    simp only [a', q', unitSource, Function.comp_apply]
    ring
  have hO : MeasurePreserving (O : Space → Space) := O.measurePreserving
  have he : MeasurableEmbedding (O : Space → Space) := O.toHomeomorph.measurableEmbedding
  have hv : (fun (i : Fin l) (x : Site) => ∫ b, a' i b * unitSource ε M (q' i b) x) = fun i x => ∫ b, a i b * unitSource ε M (q i b ∘ O) x := by
    funext i x
    simp only [hmul]
    exact hO.integral_comp he fun b => a i b * unitSource ε M (q i b ∘ O) x
  have hP : MeasurePreserving (fun (b : Fin l → Space) i => O (b i)) := volume_preserving_pi fun _ => hO
  have hPe : MeasurableEmbedding fun (b : Fin l → Space) i => O (b i) := (MeasurableEquiv.piCongrRight fun _ : Fin l => O.toHomeomorph.toMeasurableEquiv).measurableEmbedding
  let F : (Fin l → Space) → ℝ := fun b => (∏ i, a i (b i)) * T l (unitSource ε M (f ∘ O)) fun i => unitSource ε M (q i (b i) ∘ O)
  have hF (b : Fin l → Space) : (∏ i, a' i (b i)) * T l (unitSource ε M (f ∘ O)) (fun i => unitSource ε M (q' i (b i))) = F fun i => O (b i) := by
    have h1 : (fun i => unitSource ε M (q' i (b i))) = fun i => (9 : ℝ)⁻¹ • unitSource ε M (q i (O (b i)) ∘ O) := by
      funext i x
      simp only [q', unitSource, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      ring
    have h2 := (jet_smul (hT _ hs) (fun i => Transfer.finite_unitSource (ε := ε) (one_pos.trans_le hM) (compact_rotate O (KernelNorm.unitTest_compact (haq.test i (O (b i)))))) (9 : ℝ)⁻¹)
    simp only [F, a']
    rw [h1, h2, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have h9 : (9 : ℝ) ^ l * 9⁻¹ ^ l = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    linear_combination ((∏ i, a i (O (b i))) * T l (unitSource ε M (f ∘ O)) fun i => unitSource ε M (q i (O (b i)) ∘ O)) * h9
  obtain ⟨k1, k2, k3⟩ := H ε hε M hM T l hl (fun h hh => hT h hh) hfin _ hs (9 * A) c a' q' hc (fun i => ((haq.measurable_weight i).comp O.continuous.measurable).const_mul 9)
    (fun i b => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9), mul_assoc, ← O.norm_map b]
      exact mul_le_mul_of_nonneg_left (hab i (O b)) (by norm_num))
    (fun i b => by simpa using test_rotate O (haq.test i (O b)))
    fun i => ((haq.measurable_test i).comp ((O.continuous.measurable.comp measurable_fst).prodMk (O.continuous.measurable.comp measurable_snd))).const_mul _
  simp only [hv, hF] at k1 k2 k3
  exact ⟨k1, (hP.integrable_comp_emb hPe).1 k2, k3.trans (hP.integral_comp hPe F)⟩

end Phi44Eps.Proofs.LinearEq
