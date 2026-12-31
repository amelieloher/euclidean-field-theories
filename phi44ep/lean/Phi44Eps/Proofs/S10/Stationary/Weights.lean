module

public import Phi44Eps.Proofs.S10.Stationary.Operations
public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Proofs.S7.Norms.Majorants
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Series.Kernel
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The operations of the flow on the running measures

Paper `paper/phi44eps.tex`, lines 1801–1838. The operations of `Operations.lean` for the weights of `P_R` and `μ_{n,R}`. The joins and the contacts of Lemma 7.3 are written with labels in `B ∪ {a}` and in `{1,…,2n} ∪ {a,b}`; the
cumulants do not depend on the order of the labels.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedStationary

open NormFlow

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {n : ℕ}

/-! ### The weights -/

theorem shapeLaw_running (n : ℕ) : shapeLaw R (shapeWeight ε g lam R : (Fin (2 * n) → Site) → ℝ) = runningShape ε g lam R n := by
  simp only [shapeLaw, law, runningShape, shapeWeight_fin]
  rfl

theorem shapeWeight_lip (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hn : 1 ≤ n) :
    ∃ c > 0, LipFamily R (fun x : PinnedFamily Site (2 * n) => Real.exp (c * familyNorm x.1)) fun r x => shapeWeight ε g lam r x.1 := by
  obtain ⟨c, hc, h⟩ := cumulant_lipFamily hp hR hχ hn
  obtain ⟨hs, -, -, -, hC, -, -⟩ := runningEquations ε g lam R hp hR hχ
  have h1 := h.smul (fun x => (Real.exp_pos _).le) (Scaled.hasDerivAt_prefactor hR hs.chi_pos hC n).differentiableAt
  refine ⟨c, hc, ?_⟩
  have he : (fun r (x : PinnedFamily Site (2 * n)) => shapeWeight ε g lam r x.1) = fun r x => Scaled.prefactor ε g lam n r * signedCumulant (cutLaw ε g lam r 0) x.1 := by
    funext r x
    exact Scaled.weight_fin x.1
  rw [he]
  exact h1

theorem shapeWeight_pos (hp : IsFlowParam ε g lam) (hR : 0 < R) (hn : 1 ≤ n) (x : Fin (2 * n) → Site) : 0 ≤ shapeWeight ε g lam R x :=
  Present.shapeWeight_nonneg hp hR hn (Fintype.card_fin _) x

theorem isShapeWeight_running (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hn : 1 ≤ n) :
    IsShapeWeight (shapeWeight ε g lam R : (Fin (2 * n) → Site) → ℝ) := by
  obtain ⟨c, hc, M, hM, h⟩ := shapeWeight_lip hp hR hχ hn
  refine ⟨Present.shapeWeight_shift hp hR, hM.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_⟩
  exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hc.le (familyNorm_nonneg x.1)))).trans (h.self_of_nhds x).1

/-! ### The labels -/

private theorem exists_listSubset {m l : ℕ} (B : Finset (Fin m)) (h : #B + 1 = l) : ∃ e : Fin l ≃ Option B, ∀ x : Option B → Site, listSubset B h x = x ∘ e := by
  let f : Fin l → Option B := fun k => if hk : k.val < #B then some (B.orderIsoOfFin rfl ⟨k, hk⟩) else none
  have hf : Function.Injective f := by
    intro k k' hkk
    by_cases h1 : k.val < #B <;> by_cases h2 : k'.val < #B <;> simp only [f, h1, h2, dite_true, dite_false, reduceCtorEq] at hkk
    · have h3 := (B.orderIsoOfFin rfl).injective (Option.some.inj hkk)
      exact Fin.ext (Fin.mk.inj_iff.1 h3)
    · exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [Fintype.card_fin, Fintype.card_option, Fintype.card_coe, h]⟩), fun x => funext fun k => ?_⟩
  simp only [listSubset, Equiv.ofBijective_apply, Function.comp_apply, f]
  split_ifs <;> rfl

private theorem exists_attached (m : ℕ) : ∃ e : Fin (m + 2) ≃ Option (Option (Fin m)), ∀ x : Option (Option (Fin m)) → Site,
    Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none) = x ∘ e := by
  refine ⟨finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast), fun x => funext fun k => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [listAttached]

/-! ### The operations -/

theorem jumpLaw_eq (hs : ShapeSeriesConverge ε g lam R) : pointLaw R (jumpWeight ε g lam R) = (runningProfile ε g lam R).conv (latticeHeatLaw R) :=
  pointLaw_conv hs.profile.1 (FlowSeries.smoothingKernel_nonneg R) hs.profile.2.summable (Present.hasSum_kernel R).summable

theorem jumpWeight_nonneg (hs : ShapeSeriesConverge ε g lam R) (x : Site) : 0 ≤ jumpWeight ε g lam R x :=
  Present.siteConv_nonneg hs.profile.1 (FlowSeries.smoothingKernel_nonneg R) x

theorem jumpWeight_summable (hs : ShapeSeriesConverge ε g lam R) : Summable (jumpWeight ε g lam R) :=
  (Present.hasSum_siteConv hs.profile.1 (FlowSeries.smoothingKernel_nonneg R) hs.profile.2 (Present.hasSum_kernel R)).summable

/-- The law `P_R * K_R * P_R` of e.flow.dot. -/
theorem doubleLaw_eq (hs : ShapeSeriesConverge ε g lam R) :
    pointLaw R (siteConv (jumpWeight ε g lam R) (profileWeight ε g lam R)) = ((runningProfile ε g lam R).conv (latticeHeatLaw R)).conv (runningProfile ε g lam R) := by
  rw [pointLaw_conv (jumpWeight_nonneg hs) hs.profile.1 (jumpWeight_summable hs) hs.profile.2.summable, jumpLaw_eq hs]
  rfl

theorem doubleWeight_nonneg (hs : ShapeSeriesConverge ε g lam R) (x : Site) : 0 ≤ siteConv (jumpWeight ε g lam R) (profileWeight ε g lam R) x :=
  Present.siteConv_nonneg (jumpWeight_nonneg hs) hs.profile.1 x

theorem running_jump (hp : IsFlowParam ε g lam) (hR : 0 < R) (hs : ShapeSeriesConverge ε g lam R) (hn : 1 ≤ n) (i : Fin (2 * n)) {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F)
    (hinv : ∀ (z : Fin (2 * n) → Space) (c : Space), F (fun i => z i + c) = F z)
    (hi : Integrable (fun p : (Fin (2 * n) → Space) × Space => F (p.1 + Pi.single i p.2)) ((runningShape ε g lam R n).prod ((runningProfile ε g lam R).conv (latticeHeatLaw R)))) :
    HasSum (fun x : PinnedFamily Site (2 * n) => jumpShape (jumpWeight ε g lam R) i (shapeWeight ε g lam R) x.1 * F (unitPoints R x.1))
      (∫ p, F (p.1 + Pi.single i p.2) ∂(runningShape ε g lam R n).prod ((runningProfile ε g lam R).conv (latticeHeatLaw R))) := by
  rw [← jumpLaw_eq hs, ← shapeLaw_running] at hi ⊢
  exact jump_hasSum (by omega) (isShapeWeight_running hp hR hs.chi_lt_top hn) (shapeWeight_pos hp hR hn) (jumpWeight_summable hs) (jumpWeight_nonneg hs) i hF hinv hi

theorem running_join (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {B : Finset (Fin (2 * n))} {r r' : ℕ} (h : #B + 1 = 2 * r) (h' : #Bᶜ + 1 = 2 * r')
    {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F) (hinv : ∀ (z : Fin (2 * n) → Space) (c : Space), F (fun i => z i + c) = F z)
    (hi : Integrable F (measureJoin (latticeHeatLaw R) B (runningShape ε g lam R r) (runningShape ε g lam R r'))) :
    HasSum (fun x : PinnedFamily Site (2 * n) => joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 * F (unitPoints R x.1))
      (∫ z, F z ∂measureJoin (latticeHeatLaw R) B (runningShape ε g lam R r) (runningShape ε g lam R r')) := by
  have hm : 0 < 2 * n := by
    have h1 := card_le_univ B
    rw [Fintype.card_fin] at h1
    omega
  have hr : 1 ≤ r := by omega
  have hr' : 1 ≤ r' := by omega
  obtain ⟨e, he⟩ := exists_listSubset B h
  obtain ⟨e', he'⟩ := exists_listSubset Bᶜ h'
  rw [← shapeLaw_running, ← shapeLaw_running] at hi ⊢
  have h1 := join_hasSum hm B h h' (isShapeWeight_running hp hR hχ hr) (isShapeWeight_running hp hR hχ hr') (shapeWeight_pos hp hR hr) (shapeWeight_pos hp hR hr') hF hinv hi
  simp only [he, he', Present.shapeWeight_reindex] at h1
  exact h1

theorem running_contact (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ∀ x : Site, |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ δ) {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F)
    (hi : Integrable (fun z : Fin (2 * n + 2) → Space => F fun i => z (Fin.castAdd 2 i)) (runningShape ε g lam R (n + 1)))
    (hk : Integrable (fun z : Fin (2 * n + 2) → Space => spaceHeatKernel 1 (z (Fin.natAdd (2 * n) 0) - z (Fin.natAdd (2 * n) 1)) * F fun i => z (Fin.castAdd 2 i)) (runningShape ε g lam R (n + 1))) :
    ∃ T : ℝ, HasSum (fun x : PinnedFamily Site (2 * n) => contactShape R (shapeWeight ε g lam R) x.1 * F (unitPoints R x.1)) T ∧
      |T - ∫ z : Fin (2 * n + 2) → Space, spaceHeatKernel 1 (z (Fin.natAdd (2 * n) 0) - z (Fin.natAdd (2 * n) 1)) * F (fun i => z (Fin.castAdd 2 i)) ∂runningShape ε g lam R (n + 1)| ≤
        δ * ∫ z : Fin (2 * n + 2) → Space, |F fun i => z (Fin.castAdd 2 i)| ∂runningShape ε g lam R (n + 1) := by
  obtain ⟨e, he⟩ := exists_attached (2 * n)
  rw [← shapeLaw_running] at hi hk ⊢
  have h1 := contact_hasSum (m := 2 * n) hR (by omega) (isShapeWeight_running (n := n + 1) hp hR hχ (by omega)) (shapeWeight_pos (n := n + 1) hp hR (by omega)) hδ hF hi hk
  have h2 (x : Option (Option (Fin (2 * n))) → Site) :
      shapeWeight ε g lam R (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none) : Fin (2 * (n + 1)) → Site) = shapeWeight ε g lam R x :=
    (congrArg (fun y : Fin (2 * (n + 1)) → Site => shapeWeight ε g lam R y) (he x)).trans (Present.shapeWeight_reindex (κ := Fin (2 * (n + 1))) e x)
  obtain ⟨T, hT, hb⟩ := h1
  refine ⟨T, hT.congr_fun fun x => ?_, hb⟩
  exact congrArg (fun w => contactShape R w x.1 * F (unitPoints R x.1)) (funext fun y => (h2 y).symm)

end Phi44Eps.Proofs.FixedStationary
