module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Gibbs.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Classical solutions of the Helffer–Sjöstrand equation satisfy the weak
equation used at paper lines 1589–1591, 1598–1600 and 3910–3913. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem gibbs_partialContDiff {f : (X → ℝ) → ℝ} {m n : ℕ∞ω}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (x : X) :
    ContDiff ℝ m (sitePartial x f) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single x 1 : X → ℝ)).contDiff.comp (hf.fderiv_right hm)

private noncomputable def scalarTerm (W f : (X → ℝ) → ℝ) (x : X) (z : X → ℝ) :=
  sitePartial x W z * sitePartial x f z - sitePartial x (sitePartial x f) z

private theorem scalarTerm_continuous {W f : (X → ℝ) → ℝ}
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 2 f) (x : X) :
    Continuous (scalarTerm W f x) := by
  have h₁ := gibbs_partialContDiff hW (m := 1) (by norm_num) x
  have h₂ := gibbs_partialContDiff hf (m := 1) (by norm_num) x
  have h₃ := gibbs_partialContDiff h₂ (m := 0) (by norm_num) x
  exact (h₁.continuous.mul h₂.continuous).sub h₃.continuous

omit [Fintype X] in
private theorem scalarTerm_compact {W f : (X → ℝ) → ℝ} (hf : HasCompactSupport f) (x : X) :
    HasCompactSupport (scalarTerm W f x) := by
  have hd : HasCompactSupport (sitePartial x f) := HasCompactSupport.fderiv_apply ℝ hf _
  exact (HasCompactSupport.mul_left hd).sub (HasCompactSupport.fderiv_apply ℝ hd _)

private noncomputable def tensorPair {k : ℕ} (W : (X → ℝ) → ℝ)
    (u v : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) :=
  ∑ I, ∑ j, ∑ x, u z I * sitePartial (I j) (sitePartial x W) z * v z (Function.update I j x)

private theorem tensorPair_swap {k : ℕ} {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (u v : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) :
    tensorPair W u v z = tensorPair W v u z := by
  have hsym (x y : X) : sitePartial x (sitePartial y W) z = sitePartial y (sitePartial x W) z := by
    rw [gibbs_secondPartial hW, gibbs_secondPartial hW]
    exact hW.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single x 1) (Pi.single y 1)
  unfold tensorPair
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let swap : (Fin k → X) × X → (Fin k → X) × X :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hswap : Function.Involutive swap := by
    intro p
    simp [swap, Function.update_idem]
  let e := hswap.toPerm swap
  let G : (Fin k → X) × X → ℝ := fun p =>
    v z p.1 * sitePartial (p.1 j) (sitePartial p.2 W) z * u z (Function.update p.1 j p.2)
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  change _ = ∑ p, G p
  rw [← Equiv.sum_comp e G]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = v z (Function.update p.1 j p.2) *
    sitePartial (Function.update p.1 j p.2 j) (sitePartial (p.1 j) W) z *
    u z (Function.update (Function.update p.1 j p.2) j (p.1 j))
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  rw [hsym p.2 (p.1 j)]
  ring

private theorem gibbs_operatorSymmetry {k : ℕ} {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (hD : HasGibbsDensity W)
    (u v : (X → ℝ) → (Fin k → X) → ℝ) (hu : ∀ I, ContDiff ℝ 2 fun z => u z I)
    (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    (∫ z, ∑ I, u z I * hsOperator W v z I ∂gibbsLaw W) =
      ∫ z, ∑ I, hsOperator W u z I * v z I ∂gibbsLaw W := by
  let := hD.isProbabilityMeasure
  have hvc (I : Fin k → X) : ContDiff ℝ 2 fun z => v z I :=
    (contDiff_apply ℝ ℝ I).comp (hv.of_le (by simp))
  have hvs (I : Fin k → X) : HasCompactSupport (fun z => v z I) := by
    refine hs.mono' fun z hz => subset_closure ?_
    exact fun hzv => hz (congrFun hzv I)
  let D := fun (f g : (X → ℝ) → (Fin k → X) → ℝ) I x z => f z I * scalarTerm W (fun y => g y I) x z
  have hleft (I : Fin k → X) (x : X) : Integrable (D u v I x) (gibbsLaw W) :=
    ((hu I).continuous.mul (scalarTerm_continuous hW (hvc I) x)).integrable_of_hasCompactSupport
      (scalarTerm_compact (hvs I) x).mul_left
  have hright (I : Fin k → X) (x : X) : Integrable (D v u I x) (gibbsLaw W) :=
    ((hvc I).continuous.mul (scalarTerm_continuous hW (hu I) x)).integrable_of_hasCompactSupport
      (hvs I).mul_right
  have hT : Integrable (tensorPair W u v) (gibbsLaw W) := by
    refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun x _ => ?_
    have h₁ := gibbs_partialContDiff hW (m := 1) (by norm_num) x
    have h₂ := gibbs_partialContDiff h₁ (m := 0) (by norm_num) (I j)
    have hcont := ((hu I).continuous.mul h₂.continuous).mul (hvc (Function.update I j x)).continuous
    exact hcont.integrable_of_hasCompactSupport (hvs (Function.update I j x)).mul_left
  have hExpand (f g : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) :
      ∑ I, f z I * hsOperator W g z I = (∑ I, ∑ x, D f g I x z) + tensorPair W f g z := by
    simp only [hsOperator, scalarTerm, D, tensorPair, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  simp_rw [mul_comm (hsOperator W u _ _) _, hExpand, ← tensorPair_swap hW u v]
  rw [integral_add (integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hleft I x) hT,
    integral_add (integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hright I x) hT]
  congr 1
  rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _ fun x _ => hleft I x),
    integral_finsetSum _ (fun I _ => integrable_finsetSum _ fun x _ => hright I x)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_finsetSum _ (fun x _ => hleft I x), integral_finsetSum _ (fun x _ => hright I x)]
  exact Finset.sum_congr rfl fun x _ => gibbs_scalarSymmetry hW (hu I) (hvc I) (hvs I) x

public theorem hsInverseOfClassical : HSInverse.OfClassical.Stmt := by
  intro X _ _ W c hc hW hH
  have hW₂ : ContDiff ℝ 2 W := hW.contDiff.of_le (by simp)
  have hD := (gibbsLawExpMoments X W c hc hW₂ hH).1
  refine ⟨hD, fun k F u hu huLp hFLp heq => ⟨hFLp, huLp, fun v hv hs => ?_⟩⟩
  simpa only [heq] using gibbs_operatorSymmetry hW₂ hD u v hu hv hs

end Phi44.Proofs
