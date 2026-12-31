module

public import Phi44.Proofs.S12.Average.ChainLink
public import Phi44.Proofs.S12.Average.TunedLink
public import Phi44.Proofs.S12.Average.MeanCommutator
public import Phi44.Proofs.S12.Average.LinkLinearity
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Mixed row norms along the chain

The single-link estimate at paper lines 4265–4267 contracts the sum
of the scalar entry norms, and hence bounds the ordinary row norm.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs.Average

/-- The sum of the scalar (L²) norms in one row. -/
@[expose] public noncomputable def mixedRowNorm (Ch : ObservationChain) (e : ℕ)
    (F : rowSpace Ch e) : ℝ := ∑ u, cubicNorm (Ch.extLaw e) (fun z => F.1 z u)

/-- The row (L²) norm is dominated by the sum of scalar norms. -/
public theorem field_norm_le_mixed (Ch : ObservationChain) (e : ℕ) (F : rowSpace Ch e) :
    cubicFieldNorm (Ch.extLaw e) F.1 ≤ mixedRowNorm Ch e F := by
  let a u := cubicNorm (Ch.extLaw e) (fun z => F.1 z u)
  have ha u : 0 ≤ a u := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Finset.sum_nonneg fun u _ => ha u)).mp
  change cubicFieldNorm (Ch.extLaw e) F.1 ^ 2 ≤ _
  rw [cubic_fieldNorm_sq_sum F.2]
  change ∑ u, a u ^ 2 ≤ (∑ u, a u) ^ 2
  rw [pow_two, Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun v _ => ha v) (Finset.mem_univ u)) (ha u)

/-- Tuned block links contract the mixed norm at the rate in Step 5. -/
public theorem tuned_mixed_row_contraction (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (hT : TunedMass.Stmt) (hC : MixtureCoercivity.Stmt) (hB : TransferBounds.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (P : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1)),
      (∀ e (he : e ≤ M) F s y, (P e F).1 s y =
        Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y) →
      ∀ j < M, ∀ F : rowSpace Ch (j + 1), (∀ u, Measurable (fun z => F.1 z u)) →
        mixedRowNorm Ch (j + 2) (P (j + 1) F) ≤ (D.b : ℝ) ^ (-4 * D.kap) * mixedRowNorm Ch (j + 1) F := by
  refine MobilityAux.tunedEventually_mono ?_ (tuned_link_columns hT hC hB)
  intro D ⟨_, _, h⟩
  filter_upwards [h] with g h
  intro hg T M hM Ch J hJ P hP j hj F hF
  let hs := Ch.side_step j hj
  let Jl := fun (s : TorusField (Ch.side (j + 1))) (z : TorusField (D.b * Ch.side (j + 1))) =>
    Matrix.of fun u y => J (j + 1) s (castField hs.symm z) (castSite hs.symm u) y
  obtain ⟨K, hK, hcol⟩ := (h T M hM j hj).2.2 Jl (hJ.2 j hj)
  have hK' (s : TorusField (Ch.side (j + 1))) (u : TorusSite (D.b * Ch.side (j + 1))) (y : TorusSite (Ch.side (j + 1))) :
      eLpNorm (fun z => J (j + 1) s (castField hs.symm z) (castSite hs.symm u) y) 2
        (conditionalLaw D.b (Ch.stepEnergy j hj) s) ≤ K u y := hK s u y
  let G := P (j + 1) F
  have hh (s : TorusField (Ch.extSide (j + 2))) (y : TorusSite (Ch.extSide (j + 2))) :
      Ch.linkStepExt J (j + 1) (show j + 1 ≤ Ch.M from hj) (fun z (_ : Unit) u => F.1 z u) s () y =
        G.1 s y := (hP _ hj F s y).symm
  have hp (y : TorusSite (Ch.extSide (j + 2))) :
      AEStronglyMeasurable (fun s => Ch.linkStepExt J (j + 1) (show j + 1 ≤ Ch.M from hj)
        (fun z (_ : Unit) u => F.1 z u) s () y) (Ch.extLaw (j + 2)) :=
    (funext fun s => (hh s y).symm) ▸ (G.2 y).aestronglyMeasurable
  have he := block_link_row_le hD hCons hDom D.b D.Q M (T.lam M) g hg j hj J hJ K _
    hK' hcol F.1 hF F.2 hp
  change (∑ y, eLpNorm (fun s => Ch.linkStepExt J (j + 1) (show j + 1 ≤ Ch.M from hj)
    (fun z (_ : Unit) u => F.1 z u) s () y) 2 (Ch.extLaw (j + 2))) ≤ _ at he
  simp_rw [hh] at he
  have hq : 0 ≤ (D.b : ℝ) ^ (-4 * D.kap) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsF : (∑ u, eLpNorm (fun z => F.1 z u) 2 (Ch.extLaw (j + 1))) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun u _ => (F.2 u).eLpNorm_ne_top
  have he' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsF) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq,
    ENNReal.toReal_sum (fun u _ => (F.2 u).eLpNorm_ne_top),
    ENNReal.toReal_sum (fun y _ => (G.2 y).eLpNorm_ne_top)] at he'
  simp_rw [← cubic_norm_eq_eLpNorm (F.2 _), ← cubic_norm_eq_eLpNorm (G.2 _)] at he'
  exact he'

/-- Iteration of the mixed contraction, starting at an arbitrary
observation on or above the response scale. -/
public theorem mixed_row_iterate (Ch : ObservationChain) (G : ∀ e, rowSpace Ch e)
    (M j : ℕ) {q A : ℝ} (hq : 0 ≤ q)
    (h0 : mixedRowNorm Ch (j + 1) (G (j + 1)) ≤ A)
    (hG : ∀ n < M, mixedRowNorm Ch (n + 2) (G (n + 2)) ≤ q * mixedRowNorm Ch (n + 1) (G (n + 1))) :
    ∀ n, j ≤ n → n ≤ M → cubicFieldNorm (Ch.extLaw (n + 1)) (G (n + 1)).1 ≤ A * q ^ (n - j) := by
  have h : ∀ n, j ≤ n → n ≤ M → mixedRowNorm Ch (n + 1) (G (n + 1)) ≤ A * q ^ (n - j) := by
    intro n hnj
    induction n, hnj using Nat.le_induction with
    | base => simpa only [Nat.sub_self, pow_zero, mul_one] using fun _ => h0
    | succ n hjn ih =>
      intro hn
      calc
        _ ≤ _ := hG n hn
        _ ≤ q * (A * q ^ (n - j)) := mul_le_mul_of_nonneg_left (ih (by omega)) hq
        _ = _ := by rw [show n + 1 - j = n - j + 1 by omega, pow_succ]; ring
  exact fun n hn hM => (field_norm_le_mixed Ch (n + 1) (G (n + 1))).trans (h n hn hM)

end Phi44.Proofs.Average
