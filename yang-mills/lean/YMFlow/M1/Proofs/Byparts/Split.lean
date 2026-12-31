module

public import YMFlow.M1.Proofs.Byparts.NearLink
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc13

/-!
# Byparts, helper: splitting the sum over `e'` into near and far links

`‖Σ_{e'} Γ(e,e') I_{e'}‖ ≤ Σ_{e' ∈ T} |Γ(e,e')| ∫ G_{e'} + Σ_{e' ∉ T} |Γ(e,e')| c`, then the mean over `𝒰`
of the near part by the identity of Statement 6.9 (`mean_Xn`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

/-- A finite sum of lower integrals is at most the lower integral of the sum. -/
theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (T : Finset ι)
    (G : ι → α → ℝ≥0∞) : ∑ i ∈ T, ∫⁻ p, G i p ∂μ ≤ ∫⁻ p, ∑ i ∈ T, G i p ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- The split of `‖Σ Γ_i • I_i‖ₑ` along a finite set `T`. -/
theorem enorm_sum_split {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) (Γ : ι → ℝ) (I : ι → E) (T : Finset ι)
    (G : ι → α → ℝ≥0∞) (cF : ℝ≥0∞) (h1 : ∀ i ∈ T, ‖I i‖ₑ ≤ ∫⁻ p, G i p ∂μ)
    (h2 : ∀ i ∉ T, ‖I i‖ₑ ≤ cF) [DecidableEq ι] :
    ‖∑ i, Γ i • I i‖ₑ ≤ ∫⁻ p, ∑ i ∈ T, ‖Γ i‖ₑ * G i p ∂μ + ∑ i ∈ Tᶜ, ‖Γ i‖ₑ * cF := by
  calc ‖∑ i, Γ i • I i‖ₑ ≤ ∑ i, ‖Γ i • I i‖ₑ := enorm_sum_le _ _
    _ = ∑ i, ‖Γ i‖ₑ * ‖I i‖ₑ := by simp_rw [enorm_smul]
    _ = ∑ i ∈ T, ‖Γ i‖ₑ * ‖I i‖ₑ + ∑ i ∈ Tᶜ, ‖Γ i‖ₑ * ‖I i‖ₑ :=
        (Finset.sum_add_sum_compl T _).symm
    _ ≤ ∑ i ∈ T, ‖Γ i‖ₑ * ∫⁻ p, G i p ∂μ + ∑ i ∈ Tᶜ, ‖Γ i‖ₑ * cF :=
        add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul_right (h1 i hi) _)
          (Finset.sum_le_sum fun i hi => mul_le_mul_right (h2 i (Finset.mem_compl.1 hi)) _)
    _ = ∑ i ∈ T, ∫⁻ p, ‖Γ i‖ₑ * G i p ∂μ + ∑ i ∈ Tᶜ, ‖Γ i‖ₑ * cF := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => (lintegral_const_mul' _ _ enorm_ne_top).symm
    _ ≤ _ := add_le_add (sum_lintegral_le μ T _) le_rfl

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The weights `|Γ(e,e')|`. -/
def wG (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : FreeT K.b (F.side m))
    (e' : FreeT K.b (F.side m)) : ℝ≥0∞ :=
  ‖F.GammaL m hm1 e.1 e'.1‖ₑ

/-- The per-`V` bound: near links by a majorant under `𝓔_V`, far links by a constant. -/
theorem lhs_le_V (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (V : F.Coarse m) (hg : ContDiff ℝ 1 (Lib.Misc.fz K.b f (S.Bfld V))) (e : FreeT K.b (F.side m))
    (T : Finset (FreeT K.b (F.side m))) (a b d cF : ℝ≥0∞)
    (hnear : ∀ e' ∈ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        ∫⁻ p, (a * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) + b + d *
          ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'.1‖ₑ)
          ∂(F.condLaw m hm1 V))
    (hfar : ∀ e' ∉ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        cF) :
    ‖Byparts.lhs S f e.1 V‖ₑ ≤
      F.condAvgNN m hm1 (fun q => Xn S T (wG F m hm1 e) a b d (q, V)) V + ∑ e' ∈ Tᶜ, wG F m hm1 e e' * cF := by
  classical
  rw [lhs_eq S hA hD hN hc hχ hL hPD f V hg e]
  exact enorm_sum_split _ _ _ T _ cF hnear hfar

/-- The mean over `𝒰`: `‖lhs‖_{1,𝒰} ≤ Σ_{T} |Γ| (a J_A + b + d J_B) + Σ_{Tᶜ} |Γ| c`. -/
theorem norm1U_lhs_le (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hId : Jensen.Identity N ε K) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef)
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hg : ∀ V, ContDiff ℝ 1 (Lib.Misc.fz K.b f (S.Bfld V))) (e : FreeT K.b (F.side m))
    (T : Finset (FreeT K.b (F.side m))) (a b d cF : ℝ≥0∞) {JA JB : ℝ≥0∞}
    (hJA : S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤ JA)
    (hJB : ∀ e, S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V) ≤ JB)
    (hnear : ∀ V ∈ S.𝒰, ∀ e' ∈ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        ∫⁻ p, (a * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) + b + d *
          ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'.1‖ₑ)
          ∂(F.condLaw m hm1 V))
    (hfar : ∀ V ∈ S.𝒰, ∀ e' ∉ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        cF) :
    S.norm1U (Byparts.lhs S f e.1) ≤
      ∑ e' ∈ T, wG F m hm1 e e' * (a * JA + b + d * JB) + ∑ e' ∈ Tᶜ, wG F m hm1 e e' * cF := by
  classical
  have hP : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V) := fun V => ((hA F m hm1).2.1 V).1
  refine (norm1U_le S fun V hV => lhs_le_V S hA hD hN hc hχ hL hPD f V (hg V) e T a b d cF
    (hnear V hV) (hfar V hV)).trans ?_
  exact add_le_add (mean_Xn S hId hc hG hP T (wG F m hm1 e) a b d hJA hJB) le_rfl

end YMFlow.M1.Byparts
