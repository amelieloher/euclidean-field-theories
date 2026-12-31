module

public import SigmaModel.Proofs.Tools.History.Norms

/-! Inserting a measurable future parameter into a conditional identity, L4115. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SigmaModel.LiftTwisted

open Classical
noncomputable section

/-- Integrate a reverse-law identity with an arbitrary measurable future parameter. -/
theorem future_integral {E : Type*} [MeasurableSpace E] {n J : ℕ}
    (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid) (A : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    (a : X.LocHistory J n → E) (ha : X.IsLocFuture (i.val + 1) a)
    (F : E → Config (X.Grp i) n → Config (X.Grp (i.val + 1)) n → ℝ)
    (hF : Measurable (fun z : E × (Config (X.Grp i) n × Config (X.Grp (i.val+1)) n) =>
      F z.1 z.2.1 z.2.2))
    (hint : Integrable (fun q => F (a q) (q i.castSucc) (q i.succ))
      (X.locHistoryLaw g b β J)) :
    (∫ q, F (a q) (q i.castSucc) (q i.succ) ∂X.locHistoryLaw g b β J) =
      ∫ q, (∫ p, F (a q) p (q i.succ) ∂X.locBelow g b β i (q i.succ))
        ∂X.locHistoryLaw g b β J := by
  let μ := X.locHistoryLaw (n := n) g b β J
  let I := {k : Fin (J+1) // i.succ ≤ k}
  let o : I := ⟨i.succ, le_rfl⟩
  let R := fun q : X.LocHistory J n => fun k : I => q k.val
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g A b β J X hc hr).1
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let s := Classical.choice (nonempty_of_isProbabilityMeasure (sphUnif n))
  let fill (V : ∀ k : I, Config (X.Grp k.val.val) n) : X.LocHistory J n :=
    fun k => if h : i.succ ≤ k then V ⟨k, h⟩ else fun _ => s
  have hfill : Measurable fill := by
    apply Measurable.of_eval
    intro k
    by_cases h : i.succ ≤ k
    · simpa only [fill, dite_eq_left h] using
        (measurable_pi_apply (⟨k,h⟩ : I) : Measurable fun V : ∀ k : I,
          Config (X.Grp k.val.val) n => V ⟨k,h⟩)
    · simp only [fill, dite_eq_right h]
      exact measurable_const
  have hR : Measurable R := Measurable.of_eval fun _ => measurable_pi_apply _
  have haR (q : X.LocHistory J n) : a (fill (R q)) = a q := by
    apply ha.2
    intro k hk
    have h : i.succ ≤ k := hk
    simp [fill, R, h]
  obtain ⟨_, κ, hκ, hκapp, hmap⟩ := LocHistoryKernels.proof n hn g A b β J X hc hr i
  let : IsMarkovKernel κ := hκ
  let ν := μ.map R
  let f (z : (∀ k : I, Config (X.Grp k.val.val) n) × Config (X.Grp i) n) :=
    F (a (fill z.1)) z.2 (z.1 o)
  have hf : Measurable f := hF.comp
    ((ha.1.comp (hfill.comp measurable_fst)).prodMk
      (measurable_snd.prodMk ((measurable_pi_apply o).comp measurable_fst)))
  let r : X.LocHistory J n → (∀ k : I, Config (X.Grp k.val.val) n) ×
      Config (X.Grp i) n := fun q => (R q, q i.castSucc)
  have hread : Measurable r := hR.prodMk (measurable_pi_apply _)
  have he (q : X.LocHistory J n) : f (r q) = F (a q) (q i.castSucc) (q i.succ) := by
    change F (a (fill (R q))) (q i.castSucc) (q i.succ) = _
    rw [haR]
  have hcomp : ν ⊗ₘ κ = μ.map r := hmap
  have hfi : Integrable f (ν ⊗ₘ κ) := by
    rw [hcomp, integrable_map_measure hf.aestronglyMeasurable hread.aemeasurable]
    have he' : f ∘ r = fun q => F (a q) (q i.castSucc) (q i.succ) := funext he
    rw [he']
    exact hint
  calc
    _ = ∫ z, f z ∂(ν ⊗ₘ κ) := by
      rw [hcomp, integral_map hread.aemeasurable hf.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun q => (he q).symm)
    _ = ∫ V, (∫ p, f (V,p) ∂κ V) ∂ν := Measure.integral_compProd hfi
    _ = _ := by
      have hmeas : AEStronglyMeasurable (fun V => ∫ p, f (V,p) ∂κ V) ν :=
        (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
      rw [integral_map hR.aemeasurable hmeas]
      apply integral_congr_ae
      filter_upwards [] with q
      rw [hκapp (R q)]
      simp only [f, haR, R, o]

end
end SigmaModel.LiftTwisted

