import YMFlowBridge.Statements.Average
import YM.RG.Measurable

/-!
# Proof of T6.0c

A fixed tag assignment determines a rectangle in the uniform coordinates.
-/

namespace Bridge.ChoiceLaw

open MeasureTheory YMFlow YM.RG

theorem quantile_fibre (hLaw : QuantileLaw.Stmt) (hMeas : QuantileMeas.Stmt)
    {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (m : ι → ℝ) (hn : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1) (tag : ι) :
    (volume : Measure unitInterval) {u | quantile m (u : ℝ) = tag} = ENNReal.ofReal (m tag) := by
  classical
  have hm := hMeas unitInterval ι (fun _ => m) (fun _ => measurable_const)
  have hq : Measurable (fun u : unitInterval => quantile m (u : ℝ)) :=
    hm.comp (measurable_const.prodMk measurable_id :
      Measurable (fun u : unitInterval => ((0 : unitInterval), u)))
  have ht : MeasurableSet ({tag} : Set ι) := measurableSet_singleton tag
  change (volume : Measure unitInterval) ((fun u : unitInterval => quantile m (u : ℝ)) ⁻¹' {tag}) = _
  rw [← Measure.map_apply hq ht, hLaw ι m hn hs]
  simp [Measure.finsetSum_apply, Measure.smul_apply, Set.indicator,
    Finset.sum_ite_eq']

theorem frame_mass_nonneg {Gg : YM.Gauge} (P : Patch) (C : KernelChoices)
    (U : YM.Wilson.CoverConfig Gg) (t : P.FrameTag) : 0 ≤ P.frameMass C U t := by
  unfold Patch.frameMass
  split
  · positivity
  · split <;> positivity

theorem predictor_mass_nonneg {Gg : YM.Gauge} (P : Patch) (C : KernelChoices)
    (Y : P.Connector Gg) (t : P.Points) : 0 ≤ P.predictorMass C Y t := by
  unfold Patch.predictorMass
  split
  · positivity
  · exact P.weight_nonneg t

theorem proof (hLaw : QuantileLaw.Stmt) (hMeas : QuantileMeas.Stmt) : ChoiceLaw.Stmt := by
  classical
  intro Gg c f S hB U k
  let m₁ (y : YM.Lattice.Site c) := S.patch.frameMass S.kernel (YM.Lattice.expandAt (S.ratio.embed y) U)
  let m₂ (e : YM.Lattice.Edge (YM.Lattice.Site c)) := S.patch.predictorMass S.kernel (S.connector U k.1 e)
  let A₁ (y : YM.Lattice.Site c) : Set unitInterval := {u | quantile (m₁ y) (u : ℝ) = k.1 y}
  let A₂ (e : YM.Lattice.Edge (YM.Lattice.Site c)) : Set unitInterval :=
    {u | quantile (m₂ e) (u : ℝ) = k.2 e}
  let A : Site c → Set unitInterval := Sum.elim A₁ A₂
  have hrect : {ω | choicesOf S U ω = k} = Set.pi Set.univ A := by
    ext ω
    rw [Set.mem_pi]
    constructor
    · intro h i _
      have h₁ := congrArg Prod.fst h
      cases i with
      | inl y => exact congrFun h₁ y
      | inr e =>
        have he := congrFun (congrArg Prod.snd h) e
        change quantile (S.patch.predictorMass S.kernel (S.connector U (choicesOf S U ω).1 e))
          (ω (Sum.inr e) : ℝ) = k.2 e at he
        rw [h₁] at he
        exact he
    · intro h
      have h₁ : (choicesOf S U ω).1 = k.1 :=
        funext fun y => h (Sum.inl y) (Set.mem_univ _)
      apply Prod.ext h₁
      funext e
      change quantile (S.patch.predictorMass S.kernel (S.connector U (choicesOf S U ω).1 e))
        (ω (Sum.inr e) : ℝ) = k.2 e
      rw [h₁]
      exact h (Sum.inr e) (Set.mem_univ _)
  have hn₁ y t : 0 ≤ m₁ y t := frame_mass_nonneg _ _ _ _
  have hn₂ e t : 0 ≤ m₂ e t := predictor_mass_nonneg _ _ _ _
  letI : MeasurableSpace S.patch.FrameTag := ⊤
  letI : MeasurableSingletonClass S.patch.FrameTag := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hv₁ y : volume (A₁ y) = ENNReal.ofReal (m₁ y (k.1 y)) :=
    quantile_fibre hLaw hMeas _ (hn₁ y) (S.patch.frameMass_sum hB _) _
  have hv₂ e : volume (A₂ e) = ENNReal.ofReal (m₂ e (k.2 e)) :=
    quantile_fibre hLaw hMeas _ (hn₂ e) (S.patch.predictorMass_sum _) _
  rw [hrect, omegaLaw, Measure.pi_pi, Fintype.prod_sum_type]
  change ((∏ y, volume (A₁ y)) * ∏ e, volume (A₂ e)) = _
  simp_rw [hv₁, hv₂]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun y _ => hn₁ y _),
    ← ENNReal.ofReal_prod_of_nonneg (fun e _ => hn₂ e _),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun y _ => hn₁ y _)]
  rfl

end Bridge.ChoiceLaw
