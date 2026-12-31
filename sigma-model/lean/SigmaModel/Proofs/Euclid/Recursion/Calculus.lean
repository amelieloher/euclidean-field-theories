module

public import SigmaModel.Defs.Euclid.Response
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness and measurability of the response jets
P2:L2625–2635, with a fixed initial law and a finite-time parameter flow.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem partial_smooth {U : Set (κ → ℝ)} (hU : IsOpen U)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (J : List κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (euclidParamPartial F J) U := by
  induction J with
  | nil => exact hF
  | cons k J ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Joint measurability of mixed coordinate derivatives with an arbitrary
measurable auxiliary variable, at each interior parameter. -/
theorem partial_measurable {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (κ → ℝ)} (hU : IsOpen U) (F : (κ → ℝ) → Ω → ℝ)
    (hm : ∀ x ∈ U, Measurable (F x))
    (hs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (F · z) U)
    (J : List κ) (x : κ → ℝ) (hx : x ∈ U) :
    Measurable (fun z => euclidParamPartial (F · z) J x) := by
  induction J generalizing x with
  | nil => exact hm x hx
  | cons k J ih =>
    let G (y : κ → ℝ) (z : Ω) := euclidParamPartial (F · z) J y
    let v : κ → ℝ := Pi.single k 1
    have hc : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hc.smul_const v)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (hU.mem_nhds hx))
    let c (n : ℕ) : ℝ := ((n + N : ℕ) : ℝ) + 1
    have hct : Tendsto (fun n => ‖c n‖) atTop atTop := by
      simp only [c, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((_:ℕ):ℝ)+1)]
      exact tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
    refine measurable_of_tendsto_metrizable
      (f := fun n z => c n • (G (x + (c n)⁻¹ • v) z - G x z)) ?_ ?_
    · intro n
      exact ((ih _ (hN (n+N) (Nat.le_add_left _ _))).sub (ih x hx)).const_smul (c n)
    · apply tendsto_pi_nhds.2
      intro z
      have hd := ((partial_smooth hU (hs z) J).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      exact hd.hasFDerivAt.lim v hct

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem mixed_smooth {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hU : IsOpen U) (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ Set.univ))
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (euclidMixed W J)) (U ×ˢ Set.univ) := by
  induction J with
  | nil => exact hW
  | cons j J ih =>
    have hO : IsOpen (U ×ˢ (Set.univ : Set (EuclidCoords ι d))) := hU.prod isOpen_univ
    have hD := ih.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)
    cases j with
    | inl k =>
      have he : Set.EqOn (Function.uncurry (euclidMixed W (Sum.inl k :: J)))
          (fun p => fderiv ℝ (Function.uncurry (euclidMixed W J)) p
            (Pi.single k 1, 0)) (U ×ˢ Set.univ) := by
        intro p hp
        have hd := (ih.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
        have hd' : HasFDerivAt (Function.uncurry (euclidMixed W J))
            (fderiv ℝ (Function.uncurry (euclidMixed W J)) p) (p.1,p.2) :=
          hd.hasFDerivAt
        have h := hd'.comp p.1
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
        exact congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) h.fderiv
      exact (hD.clm_apply contDiffOn_const).congr he
    | inr c =>
      have he : Set.EqOn (Function.uncurry (euclidMixed W (Sum.inr c :: J)))
          (fun p => fderiv ℝ (Function.uncurry (euclidMixed W J)) p
            (0, Pi.single c 1)) (U ×ˢ Set.univ) := by
        intro p hp
        have hd := (ih.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
        have hd' : HasFDerivAt (Function.uncurry (euclidMixed W J))
            (fderiv ℝ (Function.uncurry (euclidMixed W J)) p) (p.1,p.2) :=
          hd.hasFDerivAt
        have h := hd'.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
        exact congrArg (fun L : EuclidCoords ι d →L[ℝ] ℝ => L (Pi.single c 1)) h.fderiv
      exact (hD.clm_apply contDiffOn_const).congr he

theorem jet_continuous {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ} (hW : EuclidParamTest U W)
    {θ : κ → ℝ} (hθ : θ ∈ U) (D : List κ) (C : List (EuclidCoord ι d)) :
    Continuous (euclidJet W D C θ) := by
  rw [← continuousOn_univ]
  exact (mixed_smooth hW.1 hW.2.1 _).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun z _ => ⟨hθ, Set.mem_univ z⟩

/-- The differentiated force is jointly measurable when the moving coordinates
are measurable in the auxiliary variable and smooth in the parameter. -/
theorem source_measurable {Ω : Type*} [MeasurableSpace Ω] {U : Set (κ → ℝ)}
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ} (hW : EuclidParamTest U W)
    {θ : κ → ℝ} (hθ : θ ∈ U) (P : Ω → (κ → ℝ) → EuclidCoords ι d)
    (hm : ∀ u ∈ U, Measurable (P · u))
    (hs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (P z) U)
    {m : ℕ} (label : Fin m → κ) (J : Finset (Fin m)) (e : EuclidCoord ι d) :
    Measurable (fun z => euclidResponseSource W (P z) label J θ e) := by
  classical
  unfold euclidResponseSource
  apply Finset.measurable_sum
  intro D _
  apply Finset.measurable_sum
  intro π _
  split_ifs
  · exact measurable_const
  · apply Finset.measurable_sum
    intro C _
    apply Measurable.mul
    · exact (jet_continuous hW hθ _ _).measurable.comp (hm θ hθ)
    · apply Finset.measurable_prod
      intro E _
      apply partial_measurable hW.1
        (fun u z => P z u (C E)) (fun u hu => (measurable_pi_apply _).comp (hm u hu))
        (fun z => contDiffOn_pi.mp (hs z) _) _ _ hθ

end

end SigmaModel.EuclidRecursion

