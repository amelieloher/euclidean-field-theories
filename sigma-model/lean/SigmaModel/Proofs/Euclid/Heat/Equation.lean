module

public import SigmaModel.Proofs.Euclid.Heat.GaussianStep
public import SigmaModel.Proofs.Euclid.Heat.DriftStep
public import SigmaModel.Proofs.Euclid.Heat.Spatial
public import SigmaModel.Proofs.Euclid.Heat.Semigroup
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# EuclidHeatEquation, P2:L2616–2620, L2635.
-/

public section

open MeasureTheory Set Filter Finset
open scoped NNReal ENNReal Topology

namespace SigmaModel
namespace EuclidHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem heat_zero {b : ℝ} {N : EuclidNoise ι d}
    {W f : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hN : N.IsBrownian b) (hX : X.IsSolution N W) : euclidHeat N X f 0 = f := by
  let _ := N.space
  have _ := hN.1
  have hx (ξ : N.Ω) (z : EuclidCoords ι d) : X ξ z 0 = z := by
    rw [(hX.2 ξ z).2 0 le_rfl, (hN.2.2.1 ξ).2]
    simp
  funext z
  simp [euclidHeat,hx]

private theorem generator_jets {W f : EuclidCoords ι d → ℝ} (b : ℝ)
    (hW : Bg.HasPolynomialJets W) (hf : Bg.HasPolynomialJets f) :
    Bg.HasPolynomialJets (fun z => -euclidGenerator b W f z) := by
  have he : (fun z => -euclidGenerator b W f z) = (fun _ => (-1 : ℝ)) *
      (∑ c : EuclidCoord ι d, (Bg.coordDeriv c W * Bg.coordDeriv c f -
        (fun _ => b⁻¹) * Bg.coordDeriv c (Bg.coordDeriv c f))) := by
    funext z
    simp [euclidGenerator, euclidGrad, Finset.sum_apply]
  rw [he]
  apply Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _)
  apply Bg.Homotopy.jets_sum
  intro c _
  exact Bg.Homotopy.jets_sub
    (Bg.Homotopy.jets_mul (Bg.Homotopy.jets_coordDeriv hW c)
      (Bg.Homotopy.jets_coordDeriv hf c))
    (Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _)
      (Bg.Homotopy.jets_coordDeriv (Bg.Homotopy.jets_coordDeriv hf c) c))

private theorem generator_small_step {γ b : ℝ} {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f) :
    (∀ z, Tendsto (fun h => (euclidHeat N X f h z-f z)/h) (𝓝[>] 0)
      (𝓝 (-euclidGenerator b W f z))) ∧
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z h, h ∈ Set.Ioc 0 1 →
      ‖(euclidHeat N X f h z-f z)/h‖ ≤ C*(1+‖z‖)^k := by
  let _ := N.space
  obtain ⟨hG,CG,kG,hCG,hGb⟩ := gaussian_step hf hb hN
  obtain ⟨hD,CD,kD,hCD,hDb⟩ := drift_step hb hN hW hX hf
  let G z h := ((∫ ξ, f (z+N.path ξ h) ∂N.law)-f z)/h
  let D z h := ∫ ξ, (f (X ξ z h)-f (z+N.path ξ h))/h ∂N.law
  have he z h (hh : 0 ≤ h) :
      (euclidHeat N X f h z-f z)/h = G z h + D z h := by
    obtain ⟨hi,hj⟩ := heat_test_integrable_pair hb hN hW hX hf z h hh
    unfold G D euclidHeat
    rw [integral_div, integral_sub hi hj]
    ring
  refine ⟨fun z => ?_, ⟨CG+CD,kG+kD,add_nonneg hCG hCD,fun z h hh => ?_⟩⟩
  · have h := (hG z).add (hD z)
    have hp : (∑ i, b⁻¹ * Bg.coordDeriv i (Bg.coordDeriv i f) z) +
        fderiv ℝ f z (-euclidGrad W z) = -euclidGenerator b W f z := by
      rw [fderiv_coordinate_sum, euclidGenerator, ← sum_add_distrib, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      simp [euclidGrad]
      ring
    rw [hp] at h
    have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioi 0 := self_mem_nhdsWithin
    exact h.congr' (hmem.mono fun u hu => (he z u hu.le).symm)
  · rw [he z h hh.1.le]
    refine (norm_add_le _ _).trans ((add_le_add (hGb z h hh) (hDb z h hh)).trans ?_)
    rw [add_mul]
    have hz : 1 ≤ 1+‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_right _ _)) hCG)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_left _ _)) hCD)

private theorem right_deriv_of_increment {g : ℝ → ℝ} {t a : ℝ}
    (h : Tendsto (fun u => (g (t+u)-g t)/u) (𝓝[>] 0) (𝓝 a)) :
    HasDerivWithinAt g a (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [show Ici t \ {t} = Ioi t by ext; simp]
  have ht : Tendsto (fun u : ℝ => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hmem : ∀ᶠ u in 𝓝[>] t, u ∈ Set.Ioi t := self_mem_nhdsWithin
    refine ⟨?_, hmem.mono fun u hu => sub_pos.mpr hu⟩
    have hc : ContinuousWithinAt (fun u : ℝ => u-t) (Set.Ioi t) t :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    change Tendsto (fun u : ℝ => u-t) (𝓝[>] t) (𝓝 (t-t)) at hc
    rwa [sub_self] at hc
  have h' := h.comp ht
  apply h'.congr'
  filter_upwards [] with u
  simp only [Function.comp_apply, slope_def_field]
  rw [show t+(u-t) = u by ring]

private theorem right_deriv_generator (hs : EuclidHeatSemigroup.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f)
    {t : ℝ} (ht : 0 ≤ t) (z : EuclidCoords ι d)
    (hPt : Bg.HasPolynomialJets (euclidHeat N X f t)) :
    HasDerivWithinAt (fun u => euclidHeat N X f u z)
      (-euclidGenerator b W (euclidHeat N X f t) z) (Ici t) t := by
  apply right_deriv_of_increment
  have h := (generator_small_step hb hN hW hX hPt).1 z
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [add_comm t u, hs d γ b W f N X hb hN hW hX hf u t hu.le ht]

private theorem right_deriv_source (hs : EuclidHeatSemigroup.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f)
    {t : ℝ} (ht : 0 ≤ t) (z : EuclidCoords ι d) :
    HasDerivWithinAt (fun u => euclidHeat N X f u z)
      (euclidHeat N X (fun x => -euclidGenerator b W f x) t z) (Ici t) t := by
  let _ := N.space
  have _ := hN.1
  apply right_deriv_of_increment
  obtain ⟨hlim,C,k,hC,hbound⟩ := generator_small_step hb hN hW hX hf
  let P := euclidHeat N X f
  let Q (h : ℝ) ξ := (P h (X ξ z t)-f (X ξ z t))/h
  have hXmeas : Measurable (fun ξ => X ξ z t) :=
    hX.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hQ h : AEStronglyMeasurable (Q h) N.law := by
    have hm : Measurable (P h) := by
      have H : Measurable (fun p : EuclidCoords ι d × N.Ω => f (X p.2 p.1 h)) :=
        hf.1.continuous.measurable.comp (hX.1.comp
          (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))
      exact H.stronglyMeasurable.integral_prod_right.measurable
    have hqm : Measurable (Q h) :=
      ((hm.comp hXmeas).sub (hf.1.continuous.measurable.comp hXmeas)).div_const _
    exact hqm.aestronglyMeasurable
  have hmajor := (heat_state_moment hb hN hW hX z t ht k).const_mul C
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have lim := tendsto_integral_filter_of_dominated_convergence
    (μ := N.law) (F := Q) (f := fun ξ => -euclidGenerator b W f (X ξ z t))
    (fun ξ => C*(1+‖X ξ z t‖)^k) (Eventually.of_forall hQ)
    (he.mono fun u hu => ae_of_all _ fun ξ => hbound _ u hu)
    hmajor (ae_of_all _ fun ξ => hlim (X ξ z t))
  apply lim.congr'
  filter_upwards [he] with h hh
  have hfP : Bg.HasPolynomialJets (P h) :=
    (heat_spatial_regularity EuclidFlowRegularity.proof hb hN hW hX hf).1 h hh.1.le
  obtain ⟨hi,_⟩ := heat_test_integrable_pair hb hN hW hX hfP z t ht
  obtain ⟨hj,_⟩ := heat_test_integrable_pair hb hN hW hX hf z t ht
  unfold Q
  rw [integral_div, integral_sub hi hj]
  change (euclidHeat N X (P h) t z - P t z)/h = _
  rw [hs d γ b W f N X hb hN hW hX hf t h ht hh.1.le]

private theorem heat_equation_core : EuclidHeatEquation.Stmt := by
  intro ι _ _ d γ b W f N X hb hN hW hX hf
  let P := euclidHeat N X f
  let Lf := fun z => -euclidGenerator b W f z
  obtain ⟨hP,hjet⟩ := heat_spatial_regularity EuclidFlowRegularity.proof hb hN hW hX hf
  refine ⟨hP, fun z t ht => ?_, hjet⟩
  have hsource u (hu : 0 ≤ u) :=
    right_deriv_source EuclidHeatSemigroup.proof hb hN hW hX hf hu z
  have hgen := right_deriv_generator EuclidHeatSemigroup.proof hb hN hW hX hf ht z (hP t ht)
  have hLf : Bg.HasPolynomialJets Lf := generator_jets b hW.2.1 hf
  let g (u : ℝ) := euclidHeat N X Lf (max u 0) z
  have hg : Continuous g :=
    (heat_continuous_time hb hN hW hX hLf z).comp_continuous
      (continuous_id.max continuous_const) (fun u => le_max_right u 0)
  let F (u : ℝ) := P 0 z + ∫ v in 0..u, g v
  have hF u : HasDerivAt F (g u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have he u (hu : 0 ≤ u) : P u z = F u := by
    refine eq_of_has_deriv_right_eq (a := 0) (b := u) (f := fun s => P s z) (g := F)
      (f' := fun s => euclidHeat N X Lf s z) ?_ ?_ ?_ ?_ ?_ u ⟨hu,le_rfl⟩
    · intro s hs
      exact hsource s hs.1
    · intro s hs
      simpa [g,max_eq_left hs.1] using (hF s).hasDerivWithinAt (s := Ici s)
    · exact (heat_continuous_time hb hN hW hX hf z).mono (fun _ h => h.1)
    · exact (continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt).continuousOn
    · simp [F]
  have hderiv : HasDerivWithinAt (fun u => P u z) (g t) (Ici 0) t :=
    (hF t).hasDerivWithinAt.congr (fun u hu => he u hu) (he t ht)
  have hgen' : HasDerivWithinAt (fun u => P u z) (g t) (Ici t) t :=
    hderiv.mono (fun _ hu => ht.trans hu)
  have hv : g t = -euclidGenerator b W (P t) z :=
    (hgen'.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (hgen.derivWithin (uniqueDiffWithinAt_Ici t))
  exact hv ▸ hderiv

end EuclidHeatTools

theorem EuclidHeatEquation.proof : EuclidHeatEquation.Stmt :=
  EuclidHeatTools.heat_equation_core

end SigmaModel
