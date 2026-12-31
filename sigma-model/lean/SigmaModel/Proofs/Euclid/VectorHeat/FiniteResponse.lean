module

public import SigmaModel.Proofs.Euclid.VectorHeat.Decay
public import SigmaModel.Proofs.Euclid.VectorHeat.TimeIntegral
public import SigmaModel.Proofs.Euclid.VectorHeat.SmoothWeak

/-!
# Finite-time response
EuclidResponseRepresentation, P2:L2584, L2616–2624.
Integrating the vector heat equation gives a smooth weak solution for the
source minus its time-evolved value.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {W : EuclidCoords ι d → ℝ} {γ b : ℝ}

theorem vector_heat_zero {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hN : N.IsBrownian b) (hX : X.IsSolution N W)
    (f : EuclidCoords ι d → EuclidCoords ι d) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) → euclidVectorHeat N X G f 0 = f := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG
  funext z c
  unfold euclidVectorHeat
  have hx (ξ : N.Ω) : X ξ z 0 = z := by
    rw [(hX.2 ξ z).2 0 le_rfl, (hN.2.2.1 ξ).2]
    simp
  simp_rw [hx, hG.2.1]
  simp [Matrix.one_apply, ite_mul]

@[expose] def vectorAction (b : ℝ) (W : EuclidCoords ι d → ℝ)
    (v : EuclidCoords ι d → EuclidCoords ι d) (z : EuclidCoords ι d)
    (c : EuclidCoord ι d) : ℝ :=
  euclidGenerator b W (fun t => v t c) z + ∑ e, euclidHess W z c e * v z e

/-- The order-one tensor mass agrees with the vector mass. -/
theorem mass_one (v : EuclidCoords ι d) (z : EuclidCoords ι d) (A : EuclidIndex ι d 1) :
    euclidMass W z (fun B : EuclidIndex ι d 1 => v (B 0)) A =
      ∑ e, euclidHess W z (A 0) e * v e := by
  simp [euclidMass]

private theorem heat_integral_action (T : ℝ → EuclidCoords ι d → EuclidCoords ι d)
    (R : ℝ) (hR : 0 ≤ R)
    (hm : ∀ z c, Measurable (fun t => T t z c))
    (hs : ∀ t ≥ 0, ∀ c, Bg.HasPolynomialJets (fun z => T t z c))
    (hb : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z t c, t ∈ Set.Icc 0 R →
        ‖iteratedFDeriv ℝ r (fun u => T t u c) z‖ ≤ C * (1 + ‖z‖) ^ k) :
    let ν := volume.restrict (Set.Ioc 0 R)
    let V := fun z c => ∫ t, T t z c ∂ν
    (∀ c, Bg.HasPolynomialJets (fun z => V z c)) ∧
      ∀ z c, Integrable (fun t => vectorAction b W (T t) z c) ν ∧
        vectorAction b W V z c = ∫ t, vectorAction b W (T t) z c ∂ν := by
  dsimp only
  let ν := volume.restrict (Set.Ioc 0 R)
  let V := fun (z : EuclidCoords ι d) (c : EuclidCoord ι d) => ∫ t, T t z c ∂ν
  have h (c : EuclidCoord ι d) := finite_time_integral_jets
    (fun t z => T t z c) R hR (fun z => hm z c)
    (fun t ht => (hs t ht.1 c).1)
    (fun r => by obtain ⟨C,k,hC,hk⟩ := hb r; exact ⟨C,k,hC,fun z t ht => hk z t c ht⟩)
  refine ⟨fun c => (h c).1, ?_⟩
  intro z c
  have h₀ (e : EuclidCoord ι d) : Integrable (fun t => T t z e) ν := by
    have hi := (h e).2 z 0 |>.1
    apply hi.norm.mono' (hm z e).aestronglyMeasurable
    exact ae_of_all _ fun t => by rw [norm_iteratedFDeriv_zero]
  have h₁ (e : EuclidCoord ι d) := coordDeriv_integral (h c).2 z e
  have h₂ (e : EuclidCoord ι d) := coordDeriv2_integral
    ((h c).1.1.of_le (by simp))
    (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact (hs t ht.1.le c).1.of_le (by simp)) (h c).2 z e
  have hA (e : EuclidCoord ι d) : Integrable (fun t =>
      euclidGrad W z e * Bg.coordDeriv e (fun u => T t u c) z -
        b⁻¹ * Bg.coordDeriv e (Bg.coordDeriv e (fun u => T t u c)) z) ν :=
    ((h₁ e).1.const_mul _).sub ((h₂ e).1.const_mul _)
  have hB (e : EuclidCoord ι d) :
      Integrable (fun t => euclidHess W z c e * T t z e) ν := (h₀ e).const_mul _
  refine ⟨(integrable_finsetSum _ fun e _ => hA e).add
    (integrable_finsetSum _ fun e _ => hB e), ?_⟩
  unfold vectorAction euclidGenerator euclidGrad
  have hA' (e : EuclidCoord ι d) : Integrable (fun t =>
      Bg.coordDeriv e W z * Bg.coordDeriv e (fun u => T t u c) z -
        b⁻¹ * Bg.coordDeriv e (Bg.coordDeriv e (fun u => T t u c)) z) ν := hA e
  rw [integral_add (integrable_finsetSum _ fun e _ => hA' e)
    (integrable_finsetSum _ fun e _ => hB e),
    integral_finsetSum _ (fun e _ => hA' e), integral_finsetSum _ (fun e _ => hB e)]
  congr 1
  · apply sum_congr rfl
    intro e _
    rw [integral_sub ((h₁ e).1.const_mul (Bg.coordDeriv e W z))
      ((h₂ e).1.const_mul b⁻¹), integral_const_mul, integral_const_mul,
      (h₁ e).2, (h₂ e).2]
  · apply sum_congr rfl
    intro e _
    rw [integral_const_mul]

/-- The finite-time heat integral solves the corresponding truncated resolvent. -/
theorem finite_response
    (heq : EuclidVectorHeatEquation.Stmt)
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ c, Bg.HasPolynomialJets (fun z => f z c)) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ R : ℝ, 0 ≤ R →
        let T := euclidVectorHeat N X G f
        let V := fun z (A : EuclidIndex ι d 1) => ∫ t in Set.Ioc 0 R, T t z (A 0)
        EuclidSolves b W (fun z A => f z (A 0) - T R z (A 0)) V
          (fun z A c => Bg.coordDeriv c (fun u => V u A) z) := by
  let _ := N.space
  intro G hG R hR
  dsimp only
  let T := euclidVectorHeat N X G f
  let V := fun z c => ∫ t in Set.Ioc 0 R, T t z c
  have h := heq d γ b W f N X hb hN hW hX hf G hG
  have hm (z : EuclidCoords ι d) (c : EuclidCoord ι d) : Measurable (fun t => T t z c) :=
    (vector_heat_measurable b hN hX hf G hG c).comp (measurable_id.prodMk measurable_const)
  obtain ⟨hV, hact⟩ := heat_integral_action (b := b) (W := W) T R hR hm h.1 (fun r => h.2.2 r R hR)
  apply smooth_solves hb hW (fun A => hV (A 0))
    (fun A => Bg.Homotopy.jets_sub (hf (A 0)) (h.1 R hR (A 0)))
  intro z A
  change euclidGenerator b W (fun t => V t (A 0)) z +
    euclidMass W z (fun B : EuclidIndex ι d 1 => V z (B 0)) A = _
  rw [mass_one (W := W) (V z)]
  change vectorAction b W V z (A 0) = f z (A 0) - T R z (A 0)
  rw [(hact z (A 0)).2]
  have hd t (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => T s z (A 0)) (-vectorAction b W (T t) z (A 0))
        (Set.Ici 0) t := h.2.1 z t (A 0) ht
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
    (hact z (A 0)).1.neg
  have hcont : ContinuousOn (fun s => T s z (A 0)) (Set.Icc 0 R) :=
    fun s hs => (hd s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont
    (fun s hs => (hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hint
  rw [intervalIntegral.integral_of_le hR, integral_neg] at hft
  have hzero : T 0 = f := vector_heat_zero hN hX f G hG
  rw [hzero] at hft
  linarith

end
end SigmaModel.EuclidVectorHeatTools
