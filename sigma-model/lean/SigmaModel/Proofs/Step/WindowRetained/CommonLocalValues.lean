module

public import SigmaModel.Proofs.Step.WindowRetained.CommonOriginRead
public import SigmaModel.Proofs.Step.LowExpansion.MatrixTaylor

/-! Common-pole local exponent values at an inner origin, LowWindowRetainedBound
(L2040–L2048). Adapts this repository's LowExpansion.LocalValues. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical ExpCentreMean FarPrediction LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o₀} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => X₀.g.blockPlace o₀

include D h ho in
theorem rowFar_read (r : (Fin 2 × (X).edges B) ⊕ B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (affinePlace X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (X).rowFar st (Sum.map (Prod.map id Subtype.val) Subtype.val r) =
      (1/2:ℝ) * FormalInput.pathSquares I (readLegs X₀ Y V (B := B) Z)
        (Sum.map (Prod.map id Subtype.val) Subtype.val r) X₀.eps := by
  unfold StepOn.rowFar StepOn.beyond StepOn.rowRest StepOn.rowStat
  have hfar (a : Lattice) (t : ℝ) : ¬ (X).Near (st).m t a := by
    simp [StepOn.calmState,StepOn.Near,IsNear]
  simp only [hfar,ite_false]
  -- Restore the common state after reducing the empty mark condition.
  change (‖(X).phys B (st).q V _‖^2 - ‖(X).affineAt st ((X).coord V (st).q) _‖^2)/2 +
    ‖(X).resid st _‖^2/2 = _
  rw [endpoint_physical Z D h o₀ ho r hr,endpoint_affine_read Z D h o₀ ho _ hr,
    endpoint_residual_read Z D h o₀ ho _ hr]
  unfold FormalInput.pathSquares
  simp only [real_inner_self_eq_norm_sq]
  ring

include D h ho in
theorem bondFar_read (f : (X).T'.bondsIn B) (hf : coarseEndWeight (X).T' f o₀ ≠ 0) :
    (X).bondFar st f = ∑ i : Fin 2,
      (FormalInput.pathCross I (readLegs X₀ Y V (B := B) Z) (i,f) X₀.eps +
          FormalInput.pathDefect I (readLegs X₀ Y V (B := B) Z) (i,f) X₀.eps +
        FormalInput.pathNormal I (readLegs X₀ Y V (B := B) Z) (.inl (i,f)) X₀.eps) := by
  have hh := (origin_coarse Z D h ho f hf).1
  unfold StepOn.bondFar StepOn.beyond
  have hfar (a : Lattice) (t : ℝ) : ¬ (X).Near (st).m t a := by
    simp [StepOn.calmState,StepOn.Near,IsNear]
  simp only [hfar,ite_false]
  change ((X).quad B (st).q V).U f + ((X).quad B (st).q V).Z f +
    (∑ i : Fin 2, ((X).quad B (st).q V).N (.inl (i,f))) = _
  rw [endpoint_cross Z D h o₀ ho f hh,endpoint_defect Z D h o₀ ho f hh,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (ExpRegion.nPos X (.inl (i,f.val))) :=
    hh.mono (show ((X).M:ℝ)/40 ≤ (X).M/20 by
      linarith [Nat.cast_nonneg (α := ℝ) (X).M])
  rw [endpoint_normal Z D h o₀ ho (.inl (i,f)) hn]
  rfl

include D h ho in
theorem plaquetteFar_read (a : (X).T'.plaquettesIn B) (ha : cornerWeight (X).T' a o₀ ≠ 0) :
    (X).plaquetteFar st a = FormalInput.pathNormal I
        (readLegs X₀ Y V (B := B) Z) (.inr a) X₀.eps := by
  unfold StepOn.plaquetteFar StepOn.beyond
  have hfar (a : Lattice) (t : ℝ) : ¬ (X).Near (st).m t a := by
    simp [StepOn.calmState,StepOn.Near,IsNear]
  simp only [hfar,ite_false]
  exact endpoint_normal Z D h o₀ ho (.inr a) (origin_corner Z D h ho a ha).1

include D h ho in
theorem area_read (x : Lattice) (hx : (I).parent x = o₀) :
    -(X).beyond ∅ 14 ((X).T.sitePlace x) (Real.log (inner ℝ ((X).parent V x : Amb n)
      ((st).q x))) = FormalInput.pathArea I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
  have hW : wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y := by
    rw [hx]
    exact (IntegralBase.wide_mono (X).g (X).T' (X).M (by norm_num : (1:ℝ) ≤ 2)
      (Finset.Subset.refl _)).trans ho
  unfold StepOn.beyond
  have hfar : ¬ (X).Near ∅ 14 ((X).T.sitePlace x) := by simp [StepOn.Near,IsNear]
  rw [ite_eq_right hfar, sample_context_parent Z D h x hW,sample_context_sample Z D h x hW]
  have hu : inner ℝ (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps)
      (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps) = 1 := by
    rw [real_inner_self_eq_norm_sq,h.ref_unit,one_pow]
  change -Real.log (inner ℝ (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps)
    (FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z) x X₀.eps)) = _
  unfold FormalInput.pathFineSpin FormalInput.pathArea halfLog
  rw [inner_add_right,real_inner_smul_right,hu,mul_one,
    FormalInput.pathChart_tangent_at I (readLegs X₀ Y V (B := B) Z) h x,add_zero, Real.log_sqrt]
  · ring
  · linarith [(h.chart_rad x).1]

end SigmaModel.WindowRetained.CommonRead
