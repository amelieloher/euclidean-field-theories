module

public import Phi44.Proofs.S1314.Generator.BoxFlow
import Mathlib.Analysis.ODE.ExistUnique

/-! A zero-exterior solution at time (t) depends only on the driver up to (t). -/

open Set MeasureTheory
open scoped NNReal ContDiff

namespace Phi44.Proofs.Generator

private noncomputable def boxDrift (S : Finset Site) (m g : ℝ) (u : S → ℝ) : S → ℝ :=
  fun x => langevinDrift m g (extend S (WithLp.toLp 2 u)) x

private theorem boxDrift_smooth (S : Finset Site) (m g : ℝ) :
    ContDiff ℝ 1 (boxDrift S m g) := by
  apply contDiff_pi.mpr
  intro x
  have he (z : Site) : ContDiff ℝ 1 (fun u : S → ℝ => extend S (WithLp.toLp 2 u) z) := by
    unfold extend
    split_ifs with hz
    · exact (contDiff_apply (𝕜 := ℝ) (E := ℝ) (⟨z, hz⟩ : S))
    · exact contDiff_const
  unfold boxDrift langevinDrift latticeLaplacian
  fun_prop

/-- Two box drivers with the same restriction to the past give the same spin
at the terminal time. -/
public theorem box_path_causal (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (u : BoxE S) (w v : C(ℝ≥0, BoxE S)) (t : ℝ≥0) (h : EqOn w v (Iic t)) :
    boxPath S m g hg u w t = boxPath S m g hg u v t := by
  let X (p : C(ℝ≥0, BoxE S)) (s : ℝ) (x : S) := boxPath S m g hg u p s x
  let W (p : C(ℝ≥0, BoxE S)) (s : ℝ) (x : S) := p s.toNNReal x - p 0 x
  let Z (p : C(ℝ≥0, BoxE S)) (s : ℝ) := X p s - W p s
  have hX (p : C(ℝ≥0, BoxE S)) : Continuous (X p) :=
    continuous_pi fun x => (box_path_spec S m g hg u p).1 x
  have hW (p : C(ℝ≥0, BoxE S)) : Continuous (W p) := by
    apply continuous_pi
    intro x
    exact (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) x).continuous.comp
      (p.continuous.comp continuous_real_toNNReal))).sub continuous_const
  have hZ (p : C(ℝ≥0, BoxE S)) : Continuous (Z p) := (hX p).sub (hW p)
  have he (p : C(ℝ≥0, BoxE S)) (s : ℝ) :
      extend S (WithLp.toLp 2 (X p s)) = boxPath S m g hg u p s := by
    funext x
    by_cases hx : x ∈ S
    · simp only [extend, hx, dite_true]
      rfl
    · rw [(box_path_spec S m g hg u p).2.2.1 s x hx]
      exact dite_eq_right hx
  have hDrift := boxDrift_smooth S m g
  have hderiv (p : C(ℝ≥0, BoxE S)) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (Z p) (boxDrift S m g (X p s)) (Ici s) s := by
    let B (r : ℝ) := boxDrift S m g (X p r)
    have hB : Continuous B := hDrift.continuous.comp (hX p)
    have hI : EqOn (Z p) (fun r => WithLp.ofLp u + ∫ a in (0 : ℝ)..r, B a) (Ici s) := by
      intro r hr
      funext x
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) x).intervalIntegral_comp_comm
        (hB.intervalIntegrable (μ := volume) 0 r)
      change (∫ a in (0 : ℝ)..r, B a x) = (∫ a in (0 : ℝ)..r, B a) x at hproj
      change Z p r x = u x + (∫ a in (0 : ℝ)..r, B a) x
      rw [← hproj]
      simp only [B, boxDrift, he]
      have hpath := (box_path_spec S m g hg u p).2.2.2 x r (hs.trans hr)
      change X p r x - W p r x = u x + _
      change X p r x = u x + W p r x + _ at hpath
      rw [hpath]
      abel
    have hd := intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable (μ := volume) 0 s)
      hB.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
    exact (hd.const_add (WithLp.ofLp u)).hasDerivWithinAt.congr hI (hI (le_refl s))
  let A := (Icc (0 : ℝ) t).image (X w) ∪ (Icc (0 : ℝ) t).image (X v)
  have hA : IsCompact A := (isCompact_Icc.image (hX w)).union (isCompact_Icc.image (hX v))
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : S → ℝ)
  let D := Metric.closedBall (0 : S → ℝ) R
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : S → ℝ) R).image
    (hDrift.continuous_fderiv (by simp)).nnnorm).bddAbove
  have hF : LipschitzOnWith M (boxDrift S m g) D :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hDrift.differentiable one_ne_zero z) (fun z hz => hM ⟨z, hz, rfl⟩)
  have hWsame (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : W w s = W v s := by
    have hs' : s.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
    funext x
    simp only [W, h hs', h (zero_le : (0 : ℝ≥0) ≤ t)]
  let d (s : ℝ) := {z : S → ℝ | z + W w s ∈ D}
  have hw (s : ℝ) (hs : s ∈ Ico 0 (t : ℝ)) : Z w s ∈ d s := by
    have hh : X w s ∈ A := Or.inl ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    simpa only [d, mem_ofPred_eq, Z, sub_add_cancel] using hR hh
  have hv (s : ℝ) (hs : s ∈ Ico 0 (t : ℝ)) : Z v s ∈ d s := by
    have hh : X v s ∈ A := Or.inr ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    simpa only [d, mem_ofPred_eq, hWsame s ⟨hs.1, hs.2.le⟩, Z, sub_add_cancel] using hR hh
  have hinit : Z w 0 = Z v 0 := by
    funext x
    have hh (p : C(ℝ≥0, BoxE S)) : X p 0 x = u x := by
      simp only [X, (box_path_spec S m g hg u p).2.1, extend, x.property, dite_true]
    simp only [Z, Pi.sub_apply, hh, W, Real.toNNReal_zero, sub_self]
  have hEq := ODE_solution_unique_of_mem_Icc_right
    (v := fun s z => boxDrift S m g (z + W w s)) (s := d)
    (fun s _ a ha b hb => (hF ha hb).trans_eq (by rw [edist_add_right]))
    (hZ w).continuousOn
    (fun s hs => by simpa only [Z, sub_add_cancel] using hderiv w s hs.1) hw
    (hZ v).continuousOn
    (fun s hs => by
      rw [hWsame s ⟨hs.1, hs.2.le⟩]
      simpa only [Z, sub_add_cancel] using hderiv v s hs.1) hv hinit
  have hXt : X w t = X v t := by
    have H := hEq (right_mem_Icc.mpr t.2)
    change X w t - W w t = X v t - W v t at H
    rw [hWsame _ (right_mem_Icc.mpr t.2)] at H
    exact sub_left_inj.mp H
  funext x
  by_cases hx : x ∈ S
  · exact congrFun hXt ⟨x, hx⟩
  · rw [(box_path_spec S m g hg u w).2.2.1 _ _ hx,
      (box_path_spec S m g hg u v).2.2.1 _ _ hx]

end Phi44.Proofs.Generator
