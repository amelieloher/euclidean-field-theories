module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Taylor.Taylor03

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Pointwise.Param`
- `YMFlow.M1.Proofs.Quadratic.Basic`
- `YMFlow.M1.Proofs.Realise.Local`
- `YMFlow.M1.Proofs.Sbar.Reindex`
- `YMFlow.M1.Proofs.SmallFine.Cell`
- `YMFlow.M1.Proofs.Stability.Grad`
- `YMFlow.M1.Proofs.Taylor.Act2`
- `YMFlow.M1.Proofs.Taylor.Dd`
- `YMFlow.M1.Proofs.Taylor.ExpSmooth`
- `YMFlow.M1.Proofs.Taylor.Quad`
- `YMFlow.M2.Proofs.BypartsP.Sym`
- `YMFlow.M2.Proofs.CriticalField.Weights`
- `YMFlow.M2.Proofs.ExactStep.Param`
- `YMFlow.M2.Proofs.TaylorRules.DInt`
- `YMFlow.M2.Proofs.TaylorRules.Slice`
- `YMFlow.M2.Proofs.TreePolyN.Words`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsFiniteMeasure P]

/-- First derivative under the integral sign, for derivatives bounded on an open set. -/
theorem hasFDerivAt_param {φ : E → Z → F} {s : Set E} (hs : IsOpen s)
    (hd : ∀ z, Differentiable ℝ (fun a => φ a z))
    (h0 : ∀ a ∈ s, AEStronglyMeasurable (φ a) P)
    (h1 : ∀ a ∈ s, AEStronglyMeasurable (fun z => fderiv ℝ (fun x => φ x z) a) P)
    (b0 : ∃ B, ∀ z, ∀ a ∈ s, ‖φ a z‖ ≤ B)
    (b1 : ∃ B, ∀ z, ∀ a ∈ s, ‖fderiv ℝ (fun x => φ x z) a‖ ≤ B) {a : E} (ha : a ∈ s) :
    HasFDerivAt (fun x => ∫ z, φ x z ∂P) (∫ z, fderiv ℝ (fun x => φ x z) a ∂P) a := by
  obtain ⟨B0, hB0⟩ := b0
  obtain ⟨B1, hB1⟩ := b1
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F' := fun x z => fderiv ℝ (fun x => φ x z) x) (bound := fun _ => B1) (hs.mem_nhds ha)
    ?_ ?_ (h1 a ha) ?_ ?_ ?_
  · filter_upwards [hs.mem_nhds ha] with x hx using h0 x hx
  · exact Integrable.of_bound (h0 a ha) B0 (Filter.Eventually.of_forall fun z => hB0 z a ha)
  · exact Filter.Eventually.of_forall fun z x hx => hB1 z x hx
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun z x _ => ((hd z) x).hasFDerivAt

/-- Smoothness and iterated derivatives of a parametric integral, for derivatives bounded on an
open set uniformly in the parameter. -/
theorem param_contDiff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : Type*}
    [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P] (s : Set E) (hs : IsOpen s) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (φ : E → Z → F),
      (∀ z, ContDiff ℝ ∞ (fun a => φ a z)) →
      (∀ k ≤ n, ∀ a ∈ s, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ k (fun x => φ x z) a) P) →
      (∀ k ≤ n, ∃ B, ∀ z, ∀ a ∈ s, ‖iteratedFDeriv ℝ k (fun x => φ x z) a‖ ≤ B) →
      ContDiffOn ℝ n (fun a => ∫ z, φ a z ∂P) s ∧
        ∀ a ∈ s, ∀ k ≤ n, iteratedFDeriv ℝ k (fun a => ∫ z, φ a z ∂P) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => φ x z) a ∂P := by
  induction n with
  | zero =>
    intro F _ _ _ φ hs' hm hb
    have hm0 := hm 0 le_rfl
    obtain ⟨B, hB⟩ := hb 0 le_rfl
    have hm0' : ∀ a ∈ s, AEStronglyMeasurable (φ a) P := by
      intro a ha
      have := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_aestronglyMeasurable
        (hm0 a ha)
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [iteratedFDeriv_zero_eq_comp]
    have hcont : ContinuousOn (fun a => ∫ z, φ a z ∂P) s := by
      refine continuousOn_of_dominated (bound := fun _ => B) hm0' (fun a ha => ?_)
        (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
      · exact Filter.Eventually.of_forall fun z => by
          simpa using hB z a ha
      · exact ((hs' z).continuous).continuousOn
    refine ⟨?_, fun a ha k hk => ?_⟩
    · exact contDiffOn_zero.2 hcont
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun z => φ a z)).symm
  | succ n ih =>
    intro F _ _ _ φ hs' hm hb
    set ψ : E → Z → (E →L[ℝ] F) := fun a z => fderiv ℝ (fun x => φ x z) a with hψ
    have hψs : ∀ z, ContDiff ℝ ∞ (fun a => ψ a z) := fun z => (hs' z).fderiv_right (by simp)
    have hrel : ∀ z k a, iteratedFDeriv ℝ k (fun x => ψ x z) a =
        (continuousMultilinearCurryRightEquiv' ℝ k E F)
          (iteratedFDeriv ℝ (k + 1) (fun x => φ x z) a) := by
      intro z k a
      have := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := fun x => φ x z) (x := a)
      simp only [Function.comp_apply] at this
      rw [this]
      simp [hψ]
    have hmψ : ∀ k ≤ n, ∀ a ∈ s,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ k (fun x => ψ x z) a) P := by
      intro k hk a ha
      simp_rw [hrel]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp_aestronglyMeasurable
        (hm (k + 1) (by omega) a ha)
    have hbψ : ∀ k ≤ n, ∃ B, ∀ z, ∀ a ∈ s, ‖iteratedFDeriv ℝ k (fun x => ψ x z) a‖ ≤ B := by
      intro k hk
      obtain ⟨B, hB⟩ := hb (k + 1) (by omega)
      exact ⟨B, fun z a ha => by
        have := hB z a ha
        rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun x => φ x z) (x := a) (n := k)] at this
        exact this⟩
    obtain ⟨hcd, hit⟩ := ih (E →L[ℝ] F) ψ hψs hmψ hbψ
    have hd : ∀ z, Differentiable ℝ (fun a => φ a z) := fun z => (hs' z).differentiable (by simp)
    have h0 : ∀ a ∈ s, AEStronglyMeasurable (φ a) P := by
      intro a ha
      have := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_aestronglyMeasurable
        (hm 0 (by omega) a ha)
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [iteratedFDeriv_zero_eq_comp]
    have h1 : ∀ a ∈ s, AEStronglyMeasurable (fun z => fderiv ℝ (fun x => φ x z) a) P := by
      intro a ha
      have := (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).continuous.comp_aestronglyMeasurable
        (hmψ 0 (by omega) a ha)
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [iteratedFDeriv_zero_eq_comp, hψ]
    have b0 : ∃ B, ∀ z, ∀ a ∈ s, ‖φ a z‖ ≤ B := by
      obtain ⟨B, hB⟩ := hb 0 (by omega)
      exact ⟨B, fun z a ha => by simpa using hB z a ha⟩
    have b1 : ∃ B, ∀ z, ∀ a ∈ s, ‖fderiv ℝ (fun x => φ x z) a‖ ≤ B := by
      obtain ⟨B, hB⟩ := hbψ 0 (by omega)
      exact ⟨B, fun z a ha => by simpa [hψ] using hB z a ha⟩
    have hfd : ∀ a ∈ s, HasFDerivAt (fun x => ∫ z, φ x z ∂P) (∫ z, ψ a z ∂P) a :=
      fun a ha => hasFDerivAt_param hs hd h0 h1 b0 b1 ha
    have hfd' : ∀ a ∈ s, fderiv ℝ (fun x => ∫ z, φ x z ∂P) a = ∫ z, ψ a z ∂P :=
      fun a ha => (hfd a ha).fderiv
    refine ⟨?_, fun a ha k hk => ?_⟩
    · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun a ha => (hfd a ha).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hcd.congr fun a ha => hfd' a ha
    · rcases k with _ | k
      · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
        exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
          (fun z => φ a z)).symm
      · have hev : fderiv ℝ (fun x => ∫ z, φ x z ∂P) =ᶠ[nhds a] fun y => ∫ z, ψ y z ∂P := by
          filter_upwards [hs.mem_nhds ha] with y hy using hfd' y hy
        have e1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k)
          (f := fun x => ∫ z, φ x z ∂P) (x := a)
        simp only [Function.comp_apply] at e1
        rw [e1, (hev.iteratedFDeriv ℝ k).self_of_nhds, hit a ha k (by omega)]
        have e2 : ∀ z, iteratedFDeriv ℝ (k + 1) (fun x => φ x z) a =
            (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
              (iteratedFDeriv ℝ k (fun x => ψ x z) a) := by
          intro z
          rw [hrel]; simp
        simp_rw [e2]
        exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.toContinuousLinearEquiv.integral_comp_comm
          (fun z => iteratedFDeriv ℝ k (fun x => ψ x z) a)).symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {F : Kern}

/-- The sum over the links of one direction `i'` is the sum over the points. -/
theorem tsum_slice (f : Link ℤ → ℝ) (i' : Dir) :
    ∑' e' : Link ℤ, (if e'.2 = i' then f e' else 0) = ∑' z : Pt ℤ, f (z, i') := by
  have hinj : Function.Injective (fun z : Pt ℤ => ((z, i') : Link ℤ)) := fun _ _ h => (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun z => by simp
  · intro e' he
    have : e'.2 = i' := by
      by_contra hne
      exact he (by simp [hne])
    exact ⟨e'.1, Prod.ext rfl this.symm⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {L : ℕ+}

theorem cabs_add_le (a b : Torus L) :
    CoordAbs.cabs (a + b) ≤ CoordAbs.cabs a + CoordAbs.cabs b := by
  show (ZMod.valMinAbs (a + b)).natAbs ≤ (ZMod.valMinAbs a).natAbs + (ZMod.valMinAbs b).natAbs
  exact (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

/-- The iterated derivative of a composition with a linear isometry equivalence on the right. -/
theorem iteratedFDeriv_comp_lie {G E F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : G ≃ₗᵢ[ℝ] E) (f : E → F) (x : G) (i : ℕ) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => (g : G →L[ℝ] E) := by
  have h := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f
    (s := Set.univ) uniqueDiffOn_univ (x := x) (Set.mem_univ _) i
  simp only [iteratedFDerivWithin_univ, Set.preimage_univ] at h
  exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem coarsePt_add_int (h : (Lf : ℕ) = b * Lc) (u : ZMod (Lc : ℕ)) (k : ℤ) :
    ((b * (u + (k : ZMod (Lc : ℕ))).val : ℕ) : Torus Lf) =
      ((b * u.val : ℕ) : Torus Lf) + (b : Torus Lf) * (k : Torus Lf) := by
  have e : u + (k : ZMod (Lc : ℕ)) = (((u.val : ℤ) + k : ℤ) : ZMod (Lc : ℕ)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e]
  have h1 := ZMod.val_intCast (n := (Lc : ℕ)) ((u.val : ℤ) + k)
  have h2 : (((b * ((((u.val : ℤ) + k : ℤ) : ZMod (Lc : ℕ)).val) : ℕ) : ℤ) : Torus Lf) =
      ((b * ((u.val : ℤ) + k) : ℤ) : Torus Lf) := by
    have : ((b * ((((u.val : ℤ) + k : ℤ) : ZMod (Lc : ℕ)).val) : ℕ) : ℤ) =
        ((b : ℤ) * (((u.val : ℤ) + k) % (Lc : ℤ))) := by
      rw [Nat.cast_mul, h1]
    rw [this, ← Int.mul_emod_mul_of_pos _ _ (show (0 : ℤ) < b by exact_mod_cast YMFlow.Lib.Misc.b_pos h)]
    have hL : ((Lf : ℕ) : ℤ) = (b : ℤ) * (Lc : ℤ) := by exact_mod_cast h
    rw [← hL]
    exact ZMod.intCast_mod _ _
  have h3 : ((b * ((((u.val : ℤ) + k : ℤ) : ZMod (Lc : ℕ)).val) : ℕ) : Torus Lf) =
      (((b * ((((u.val : ℤ) + k : ℤ) : ZMod (Lc : ℕ)).val) : ℕ) : ℤ) : Torus Lf) := by
    simp
  rw [h3, h2]
  push_cast
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Matrix

theorem curlSq_gradFin (φ : Pt ℤ →₀ ℝ) : curlSq (gradFin φ) = 0 := by
  unfold curlSq
  refine Finset.sum_eq_zero fun p _ => ?_
  have : curl (⇑(gradFin φ)) p = curl (grad (⇑φ)) p := by
    unfold curl
    simp only [gradFin_apply]
  rw [this, YMFlow.Lib.Poly.curl_grad']
  simp

/-- A symmetric kernel whose quadratic form is `≥ 0` annihilates every `g` with `Q(g) = 0`. -/
theorem row_zero_of_quad_zero (K : Kern) (hs : K.IsSymm) (hpos : ∀ A : Link ℤ →₀ ℝ, 0 ≤ K.quad A)
    (g : Link ℤ →₀ ℝ) (hg : K.quad g = 0) (e : Link ℤ) :
    ∑ e' ∈ g.support, K e e' * g e' = 0 := by
  classical
  set S : Finset (Link ℤ) := insert e g.support with hSdef
  let M : Matrix S S ℝ := fun a b => K a b
  have hM : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext a b
      simp [M, hs a b]
    · intro x
      let A : Link ℤ →₀ ℝ := ∑ a : S, Finsupp.single (a : Link ℤ) (x a)
      have hA : ∀ a : S, A a = x a := by
        intro a
        simp only [A, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          have : (b : Link ℤ) ≠ a := fun h => hb (Subtype.ext h)
          simp [this]
        · simp
      have hsub : A.support ⊆ S := by
        intro f hf
        by_contra hfS
        have : A f = 0 := by
          simp only [A, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
          refine Finset.sum_eq_zero fun a _ => ?_
          have : (a : Link ℤ) ≠ f := fun h => hfS (h ▸ a.2)
          simp [this]
        exact (Finsupp.mem_support_iff.1 hf) this
      have := hpos A
      rw [YMFlow.Lib.Misc.quad_eq_sum_superset K A S hsub] at this
      have e1 : ∑ a ∈ S, ∑ b ∈ S, A a * K a b * A b = star x ⬝ᵥ M *ᵥ x := by
        rw [← Finset.sum_coe_sort S]
        simp only [dotProduct, Matrix.mulVec, M, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hA a, hA b]
        ring
      rwa [e1] at this
  have hx : star (fun a : S => g a) ⬝ᵥ M *ᵥ (fun a : S => g a) = 0 := by
    have hsub : g.support ⊆ S := Finset.subset_insert _ _
    rw [← hg, YMFlow.Lib.Misc.quad_eq_sum_superset K g S hsub]
    rw [← Finset.sum_coe_sort S]
    simp only [dotProduct, Matrix.mulVec, M, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h0 := (hM.dotProduct_mulVec_zero_iff _).1 hx
  have h1 := congrFun h0 ⟨e, Finset.mem_insert_self _ _⟩
  simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at h1
  rw [Finset.sum_coe_sort S (fun b => K e b * g b)] at h1
  rw [← h1]
  exact Finset.sum_subset (Finset.subset_insert _ _) (fun b _ hb => by
    simp [Finsupp.notMem_support_iff.1 hb])

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `t ↦ D^k g(t v)[m]` is `D^{k+1} g(t v)[v, m]`. -/
theorem hasDerivAt_iter {g : E → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (k : ℕ)
    (hk : (k : WithTop ℕ∞) < n) (v : E) (m : Fin k → E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k g (t • v) m)
      (iteratedFDeriv ℝ (k + 1) g (t • v) (Fin.cons v m)) t := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ k g) := hg.differentiable_iteratedFDeriv hk
  have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h2 : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k g (t • v))
      (fderiv ℝ (iteratedFDeriv ℝ k g) (t • v) v) t :=
    (hd (t • v)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ m).hasFDerivAt.comp_hasDerivAt t h2
  have h4 : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k g (t • v) m)
      ((fderiv ℝ (iteratedFDeriv ℝ k g) (t • v) v) m) t := h3
  have h5 : (iteratedFDeriv ℝ (k + 1) g (t • v)) (Fin.cons v m) =
      (fderiv ℝ (iteratedFDeriv ℝ k g) (t • v) v) m := by
    rw [iteratedFDeriv_succ_apply_left]; rfl
  rw [h5]; exact h4

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ}

theorem iteratedFDeriv_comp_clm_at_Taylor {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : G →L[ℝ] E) {f : E → F} {x : G} {n : ℕ} (hf : ContDiffAt ℝ n f (S x)) :
    iteratedFDeriv ℝ n (f ∘ S) x =
      (iteratedFDeriv ℝ n f (S x)).compContinuousLinearMap fun _ => S := by
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 (hf.eventually (by simp))
  have hon : ContDiffOn ℝ n f t := fun y hy => (ht y hy).contDiffWithinAt
  have hu : IsOpen (S ⁻¹' t) := hto.preimage S.continuous
  have h1 := S.iteratedFDerivWithin_comp_right hon hto.uniqueDiffOn hu.uniqueDiffOn hxt le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hu hxt,
    iteratedFDerivWithin_of_isOpen n hto hxt] at h1
  exact h1

theorem iter_scale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} (c s : ℝ) (g : W → ℝ)
    {x : W} (hg : ContDiffAt ℝ n g (s • x)) (m : Fin n → W) :
    iteratedFDeriv ℝ n (fun y => c * g (s • y)) x m = c * s ^ n * iteratedFDeriv ℝ n g (s • x) m := by
  let S : W →L[ℝ] W := s • ContinuousLinearMap.id ℝ W
  have hS : ∀ y, S y = s • y := fun y => rfl
  have hg' : ContDiffAt ℝ n g (S x) := by rw [hS]; exact hg
  have h1 : ContDiffAt ℝ n (g ∘ S) x := ContDiffAt.comp x (by rwa [hS] at hg') S.contDiff.contDiffAt
  have h2 : (fun y => c * g (s • y)) = c • (g ∘ S) := by
    funext y; simp [hS]
  rw [h2, iteratedFDeriv_const_smul_apply h1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor S hg']
  simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hS, smul_eq_mul]
  rw [show (fun i => s • m i) = fun i => s • m i from rfl, ContinuousMultilinearMap.map_smul_univ]
  simp [mul_assoc]

/-- `dirDeriv` of a function `g ∘ (w₀ + M ·)`. -/
theorem dirDeriv_comp_aff {R : Type} [CommRing R] [DecidableEq R] [Fintype (Link R)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : W → ℝ) (M : Field R (Lie N) →L[ℝ] W) (w₀ : W) (A : Field R (Lie N)) {j : ℕ}
    (es : Fin j → Link R) (Xs : Fin j → Lie N) (hg : ContDiffAt ℝ j g (w₀ + M A)) :
    dirDeriv (fun A' => g (w₀ + M A')) A es Xs =
      iteratedFDeriv ℝ j g (w₀ + M A) (fun i => M (atLink (es i) (Xs i))) := by
  unfold dirDeriv
  let S : (Fin j → ℝ) →L[ℝ] W :=
    ∑ i : Fin j, (ContinuousLinearMap.proj i : (Fin j → ℝ) →L[ℝ] ℝ).smulRight
      (M (atLink (es i) (Xs i)))
  have hS : ∀ t : Fin j → ℝ, S t = ∑ i, t i • M (atLink (es i) (Xs i)) := by
    intro t; simp [S]
  have hfun : (fun t : Fin j → ℝ => g (w₀ + M (A + ∑ i, t i • atLink (es i) (Xs i)))) =
      (g ∘ fun w => (w₀ + M A) + w) ∘ S := by
    funext t
    simp only [Function.comp, hS, map_add, map_sum, map_smul]
    congr 1; abel
  rw [hfun]
  have hg' : ContDiffAt ℝ j (g ∘ fun w => (w₀ + M A) + w) (S 0) := by
    have : S 0 = 0 := by simp
    rw [this]
    have h0 : ContDiffAt ℝ j (fun w : W => (w₀ + M A) + w) 0 :=
      contDiffAt_const.add contDiffAt_id
    exact ContDiffAt.comp (E := W) (F := W) (G := ℝ) (𝕜 := ℝ) (f := fun w => (w₀ + M A) + w) (g := g)
      (0 : W) (by simpa using hg) h0
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor S hg']
  have e : iteratedFDeriv ℝ j (g ∘ fun w => w₀ + M A + w) (S 0) =
      iteratedFDeriv ℝ j g (w₀ + M A) := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) j (w₀ + M A) (S 0)
    simpa [Function.comp_def, map_zero] using this
  rw [e]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => ?_)
  simp [S, Pi.single_apply]

/-- A function of torus fields which is `C^j` along every slice is `C^j`. -/
theorem contDiff_of_smoothSlices {L : ℕ+} {j : ℕ} {f : Field (Torus L) (Lie N) → ℝ}
    (hf : SmoothSlices j f) : ContDiff ℝ j f := by
  classical
  let b := Module.finBasis ℝ (Lie N)
  let κ := Fintype.equivFin (Link (Torus L) × Fin (Module.finrank ℝ (Lie N)))
  let es : Fin _ → Link (Torus L) := fun i => (κ.symm i).1
  let Xs : Fin _ → Lie N := fun i => b (κ.symm i).2
  let T : Field (Torus L) (Lie N) →ₗ[ℝ] (Fin _ → ℝ) :=
    { toFun := fun A i => b.coord (κ.symm i).2 (A (κ.symm i).1)
      map_add' := fun A B => by funext i; simp
      map_smul' := fun c A => by funext i; simp }
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hid : ∀ A : Field (Torus L) (Lie N), A = 0 + ∑ i, T A i • atLink (es i) (Xs i) := by
    intro A
    funext e
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, atLink,
      Pi.single_apply, smul_ite, smul_zero, T, LinearMap.coe_mk, AddHom.coe_mk, es, Xs]
    rw [Fintype.sum_equiv κ.symm _ (fun p : Link (Torus L) × Fin (Module.finrank ℝ (Lie N)) =>
      if e = p.1 then b.coord p.2 (A p.1) • b p.2 else 0) (fun i => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
    · simp [b.sum_repr]
    · intro e' _ hne; simp [Ne.symm hne]
    · simp
  have h := (hf _ 0 es Xs).comp (LinearMap.toContinuousLinearMap T).contDiff
  convert h using 1
  funext A
  exact congrArg f (hid A)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open NormedSpace
variable {N : ℕ}

/-- The matrix entries as a function on the entries space. -/
def entriesL (N : ℕ) : (Matrix (Fin N) (Fin N) ℂ) →L[ℝ] (Fin N → Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.id : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] (Fin N → Fin N → ℂ))

open scoped Matrix.Norms.Frobenius in
/-- The entries of `exp b`, a `C^∞` function of `b ∈ 𝔰𝔲(N)`. -/
theorem contDiff_expEntries : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun X : Lie N => (fun s t => (expSU X : Matrix (Fin N) (Fin N) ℂ) s t : Fin N → Fin N → ℂ)) := by
  have h : (fun X : Lie N => (fun s t => (expSU X : Matrix (Fin N) (Fin N) ℂ) s t : Fin N → Fin N → ℂ)) =
      (entriesL N) ∘ (NormedSpace.exp ∘ (YMFlow.Lib.Misc.matL N)) := rfl
  rw [h]
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (entriesL N) :=
    ContinuousLinearMap.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (entriesL N)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Misc.matL N) :=
    ContinuousLinearMap.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (YMFlow.Lib.Misc.matL N)
  exact h1.comp (YMFlow.Lib.SUChart.contDiff_exp_mat_Lowest.comp h2)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem hess_eq_iter (f : W → ℝ) (v u u' : W) :
    fderiv ℝ (fderiv ℝ f) v u' u = iteratedFDeriv ℝ 2 f v ![u', u] := by
  rw [iteratedFDeriv_two_apply]; rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDeriv_apply_fderiv {f : E → ℝ} {x : E} {n : ℕ} (hf : ContDiffAt ℝ (n + 1) f x)
    (v : E) (u : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x u = iteratedFDeriv ℝ n (fderiv ℝ f) x u v := by
  have hd : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  have e : (fun y => fderiv ℝ f y v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f := rfl
  rw [e, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hd le_rfl]
  rfl

/-- **The slot lemma.** -/
theorem iteratedFDeriv_update_const :
    ∀ (k : ℕ) (f : E → ℝ) (x : E), ContDiffAt ℝ (k + 1) f x → ∀ (P δ : E) (i : Fin (k + 1)),
      iteratedFDeriv ℝ (k + 1) f x (Function.update (fun _ => P) i δ) =
        iteratedFDeriv ℝ (k + 1) f x (Fin.snoc (fun _ => P) δ)
  | 0, f, x, _, P, δ, i => by
      fin_cases i
      congr 1
      funext j
      fin_cases j
      simp [Fin.snoc]
  | k + 1, f, x, hf, P, δ, i => by
      -- the case of a slot after the first one
      have hsucc : ∀ j : Fin (k + 1),
          iteratedFDeriv ℝ (k + 2) f x (Function.update (fun _ => P) j.succ δ) =
            iteratedFDeriv ℝ (k + 2) f x (Fin.snoc (fun _ => P) δ) := by
        intro j
        have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ (k + 1 + 1) f y :=
          hf.eventually (by simp)
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) x :=
          hf.differentiableAt_iteratedFDeriv (by norm_cast; omega)
        have heq : (fun y => iteratedFDeriv ℝ (k + 1) f y (Function.update (fun _ => P) j δ)) =ᶠ[nhds x]
            (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.snoc (fun _ => P) δ)) := by
          filter_upwards [hev] with y hy
          exact iteratedFDeriv_update_const k f y (hy.of_le (by norm_cast; omega)) P δ j
        have h1 : Function.update (fun _ => P) j.succ δ =
            Fin.cons P (Function.update (fun _ : Fin (k + 1) => P) j δ) := by
          funext l
          refine Fin.cases ?_ (fun l => ?_) l
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hl : l = j
            · subst hl; simp
            · simp [Function.update_of_ne hl, Function.update_of_ne (fun h => hl (Fin.succ_injective _ h))]
        have hcc : (Fin.cons P (fun _ : Fin k => P) : Fin (k + 1) → E) = fun _ => P := by
          funext l
          refine Fin.cases ?_ (fun l => ?_) l <;> simp
        have h2 : (Fin.snoc (fun _ => P) δ : Fin (k + 2) → E) =
            Fin.cons P (Fin.snoc (fun _ : Fin k => P) δ) := by
          rw [Fin.cons_snoc_eq_snoc_cons, hcc]
        rw [h1, h2, iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
        simp only [Fin.cons_zero, Fin.tail_cons]
        rw [YMFlow.Lib.LatticeSym.fderiv_iteratedFDeriv_apply hd, YMFlow.Lib.LatticeSym.fderiv_iteratedFDeriv_apply hd, heq.fderiv_eq]
      -- the first slot
      refine Fin.cases ?_ (fun j => hsucc j) i
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp; norm_num)
        have e1 : (Function.update (fun _ => P) 0 δ : Fin 2 → E) = ![δ, P] := by
          funext l; fin_cases l <;> simp
        have e2 : (Fin.snoc (fun _ : Fin 1 => P) δ : Fin 2 → E) = ![P, δ] := by
          funext l; fin_cases l <;> rfl
        rw [e1, e2]
        exact hs.iteratedFDeriv_cons
      · -- move `δ` from the first slot to the slot `k` through the derivative of `y ↦ Df(y)P`
        have hg : ContDiffAt ℝ (k + 1) (fun y => fderiv ℝ f y P) x := by
          have : ContDiffAt ℝ (k + 1) (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
          exact (ContinuousLinearMap.apply ℝ ℝ P).contDiff.contDiffAt.comp x this
        have hIH := iteratedFDeriv_update_const k (fun y => fderiv ℝ f y P) x hg P δ 0
        rw [iteratedFDeriv_apply_fderiv hf, iteratedFDeriv_apply_fderiv hf] at hIH
        have e1 : (Function.update (fun _ => P) 0 δ : Fin (k + 2) → E) =
            Fin.snoc (Function.update (fun _ : Fin (k + 1) => P) 0 δ) P := by
          funext l
          refine Fin.lastCases ?_ (fun l => ?_) l
          · simp
          · rw [Fin.snoc_castSucc]
            by_cases hl : l = 0
            · subst hl; simp
            · rw [Function.update_of_ne hl, Function.update_of_ne]
              exact fun h => hl (Fin.castSucc_injective _ (by simpa using h))
        have e2 : (Fin.snoc (Fin.snoc (fun _ : Fin k => P) δ) P : Fin (k + 2) → E) =
            Function.update (fun _ => P) (⟨k - 1, by omega⟩ : Fin (k + 1)).succ δ := by
          funext l
          refine Fin.lastCases ?_ (fun l => ?_) l
          · rw [Fin.snoc_last, Function.update_of_ne]
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          · rw [Fin.snoc_castSucc]
            refine Fin.lastCases ?_ (fun l => ?_) l
            · rw [Fin.snoc_last]
              have : (Fin.castSucc (Fin.last k) : Fin (k + 2)) = (⟨k - 1, by omega⟩ : Fin (k + 1)).succ := by
                ext; simp; omega
              rw [this, Function.update_self]
            · rw [Fin.snoc_castSucc, Function.update_of_ne]
              intro h
              have := congrArg Fin.val h
              simp at this
              have := l.isLt
              omega
        have h4 : iteratedFDeriv ℝ (k + 2) f x (Fin.snoc (Fin.snoc (fun _ : Fin k => P) δ) P) =
            iteratedFDeriv ℝ (k + 1) (fderiv ℝ f) x (Fin.snoc (fun _ => P) δ) P := by
          rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
        rw [e1, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, hIH, ← h4, e2]
        exact hsucc _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `(1 + d(S))^m ‖a_S‖_{C^k}` on the terms `q = (p, S)` with `e - p ∈ S`. -/
def wq (W : LocalTerms N c Cj) (k m : ℕ) (e : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 then (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal
  else 0

theorem wq_nonneg (W : LocalTerms N c Cj) (k m : ℕ) (e : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) :
    0 ≤ wq W k m e q := by
  unfold wq; split_ifs <;> positivity

theorem summable_sigma_wt (W : LocalTerms N c Cj) (k m : ℕ) :
    Summable fun σ : (Σ S : Finset (Link ℤ), ↥S) =>
      (1 + (dOrigin σ.1 : ℝ)) ^ m * (cNorm (W.a σ.1) σ.1 k).toReal := by
  refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
  have h : ∀ S : Finset (Link ℤ), ∑' _ : ↥S, (1 + (dOrigin S : ℝ)) ^ m * (cNorm (W.a S) S k).toReal =
      (S.card : ℝ) * ((1 + (dOrigin S : ℝ)) ^ m * (cNorm (W.a S) S k).toReal) := fun S => by
    rw [tsum_fintype]; simp
  simp only [h]
  have hs := ENNReal.summable_toReal (YMFlow.Lib.OneStep.weighted_ne_top W k)
  have hc := W.c_pos
  refine Summable.of_nonneg_of_le (fun S => by positivity) (fun S => ?_)
    (hs.mul_left (64 * YMFlow.Lib.Series.powA (m + 4) c))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  set d : ℝ := (dOrigin S : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 := YMFlow.Lib.Series.pow_exp_le (m + 4) hc hd
  have h2 : Real.exp (-(c / 2 * d)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hp := YMFlow.Lib.Series.powA_nonneg (m + 4) hc
  have h3 : (1 + d) ^ (m + 4) ≤ YMFlow.Lib.Series.powA (m + 4) c * Real.exp (c * d) := by
    have e2 : Real.exp (-(c * d)) * Real.exp (c * d) = 1 := by
      rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (c * d)
    calc (1 + d) ^ (m + 4) = (1 + d) ^ (m + 4) * Real.exp (-(c * d)) * Real.exp (c * d) := by
          rw [mul_assoc, e2, mul_one]
      _ ≤ YMFlow.Lib.Series.powA (m + 4) c * Real.exp (c * d) := by
          gcongr
          exact h1.trans (mul_le_of_le_one_right hp h2)
  have hcard := YMFlow.Lib.Graphs.card_le_ball_CriticalField S
  have hN := ENNReal.toReal_nonneg (a := cNorm (W.a S) S k)
  calc (S.card : ℝ) * ((1 + d) ^ m * (cNorm (W.a S) S k).toReal)
      ≤ 64 * (1 + d) ^ 4 * ((1 + d) ^ m * (cNorm (W.a S) S k).toReal) := by gcongr
    _ = 64 * (1 + d) ^ (m + 4) * (cNorm (W.a S) S k).toReal := by ring
    _ ≤ 64 * (YMFlow.Lib.Series.powA (m + 4) c * Real.exp (c * d)) * (cNorm (W.a S) S k).toReal := by gcongr
    _ = _ := by ring

theorem summable_wq (W : LocalTerms N c Cj) (k m : ℕ) (e : Link ℤ) : Summable (wq W k m e) := by
  let T := {q : Pt ℤ × Finset (Link ℤ) // ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2}
  let j : T → (Σ S : Finset (Link ℤ), ↥S) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2⟩⟩
  have hj : Function.Injective j := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [j, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  have hcoe : Function.Injective (fun t : T => t.1) := Subtype.val_injective
  have hrange : ∀ q ∉ Set.range (fun t : T => t.1), wq W k m e q = 0 := by
    intro q hq
    unfold wq
    rw [if_neg]
    intro hm
    exact hq ⟨⟨q, hm⟩, rfl⟩
  have hcomp : (wq W k m e ∘ fun t : T => t.1) = (fun σ : (Σ S : Finset (Link ℤ), ↥S) =>
      (1 + (dOrigin σ.1 : ℝ)) ^ m * (cNorm (W.a σ.1) σ.1 k).toReal) ∘ j := by
    funext t
    simp only [Function.comp, wq, j, if_pos t.2]
  have hs : Summable (wq W k m e ∘ fun t : T => t.1) := by
    rw [hcomp]
    exact (summable_sigma_wt W k m).comp_injective hj
  exact (hcoe.summable_iff hrange).1 hs

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory
open scoped ContDiff
variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated derivative of the slice `x ↦ f (x, y)` of a smooth function. -/
theorem iteratedFDeriv_slice_left {f : E₁ × E₂ → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (a : E₁) (y : E₂) :
    iteratedFDeriv ℝ k (fun x => f (x, y)) a =
      (iteratedFDeriv ℝ k f (a, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E₁ E₂) := by
  set h : E₁ × E₂ → F := fun z => f (z + (0, y)) with hh
  have hc : ContDiff ℝ ∞ h := hf.comp (contDiff_id.add contDiff_const)
  have key := (ContinuousLinearMap.inl ℝ E₁ E₂).iteratedFDeriv_comp_right hc a
    (i := k) (by exact_mod_cast le_top)
  have e1 : h ∘ (ContinuousLinearMap.inl ℝ E₁ E₂) = fun x => f (x, y) := by
    funext x
    simp [hh]
  rw [e1] at key
  rw [key, hh, iteratedFDeriv_comp_add_right]
  simp

/-- The iterated derivatives of the slices are jointly continuous. -/
theorem continuous_iteratedFDeriv_slice {f : E₁ × E₂ → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous fun p : E₁ × E₂ => iteratedFDeriv ℝ k (fun x => f (x, p.2)) p.1 := by
  simp_rw [iteratedFDeriv_slice_left hf]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin k => ContinuousLinearMap.inl ℝ E₁ E₂)).continuous.comp
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Set MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E → ℝ} {s : Set E} {a b : ℝ} {n : ℕ}

theorem mem_Icc_of_uIoc (hab : a ≤ b) {θ : ℝ} (h : θ ∈ uIoc a b) : θ ∈ Icc a b := by
  rw [uIoc_of_le hab] at h
  exact Ioc_subset_Icc_self h

theorem intervalIntegrable_of_continuousOn {G : Type} [NormedAddCommGroup G] {F : ℝ → G} (hab : a ≤ b)
    (h : ContinuousOn F (Icc a b)) : IntervalIntegrable F volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rwa [uIcc_of_le hab]

theorem aesm_of_continuousOn {G : Type} [NormedAddCommGroup G] {F : ℝ → G} (hab : a ≤ b)
    (h : ContinuousOn F (Icc a b)) : AEStronglyMeasurable F (volume.restrict (uIoc a b)) :=
  (h.mono fun _ hθ => mem_Icc_of_uIoc hab hθ).aestronglyMeasurable measurableSet_uIoc

theorem intervalIntegral_mlm_apply {k : ℕ} {φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ}
    (hab : a ≤ b) (h : ContinuousOn φ (Icc a b)) (w : Fin k → E) :
    (∫ θ in a..b, φ θ) w = ∫ θ in a..b, φ θ w :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ w).intervalIntegral_comp_comm
    (intervalIntegrable_of_continuousOn hab h)).symm

/-- Differentiation under the integral of the `m`-th derivatives. -/
theorem hasFDerivAt_integral_iteratedFDeriv (hab : a ≤ b) (hs : IsOpen s)
    (hf : ∀ θ ∈ Icc a b, ContDiffOn ℝ (n + 1 : ℕ) (f θ) s)
    (hc : ∀ i ≤ n + 1, ∀ x ∈ s, ContinuousOn (fun θ => iteratedFDeriv ℝ i (f θ) x) (Icc a b))
    (hb : ∀ i ≤ n + 1, ∃ C, ∀ θ ∈ Icc a b, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (f θ) x‖ ≤ C)
    {m : ℕ} (hm : m ≤ n) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ θ in a..b, iteratedFDeriv ℝ m (f θ) y)
      (∫ θ in a..b, iteratedFDeriv ℝ (m + 1) (f θ) x).curryLeft x := by
  obtain ⟨C, hC⟩ := hb (m + 1) (by omega)
  have hd : ∀ θ ∈ Icc a b, ∀ y ∈ s, HasFDerivAt (iteratedFDeriv ℝ m (f θ))
      (fderiv ℝ (iteratedFDeriv ℝ m (f θ)) y) y := by
    intro θ hθ y hy
    have h1 : ContDiffAt ℝ (n + 1 : ℕ) (f θ) y := (hf θ hθ).contDiffAt (hs.mem_nhds hy)
    exact ((h1.iteratedFDeriv_right (m := 1) (i := m) (by norm_cast; omega)).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y θ => iteratedFDeriv ℝ m (f θ) y)
    (F' := fun y θ => fderiv ℝ (iteratedFDeriv ℝ m (f θ)) y) (bound := fun _ => C)
    (hs.mem_nhds hx)
    (Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy => aesm_of_continuousOn hab (hc m (by omega) y hy))
    (intervalIntegrable_of_continuousOn hab (hc m (by omega) x hx))
    (by
      simp only [fderiv_iteratedFDeriv]
      exact L.continuous.comp_aestronglyMeasurable
        (aesm_of_continuousOn hab (hc (m + 1) (by omega) x hx)))
    (Filter.Eventually.of_forall fun θ hθ y hy => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hC θ (mem_Icc_of_uIoc hab hθ) y hy)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ y hy => hd θ (mem_Icc_of_uIoc hab hθ) y hy)
  have hcont1 : ContinuousOn (fun θ => fderiv ℝ (iteratedFDeriv ℝ m (f θ)) x) (Icc a b) := by
    simp only [fderiv_iteratedFDeriv]
    exact L.continuous.comp_continuousOn (hc (m + 1) (by omega) x hx)
  have e : ∫ θ in a..b, fderiv ℝ (iteratedFDeriv ℝ m (f θ)) x =
      (∫ θ in a..b, iteratedFDeriv ℝ (m + 1) (f θ) x).curryLeft := by
    ext v w
    rw [ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_of_continuousOn hab hcont1) v,
      intervalIntegral_mlm_apply (φ := fun θ => fderiv ℝ (iteratedFDeriv ℝ m (f θ)) x v) hab
        ((ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn hcont1) w,
      ContinuousMultilinearMap.curryLeft_apply,
      intervalIntegral_mlm_apply hab (hc (m + 1) (by omega) x hx)]
    simp only [fderiv_iteratedFDeriv, Function.comp_apply]
    rfl
  rw [e] at h
  exact h

/-- **Smooth parametric integrals.** -/
theorem contDiffOn_intervalIntegral (hab : a ≤ b) (hs : IsOpen s)
    (hf : ∀ θ ∈ Icc a b, ContDiffOn ℝ (n + 1 : ℕ) (f θ) s)
    (hc : ∀ i ≤ n + 1, ∀ x ∈ s, ContinuousOn (fun θ => iteratedFDeriv ℝ i (f θ) x) (Icc a b))
    (hb : ∀ i ≤ n + 1, ∃ C, ∀ θ ∈ Icc a b, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (f θ) x‖ ≤ C) :
    ContDiffOn ℝ n (fun x => ∫ θ in a..b, f θ x) s ∧
      ∀ i ≤ n, ∀ x ∈ s, iteratedFDeriv ℝ i (fun x => ∫ θ in a..b, f θ x) x =
        ∫ θ in a..b, iteratedFDeriv ℝ i (f θ) x := by
  set p : E → FormalMultilinearSeries ℝ E ℝ := fun x i => ∫ θ in a..b, iteratedFDeriv ℝ i (f θ) x
  have hT : HasFTaylorSeriesUpToOn n (fun x => ∫ θ in a..b, f θ x) p s := by
    refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => ?_⟩
    · set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0
      have := L.intervalIntegral_comp_comm
        (intervalIntegrable_of_continuousOn hab (hc 0 (Nat.zero_le _) x hx))
      simp only [p, ContinuousMultilinearMap.curry0_apply]
      rw [show (∫ θ in a..b, iteratedFDeriv ℝ 0 (f θ) x) 0 =
        L (∫ θ in a..b, iteratedFDeriv ℝ 0 (f θ) x) from rfl, ← this]
      simp [L]
    · have hm0 : m < n := by exact_mod_cast hm
      exact (hasFDerivAt_integral_iteratedFDeriv hab hs hf hc hb hm0.le hx).hasFDerivWithinAt
    · have hm' : m ≤ n := by exact_mod_cast hm
      exact fun x hx =>
        (hasFDerivAt_integral_iteratedFDeriv hab hs hf hc hb hm' hx).continuousAt.continuousWithinAt
  refine ⟨hT.contDiffOn, fun i hi x hx => ?_⟩
  have := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at this
  exact this.symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- The slice of `F` at `B` along the fields `X i`. -/
def sliceX_TaylorRules (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ} (X : Fin k → Field ℤ (Lie N))
    (t : Fin k → ℝ) : ℝ :=
  F (B + ∑ i, t i • X i)

theorem sum_embL_TaylorRules {m K : ℕ} (ι : Fin m → Fin K) (u : Fin m → ℝ) (X : Fin K → Field ℤ (Lie N)) :
    ∑ i, YMFlow.Lib.Misc.embL ι u i • X i = ∑ l, u l • X (ι l) := by
  simp only [YMFlow.Lib.Misc.embL_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [ite_smul]

theorem sliceX_sub_TaylorRules (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ) :
    YMFlow.Lib.Taylor.sliceX_TaylorRules F (B + ∑ i, p i • X i) (X ∘ ι) = fun u => YMFlow.Lib.Taylor.sliceX_TaylorRules F B X (p + YMFlow.Lib.Misc.embL ι u) := by
  funext u
  simp only [YMFlow.Lib.Taylor.sliceX_TaylorRules, Function.comp_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib, YMFlow.Lib.Taylor.sum_embL_TaylorRules,
    add_assoc]

/-- The iterated derivative of `u ↦ φ (p + L u)`, `φ` of class `C^j` at `p + L x`. -/
theorem iteratedFDeriv_comp_affine {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {φ : E → ℝ} {p : E} {j : ℕ} (L : E' →L[ℝ] E)
    {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) :
    iteratedFDeriv ℝ j (fun u => φ (p + L u)) x =
      (iteratedFDeriv ℝ j φ (p + L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U, hUo, hpU, hU⟩ : ∃ U, IsOpen U ∧ p + L x ∈ U ∧ ContDiffOn ℝ j φ U := by
    obtain ⟨U, hU, hUc⟩ := hφ.contDiffOn (m := j) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hpV, hUc.mono hVU⟩
  set V : Set E := (fun z => p + z) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (continuous_const.add continuous_id)
  have hψ : ContDiffOn ℝ j (fun z => φ (p + z)) V :=
    hU.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hxV : L x ∈ V := hpU
  have hW : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hψ hVo.uniqueDiffOn hW.uniqueDiffOn hxV le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hW hxV, iteratedFDerivWithin_of_isOpen _ hVo hxV,
    iteratedFDeriv_comp_add_left] at key
  exact key

theorem contDiffAt_comp_affine {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {φ : E → ℝ} {p : E} {j : ℕ∞} (L : E' →L[ℝ] E)
    {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) : ContDiffAt ℝ j (fun u => φ (p + L u)) x :=
  hφ.comp x (contDiffAt_const.add L.contDiff.contDiffAt)

/-- The derivative of a slice at a shifted base point along a sub-family. -/
theorem iteratedFDeriv_sliceX_sub_TaylorRules (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K j : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ j (YMFlow.Lib.Taylor.sliceX_TaylorRules F B X) p) (v : Fin j → Fin m → ℝ) :
    iteratedFDeriv ℝ j (YMFlow.Lib.Taylor.sliceX_TaylorRules F (B + ∑ i, p i • X i) (X ∘ ι)) 0 v =
      iteratedFDeriv ℝ j (YMFlow.Lib.Taylor.sliceX_TaylorRules F B X) p (fun l => YMFlow.Lib.Misc.embL ι (v l)) := by
  rw [YMFlow.Lib.Taylor.sliceX_sub_TaylorRules]
  have h' : ContDiffAt ℝ j (YMFlow.Lib.Taylor.sliceX_TaylorRules F B X) (p + YMFlow.Lib.Misc.embL ι 0) := by simpa using h
  rw [iteratedFDeriv_comp_affine (YMFlow.Lib.Misc.embL ι) h']
  simp

theorem iteratedFDeriv_sliceX_sub_ev_TaylorRules (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ m (YMFlow.Lib.Taylor.sliceX_TaylorRules F B X) p) :
    iteratedFDeriv ℝ m (YMFlow.Lib.Taylor.sliceX_TaylorRules F (B + ∑ i, p i • X i) (X ∘ ι)) 0 (YMFlow.Lib.Misc.ev m) =
      iteratedFDeriv ℝ m (YMFlow.Lib.Taylor.sliceX_TaylorRules F B X) p (fun l => Pi.single (ι l) 1) := by
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_sliceX_sub_TaylorRules F B X ι p h]
  simp [YMFlow.Lib.Misc.embL_single]

/-- **Exchange of the first two directions** of an iterated derivative of a `C^{k+2}` function. -/
theorem iteratedFDeriv_swap01 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    {x : E} {k : ℕ} (hφ : ContDiffAt ℝ (k + 2) φ x) (v : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) φ x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (k + 2) φ x v := by
  set u := Fin.tail (Fin.tail v)
  set h : E → ℝ := fun z => iteratedFDeriv ℝ k φ z u
  have hh : ContDiffAt ℝ 2 h x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ u).contDiff.contDiffAt.comp x
      (hφ.iteratedFDeriv_right (by norm_cast; omega))
  have hsym := hh.isSymmSndFDerivAt (by simp)
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ w : Fin (k + 2) → E, Fin.tail (Fin.tail w) = u →
      iteratedFDeriv ℝ (k + 2) φ x w = fderiv ℝ (fderiv ℝ h) x (w 0) (w 1) := by
    intro w hw
    have d1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) φ) x :=
      (hφ.iteratedFDeriv_right (m := 1) (i := k + 1) (by norm_cast; omega)).differentiableAt
        one_ne_zero
    rw [d1.iteratedFDeriv_succ_apply_left']
    have hev : (fun y => iteratedFDeriv ℝ (k + 1) φ y (Fin.tail w)) =ᶠ[nhds x]
        fun y => fderiv ℝ h y (w 1) := by
      have : ∀ᶠ y in nhds x, ContDiffAt ℝ (k + 1) φ y :=
        (hφ.of_le (by norm_cast; omega)).eventually (by simp)
      filter_upwards [this] with y hy
      have dy : DifferentiableAt ℝ (iteratedFDeriv ℝ k φ) y :=
        (hy.iteratedFDeriv_right (m := 1) (i := k) (by norm_cast; omega)).differentiableAt
          one_ne_zero
      rw [dy.iteratedFDeriv_succ_apply_left']
      simp only [h, ← hw]
      rfl
    rw [hev.fderiv_eq, fderiv_clm_apply hdh (differentiableAt_const _)]
    simp
  rw [key v rfl, key (v ∘ Equiv.swap 0 1), hsym]
  · simp
  · funext i
    simp only [u, Fin.tail, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]

/-- A slot: a link and the index of a basis vector. -/
abbrev Slot (N : ℕ) := Link ℤ × LieIdx N

/-- The coordinate `⟪u_α, A e⟫` of a field at the slot `(e, α)`. -/
def coord (A : Field ℤ (Lie N)) (x : Slot N) : ℝ := inner ℝ (lieBasis N x.2) (A x.1)

end YMFlow.Lib.Taylor
