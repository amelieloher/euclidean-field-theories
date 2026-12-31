module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Prod

public section

noncomputable section

open Filter Topology
open scoped Pointwise

namespace YMFlow.M1.Ibp

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- C1: the iterated derivative of a slice. -/
theorem slice_eq {Ψ : Y → ℝ} (g : P →L[ℝ] Y) {a₀ : Y} {j : ℕ}
    (hΨ : ContDiffAt ℝ (j : WithTop ℕ∞) Ψ a₀) :
    ∀ᶠ x in 𝓝 a₀, iteratedFDeriv ℝ j (fun s => Ψ (x + g s)) 0 =
      (iteratedFDeriv ℝ j Ψ x).compContinuousLinearMap (fun _ => g) := by
  have hev := hΨ.eventually (by simp)
  obtain ⟨W, hWsub, hWo, ha₀⟩ := eventually_nhds_iff.mp hev
  filter_upwards [hWo.mem_nhds ha₀] with x hx
  have hΨW : ContDiffOn ℝ (j : WithTop ℕ∞) Ψ W := fun y hy => (hWsub y hy).contDiffWithinAt
  set s : Set Y := (fun z => x + z) ⁻¹' W with hs
  have hso : IsOpen s := hWo.preimage (continuous_const.add continuous_id)
  have hΨs : ContDiffOn ℝ (j : WithTop ℕ∞) (fun z => Ψ (x + z)) s :=
    hΨW.comp (ContDiff.add contDiff_const contDiff_id : ContDiff ℝ (j : WithTop ℕ∞) (fun z : Y => x + z)).contDiffOn (fun z hz => hz)
  have hgo : IsOpen (g ⁻¹' s) := hso.preimage g.continuous
  have h0 : (0 : P) ∈ g ⁻¹' s := by simpa [hs] using hx
  have h1 := g.iteratedFDerivWithin_comp_right hΨs hso.uniqueDiffOn hgo.uniqueDiffOn h0
    (i := j) le_rfl
  have h2 : iteratedFDerivWithin ℝ j (fun z => Ψ (x + z)) s (g 0) =
      iteratedFDeriv ℝ j Ψ x := by
    have hxs : x +ᵥ s = W := by
      ext z
      simp only [hs, Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨z - x, by simpa using hz, by abel⟩
    rw [iteratedFDerivWithin_comp_add_left, hxs, iteratedFDerivWithin_of_isOpen j hWo]
    · simp
    · simpa using hx
  rw [iteratedFDerivWithin_of_isOpen j hgo h0] at h1
  rw [h2] at h1
  exact h1

/-- C2: the iterated derivative of the slices `s ↦ Φ (s, b)` at `0` is continuous in `b`. -/
theorem slice_continuousAt {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {Φ : P × Q → ℝ}
    {j n : ℕ} (hΦ : ContDiffAt ℝ (n : WithTop ℕ∞) Φ (0, 0)) (hjn : j ≤ n) (v : Fin j → P) :
    ContinuousAt (fun b : Q => iteratedFDeriv ℝ j (fun s : P => Φ (s, b)) 0 v) 0 := by
  have hΦj : ContDiffAt ℝ (j : WithTop ℕ∞) Φ (0, 0) := hΦ.of_le (by exact_mod_cast hjn)
  have hev := slice_eq (ContinuousLinearMap.inl ℝ P Q) hΦj
  have hmap : Tendsto (fun b : Q => ((0 : P), b)) (𝓝 0) (𝓝 ((0 : P), (0 : Q))) :=
    (Continuous.prodMk continuous_const continuous_id).tendsto' _ _ rfl
  have hev' := hmap.eventually hev
  have hc : ContDiffAt ℝ (0 : WithTop ℕ∞) (iteratedFDeriv ℝ j Φ) (0, 0) :=
    hΦ.iteratedFDeriv_right (m := 0) (by exact_mod_cast (by omega : 0 + j ≤ n))
  have hc2 : ContinuousAt (fun b : Q => iteratedFDeriv ℝ j Φ ((0 : P), b)) 0 :=
    hc.continuousAt.comp (f := fun b : Q => ((0 : P), b))
      (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hc3 : ContinuousAt (fun b : Q => iteratedFDeriv ℝ j Φ ((0 : P), b)
      (fun i => ContinuousLinearMap.inl ℝ P Q (v i))) 0 :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.continuousAt).comp hc2
  refine hc3.congr ?_
  filter_upwards [hev'] with b hb
  have := congrArg (fun m => m v) hb
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at this
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] at this
  simpa using this.symm

/-- The embedding `s ↦ (0, s)` of `ℝ^j` in `ℝ^(j+1)`. -/
def tailEmb (j : ℕ) : (Fin j → ℝ) →L[ℝ] (Fin (j + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => Fin.cons 0 s
      map_add' := fun a b => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c a => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp }

theorem tailEmb_apply (j : ℕ) (s : Fin j → ℝ) : tailEmb j s = Fin.cons 0 s := by
  simp [tailEmb]

theorem cons_eq_add (j : ℕ) (t : ℝ) (s : Fin j → ℝ) :
    (Fin.cons t s : Fin (j + 1) → ℝ) = Pi.single 0 t + tailEmb j s := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [tailEmb_apply]

/-- C3: the derivative in the first variable of the iterated derivative of the slices. -/
theorem slice_hasDerivAt {j : ℕ} {Ψ : (Fin (j + 1) → ℝ) → ℝ}
    (hΨ : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) Ψ 0) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ j (fun s : Fin j → ℝ => Ψ (Fin.cons t s)) 0
      (fun i => Pi.single i 1)) (iteratedFDeriv ℝ (j + 1) Ψ 0 (fun i => Pi.single i 1)) 0 := by
  have hΨj : ContDiffAt ℝ (j : WithTop ℕ∞) Ψ 0 := hΨ.of_le (by exact_mod_cast Nat.le_succ j)
  have hev := slice_eq (tailEmb j) hΨj
  let s0 : ℝ →L[ℝ] (Fin (j + 1) → ℝ) := ContinuousLinearMap.single ℝ (fun _ : Fin (j + 1) => ℝ) 0
  have hs0 : ∀ t, s0 t = Pi.single 0 t := fun t => by simp [s0]
  have hmap : Tendsto (fun t : ℝ => s0 t) (𝓝 0) (𝓝 0) := by
    simpa using s0.continuous.tendsto 0
  have hev' := hmap.eventually hev
  simp only [hs0] at hev'
  set h : (Fin (j + 1) → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin (j + 1) → ℝ) ℝ :=
    iteratedFDeriv ℝ j Ψ with hh
  have hh1 : ContDiffAt ℝ 1 h 0 :=
    hΨ.iteratedFDeriv_right (m := 1) (by exact_mod_cast (by omega : 1 + j ≤ j + 1))
  have hd : HasFDerivAt h (fderiv ℝ h 0) 0 := (hh1.differentiableAt (by simp)).hasFDerivAt
  have hs : HasDerivAt (fun t : ℝ => s0 t) (s0 1) 0 := by simpa using (s0.hasFDerivAt (x := (0 : ℝ))).comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
  have hd' : HasFDerivAt h (fderiv ℝ h 0) (s0 0) := by simpa using hd
  have hd2 := hd'.comp_hasDerivAt (0 : ℝ) hs
  let w : Fin j → (Fin (j + 1) → ℝ) := fun i => tailEmb j (Pi.single i 1)
  have hd3 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin (j + 1) → ℝ) ℝ w)
    |>.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd2
  refine (hd3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev'] with t ht
    have := congrArg (fun m => m (fun i => Pi.single i 1)) ht
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at this
    simp only [cons_eq_add]
    simpa [w, hs0] using this
  · rw [iteratedFDeriv_succ_apply_left]
    simp only [ContinuousMultilinearMap.apply_apply]
    have h1 : s0 1 = Pi.single 0 1 := by simp [s0]
    have h2 : w = Fin.tail fun i : Fin (j + 1) => (Pi.single i 1 : Fin (j + 1) → ℝ) := by
      funext i
      simp only [w, tailEmb_apply, Fin.tail]
      ext l
      refine Fin.cases ?_ (fun l => ?_) l <;> simp [Pi.single_apply, Fin.succ_ne_zero]
    rw [h1, h2]

end YMFlow.M1.Ibp
