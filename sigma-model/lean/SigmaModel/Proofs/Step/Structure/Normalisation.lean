module

public import SigmaModel.Proofs.Step.Structure.Frames
public import SigmaModel.Proofs.Step.RestoreBounds.Counter

/-! Aligned and directional tests of the restored smooth families (L2116–L2126). -/

public section

namespace SigmaModel.StepRestoration

open Classical RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem axis_line (Y : Lattice) (μ ν : Fin 2) (t : ℝ) :
    axisSquare μ Y (fun x => tilt R.frame (t * (x ν - Y ν : ℤ))) =
      if μ = ν then Real.sin t ^ 2 / 2 else 0 := by
  simp only [axis_formula, ← real_inner_self_eq_norm_sq,
    DriftFiniteSide.tilt_tangent_inner]
  fin_cases μ <;> fin_cases ν <;>
    simp [unitStep, Pi.add_apply, Pi.sub_apply] <;> ring

private theorem sin_sq_half_second :
    iteratedDeriv 2 (fun t : ℝ => Real.sin t ^ 2 / 2) 0 = 1 := by
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t ^ 2 / 2)
      (Real.sin t * Real.cos t) t := by
    convert ((Real.hasDerivAt_sin t).pow 2).div_const 2 using 1
    ring
  have h' (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t)
      (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) t := by
    exact (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ => Real.sin t ^ 2 / 2) =
      fun t => Real.sin t * Real.cos t from funext fun t => (h t).deriv,
    (h' 0).deriv]
  simp

theorem axis_tests (Y : Lattice) (μ ν : Fin 2) :
    R.testValue (fun q => (axisSquare μ Y q : 𝕜)) = 0 ∧
      R.testSlope ν Y (fun q => (axisSquare μ Y q : 𝕜)) = if μ = ν then 1 else 0 := by
  have hval := axis_line R Y μ ν 0
  simp only [zero_mul, Real.sin_zero, zero_pow (by decide : 2 ≠ 0), zero_div, ite_self] at hval
  refine ⟨by simp [Restoration.testValue, hval], ?_⟩
  unfold Restoration.testSlope
  simp_rw [axis_line]
  by_cases he : μ = ν
  · simp only [he, ite_true]
    let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
    let f : ℝ → ℝ := fun t => Real.sin t ^ 2 / 2
    have hf : ContDiffAt ℝ 2 f 0 := (Real.contDiff_sin.pow 2).contDiffAt.div_const 2
    change iteratedDeriv 2 (L ∘ f) 0 = 1
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf le_rfl]
    change L (iteratedFDeriv ℝ 2 f 0 (fun _ => 1)) = 1
    rw [← iteratedDeriv_eq_iteratedFDeriv, sin_sq_half_second]
    exact RCLike.ofReal_one
  · simp [he]

private theorem axis_line_smooth (Y : Lattice) (μ ν : Fin 2) :
    ContDiffAt ℝ 2 (fun t : ℝ => (axisSquare μ Y
      (fun x => tilt R.frame (t * (x ν - Y ν : ℤ))) : 𝕜)) 0 := by
  simp_rw [axis_line]
  split_ifs
  · let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
    exact L.contDiff.contDiffAt.comp 0
      ((Real.contDiff_sin.pow 2).contDiffAt.div_const 2)
  · exact contDiffAt_const

/-- The counter term has the same aligned value and both axial derivatives as the raw key. -/
theorem counter_tests {r : ℕ} (hr : 2 ≤ r) (hu : 0 < R.u)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (he : R.energyRaw.IsLocal Periods.plane r R.u)
    (hp : (R.polyRaw R.strength).IsLocal Periods.plane r R.u)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (ν : Fin 2) :
    R.testValue (R.counter Y P E) = R.testValue (R.raw Y P E) ∧
      R.testSlope ν Y (R.counter Y P E) = R.testSlope ν Y (R.raw Y P E) := by
  have hpoly := polyRaw_tests R hs R.strength Y P E ν
  refine ⟨?_, ?_⟩
  · change R.testValue (R.raw Y P E) +
      (∑ μ, R.slopeRest μ Y P E * R.testValue (fun q => (axisSquare μ Y q : 𝕜))) +
      R.shift * R.testValue (R.energyRaw Y P E) + R.testValue (R.polyRaw R.strength Y P E) = _
    simp [fun μ => (axis_tests R Y μ ν).1, energy_testValue, hpoly.1]
  · let q (t : ℝ) := fun x : Lattice => tilt R.frame (t * (x ν - Y ν : ℤ))
    let c : ℝ → 𝕜 := fun _ => R.testValue (R.raw Y P E)
    let a (μ : Fin 2) : ℝ → 𝕜 := fun t => R.slopeRest μ Y P E * (axisSquare μ Y (q t) : 𝕜)
    let b : ℝ → 𝕜 := fun t => R.shift * R.energyRaw Y P E (q t)
    let p : ℝ → 𝕜 := fun t => R.polyRaw R.strength Y P E (q t)
    have ha (μ : Fin 2) : ContDiffAt ℝ 2 (a μ) 0 :=
      contDiffAt_const.mul (axis_line_smooth R Y μ ν)
    have hb₀ := affine_smooth R he hu hr ν Y P E
    have hb : ContDiffAt ℝ 2 b 0 := contDiffAt_const.mul hb₀
    have hp₀ : ContDiffAt ℝ 2 p 0 := affine_smooth R hp hu hr ν Y P E
    have hc : ContDiffAt ℝ 2 c 0 := contDiffAt_const
    let A : ℝ → 𝕜 := fun t => ∑ μ, a μ t
    have hA : ContDiffAt ℝ 2 A 0 := ContDiffAt.sum fun μ _ => ha μ
    change iteratedDeriv 2 (c + A + b + p) 0 = _
    have hcA : ContDiffAt ℝ 2 (c + A) 0 := hc.add hA
    have hcAb : ContDiffAt ℝ 2 (c + A + b) 0 := hcA.add hb
    rw [iteratedDeriv_add hcAb hp₀, iteratedDeriv_add hcA hb, iteratedDeriv_add hc hA]
    have ha' (μ : Fin 2) : iteratedDeriv 2 (a μ) 0 =
        R.slopeRest μ Y P E * (if μ = ν then 1 else 0) := by
      unfold a
      rw [iteratedDeriv_const_mul _ (axis_line_smooth R Y μ ν)]
      exact congrArg (R.slopeRest μ Y P E * ·) (axis_tests R Y μ ν).2
    have hb' : iteratedDeriv 2 b 0 = R.shift * R.testSlope ν Y (R.energyRaw Y P E) :=
      iteratedDeriv_const_mul _ hb₀
    have hA' : iteratedDeriv 2 A 0 = R.slopeRest ν Y P E := by
      rw [show A = ∑ μ, a μ by
        funext t
        simp only [A, Finset.sum_apply]]
      rw [iteratedDeriv_sum (fun μ _ => ha μ)]
      simp [ha', mul_ite]
    rw [hA', hb', show iteratedDeriv 2 p 0 = 0 from hpoly.2]
    simp [c, Restoration.slopeRest, iteratedDeriv_const]

private theorem gather_zero_tests {r : ℕ} {F : TermFamily 𝕜 n Lattice}
    (hr : 2 ≤ r) (hu : 0 < R.u) (hF : F.IsLocal Periods.plane r R.u)
    (hzero : ∀ Y P E, R.testValue (F Y P E) = 0 ∧ R.testSlope 0 Y (F Y P E) = 0)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    R.testValue (F.gather Periods.plane R.M Y P E) = 0 ∧
      R.testSlope 0 Y (F.gather Periods.plane R.M Y P E) = 0 := by
  by_cases hi : P ⊆ Periods.plane.ball R.M Y ∧ E ⊆ Periods.plane.bondsIn
      (Periods.plane.ball R.M Y)
  · by_cases he : P = Periods.plane.ball R.M Y ∧ E = Periods.plane.bondsIn
        (Periods.plane.ball R.M Y)
    · let S := (Periods.plane.ball R.M Y).powerset ×ˢ
        (Periods.plane.bondsIn (Periods.plane.ball R.M Y)).powerset
      have heq : F.gather Periods.plane R.M Y P E = fun q => ∑ p ∈ S, F Y p.1 p.2 q := by
        funext q
        simp [TermFamily.gather, he, S, Finset.sum_product]
      rw [heq, testSlope_sum R S 0 Y _ (fun p _ => affine_smooth R hF hu hr 0 Y p.1 p.2)]
      exact ⟨Finset.sum_eq_zero fun p _ => (hzero Y p.1 p.2).1,
        Finset.sum_eq_zero fun p _ => (hzero Y p.1 p.2).2⟩
    · have heq : F.gather Periods.plane R.M Y P E = 0 := by
        funext q
        simp [TermFamily.gather, hi, he]
      rw [heq]
      simp [Restoration.testValue, Restoration.testSlope]
  · have heq : F.gather Periods.plane R.M Y P E = F Y P E := by
      funext q
      simp [TermFamily.gather, hi]
    rw [heq]
    exact hzero Y P E

/-- The restored bulk smooth family has the two normalization tests for every frame. -/
theorem smooth_normalised (hn : 2 ≤ n) {r : ℕ} (hr : 2 ≤ r) (hu : 0 < R.u)
    (hM : 0 < R.M) (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (hraw : R.raw.IsLocal Periods.plane r R.u)
    (hcounter : R.counter.IsLocal Periods.plane r R.u)
    (he : R.energyRaw.IsLocal Periods.plane r R.u)
    (hp : (R.polyRaw R.strength).IsLocal Periods.plane r R.u) :
    (R.smoothOn Periods.plane R.raw).IsNormalised := by
  let F := R.raw - R.counter
  have hF : F.IsLocal Periods.plane r R.u := hraw.sub hcounter
  have hzero : ∀ Y P E, R.testValue (F Y P E) = 0 ∧ R.testSlope 0 Y (F Y P E) = 0 := by
    intro Y P E
    have htest := counter_tests R hr hu hs he hp Y P E 0
    refine ⟨?_, ?_⟩
    · change R.testValue (R.raw Y P E) - R.testValue (R.counter Y P E) = 0
      rw [htest.1, sub_self]
    · change R.testSlope 0 Y (R.raw Y P E - R.counter Y P E) = 0
      rw [testSlope_sub R 0 Y _ _ (affine_smooth R hraw hu hr 0 Y P E)
        (affine_smooth R hcounter hu hr 0 Y P E), htest.2, sub_self]
  have hR : R.smoothOn Periods.plane R.raw = F.gather Periods.plane R.M := by
    simp [Restoration.smoothOn, Periods.foldTerms_plane, F]
  rw [hR]
  intro Y P E e v hf
  obtain ⟨g, hge, hgv⟩ := frame_equiv hn R.frame hf
  have hi := (hF.gather hM).invariant Y P E g
  have hrot : ∀ a : Lattice → ℝ,
      rotConfig g (fun x => tilt R.frame (a x)) = fun x => tilt hf (a x) := by
    intro a
    funext x
    exact rotSpin_tilt g hge hgv (a x)
  have hvalue := hi (fun _ => tilt R.frame 0)
  rw [hrot] at hvalue
  have hline (t : ℝ) := hi (fun x => tilt R.frame (t * (x 0 - Y 0 : ℤ)))
  simp only [hrot] at hline
  obtain ⟨hv, ha⟩ := gather_zero_tests R hr hu hF hzero Y P E
  refine ⟨hvalue.trans hv, ?_⟩
  simp_rw [hline]
  exact ha

end SigmaModel.StepRestoration
