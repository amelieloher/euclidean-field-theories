module

public import SigmaModel.Proofs.Step.RestoreBounds.Family
public import SigmaModel.Proofs.Step.RestoreBounds.Polynomial

/-! The extraction of bulk tests from the gathered error, L2116–L2120. -/

public section

namespace SigmaModel.RestoreBoundsAux

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

abbrev PlaneKey := Finset Lattice × Finset (EdgeOf Lattice)

private theorem testSlope_const (μ : Fin 2) (Y : Lattice) (c : 𝕜) :
    R.testSlope μ Y (fun _ => c) = 0 := by simp [Restoration.testSlope, iteratedDeriv_const]

/-- At alignment every energy square vanishes. -/
theorem energy_testValue (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    R.testValue (R.energyRaw Y P E) = 0 := by
  simp [Restoration.testValue, Restoration.energyRaw, Restoration.squareAvg,
    Restoration.squarePart, Restoration.rootPart, Restoration.turned, Periods.diff]

/-- Each nominal affine coefficient is exactly the prescribed shift times the energy test. -/
theorem nominal_tests {r : ℕ} (hr : 2 ≤ r) (hu : 0 < R.u)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (d c : 𝕜) (he : R.energyRaw.IsLocal Periods.plane r R.u)
    (hp : (R.polyRaw ((R.b : 𝕜) + c)).IsLocal Periods.plane r R.u)
    (μ : Fin 2) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    R.testValue (R.nominal d c Y P E) =
      (if P = Periods.plane.ball R.M Y ∧ E = Periods.plane.bondsIn (Periods.plane.ball R.M Y)
        then d else 0) ∧
      R.testSlope μ Y (R.nominal d c Y P E) =
        c * R.testSlope μ Y (R.energyRaw Y P E) := by
  let D : 𝕜 := if P = Periods.plane.ball R.M Y ∧
    E = Periods.plane.bondsIn (Periods.plane.ball R.M Y) then d else 0
  let f := R.energyRaw Y P E
  let g := R.polyRaw ((R.b : 𝕜) + c) Y P E
  have hPoly := polyRaw_tests R hs ((R.b : 𝕜) + c) Y P E μ
  refine ⟨?_, ?_⟩
  · change D + c * R.testValue f + R.testValue g = D
    rw [energy_testValue R Y P E, hPoly.1]
    simp
  · let q (t : ℝ) := fun x : Lattice => tilt R.frame (t * (x μ - Y μ : ℤ))
    let F (t : ℝ) := f (q t)
    let G (t : ℝ) := g (q t)
    have hf : ContDiffAt ℝ 2 F 0 := affine_smooth R he hu hr μ Y P E
    have hg : ContDiffAt ℝ 2 G 0 := affine_smooth R hp hu hr μ Y P E
    have hg0 : iteratedDeriv 2 G 0 = 0 := hPoly.2
    have hc : ContDiffAt ℝ 2 (fun t => c * F t) 0 := contDiffAt_const.mul hf
    have hD : ContDiffAt ℝ 2 (fun _ : ℝ => D) 0 := contDiffAt_const
    change iteratedDeriv 2 ((fun _ : ℝ => D) + (fun t => c * F t) + G) 0 =
      c * iteratedDeriv 2 F 0
    have hDhc : ContDiffAt ℝ 2 ((fun _ : ℝ => D) + (fun t => c * F t)) 0 := hD.add hc
    rw [iteratedDeriv_add hDhc hg, iteratedDeriv_add hD hc,
      iteratedDeriv_const_mul c hf, hg0]
    simp [iteratedDeriv_const]

/-- The weighted family budget gives an absolute sum bound for affine tests. -/
theorem tests_budget {F : TermFamily 𝕜 n Lattice} {r : ℕ} {s N : ℝ}
    (hr : 2 ≤ r) (hu : 0 < R.u) (hs : 0 ≤ s) (hF : F.IsLocal Periods.plane r R.u)
    (hN : F.NormLe Periods.plane r R.M R.u s N) (Y : Lattice) (μ : Fin 2) :
    Summable (fun p : PlaneKey => ‖R.testSlope μ Y (F Y p.1 p.2)‖) ∧
      R.u ^ 2 * ‖∑' p : PlaneKey, R.testSlope μ Y (F Y p.1 p.2)‖ ≤ N := by
  obtain ⟨B, hB, hsum⟩ := hN
  have ht := ChangeBudget.term_tests R hr hu F hF B hB Y
  have hpos (p : PlaneKey) : 0 ≤ B Y p.1 p.2 :=
    (norm_nonneg _).trans (ht p.1 p.2).1
  let a (p : PlaneKey) := R.testSlope μ Y (F Y p.1 p.2)
  have ha (p : PlaneKey) : ‖a p‖ ≤ B Y p.1 p.2 / R.u ^ 2 := (ht p.1 p.2).2 μ
  have hu2 : 0 < R.u ^ 2 := sq_pos_of_pos hu
  have hsumA (S : Finset PlaneKey) : ∑ p ∈ S, ‖a p‖ ≤ N / R.u ^ 2 := by
    calc
      _ ≤ ∑ p ∈ S, B Y p.1 p.2 / R.u ^ 2 := Finset.sum_le_sum fun p _ => ha p
      _ = (∑ p ∈ S, B Y p.1 p.2) / R.u ^ 2 := by rw [Finset.sum_div]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hu2.le
        refine (Finset.sum_le_sum fun p _ => ?_).trans (hsum Y S)
        exact le_mul_of_one_le_left (hpos p) (Real.one_le_exp (by positivity))
  have htest : Summable (fun p : PlaneKey => ‖a p‖) :=
    summable_of_sum_le (fun p => norm_nonneg (a p)) hsumA
  refine ⟨htest, ?_⟩
  change R.u ^ 2 * ‖∑' p : PlaneKey, a p‖ ≤ N
  calc
    _ ≤ R.u ^ 2 * (N / R.u ^ 2) := mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm htest).trans (htest.tsum_le_of_sum_le hsumA)) hu2.le
    _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hu2.ne']

private noncomputable def insideKeys (Y : Lattice) : Finset PlaneKey :=
  (Periods.plane.ball R.M Y).powerset ×ˢ
    (Periods.plane.bondsIn (Periods.plane.ball R.M Y)).powerset

private noncomputable def ballKey (Y : Lattice) : PlaneKey :=
  (Periods.plane.ball R.M Y, Periods.plane.bondsIn (Periods.plane.ball R.M Y))

private theorem mem_inside (Y : Lattice) (p : PlaneKey) :
    p ∈ insideKeys R Y ↔
      p.1 ⊆ Periods.plane.ball R.M Y ∧
        p.2 ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y) := by
  simp [insideKeys]

private theorem gather_inside_slope {F : TermFamily 𝕜 n Lattice} {r : ℕ}
    (hF : F.IsLocal Periods.plane r R.u) (hr : 2 ≤ r) (hu : 0 < R.u)
    (μ : Fin 2) (Y : Lattice) (p : PlaneKey) (hp : p ∈ insideKeys R Y) :
    R.testSlope μ Y (F.gather Periods.plane R.M Y p.1 p.2) =
      if p = ballKey R Y then ∑ k ∈ insideKeys R Y, R.testSlope μ Y (F Y k.1 k.2) else 0 := by
  by_cases he : p = ballKey R Y
  · subst p
    have hf : F.gather Periods.plane R.M Y (ballKey R Y).1 (ballKey R Y).2 =
        fun q => ∑ k ∈ insideKeys R Y, F Y k.1 k.2 q := by
      funext q
      simp [TermFamily.gather, ballKey, insideKeys, Finset.sum_product]
    rw [hf, ite_eq_left rfl, testSlope_sum]
    exact fun k _ => affine_smooth R hF hu hr μ Y k.1 k.2
  · have hne : ¬(p.1 = Periods.plane.ball R.M Y ∧
        p.2 = Periods.plane.bondsIn (Periods.plane.ball R.M Y)) :=
      fun h => he (Prod.ext h.1 h.2)
    have hz : F.gather Periods.plane R.M Y p.1 p.2 = 0 := by
      funext q
      simp [TermFamily.gather, (mem_inside R Y p).mp hp, hne]
    rw [hz, ite_eq_right he]
    exact testSlope_const R μ Y 0

/-- Gathering a finite ball preserves the absolutely convergent sum of affine tests. -/
theorem gathered_slope_sum {F : TermFamily 𝕜 n Lattice} {r : ℕ}
    (hF : F.IsLocal Periods.plane r R.u) (hr : 2 ≤ r) (hu : 0 < R.u)
    (μ : Fin 2) (Y : Lattice)
    (h : Summable fun p : PlaneKey => R.testSlope μ Y (F Y p.1 p.2))
    (hg : Summable fun p : PlaneKey =>
      R.testSlope μ Y (F.gather Periods.plane R.M Y p.1 p.2)) :
    (∑' p : PlaneKey, R.testSlope μ Y (F.gather Periods.plane R.M Y p.1 p.2)) =
      ∑' p : PlaneKey, R.testSlope μ Y (F Y p.1 p.2) := by
  rw [← hg.sum_add_tsum_compl (s := insideKeys R Y),
    ← h.sum_add_tsum_compl (s := insideKeys R Y)]
  congr 1
  · rw [Finset.sum_congr rfl (fun p hp => gather_inside_slope R hF hr hu μ Y p hp)]
    rw [Finset.sum_ite_eq']
    have hk : ballKey R Y ∈ insideKeys R Y := by simp [mem_inside, ballKey]
    simp [hk]
  · apply tsum_congr
    intro p
    have hn : ¬(p.val.1 ⊆ Periods.plane.ball R.M Y ∧
        p.val.2 ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)) :=
      fun h => p.property ((mem_inside R Y p.val).mpr h)
    congr 1
    funext q
    simp [TermFamily.gather, hn]

/-- The entire affine shift is controlled by the gathered bulk error. -/
theorem shift_bound {r : ℕ} {s Nraw Nnom R₀ : ℝ}
    (hr : 2 ≤ r) (hu : 0 < R.u) (hs : 0 ≤ s) (hM : 0 < R.M)
    (hsym : R.sym = Finset.univ ∨ R.sym = turnCodes) (d c : 𝕜)
    (hraw : R.raw.IsRegular Periods.plane r R.M R.u s Nraw)
    (hnom : (R.nominal d c).IsRegular Periods.plane r R.M R.u s Nnom)
    (he : R.energyRaw.IsLocal Periods.plane r R.u)
    (hp : (R.polyRaw ((R.b : 𝕜) + c)).IsLocal Periods.plane r R.u)
    (hE : HasSum (fun p : PlaneKey => R.testSlope 0 0 (R.energyRaw 0 p.1 p.2)) 1)
    (hG : ((R.raw - R.nominal d c).gather Periods.plane R.M).NormLe
      Periods.plane r R.M R.u s R₀) :
    R.u ^ 2 * ‖R.shift - c‖ ≤ R₀ := by
  let F := R.raw - R.nominal d c
  have hRL := (TermFamily.isRegular_iff _).mp hraw |>.2.1
  have hNL := (TermFamily.isRegular_iff _).mp hnom |>.2.1
  have hFL := hRL.sub hNL
  have hFB := TermFamily.NormLe.sub_of_smooth hraw.bound hnom.bound hRL.smooth hNL.smooth
  have hf := (tests_budget R hr hu hs hFL hFB 0 0).1.of_norm
  have hg := tests_budget R hr hu hs (hFL.gather hM) hG 0 0
  have hsum := gathered_slope_sum R hFL hr hu 0 0 hf hg.1.of_norm
  have hrawsum := (tests_budget R hr hu hs hRL hraw.bound 0 0).1.of_norm
  have hnomsum : HasSum (fun p : PlaneKey => R.testSlope 0 0 (R.nominal d c 0 p.1 p.2)) c := by
    have h := hE.mul_left c
    simp only [mul_one] at h
    have heq : (fun p : PlaneKey => R.testSlope 0 0 (R.nominal d c 0 p.1 p.2)) =
        fun p => c * R.testSlope 0 0 (R.energyRaw 0 p.1 p.2) :=
      funext fun p => (nominal_tests R hr hu hsym d c he hp 0 0 p.1 p.2).2
    rw [heq]
    exact h
  have hsub : (∑' p : PlaneKey, R.testSlope 0 0 (F 0 p.1 p.2)) = R.shift - c := by
    have he (p : PlaneKey) : R.testSlope 0 0 (F 0 p.1 p.2) =
        R.testSlope 0 0 (R.raw 0 p.1 p.2) - R.testSlope 0 0 (R.nominal d c 0 p.1 p.2) := by
      exact testSlope_sub R 0 0 _ _ (affine_smooth R hRL hu hr 0 0 p.1 p.2)
        (affine_smooth R hNL hu hr 0 0 p.1 p.2)
    simp_rw [he]
    rw [hrawsum.tsum_sub hnomsum.summable, hnomsum.tsum_eq]
    rfl
  rw [hsum, hsub] at hg
  exact hg.2

end SigmaModel.RestoreBoundsAux
