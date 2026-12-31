module

public import SigmaModel.Proofs.Step.Away.AffineSquare
public import SigmaModel.Proofs.Step.Away.EnergyMass
public import SigmaModel.Proofs.Step.Nominal.Family
public import SigmaModel.Proofs.Step.ChangeBounds.Affine
public import SigmaModel.Proofs.Exp.LargeStep.Scales
public import SigmaModel.Proofs.Count.RawTail.ScaleInput

/-! EnergyTerms (L2068–L2074): weighted jets and exact affine normalization
of the symmetrized coarse energy. -/

public section

namespace SigmaModel.Away

open Classical Nominal

private theorem energy_test_sum {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (μ : Fin 2) (Y : Lattice)
    (ha : HasSum (slopeAtom R Y) 1) :
    HasSum (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1 := by
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have h := L.hasSum (ha.tsum_fiberwise (squareKey R Y))
  convert h using 1
  · funext p
    rw [grouped_slope R hs, tsum_group_indicator]
    rfl
  · simp [L]

private theorem slope_bound {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    {C s : ℝ} (hu : 0 < R.u)
    (hl : R.energyRaw.IsLocal Periods.plane 8 R.u)
    (hb : R.energyRaw.NormLe Periods.plane 8 R.M R.u s (C * R.u^2))
    (μ : Fin 2) (Y : Lattice) (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))) :
    ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) *
      ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖ ≤ C := by
  obtain ⟨N,hN,hn⟩ := hb
  have h (p : Finset Lattice × Finset (EdgeOf Lattice)) :=
    (ChangeBudget.term_tests R (by decide) hu R.energyRaw hl N hN Y p.1 p.2).2 μ
  calc
    _ ≤ ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) *
      (N Y p.1 p.2 / R.u ^ 2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (Real.exp_nonneg _)
    _ = (∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * N Y p.1 p.2) /
        R.u ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ => (mul_div_assoc _ _ _).symm
    _ ≤ (C * R.u ^ 2) / R.u ^ 2 :=
      div_le_div_of_nonneg_right (hn Y S) (sq_nonneg R.u)
    _ = C := mul_div_cancel_right₀ _ (pow_ne_zero _ hu.ne')

private theorem regular_energy_slope {𝕜 : Type} [RCLike 𝕜] {n L k : ℕ}
    {Cl : StepClass} (hCl : Cl.IsValid) {X : StepData}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ}
    (hX : X.IsRegular Cl n L σ a W Kc P H k)
    (e v : Amb n) (hf : IsFrame e v) (μ : Fin 2) (Y : Lattice) :
    let R := X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) hf
    HasSum (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1 := by
  let R := X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) hf
  obtain ⟨ε,κ,C,hS,hO,_⟩ := hX.kernels
  let ε' := ε (X.lvl + 1)
  have hgeom (e f : EdgeOf Lattice) :
      R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2 = edgeKer ε' e f := by
    change X.S.edge (X.lvl+1) (toPlane (f.1-e.1)) e.2 f.2 = _
    rw [hS]
    simp [StepGeometry.ofRoots, edgeKer, ε', LocSiteSums.toLattice_toPlane]
  have hc₀ : R.geom.c₀ = Cl.c₀ := by change X.S.c₀ = _; rw [hS]; rfl
  have hE := hO.bounded.root'
  rw [hO.step.2.2.2.2] at hE
  have hmass := affine_energy_mass R hCl.c_pos hCl.B_pos.le hE hgeom hc₀ Y
  have hnorm := root_mass_normalized (show 0 ≤ Cl.c₀ by
    linarith [hCl.d_pos, hCl.d_lt]) hCl.c_pos hCl.B_pos.le hO.form' hO.root' hE
  apply energy_test_sum R hX.sym μ Y
  have ha : Summable (fun l => |slopeAtom R Y l|) := hmass.1
  have he : (∑' l, slopeAtom R Y l) = 1 := hmass.2.trans hnorm
  rw [← he]
  exact ha.of_abs.hasSum

private theorem energy_scales {X : StepData} {c s T : ℝ} (hc : 0 < c)
    (hT : 4 ≤ T) (hcut : 1024 * s / c ≤ T) (hX : X.IsLarge 1 T) :
    0 < X.u' ∧ X.u' ≤ 1 ∧ 0 < X.M' ∧ 1024 * s ≤ c * X.M' := by
  have hu := hX.ratioU.1.trans_le hX.ratioU.2.1
  have hep : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hu₁ : X.u' ≤ 1 := calc
    _ ≤ 2 * X.u := hX.ratioU.2.2
    _ ≤ 2 * (2 * (X.eps * X.p)) := mul_le_mul_of_nonneg_left hX.window.2 (by norm_num)
    _ ≤ 4 * (X.eps * X.big) := by
      rw [show (2 : ℝ) * (2 * (X.eps * X.p)) = 4 * (X.eps * X.p) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hep) (by norm_num)
    _ ≤ T * X.big * X.eps := by
      rw [show (4 : ℝ) * (X.eps * X.big) = 4 * X.big * X.eps by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hT (zero_le_one.trans hX.normal.big)) hep
    _ ≤ 1 := by simpa only [pow_one] using hX.small
  have hM : 0 < X.M' := by
    exact_mod_cast (show (0 : ℝ) < X.M' by linarith [hX.range.2])
  refine ⟨hu,hu₁,hM,?_⟩
  have h := (div_le_iff₀ hc).mp (hcut.trans hX.range.2)
  simpa only [mul_comm c] using h

end SigmaModel.Away

namespace SigmaModel

open Nominal Away

theorem EnergyTerms.proof : EnergyTerms.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨C,hC,hE⟩ := energy_type_bounds n s Cl.c Cl.B Cl.c₀ hs
    hCl.c_pos hCl.B_pos.le
  let T : ℝ := max 4 (1024*s/Cl.c)
  have hT : 4 ≤ T := le_max_left _ _
  have hT₁ : 1 ≤ T := by linarith
  obtain ⟨P₀,hLarge⟩ := LargeStep.proof_of CountRawTail.scaleInput n 1 Cl hn
  refine ⟨C, zero_lt_one.trans_le hC, 0,2,P₀,fun L hL σ a =>
    ⟨1,le_rfl,fun W hW => ⟨1,le_rfl,fun Kc hKc =>
    ⟨1,le_rfl,fun P hP => ?_⟩⟩⟩⟩
  obtain ⟨H₀,hLrg⟩ := hLarge P hP L hL T hT₁
  refine ⟨H₀,fun H hH k hk X hX 𝕜 _ e v hf => ?_⟩
  obtain ⟨hu,hu₁,hM,hcut⟩ := energy_scales hCl.c_pos hT (le_max_right _ _)
    (hLrg H hH σ a W Kc k hk X hX)
  let R := X.restoration (⟨0,0,0⟩ : BulkPart 𝕜 n) hf
  obtain ⟨ε,κ,C',hS,hO,_⟩ := hX.kernels
  have hc₀ : R.geom.c₀ = Cl.c₀ := by change X.S.c₀ = _; rw [hS]; rfl
  have hrows (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)) :
      ∑ f ∈ S, Real.exp (Cl.c * euclNorm (e.1-f.1)) *
        |R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2| ≤ Cl.B := by
    have hr := hO.bounded.root'.1 e
    rw [hO.step.2.2.2.2] at hr
    have h := (hr.1.sum_le_tsum S (fun f _ => by positivity)).trans hr.2
    change ∑ f ∈ S, Real.exp (Cl.c * euclNorm (e.1-f.1)) *
        |X.S.edge (X.lvl+1) (toPlane (f.1-e.1)) e.2 f.2| ≤ Cl.B
    simpa [hS, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane,
      Real.norm_eq_abs] using h
  have he := hE 𝕜 R X.u' X.M' hu hu₁ hM hcut hc₀ hrows
  have hc := cast_tested (𝕜 := 𝕜) he.1 he.2.1
  rw [← energyRaw_eq] at hc
  refine ⟨hc.1,hc.2,fun μ Y => ⟨?_,?_⟩⟩
  · exact regular_energy_slope hCl hX e v hf μ Y
  · exact slope_bound R hu hc.1 hc.2 μ Y

end SigmaModel
