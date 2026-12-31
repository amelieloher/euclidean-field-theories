module

public import SigmaModel.Proofs.Step.NominalFold.ScaleInput
public import SigmaModel.Proofs.Step.NominalFold.Scales
public import SigmaModel.Proofs.Step.Nominal.Family
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! The tested energy budget used in nominal regularity, L2068–L2074. -/

public section

namespace SigmaModel.NominalFold

private theorem energy_rows_uniform (n : ℕ) (Cl : StepClass) :
    Uniformly n Cl fun _ _ X =>
      X.S.c₀ = Cl.c₀ ∧
      ∀ (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)),
        ∑ f ∈ S, Real.exp (Cl.c * euclNorm (e.1 - f.1)) *
          |X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2| ≤ Cl.B := by
  refine ⟨0, 0, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP => ⟨0, fun H hH k hk X hX => ?_⟩⟩⟩⟩⟩
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  refine ⟨by rw [hS]; rfl, ?_⟩
  intro e S
  have hr := hO.bounded.root'.1 e
  rw [hO.step.2.2.2.2] at hr
  have h := (hr.1.sum_le_tsum S (fun f _ => by positivity)).trans hr.2
  simpa [hS, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane, Real.norm_eq_abs] using h

/-- The energy locality and norm parts of the estimate suffice for nominal folding. -/
theorem energy_tested_uniform (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ Uniformly n Cl fun _ _ X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v),
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
        R.energyRaw.IsLocal Periods.plane 8 X.u' ∧
          R.energyRaw.NormLe Periods.plane 8 X.M' X.u' s (C * X.u' ^ 2) := by
  obtain ⟨C, hC, hE⟩ := Nominal.energy_type_bounds n s Cl.c Cl.B Cl.c₀ hs
    hCl.c_pos hCl.B_pos.le
  let T : ℝ := max 4 (1024 * s / Cl.c)
  have hT : 4 ≤ T := le_max_left _ _
  have hT₁ : 1 ≤ T := by linarith
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  refine Uniformly.step largeStepInput hn (energy_rows_uniform n Cl)
    (fun _ => 1) id (fun _ _ => T) (fun _ K => K) (fun _ _ hK => hK) ?_
  intro m K X hK hL hkin 𝕜 _ e v hf
  have hL' : X.IsLarge 1 T := by simpa only [max_eq_right hT₁] using hL
  have hM : 0 < X.M' := by exact_mod_cast (zero_lt_one.trans_le (hT₁.trans hL'.range.2))
  have hu : 0 < X.u' := hL'.ratioU.1.trans_le hL'.ratioU.2.1
  have hep := (eps_bounds hL'.normal).1
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hu₁ : X.u' ≤ 1 := calc
    _ ≤ 2 * X.u := hL'.ratioU.2.2
    _ ≤ 2 * (2 * (X.eps * X.p)) := mul_le_mul_of_nonneg_left hL'.window.2 (by norm_num)
    _ ≤ 4 * (X.eps * X.big) := by
      rw [show (2 : ℝ) * (2 * (X.eps * X.p)) = 4 * (X.eps * X.p) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hep) (by norm_num)
    _ ≤ T * X.big * X.eps := by
      rw [show (4 : ℝ) * (X.eps * X.big) = 4 * X.big * X.eps by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hT (zero_le_one.trans hL'.normal.big)) hep
    _ ≤ 1 := by simpa only [pow_one] using hL'.small
  have hcut : 1024 * s ≤ Cl.c * X.M' := by
    have h := (div_le_iff₀ hCl.c_pos).mp ((le_max_right 4 _).trans hL'.range.2)
    simpa only [mul_comm] using h
  let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
  have he := hE 𝕜 R X.u' X.M' hu hu₁ hM hcut hkin.1 hkin.2
  have hcast := Nominal.cast_tested (𝕜 := 𝕜) he.1 he.2.1
  rw [← Nominal.energyRaw_eq] at hcast
  exact hcast

end SigmaModel.NominalFold
