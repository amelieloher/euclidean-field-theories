module

public import YMFlow.M456.Proofs.GaussianEnergy.Clause
public import YMFlow.M456.Proofs.GaussianEnergy.Sigma
public import YMFlow.M456.Proofs.GaussianEnergy.Fourier
public import YMFlow.M456.Statements.Restrict
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Gaussian.PH1
import YMFlow.Lib.Gaussian.PH2

/-!
# x.gaussianenergy, helper: the statement from the facts of M1

`stmt_of_facts`: the statement from `KmAll.Stmt` and the M1 facts `Facts.Gauss.MomentStmt`,
`Facts.Fourier.L1Stmt`, `dim Lie(N) = N² - 1`, the two formulas for `curl*1_p`, and the existence of a
realisation of the field (all proved in M1's proofs).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ}

theorem SuppIn.mono {S T : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (h : S ⊆ T) : SuppIn T q :=
  fun x y hxy => ⟨h (hq x y hxy).1, h (hq x y hxy).2⟩

/-- The links and basis indices of the box `[-R,R]⁴`. -/
@[expose] def boxSet (N R : ℕ) : Finset (Link ℤ × LieIdx N) :=
  ((Fintype.piFinset fun _ : Dir => Finset.Icc (-(R : ℤ)) R) ×ˢ Finset.univ) ×ˢ Finset.univ

theorem suppIn_box {R : ℕ} {q : LMat N} (hq : q.SupportedIn R) : SuppIn (boxSet N R) q := by
  have hmem : ∀ x : Link ℤ × LieIdx N, InBox R x.1 → x ∈ boxSet N R := fun x hx => by
    refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun α => ?_, Finset.mem_univ _⟩,
      Finset.mem_univ _⟩
    have h := hx.1 α
    simp only [Pi.zero_apply, sub_zero] at h
    exact Finset.mem_Icc.2 (abs_le.1 h)
  exact fun x y hxy => ⟨hmem x (hq x y hxy).1, hmem y (hq x y hxy).2⟩

/-- The statement, given the facts of M1 as hypotheses. -/
theorem stmt_of_facts {ε : ℝ} (K : Construction N ε) (hM : Facts.Gauss.MomentStmt) (hF : Facts.Fourier.L1Stmt)
    (hdim : Module.finrank ℝ (Lie N) = N ^ 2 - 1)
    (hct : ∀ (p : Plaq ℤ) (e : Link ℤ), e ∉ Finset.univ.image p.links → curlTest p e = 0)
    (hcs : ∀ (p : Plaq ℤ) (g : Link ℤ → ℝ), ∑' e, curlTest p e * g e = ∑ s : Fin 4, plaqSign s * g (p.links s))
    (hex : ∀ m : ℕ, ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)),
      IsProbabilityMeasure P ∧ IsCentredGaussianField P A (scalarCov (Cm K.params m)))
    (hK : M2.KmAll.Stmt N ε K) : M456.GaussianEnergy.Stmt N ε K := by
  refine ⟨hex, fun m Ω₀ _ P A hP hA => ?_⟩
  obtain ⟨⟨η, ν, hη, -, hν, hcl⟩, -, hint, hinv⟩ := hK.1 m
  set C := Cm K.params m
  set M := ((2 * Real.pi) ^ 4)⁻¹ * ∑ i : Dir, ∑ j : Dir, ∫ k in kbox, ‖(Kseq K.params m).transInv k i j‖
  have hCb : ∀ e e', |C e e'| ≤ M := abs_covKernel_le _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hCb (0, 0) (0, 0))
  have hd : ∀ a : Link ℤ × LieIdx N, scalarCov C a a ≤ M := fun a =>
    (le_abs_self _).trans (Lib.Gaussian.abs_scalarCov_le hM0 hCb a a)
  have hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x := cov_symm_field hA
  have hkey : KeyId C (Kseq K.params m) := fun u L hL hu e =>
    cov_act_eq hF hη hν.le hcl hint (fun k hk hk0 => (hinv k hk hk0).2.1) hL hu e
  have hKr : ∀ e, Summable fun f => |Kseq K.params m e f| := fun e => (Lib.Misc.rowB_of_wnorm hν.le (inv_pos.2 hη).le hcl.2.2.1 e).1
  have hσ := flat_energy hM K m hA hM0 hCb hdim (hct (plaqJ 0)) (hcs (plaqJ 0))
  refine ⟨fun q hq => ⟨(quad_ae_summable_memLp hM hA hd q hq).1, memLp_centredQuad hM hA hd q hq⟩,
    fun q q' hq _ _ hq' hs' _ => integral_centredQuad_mul hM hA hd q q' hq hq' hs', hσ, ?_⟩
  rintro q hs hv ⟨R, hR⟩
  have hf := flat_supp (N := N) (hct (plaqJ 0))
  exact energy_identity hM hA hkey hM0 hCb hCs hKr hcl.1 (hf.mono Finset.subset_union_left) (Lib.Gaussian.flat_symm _)
    ((suppIn_box hR).mono Finset.subset_union_right) hs hv hσ

end YMFlow.M456.Proofs.GaussianEnergy
