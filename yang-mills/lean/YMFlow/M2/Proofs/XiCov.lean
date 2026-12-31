module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Proofs.XiCov.Assemble
public import YMFlow.M2.Proofs.XiCov.Var
public import YMFlow.Lib.Haar.RJ1
public import YMFlow.Lib.Haar.RJ2
public import YMFlow.Lib.Torus.RJ1
public import YMFlow.Lib.Misc.Misc09

/-!
# t.xi.cov: two plaquettes at distance `R` through the blocked fields (Steps 1-2 of t.xi, 05:228-249)

Step 1 is `step1` (`XiCov/Cov`), from (e.covexp) with `q = 0` and the cone bound of l.maxwell; here are the
symmetry of the covariance kernel of `C_m` and Step 2: `F̄_0`, `F̄_R` are functions of `U_0` near `0` and near
`4y` (l.realise), conditionally independent on a large torus, and `var_0[F̄_0] ≤ var_M[F_0]`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.XiCov

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `C_m(k)` is Hermitian: `K_m` is symmetric and translation invariant (l.km in l.maxwell). -/
private theorem transInv_herm (hMC : M2.MaxwellCone.Stmt N ε K) (m : ℕ) (k : Dir → ℝ) :
    ((Kseq K.params m).transInv k).IsHermitian := by
  obtain ⟨⟨_, _, _, _, _, hcl⟩, -⟩ := hMC.1 m
  exact YMFlow.Lib.Torus.transInvMat_herm
    (YMFlow.Lib.Torus.symbolK_herm hcl.isSymm hcl.transInv k) _

/-- **`var_0[F̄_0] ≤ var_M[F_0]`** ((e.condcov), second part, 05:246). -/
private theorem variance_Fbar_le (F : Flow K) (M : ℕ) (hM : F.Def M) (hG : Joint.Given F M hM)
    (hJ : (F.chainLaw M hM).map (F.chainU M hM) = F.law M hM) :
    variance (CondExp.Fbar F M hM 0) (wilsonLaw (F.side 0) (F.βs 0)) ≤
      covM F M hM (plaqFn 0) (plaqFn 0) := by
  haveI := isProbabilityMeasure_wilsonLaw N (F.side 0) (F.βs 0)
  let κ : Kernel (Field (Torus (F.side 0)) (SU N)) (F.chainSpace M) := ⟨F.chainFrom M, hG.2.2.2.2.1⟩
  haveI : IsMarkovKernel κ := ⟨fun U => YMFlow.Lib.Misc.isProbabilityMeasure_chainFrom F M U⟩
  have hb := YMFlow.Lib.Haar.isBounded_plaq F M hM 0
  have hm := YMFlow.Lib.Haar.measurable_plaqFn_periodic (N := N) (F.side M) 0
  obtain ⟨hf, B, hB⟩ := id hb
  have h := variance_condMean_le (wilsonLaw (F.side 0) (F.βs 0)) κ hf hB
  have e : CondExp.Fbar F M hM 0 =
      fun U => ∫ x, plaqFn 0 (periodic (F.side M) (F.chainU M hM x)) ∂κ U :=
    funext fun U => YMFlow.Lib.Haar.Fbar_eq F M hM hG 0 U
  rw [e]
  refine h.trans (le_of_eq ?_)
  unfold covM
  rw [YMFlow.Lib.Haar.expM_integral F M hM hJ hG _ hb hm,
    YMFlow.Lib.Haar.expM_integral F M hM hJ hG (fun U => plaqFn 0 U * plaqFn 0 U)
      (YMFlow.Lib.Haar.mulBB hb hb) (hm.mul hm), ← sq]
  rfl

/-- **Step 2** (05:241-249) for every `R` with `4 ∣ R` and `6R₀ + 24 ≤ R`. -/
private theorem step2 (hRe : _root_.YMFlow.Realise.Stmt N ε K) (hJ : _root_.YMFlow.Joint.Stmt N ε K)
    (hHi : _root_.YMFlow.Hinv.Stmt N ε K) (R : ℕ) (hR4 : 4 ∣ R) (hR0 : 6 * K.R₀ + 24 ≤ R) :
    Step2Facts K R := by
  intro M F hM hsM
  obtain ⟨-, -, hlaw, hG⟩ := (hJ.2 F).1 M hM
  have S : YMFlow.Lib.Haar.Setup F M hM R (M2.xiHeight K R M) :=
    ⟨hRe.1, hRe.2.1, hHi.1, hG, hlaw, four_xiHeight K hR4 M, hR0, hsM,
      YMFlow.Lib.LatticeSym.side_zero F hM⟩
  obtain ⟨-, -, -, H, hHm, hH2, hHg, hH0⟩ := YMFlow.Lib.Haar.part_a S
  refine ⟨YMFlow.Lib.Haar.part_c S, variance_Fbar_le F M hM hG hlaw, H, hHm, hH2, hHg, hH0, fun U => ?_⟩
  rw [YMFlow.Lib.Haar.part_a_R S H hH0, y4_eq]

/-- **t.xi.cov** (Steps 1-2 of the proof of Theorem t.xi, 05:228-249). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.MaxwellCone.Stmt N ε K) → (_root_.YMFlow.M2.CovExp.Stmt N ε K) →
    (_root_.YMFlow.M2.Sigma.Stmt N ε K) → (_root_.YMFlow.M2.Exit.Stmt N ε K) →
    (_root_.YMFlow.Realise.Stmt N ε K) → (_root_.YMFlow.Joint.Stmt N ε K) →
    (_root_.YMFlow.Hinv.Stmt N ε K) → _root_.YMFlow.M2.XiCov.Stmt N ε K :=
  fun _ _ _ hMC hCE _ _ hRe hJ hHi =>
    assemble hCE hMC (transInv_herm hMC) (step2 hRe hJ hHi)

end YMFlow.M2.Proofs.XiCov
