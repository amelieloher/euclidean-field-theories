module

public import YMFlow.M2.Proofs.BlockSymbols.Cls
public import YMFlow.M2.Proofs.BlockSymbols.UnifQ
public import YMFlow.M2.Proofs.BlockSymbols.Zero
public import YMFlow.M2.Proofs.BlockSymbols.Block0
public import YMFlow.Lib.Misc.Misc31
public import YMFlow.Lib.Misc.Misc32
import YMFlow.Lib.Misc.Misc14

/-!
# x.blocksymbols: the `t`-kernels of l.changevariables are uniformly bounded families

For a family `x` of unit vectors of the Lie algebra, `𝒦̃`, `Q'`, `∇̃`, `∇^{(t)}`, the constant maps, `𝒞`, `𝒥`, `𝒜`, `ℬ`,
`𝒜𝒜*`, `ℬℬ*` and the inverses of the last two are in the class `BC`: the primitive kernels by the decay of their
coefficients uniform in `X`, the products by the Moyal rule, `𝒞` by the lower bound of x.covops, and `(𝒜𝒜*)⁻¹`, `(ℬℬ*)⁻¹`
because their coefficients of `t⁰` do not depend on `X`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus
open scoped ContDiff Matrix ComplexOrder

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Λ : Type}

section AdOk

variable {x : Λ → Lie N} (hx : ∀ l, ‖x l‖ = 1)
include hx

theorem adOk_idx {ι κ : Type} [Fintype ι] [DecidableEq κ] (rest : ι → κ) (lie : ι → LieIdx N) :
    AdOk fun l => adIdx (x l) rest lie :=
  ⟨fun l => YMFlow.Lib.Taylor.adIdx_transpose (x l) rest lie,
    (Fintype.card ι : ℝ) ^ 2 * adB N, fun l => by rw [mN_ad_eq]; exact normA_adIdx_le (x l) (hx l) rest lie⟩

theorem ok_cell (b : ℕ) : AdOk fun l => adCell (x l) b := adOk_idx hx _ _
theorem ok_free (b : ℕ) : AdOk fun l => adFree (x l) b := adOk_idx hx _ _
theorem ok_fun (b : ℕ) : AdOk fun l => adFun (x l) b := adOk_idx hx _ _
theorem ok_int (b : ℕ) : AdOk fun l => adInt (x l) b := adOk_idx hx _ _
theorem ok_pair (b : ℕ) : AdOk fun l => adPair (x l) b := (ok_cell hx b).sum (ok_cell hx 1)
theorem ok_triple (b : ℕ) : AdOk fun l => adTriple (x l) b :=
  (ok_free hx b).sum ((ok_int hx b).sum (ok_cell hx 1))
theorem ok_funPair (b : ℕ) : AdOk fun l => adFunPair (x l) b := (ok_int hx b).sum (ok_fun hx 1)

end AdOk

section General

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {A : Λ → Matrix ι ι ℝ} {A' : Λ → Matrix ι' ι' ℝ}

theorem rs_entry_bound {O : TKernel ι ι'} {a : Matrix ι ι ℝ} {a' : Matrix ι' ι' ℝ} (h : IsCov a a' O) :
    ∃ M : ℝ, ∀ k i j, ‖rs O k i j‖ ≤ M := by
  obtain ⟨Oz, hO⟩ := h
  obtain ⟨s, C, hs, hC⟩ := hO.2.1
  exact ⟨_, fun k i j => by rw [← sym0_eq hO]; exact norm_tSymbol_le hs hC 0 k i j⟩

omit [Fintype ι] [Fintype ι'] in
theorem rs_congr0 {O P : TKernel ι ι'} (h : O 0 = P 0) : rs O = rs P := by
  funext k; ext i j; simp only [rs, h]

/-- Symbols which do not depend on the parameter at `t = 0` are uniformly bounded there. -/
theorem bdd_of_free {O : Λ → TKernel ι ι'} (hO : ∀ l, IsCov (A l) (A' l) (O l)) (h : ∀ l l', O l 0 = O l' 0) :
    ∃ M : ℝ, ∀ l, ∀ k ∈ kbox, ∀ i j, ‖rs (O l) k i j‖ ≤ M := by
  rcases isEmpty_or_nonempty Λ with hE | ⟨⟨l0⟩⟩
  · exact ⟨0, fun l => (hE.false l).elim⟩
  · obtain ⟨M, hM⟩ := rs_entry_bound (hO l0)
    exact ⟨M, fun l k _ i j => by rw [rs_congr0 (h l l0)]; exact hM k i j⟩

variable [DecidableEq ι]

omit [Fintype ι] in
theorem posDef_of_low {M : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a)
    (h : (M - (a : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) : M.PosDef := by
  have h1 : (((a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast ha)
  simpa using h1.add_posSemidef h

/-- The inverse of a uniformly bounded family with a uniform lower bound at `t = 0`. -/
theorem BC.inv_low (hA : AdOk A) {O : Λ → TKernel ι ι} (h : BC A A O) {a : ℝ} (ha : 0 < a)
    (hl : ∀ l k, (rs (O l) k - (a : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    BC A A (fun l => (O l).inv) ∧ ∀ l, (O l).mul (O l).inv = TKernel.one ∧ (O l).inv.mul (O l) = TKernel.one := by
  have hp := fun l => YMFlow.Lib.Misc.inv_props (h.cov l) fun Oz hO k => by
    rw [sym0_eq hO]; exact posDef_of_low ha (hl l k)
  refine ⟨h.inv hA (fun l => (hp l).1) (fun l => (hp l).2.1) ⟨a⁻¹, fun l k _ i j => ?_⟩, fun l => (hp l).2⟩
  obtain ⟨Oz, hO⟩ := h.cov l
  obtain ⟨Gz, hG⟩ := (hp l).1
  have e := (inv_rec hO hG (hp l).2.1 k).1
  rw [sym0_eq hO, sym0_eq hG] at e
  exact entry_inv_le ha (hl l k) e i j

end General

/-! ## The primitive kernels -/

section Prims

/-- The clauses of x.covops on covariance and the constant maps, with l.changevariables, for all unit `X`. -/
structure Pr (K : Construction N ε) (W0 : LocalAction N c Cj) (c₀ : ℝ) : Prop where
  d1 : ∀ X : Lie N, ‖X‖ = 1 → Data1 K W0 X c₀
  q : ∀ X : Lie N, ‖X‖ = 1 → IsCov (adCell X 1) (adCell X K.b) (qPrime K X)
  I : ∀ X : Lie N, ‖X‖ = 1 → ConstCov (adCell X K.b) (adFree X K.b) (injI K.b N)
  Is : ∀ X : Lie N, ‖X‖ = 1 → ConstCov (adFree X K.b) (adCell X K.b) (injIstar K.b N)
  KtSelf : ∀ X : Lie N, ‖X‖ = 1 → (Ktilde K.b W0 X).adj = Ktilde K.b W0 X
  KtGrad : ∀ X : Lie N, ‖X‖ = 1 → (Ktilde K.b W0 X).mul (gradTilde K.b X) = 0
  invB : ∀ X : Lie N, ‖X‖ = 1 → HasCovInv (adFun X K.b) (adFunPair X K.b) (changeB K.b X)

theorem pr (K : Construction N ε) (hC : Covariant.Stmt) (hCV : ChangeVariables.Stmt N ε K)
    (hCO : CovOps.Stmt N ε K) (q : ℕ) (hq : 1 ≤ q) (Fd : PertFlow K q) :
    ∃ c₀ : ℝ, Pr K (Fd.Winf 0) c₀ := by
  obtain ⟨c₀, h1⟩ := data1 K hC hCV hCO q hq Fd
  obtain ⟨c₁, -, hc⟩ := hCO q hq Fd
  exact ⟨c₀, h1, fun X hX => (hc X hX).1.2.2.1, fun X hX => (hc X hX).2.1.1, fun X hX => (hc X hX).2.1.2.1,
    fun X hX => (hc X hX).2.2.1.1, fun X hX => (hc X hX).2.2.2.2.1.2.1, fun X hX => (hCV q hq Fd X hX).2.2.2.1⟩

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {c₀ : ℝ} (p : Pr K W0 c₀) {x : Λ → Lie N}
  (hx : ∀ l, ‖x l‖ = 1)
include p hx

theorem bc_Kt : BC (fun l => adCell (x l) K.b) (fun l => adCell (x l) K.b) fun l => Ktilde K.b W0 (x l) := by
  obtain ⟨a, C, ha, hC, h⟩ := Ktilde_unif K.b (Lib.Misc.K_b_pos K) W0
  exact BC.of_decay (fun l => (p.d1 _ (hx l)).Kt) ⟨a, C, ha, hC, fun l Oz hO => h (x l) (hx l) Oz hO⟩

theorem bc_q : BC (fun l => adCell (x l) 1) (fun l => adCell (x l) K.b) fun l => qPrime K (x l) := by
  obtain ⟨a, C, ha, hC, h⟩ := qPrime_unif K
  exact BC.of_decay (fun l => p.q _ (hx l)) ⟨a, C, ha, hC, fun l Oz hO => h (x l) (hx l) Oz hO⟩

theorem bc_D : BC (fun l => adCell (x l) K.b) (fun l => adFun (x l) K.b) fun l => gradTilde K.b (x l) := by
  obtain ⟨a, C, ha, hC, h⟩ := gradTilde_unif (N := N) K.b (Lib.Misc.K_b_pos K)
  exact BC.of_decay (fun l => (p.d1 _ (hx l)).d0.gradT) ⟨a, C, ha, hC, fun l Oz hO => h (x l) (hx l) Oz hO⟩

omit p hx in
theorem bc_Dc : BC (fun l => adCell (x l) 1) (fun l => adFun (x l) 1) fun l => gradCoarse (x l) := by
  choose Oz hO using fun l => YMFlow.Lib.Taylor.gradCoarse_cov (x l)
  refine ⟨Oz, hO, fun n r => ?_⟩
  have h := fun l k => YMFlow.Lib.Taylor.tSymbol_gradCoarse (x l) (hO l) k
  obtain ⟨Gz, hG⟩ := YMFlow.Lib.Taylor.gradCoarse_cov (0 : Lie N)
  have hs : Sm (YMFlow.Lib.Taylor.hcol (N := N)) := by
    have := sm_cov hG 0
    rwa [show tSymbol Gz 0 = YMFlow.Lib.Taylor.hcol from
      funext fun k => (YMFlow.Lib.Taylor.tSymbol_gradCoarse _ hG k).1] at this
  have hz := OS.const (e := one1 Λ) (fun _ => (0 : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ)) (fun _ => le_rfl) r
  fin_cases n
  · exact (os_fixed eok_one hs r).congr fun l k => (h l k).1
  · exact hz.congr fun l k => (h l k).2.1
  · exact hz.congr fun l k => (h l k).2.2

theorem bc_Cinv : BC (fun l => adFree (x l) K.b) (fun l => adFree (x l) K.b) fun l => CinvOp K W0 (x l) :=
  (BC.of_const fun l => p.Is _ (hx l)).mul (ok_free hx K.b)
    (((bc_Kt p hx).add (((bc_q p hx).adj (ok_cell hx 1) (ok_cell hx K.b)).mul (ok_cell hx K.b) (bc_q p hx))).mul
      (ok_cell hx K.b) (BC.of_const fun l => p.I _ (hx l)))

theorem bc_Cop (hc : 0 < c₀) :
    BC (fun l => adFree (x l) K.b) (fun l => adFree (x l) K.b) fun l => Cop K W0 (x l) :=
  ((bc_Cinv p hx).inv_low (ok_free hx K.b) hc fun l k => by
    obtain ⟨Oz, hO⟩ := (p.d1 _ (hx l)).Ci
    rw [← sym0_eq hO]; exact (p.d1 _ (hx l)).CiLow Oz hO k).1

theorem bc_J (hc : 0 < c₀) :
    BC (fun l => adCell (x l) K.b) (fun l => adCell (x l) 1) fun l => Jop K W0 (x l) :=
  (BC.of_const fun l => p.I _ (hx l)).mul (ok_cell hx K.b) ((bc_Cop p hx hc).mul (ok_free hx K.b)
    ((BC.of_const fun l => p.Is _ (hx l)).mul (ok_free hx K.b) ((bc_q p hx).adj (ok_cell hx 1) (ok_cell hx K.b))))

theorem bc_Afine (hc : 0 < c₀) : BC (fun l => adCell (x l) K.b) (fun l => adTriple (x l) K.b)
    fun l => changeAfine K W0 (x l) := by
  have hI := BC.of_const fun l => (p.d1 _ (hx l)).d0.injInt
  have hχ := BC.of_const fun l => (p.d1 _ (hx l)).d0.chiMap
  exact (BC.of_const fun l => p.I _ (hx l)).fromCols (ok_cell hx K.b) (ok_free hx K.b)
    ((ok_int hx K.b).sum (ok_cell hx 1))
    (((bc_D p hx).mul (ok_cell hx K.b) hI).fromCols (ok_cell hx K.b) (ok_int hx K.b) (ok_cell hx 1)
      (((bc_J p hx hc).add ((bc_D p hx).mul (ok_cell hx K.b) (hI.mul (ok_fun hx K.b) hχ))).smul
        (r := fun _ => (K.b : ℝ)⁻¹) (fun _ => le_rfl)))

theorem bc_A (hc : 0 < c₀) : BC (fun l => adPair (x l) K.b) (fun l => adTriple (x l) K.b)
    fun l => changeA K W0 (x l) := by
  have h1 : BC (fun l => adCell (x l) 1) (fun l => adTriple (x l) K.b) fun _ : Λ =>
      (TKernel.fromCols 0 (TKernel.fromCols 0 TKernel.one) :
        TKernel (CellIdx 1 N) (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N))) :=
    BC.zero.fromCols (ok_cell hx 1) (ok_free hx K.b) ((ok_int hx K.b).sum (ok_cell hx 1))
      (BC.zero.fromCols (ok_cell hx 1) (ok_int hx K.b) (ok_cell hx 1) BC.one)
  exact (bc_Afine p hx hc).fromRows ((h1.smul (r := fun _ => (K.b : ℝ)⁻¹) (fun _ => le_rfl)).sub
    ((bc_q p hx).mul (ok_cell hx 1) (bc_Afine p hx hc)))

theorem bc_B : BC (fun l => adFun (x l) K.b) (fun l => adFunPair (x l) K.b) fun l => changeB K.b (x l) := by
  have hI := BC.of_const fun l => (p.d1 _ (hx l)).d0.injInt
  have hχ := BC.of_const fun l => (p.d1 _ (hx l)).d0.chiMap
  have hE := BC.of_const fun l => (p.d1 _ (hx l)).d0.barExt
  exact hI.fromCols (ok_fun hx K.b) (ok_int hx K.b) (ok_fun hx 1)
    ((hE.add (hI.mul (ok_fun hx K.b) (hχ.mul (ok_int hx K.b) bc_Dc))).smul
      (r := fun _ => ((K.b : ℝ) ^ 2)⁻¹) (fun _ => le_rfl))

/-- `(𝒜𝒜*)⁻¹`. -/
theorem bc_Q (hc : 0 < c₀) : BC (fun l => adPair (x l) K.b) (fun l => adPair (x l) K.b)
      (fun l => (AAstar K W0 (x l)).inv) ∧
    ∀ l, (AAstar K W0 (x l)).mul (AAstar K W0 (x l)).inv = TKernel.one := by
  have hp := fun l => YMFlow.Lib.Misc.posCov_AA (anti_pair (x l) K.b) (YMFlow.Lib.SUChart.anti_triple (x l) K.b)
    (p.d1 _ (hx l)).d0.covA (p.d1 _ (hx l)).d0.invA
  have hi := fun l => YMFlow.Lib.Misc.inv_props ((hp l).imp fun _ h => h.1) fun Oz hO k => by
    obtain ⟨Pz, hP, -, h⟩ := hp l
    rw [sym0_eq hO, ← sym0_eq hP]; exact h k
  have hAA : BC (fun l => adPair (x l) K.b) (fun l => adPair (x l) K.b) fun l => AAstar K W0 (x l) :=
    (bc_A p hx hc).mul (ok_pair hx K.b) ((bc_A p hx hc).adj (ok_pair hx K.b) (ok_triple hx K.b))
  exact ⟨hAA.inv (ok_pair hx K.b) (fun l => (hi l).1) (fun l => (hi l).2.1)
    (bdd_of_free (fun l => (hi l).1) fun l l' => inv0 (AAstar0 K W0 (x l) (x l'))), fun l => (hi l).2.1⟩

/-- `(ℬℬ*)⁻¹`. -/
theorem bc_QB : BC (fun l => adFun (x l) K.b) (fun l => adFun (x l) K.b) (fun l => (BBstar K.b (x l)).inv) ∧
    ∀ l, (BBstar K.b (x l)).mul (BBstar K.b (x l)).inv = TKernel.one := by
  have hp := fun l => YMFlow.Lib.Misc.posCov_AA (YMFlow.Lib.Taylor.adFun_transpose (x l) K.b)
    (anti_funPair (x l) K.b) (p.d1 _ (hx l)).d0.covB (p.invB _ (hx l))
  have hi := fun l => YMFlow.Lib.Misc.inv_props ((hp l).imp fun _ h => h.1) fun Oz hO k => by
    obtain ⟨Pz, hP, -, h⟩ := hp l
    rw [sym0_eq hO, ← sym0_eq hP]; exact h k
  have hBB : BC (fun l => adFun (x l) K.b) (fun l => adFun (x l) K.b) fun l => BBstar K.b (x l) :=
    (bc_B p hx).mul (ok_fun hx K.b) ((bc_B p hx).adj (ok_fun hx K.b) (ok_funPair hx K.b))
  exact ⟨hBB.inv (ok_fun hx K.b) (fun l => (hi l).1) (fun l => (hi l).2.1)
    (bdd_of_free (fun l => (hi l).1) fun l l' => inv0 (BBstar0 (x l) (x l') K.b)), fun l => (hi l).2.1⟩

end Prims

end YMFlow.M2.Proofs.BlockSymbols
