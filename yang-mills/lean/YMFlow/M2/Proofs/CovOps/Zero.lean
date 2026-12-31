module

public import YMFlow.M2.Proofs.CovOps.Ids
public import YMFlow.M2.Proofs.CovOps.Const
public import YMFlow.M2.Proofs.CovOps.Tb
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.PJ1
import YMFlow.Lib.SUChart.PJ2
public import YMFlow.Lib.SUChart.PJ3
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor27

/-!
# x.covops, helper: the operators at `t = 0`

Products with `I`, `I*` entry by entry, adjoints of products, `Q'` at `t = 0` (`TbKern` on each component) and
`𝒞⁻¹` at `t = 0` (the kernel `Mker` of `K_∞ + T̄*T̄` on the free links).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Products of `t`-kernels -/

theorem mul_zero_order {ι κ μ : Type} [Fintype κ] (O : TKernel ι κ) (O' : TKernel κ μ) (y y' : Pt ℤ) :
    (O.mul O') 0 y y' = (O 0).comp (O' 0) y y' := by
  simp [TKernel.mul, Fin.sum_univ_three]

theorem mul_injI (b : ℕ) {ι : Type} (O : TKernel ι (CellIdx b N)) (n : Fin 3) (y y' : Pt ℤ) (i : ι)
    (a : FreeIdx b N) : (O.mul (injI b N)) n y y' i a = O n y y' i a.1 := by
  have h : ∀ d e : Fin 3, (O d).comp (injI b N e) y y' = if e = 0 then O d y y' * mI b N else 0 := by
    intro d e
    unfold KernelM.comp
    rw [tsum_eq_single y' fun z hz => by rw [injI_eq, if_neg fun h => hz h.2, Matrix.mul_zero], injI_eq]
    by_cases he : e = 0 <;> simp [he]
  have h2 : (O.mul (injI b N)) n y y' = O n y y' * mI b N := by
    simp only [TKernel.mul, h]
    fin_cases n <;> simp [Fin.sum_univ_three]
  rw [h2, Matrix.mul_apply]
  simp [mI]

theorem injIstar_mul (b : ℕ) {ι : Type} (O : TKernel (CellIdx b N) ι) (n : Fin 3) (y y' : Pt ℤ)
    (a : FreeIdx b N) (i : ι) : ((injIstar b N).mul O) n y y' a i = O n y y' a.1 i := by
  have h : (injIstar b N).mul O = (O.adj.mul (injI b N)).adj := by rw [Lib.SUChart.adj_mul]; rfl
  rw [h]
  exact mul_injI b O.adj n y' y i a

theorem injI_mul (b : ℕ) {ι : Type} (O : TKernel (FreeIdx b N) ι) (n : Fin 3) (y y' : Pt ℤ)
    (a : CellIdx b N) (i : ι) :
    ((injI b N).mul O) n y y' a i = if h : ¬ inTree b (a.link 0) then O n y y' ⟨a, h⟩ i else 0 := by
  have h : ∀ d e : Fin 3, (injI b N d).comp (O e) y y' = if d = 0 then mI b N * O e y y' else 0 := by
    intro d e
    unfold KernelM.comp
    rw [tsum_eq_single y fun z hz => by rw [injI_eq, if_neg fun h => hz h.2.symm, Matrix.zero_mul], injI_eq]
    by_cases he : d = 0 <;> simp [he]
  have h2 : ((injI b N).mul O) n y y' = mI b N * O n y y' := by
    simp only [TKernel.mul, h]
    fin_cases n <;> simp [Fin.sum_univ_three]
  rw [h2, Matrix.mul_apply]
  simp only [mI, ite_mul, one_mul, zero_mul]
  by_cases hf : ¬ inTree b (a.link 0)
  · rw [dif_pos hf, Fintype.sum_eq_single ⟨a, hf⟩]
    · simp
    · intro d hd
      rw [if_neg fun h => hd (Subtype.ext h.symm)]
  · rw [dif_neg hf]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    rintro rfl
    exact hf d.2

/-! ## `Q'` at `t = 0` -/

theorem Tbar_atLink (K : Construction N ε) (e f : Link ℤ) (u : Lie N) :
    Tbar K.b K.r K.R₀ K.ψ (atLink e u) f = K.params.TbKern f e • u := by
  rw [← TbarM_eq_Tbar]
  have : (atLink e u : Field ℤ (Lie N)) = fun l => (Pi.single e (1 : ℝ) : Field ℤ ℝ) l • u := by
    funext l
    simp only [atLink, Pi.single_apply]
    split_ifs <;> simp
  rw [this, TbarM_smul]
  rfl

theorem dq_one (K : Construction N ε) (i : Dir) (hq : K.q i 1 = 1) (A : Field ℤ (Lie N)) :
    Lib.SUChart.dq K 1 i A = Tbar K.b K.r K.R₀ K.ψ A ((0 : Pt ℤ), i) := by
  have h1 : ∀ p, absSU (hol (1 : Field ℤ (SU N)) p) ≤ K.δ₀ := fun p => by
    have : hol (1 : Field ℤ (SU N)) p = 1 := by simp [hol]
    rw [this, Lib.SUChart.absSU_one' (Lib.Misc.K_N_pos K)]; exact K.δ₀_pos.le
  have h2 := (Lib.SUChart.ofCL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (K.q_deriv i A)
  have e : (fun s : ℝ => ((K.q i (expMul (s • A) 1) : SU N) : Lib.SUChart.Mat N)) =
      (Lib.SUChart.ofCL N) ∘ fun t : ℝ => fun s u : Fin N =>
        ((K.q i (expField (t • A)) : Matrix (Fin N) (Fin N) ℂ) s u) := by
    funext s
    have : expMul (s • A) (1 : Field ℤ (SU N)) = expField (s • A) := by
      funext l; simp [expMul, expField]
    rw [this]; rfl
  have h3 := Lib.SUChart.hasDerivAt_q K 1 h1 i A
  rw [e] at h3
  have h4 : Lib.SUChart.dqM K 1 i A = (Tbar K.b K.r K.R₀ K.ψ A ((0 : Pt ℤ), i)).mat := h3.unique h2
  unfold Lib.SUChart.dq
  rw [h4, hq]
  have e1 : ((1 : SU N) : Lib.SUChart.Mat N) = 1 := rfl
  rw [e1, star_one, Matrix.mul_one, Lib.SUChart.skewL_apply_Mixed, Lib.SUChart.skewPart_mat]

/-- **`Q'` at `t = 0` is `T̄` on each component.** -/
theorem qPrime_zero (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (y y' : Pt ℤ)
    (a : CellIdx 1 N) (a' : CellIdx K.b N) : qPrime K X 0 y y' a a' =
      if a.2.2 = a'.2.2 then K.params.TbKern (a.link y) (a'.link y') else 0 := by
  have hG : Lib.SUChart.Good K X 0 := (Lib.SUChart.eventually_good K hI X hX).self_of_nhds
  have h0 : qPrime K X 0 y y' a a' = Lib.SUChart.qF K X 0 y y' a a' := Lib.Taylor.taylorCoeff_zero_eq _
  have htr : ∀ u : Pt ℤ, translate u (1 : Field ℤ (SU N)) = 1 := fun u => rfl
  have hq : K.q a.2.1 1 = 1 := by
    have h := hG.2 0 a.2.1
    rw [linF_zero, htr] at h
    rw [h, magField]
    simp [Lib.SUChart.expSU_zero']
  obtain ⟨z, rfl⟩ : ∃ z, y' = y + z := ⟨y' - y, by abel⟩
  rw [h0, Lib.SUChart.qF_dq K X 0 hG, linF_zero, htr, dq_one K _ hq, Tbar_atLink, inner_smul_right, Lib.Taylor.inner_basis,
    Matrix.one_apply, Lib.SUChart.link_add', Lib.Misc.link_fst_one]
  have h := Lib.Resolvent.TbKern_shift K.params ((0 : Pt ℤ), a.2.1) (a'.link z) y
  simp only [zero_add] at h
  rw [show coarseZ K.b y = coarseZ K.params.b y from rfl, h]
  split_ifs <;> simp

/-! ## `𝒞⁻¹` at `t = 0` -/

/-- The coarse points read by the columns of `T̄` at the cell `y`. -/
def sQ (K : Construction N ε) (y : Pt ℤ) : Finset (Pt ℤ) :=
  Finset.univ.biUnion fun a : CellIdx K.b N =>
    (colSet K.params (a.link y)).image fun f => ((Lib.SUChart.linkE 1 one_pos).symm f).1

theorem TbKern_sQ (K : Construction N ε) (y : Pt ℤ) (a : CellIdx K.b N) (f : Link ℤ)
    (hf : ((Lib.SUChart.linkE 1 one_pos).symm f).1 ∉ sQ K y) : K.params.TbKern f (a.link y) = 0 :=
  TbKern_col_zero K.params (Lib.Misc.K_b_pos K) _ f fun h => hf
    (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨f, h, rfl⟩⟩)

theorem qq_zero (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (y y' : Pt ℤ)
    (a a' : CellIdx K.b N) : ((qPrime K X).adj.mul (qPrime K X)) 0 y y' a a' =
      if a.2.2 = a'.2.2 then ∑' f, K.params.TbKern f (a.link y) * K.params.TbKern f (a'.link y') else 0 := by
  have hz : ∀ z ∉ sQ K y', qPrime K X 0 z y' = 0 := by
    intro z hz
    ext j d
    rw [qPrime_zero K hI X hX, TbKern_sQ K y' d _ (by
      rw [← Lib.SUChart.linkE_apply 1 one_pos, Equiv.symm_apply_apply]; exact hz), ite_self]
    rfl
  rw [mul_zero_order]
  unfold KernelM.comp
  rw [tsum_eq_sum (s := sQ K y') fun z h => by rw [hz z h, Matrix.mul_zero], Matrix.sum_apply]
  simp only [Matrix.mul_apply, TKernel.adj, Matrix.transpose_apply, qPrime_zero K hI X hX]
  rw [Lib.SUChart.sum_cells 1 one_pos _ fun f l => (if l = a.2.2 then K.params.TbKern f (a.link y) else 0) *
    if l = a'.2.2 then K.params.TbKern f (a'.link y') else 0]
  rw [tsum_eq_sum (s := (sQ K y' ×ˢ (Finset.univ : Finset ((Dir → Fin 1) × Dir))).map
    (Lib.SUChart.linkE 1 one_pos).toEmbedding) fun f hf => ?_]
  · split_ifs with h
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_eq_single a.2.2 fun l hl => by rw [if_neg hl, zero_mul], if_pos rfl, if_pos h]
    · refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = a.2.2
      · rw [if_neg (fun h' => h (hl.symm.trans h')), mul_zero]
      · rw [if_neg hl, zero_mul]
  · rw [TbKern_sQ K y' a' f fun h => hf ?_, mul_zero]
    exact Finset.mem_map.2 ⟨(Lib.SUChart.linkE 1 one_pos).symm f, Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, by simp⟩

/-- **`𝒞⁻¹` at `t = 0`** is the kernel of `K_∞ + T̄*T̄` on the free links, on each component. -/
theorem CinvOp_zero (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (Kinf : Kern) (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y)
    (y y' : Pt ℤ) (a a' : FreeIdx K.b N) : CinvOp K W0 X 0 y y' a a' =
      if a.1.2.2 = a'.1.2.2 then Mker K.params Kinf (a.1.link y) (a'.1.link y') else 0 := by
  unfold CinvOp
  rw [injIstar_mul, mul_injI]
  change Ktilde K.b W0 X 0 y y' a.1 a'.1 + ((qPrime K X).adj.mul (qPrime K X)) 0 y y' a.1 a'.1 = _
  rw [Ktilde_zero K.b W0 X Kinf hK, qq_zero K hI X hX]
  split_ifs
  · rfl
  · exact add_zero 0

theorem CinvOp_adj (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) :
    (CinvOp K W0 X).adj = CinvOp K W0 X := by
  funext n y y'
  ext a a'
  have h : (Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)).adj =
      Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X) := by
    rw [Lib.SUChart.adj_add, Lib.SUChart.Ktilde_adj, Lib.SUChart.adj_mul, Lib.SUChart.adj_adj]
  change CinvOp K W0 X n y' y a' a = _
  unfold CinvOp
  rw [injIstar_mul, mul_injI, injIstar_mul, mul_injI]
  exact congrFun (congrFun (congrFun (congrFun (congrFun h n) y) y') a.1) a'.1

end YMFlow.M2.Proofs.CovOps
