module

public import YMFlow.M2.Proofs.CovOps.Zero
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.SUChart.PJ1
import YMFlow.Lib.SUChart.PJ3
import YMFlow.Lib.Series.Series01

/-!
# x.covops, helper: `𝒞` and `𝒥` at `t = 0`

`𝒞` at `t = 0` is `Γ_∞` on the free links: `Γ_∞` is a left inverse of the kernel of `𝒞⁻¹` at `t = 0`
(l.fluctuation (i)), and kernels form an associative algebra (l.covariant).
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Sums over cells and free links -/

/-! ## Left inverses -/

theorem comp_one {ι κ : Type} [Fintype κ] [DecidableEq κ] (O : KernelM ι κ) :
    O.comp ((TKernel.one : TKernel κ κ) 0) = O := by
  funext y y'
  unfold KernelM.comp
  rw [tsum_eq_single y' fun z hz => by simp [TKernel.one, hz]]
  simp [TKernel.one]

theorem one_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] (O : KernelM ι κ) :
    ((TKernel.one : TKernel ι ι) 0).comp O = O := by
  funext y y'
  unfold KernelM.comp
  rw [tsum_eq_single y fun z hz => by simp [TKernel.one, hz.symm]]
  simp [TKernel.one]

theorem inv_zero (hC : M2.Covariant.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] (O P G : TKernel ι ι)
    (hO : ∀ n, (O n).IsKernel) (hP : ∀ n, (P n).IsKernel) (hG : ∀ n, (G n).IsKernel)
    (h1 : O.mul P = TKernel.one) (h2 : (G.mul O) 0 = (TKernel.one : TKernel ι ι) 0) : P 0 = G 0 := by
  have h := congrFun (hC.1.1 ι ι ι ι G O P hG hO hP).1 0
  have e1 : ((G.mul O).mul P) 0 = P 0 := by
    funext y y'
    rw [mul_zero_order, h2, one_comp]
  have e2 : (G.mul (O.mul P)) 0 = G 0 := by
    funext y y'
    rw [mul_zero_order, h1, comp_one]
  rw [← e1, h, e2]

/-- The `t`-kernel of a kernel on the free links. -/
def gK (b N : ℕ) (G : Kern) : TKernel (FreeIdx b N) (FreeIdx b N) := fun n y y' a a' =>
  if n = 0 ∧ a.1.2.2 = a'.1.2.2 then G (a.1.link y) (a'.1.link y') else 0

theorem pdist_link (b : ℕ) (hb : 0 < b) (y y' : Pt ℤ) (a a' : CellIdx b N) :
    (pdist y y' : ℝ) ≤ ldist (a.link y) (a'.link y') + b := by
  obtain ⟨z, rfl⟩ : ∃ z, y' = y + z := ⟨y' - y, by abel⟩
  have h := Lib.SUChart.pdist_link_ge b hb z a a'
  have h1 : pdist y (y + z) = pdist z 0 := by rw [Lib.Series.pdist_eq_sub]; congr 1; abel
  have h2 : ldist (a.link y) (a'.link (y + z)) = pdist (a.link 0).1 (a'.link z).1 := by
    have e : a.link y = a.link (y + 0) := by rw [add_zero]
    rw [ldist, e, Lib.SUChart.link_add', Lib.SUChart.link_add', Lib.Series.pdist_add_right]
  rw [h1, h2]
  exact h

theorem isKernel_gK (b : ℕ) (hb : 0 < b) (G : Kern) {c C : ℝ} (hc : 0 < c)
    (h : ∀ e e', |G e e'| ≤ C * Real.exp (-(c * ldist e e'))) (n : Fin 3) : (gK b N G n).IsKernel := by
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (h ((0 : Pt ℤ), 0) ((0 : Pt ℤ), 0))
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  set D := C * Real.exp (c * b)
  have hD : 0 ≤ D := mul_nonneg hC (Real.exp_pos _).le
  refine ⟨c, D, hc, fun y y' a a' => ?_⟩
  have hB : (1 : ℝ) ≤ (1 + pdist y 0 + pdist y' 0 : ℝ) ^ D :=
    Real.one_le_rpow (by have := Lib.Series.pdist_nonneg' y 0; have := Lib.Series.pdist_nonneg' y' 0; linarith) hD
  have h0 : D * Real.exp (-(c * pdist y y')) ≤
      D * (1 + pdist y 0 + pdist y' 0 : ℝ) ^ D * Real.exp (-(c * pdist y y')) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hB) (Real.exp_pos _).le
  refine le_trans ?_ h0
  unfold gK
  split_ifs
  · refine (h _ _).trans ?_
    simp only [D]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have := mul_le_mul_of_nonneg_left (pdist_link b hb y y' a.1 a'.1) hc.le
    linarith
  · rw [abs_zero]; positivity

/-! ## `𝒞` and `𝒥` at `t = 0` -/

theorem link_inj (b : ℕ) (hb : 0 < b) (y y' : Pt ℤ) (a a' : CellIdx b N) (hl : a.2.2 = a'.2.2) :
    a.link y = a'.link y' ↔ y = y' ∧ a = a' := by
  constructor
  · intro h
    have h1 := (Lib.SUChart.linkE b hb).injective (a₁ := (y, a.1, a.2.1)) (a₂ := (y', a'.1, a'.2.1)) h
    simp only [Prod.mk.injEq] at h1
    exact ⟨h1.1, Prod.ext h1.2.1 (Prod.ext h1.2.2 hl)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem summable_comp (hC : M2.Covariant.Stmt) {ι κ μ : Type} {O : KernelM ι κ} {O' : KernelM κ μ}
    (hO : O.IsKernel) (hO' : O'.IsKernel) (y y' : Pt ℤ) (i : ι) (j : κ) (k : μ) :
    Summable fun z => O y z i j * O' z y' j k :=
  (hC.2.2.2.2.2.2.2.1 ι κ μ O O' hO hO' y y' i j k).of_abs

/-- **`𝒞` at `t = 0` is `Γ_∞`.** -/
theorem Cop_zero (hC : M2.Covariant.Stmt) (K : Construction N ε) (hI : M2.Image.Stmt N ε K)
    (W0 : LocalAction N c Cj) (X : Lie N) (hX : ‖X‖ = 1) (Kinf : Kern)
    (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hinv : Fluctuation.Inverse K.params Kinf)
    (hdec : ∀ e e', |Kinf.gamma K.params e e'| ≤ C₁ * Real.exp (-(c₁ * ldist e e')))
    (hk : ∀ n, (CinvOp K W0 X n).IsKernel) (hk' : ∀ n, (Cop K W0 X n).IsKernel)
    (h1 : (CinvOp K W0 X).mul (Cop K W0 X) = TKernel.one) :
    Cop K W0 X 0 = gK K.b N (Kinf.gamma K.params) 0 := by
  have hb := Lib.Misc.K_b_pos K
  have hg := isKernel_gK (N := N) K.b hb _ hc₁ hdec
  refine inv_zero hC (CinvOp K W0 X) _ _ hk hk' hg h1 ?_
  funext y y'
  ext a a'
  rw [mul_zero_order, Lib.SUChart.comp_free K.b hb (Kinf.gamma K.params) (Mker K.params Kinf) _ _ (fun k => k.1.2.2)
    (fun k => k.1.link y') y y' (fun e f hf => hinv.1 e f (Or.inr hf)) (fun z a j => by simp [gK])
    (fun z j k => CinvOp_zero K hI W0 X hX Kinf hK z y' j k)
    fun a j k => summable_comp hC (hg 0) (hk 0) y y' a j k]
  have hT : ∀ (a : FreeIdx K.b N) z, ¬ inTree K.b (a.1.link z) := fun a z h => a.2 ((Lib.Graphs.inTree_link K.b z a.1).1 h)
  rw [hinv.2.2 _ _ (hT a y) (hT a' y')]
  simp only [TKernel.one, true_and]
  by_cases hl : a.1.2.2 = a'.1.2.2
  · rw [if_pos hl]
    simp only [link_inj K.b hb y y' a.1 a'.1 hl]
    by_cases hy : y = y'
    · simp only [hy, true_and, if_true, Matrix.one_apply, Subtype.ext_iff]
    · simp [hy]
  · rw [if_neg hl]
    have : a ≠ a' := fun h => hl (by rw [h])
    split_ifs <;> simp [this]

/-- **`𝒥` at `t = 0` is `J = ΓT̄*`.** -/
theorem Jop_zero (hC : M2.Covariant.Stmt) (K : Construction N ε) (hI : M2.Image.Stmt N ε K)
    (W0 : LocalAction N c Cj) (X : Lie N) (hX : ‖X‖ = 1) (Kinf : Kern)
    (hinv : Fluctuation.Inverse K.params Kinf) (hk' : ∀ n, (Cop K W0 X n).IsKernel)
    (hQ : ∀ n, (((injIstar K.b N).mul (qPrime K X).adj) n).IsKernel)
    (hC0 : Cop K W0 X 0 = gK K.b N (Kinf.gamma K.params) 0) (y y' : Pt ℤ) (a : CellIdx K.b N)
    (a' : CellIdx 1 N) : Jop K W0 X 0 y y' a a' =
      if a.2.2 = a'.2.2 then Jinf K.params Kinf (a.link y) (a'.link y') else 0 := by
  have hb := Lib.Misc.K_b_pos K
  unfold Jop
  rw [injI_mul]
  by_cases hf : ¬ inTree K.b (a.link 0)
  · rw [dif_pos hf, mul_zero_order]
    exact Lib.SUChart.comp_free K.b hb (Kinf.gamma K.params) (fun f g => K.params.TbKern g f) _ _ (fun k => k.2.2)
      (fun k => k.link y') y y' (fun e f hf => hinv.1 e f (Or.inr hf)) (fun z a j => by rw [hC0]; simp [gK])
      (fun z j k => by
        rw [injIstar_mul]
        change qPrime K X 0 y' z k j.1 = _
        rw [qPrime_zero K hI X hX]
        simp only [eq_comm])
      (fun a j k => summable_comp hC (hk' 0) (hQ 0) y y' a j k) ⟨a, hf⟩ a'
  · rw [dif_neg hf]
    push Not at hf
    have : Jinf K.params Kinf (a.link y) (a'.link y') = 0 := by
      unfold Jinf Kern.jmap
      simp only [hinv.1 _ _ (Or.inl ((Lib.Graphs.inTree_link K.b y a).2 hf)), zero_mul, tsum_zero]
    rw [this, ite_self]

end YMFlow.M2.Proofs.CovOps
