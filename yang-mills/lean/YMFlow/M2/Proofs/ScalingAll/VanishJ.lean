module

public import YMFlow.M2.Proofs.ScalingAll.GradJ
public import YMFlow.M2.Proofs.ScalingAll.FormPull
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Torus.Torus01

/-!
# `J^*F` vanishes on gradients

`(J^*F)(A_1,…,A_l) = Σ_e F(e)[(JA_1)(e_1),…]` (finite sums inside an absolutely convergent series); in the
slot of a gradient `JA_i = J∇φ = ∇φ̄` is the gradient of a finitely supported function, and for fixed
other links the sum over `e_i` is `F` on single fields and that gradient, which vanishes.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

attribute [local instance] Lib.Resolvent.normSMulCML

variable {N : ℕ}

theorem summable_pull_apply {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (fs : Fin l → Link ℤ) (v : Fin l → Lie N) :
    Summable fun es : Fin l → Link ℤ => (∏ s, J (es s) (fs s)) * F es v := by
  refine Summable.of_norm_bounded ((hA fs).mul_right (∏ s, ‖v s‖)) fun es => ?_
  rw [norm_mul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((F es).le_opNorm v) (norm_nonneg _)

/-- `(J^*F)(A) = Σ_e F(e)[(JA_s)(e_s)]`. -/
theorem pull_evalFin {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (A : Fin l → (Link ℤ →₀ Lie N)) :
    (formPullK J F).evalFin A =
      ∑' es, F es (fun s => ∑ f ∈ (A s).support, J (es s) f • A s f) := by
  classical
  unfold Form.evalFin
  simp only [pull_apply hA]
  rw [← Summable.tsum_finsetSum (fun fs _ => summable_pull_apply hA fs _)]
  refine tsum_congr fun es => ?_
  rw [(F es).map_sum_finset]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(F es).map_smul_univ, smul_eq_mul]

/-- The tuples with a given value at `i`, and the remaining coordinate. -/
def splitAt {l : ℕ} (i : Fin l) (e₀ : Link ℤ) :
    (Fin l → Link ℤ) ≃ {r : Fin l → Link ℤ // r i = e₀} × Link ℤ where
  toFun es := (⟨Function.update es i e₀, Function.update_self i e₀ es⟩, es i)
  invFun q := Function.update q.1.1 i q.2
  left_inv es := by simp
  right_inv q := by
    obtain ⟨⟨r, hr⟩, e⟩ := q
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    apply Subtype.ext
    simp only
    rw [← hr, Function.update_eq_self]

/-- **The sum with a gradient in one slot vanishes.** -/
theorem tsum_grad_slot {l : ℕ} {F : Form N l} (hF : F.VanishesOnGrad) (i : Fin l)
    (W : Fin l → Link ℤ → Lie N) (ψ : Pt ℤ →₀ Lie N) (hWi : W i = ⇑(gradFin ψ))
    (hs : Summable fun es : Fin l → Link ℤ => F es (fun s => W s (es s))) :
    ∑' es : Fin l → Link ℤ, F es (fun s => W s (es s)) = 0 := by
  classical
  set e₀ : Link ℤ := (0, 0)
  set τ := splitAt i e₀
  have hs' : Summable fun q : {r : Fin l → Link ℤ // r i = e₀} × Link ℤ =>
      F (τ.symm q) (fun s => W s (τ.symm q s)) := τ.symm.summable_iff.2 hs
  rw [← τ.symm.tsum_eq, hs'.tsum_prod]
  refine (tsum_congr fun r => ?_).trans tsum_zero
  -- the single fields at the other links, and the gradient at `i`
  set A : Fin l → (Link ℤ →₀ Lie N) := fun s =>
    if s = i then gradFin ψ else Finsupp.single (r.1 s) (W s (r.1 s)) with hAdef
  have hAi : Function.update A i (gradFin ψ) = A := by
    funext s
    by_cases h : s = i
    · subst h; simp [hAdef]
    · rw [Function.update_of_ne h]
  have h0 := hF A i ψ
  rw [hAi, Lib.Gaussian.evalFin_eq_tsum] at h0
  rw [← h0]
  have hinj : Function.Injective fun e : Link ℤ => τ.symm (r, e) := by
    intro e e' h
    have := congrFun h i
    simpa [τ, splitAt] using this
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun e => ?_
    congr 1
    funext s
    by_cases h : s = i
    · subst h; simp [τ, splitAt, hAdef, hWi]
    · simp [τ, splitAt, hAdef, h]
  · intro es hes
    by_contra hnot
    apply hes
    have : ∃ s, s ≠ i ∧ es s ≠ r.1 s := by
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨es i, ?_⟩
      funext s
      by_cases h : s = i
      · subst h; simp [τ, splitAt]
      · simp [τ, splitAt, Function.update_of_ne h, hall s h]
    obtain ⟨s, hsi, hne⟩ := this
    refine (F es).map_coord_zero s ?_
    simp [hAdef, hsi, Ne.symm hne]

theorem exists_bdd_finsupp {M : Type} [Zero M] (φ : Pt ℤ →₀ M) :
    ∃ R : ℕ, ∀ x, R < pdist x 0 → φ x = 0 := by
  refine ⟨φ.support.sup fun x => pdist x 0, fun x hx => ?_⟩
  by_contra h
  have := Finset.le_sup (f := fun x => pdist x 0) (Finsupp.mem_support_iff.2 h)
  omega

/-- `φ̄(x) = φ(⌊x/L⌋)` as a finitely supported function. -/
def coarseFin (L : ℕ) (hL : 1 ≤ L) (φ : Pt ℤ →₀ Lie N) : Pt ℤ →₀ Lie N :=
  Finsupp.onFinset (Lib.Torus.cubeN (L * ((exists_bdd_finsupp φ).choose + 1)))
    (fun x => φ (fun α => x α / (L : ℤ))) (by
      intro x hx
      rw [Lib.Taylor.mem_Bset]
      by_contra h
      apply hx
      refine (exists_bdd_finsupp φ).choose_spec _ ?_
      have h2 := pdist_le_div L hL x
      have : L * (exists_bdd_finsupp φ).choose < L * pdist (fun α => x α / (L : ℤ)) 0 := by
        nlinarith
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _))

theorem coarseFin_apply (L : ℕ) (hL : 1 ≤ L) (φ : Pt ℤ →₀ Lie N) (x : Pt ℤ) :
    coarseFin L hL φ x = φ (fun α => x α / (L : ℤ)) := by
  simp [coarseFin]

/-- **`J∇φ = ∇φ̄` for Lie valued `φ`**, componentwise in an orthonormal basis. -/
theorem J_gradFin {J : Kern} {L : ℕ} (hL : 1 ≤ L)
    (hgrad : ∀ ψ : Pt ℤ → ℝ, BddSupp ψ → J.act (grad ψ) = grad (Lib.Misc.bar L ψ))
    (φ : Pt ℤ →₀ Lie N) (e : Link ℤ) :
    ∑ f ∈ (gradFin φ).support, J e f • gradFin φ f = gradFin (coarseFin L hL φ) e := by
  set b := stdOrthonormalBasis ℝ (Lie N)
  set φa : _ → Pt ℤ → ℝ := fun a x => inner ℝ (b a) (φ x)
  have hφa : ∀ a, BddSupp (φa a) := fun a => by
    obtain ⟨R, hR⟩ := exists_bdd_finsupp φ
    exact ⟨R, fun x hx => by simp [φa, hR x hx]⟩
  have hg : ∀ a f, grad (φa a) f = inner ℝ (b a) (gradFin φ f) := fun a f => by
    simp [φa, grad, gradFin_apply, inner_sub_right]
  have hact : ∀ a, J.act (grad (φa a)) e = ∑ f ∈ (gradFin φ).support, J e f * grad (φa a) f :=
    fun a => by
      unfold Kern.act
      rw [tsum_eq_sum (s := (gradFin φ).support)]
      · simp only [smul_eq_mul]
      · intro f hf
        rw [hg, Finsupp.notMem_support_iff.1 hf, inner_zero_right, smul_zero]
  have hrepr : ∀ v : Lie N, v = ∑ a, inner ℝ (b a) v • b a := fun v => (b.sum_repr' v).symm
  rw [hrepr (gradFin (coarseFin L hL φ) e)]
  have hlhs : ∑ f ∈ (gradFin φ).support, J e f • gradFin φ f =
      ∑ a, (∑ f ∈ (gradFin φ).support, J e f * grad (φa a) f) • b a := by
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [hrepr (gradFin φ f)]
    simp [hg]
  rw [hlhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← hact, hgrad _ (hφa a)]
  simp [grad, gradFin_apply, Lib.Misc.bar, φa, coarseFin_apply, inner_sub_right]

/-- **`J^*F` vanishes on gradients** if `F` does, `J` maps gradients to gradients and is bounded, and
the sums of `|F|` over the tuples with one fixed link converge. -/
theorem pull_vanishes {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (hF : F.VanishesOnGrad) {L : ℕ} (hL : 1 ≤ L)
    (hgrad : ∀ ψ : Pt ℤ → ℝ, BddSupp ψ → J.act (grad ψ) = grad (Lib.Misc.bar L ψ))
    {M : ℝ} (hJb : ∀ e f, |J e f| ≤ M)
    (hfib : ∀ (i : Fin l) (e : Link ℤ),
      Summable fun x : {es : Fin l → Link ℤ // es i = e} => ‖F x.1‖) :
    (formPullK J F).VanishesOnGrad := by
  classical
  intro A i φ
  rw [pull_evalFin hA]
  set A' := Function.update A i (gradFin φ) with hA'
  set W : Fin l → Link ℤ → Lie N := fun s e => ∑ f ∈ (A' s).support, J e f • A' s f with hW
  have hWi : W i = ⇑(gradFin (coarseFin L hL φ)) := by
    funext e
    simp only [hW, hA', Function.update_self]
    exact J_gradFin hL hgrad φ e
  refine tsum_grad_slot hF i W _ hWi ?_
  have hM : 0 ≤ M := (abs_nonneg _).trans (hJb ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (0 : Dir)))
  set B : Fin l → ℝ := fun s => M * ∑ f ∈ (A' s).support, ‖A' s f‖ with hB
  have hB0 : ∀ s, 0 ≤ B s := fun s => mul_nonneg hM (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hWb : ∀ s e, ‖W s e‖ ≤ B s := fun s e => by
    refine (norm_sum_le _ _).trans ?_
    show _ ≤ M * ∑ f ∈ (A' s).support, ‖(A' s) f‖
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hJb e f) (norm_nonneg _)
  set T := (gradFin (coarseFin L hL φ)).support
  have hind : ∀ e, Summable fun es : Fin l → Link ℤ => if es i = e then ‖F es‖ else 0 := fun e => by
    have := (summable_subtype_iff_indicator (s := {es : Fin l → Link ℤ | es i = e})
      (f := fun es => ‖F es‖)).1 (hfib i e)
    refine this.congr fun es => ?_
    simp [Set.indicator_apply]
  refine Summable.of_norm_bounded ((summable_sum (s := T) fun e _ => hind e).mul_left (∏ s, B s))
    fun es => ?_
  have hsum0 : 0 ≤ ∑ e ∈ T, (if es i = e then ‖F es‖ else 0) :=
    Finset.sum_nonneg fun e _ => by
      by_cases h : es i = e
      · rw [if_pos h]; exact norm_nonneg (F es)
      · rw [if_neg h]
  by_cases hT : es i ∈ T
  · rw [Finset.sum_eq_single (es i) (fun e _ he => by rw [if_neg (Ne.symm he)])
      (fun h => absurd hT h), if_pos rfl]
    refine ((F es).le_opNorm _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun s _ => norm_nonneg _)
      (fun s _ => hWb s (es s))) (norm_nonneg _)
  · have h0 : W i (es i) = 0 := by rw [hWi]; exact Finsupp.notMem_support_iff.1 hT
    rw [(F es).map_coord_zero i h0, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun s _ => hB0 s) hsum0

end YMFlow.M2.Proofs.ScalingAll
