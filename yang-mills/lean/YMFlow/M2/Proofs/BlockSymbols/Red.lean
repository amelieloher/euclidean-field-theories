module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Misc.Misc25
public import YMFlow.Lib.Misc.Misc32

/-!
# x.blocksymbols: the reduction of the two traces (11:356-368)

With `N = (1-ϑ) + ϑQ`, `Q = (𝒜𝒜*)⁻¹`, the path is `𝒜_ϑ = N^{-1/2}`, so `𝒜_ϑ𝒜_ϑN = 1` (`sqrt_sq`) and
`(𝒜'𝒜 + 𝒜𝒜')N + 𝒜𝒜(Q-1) = 0` (`sqrt_deriv`). Hence `w = N𝒜'𝒜⁻¹` has `w + w* = -(Q-1)`, and for `𝒢 = 𝒜𝒪𝒜`
`2Tr(𝒪𝒜⁻¹𝒜') = -Tr(𝒢(Q-1))` (`ring_red`, in the ring of the covariant `t`-kernels of one space): the square roots and their
derivatives in `ϑ` leave the estimate.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2
open scoped ContDiff Matrix ComplexOrder

/-! ## The identity in a ring -/

theorem ring_red {R : Type*} [Ring R] (τ : R →+ ℝ) (st : R →+ R) (hc : ∀ x y, τ (x * y) = τ (y * x))
    (hs : ∀ x, τ (st x) = τ x) (hm : ∀ x y, st (x * y) = st y * st x) {A Ai A' Q1 B O : R} (h1 : A * Ai = 1)
    (h2 : Ai * A = 1) (sA : st A = A) (sAi : st Ai = Ai) (sA' : st A' = A') (hO : B * O = 1) (sO : st O = O)
    (hd : (A' * A + A * A') * (Ai * Ai) + A * A * Q1 = 0) :
    (Ai * B * Ai) * (A * O * A) = 1 ∧ 2 * τ (O * (Ai * A')) = -τ (A * O * A * Q1) := by
  have c1 : ∀ x, A * (Ai * x) = x := fun x => by rw [← mul_assoc, h1, one_mul]
  have c2 : ∀ x, Ai * (A * x) = x := fun x => by rw [← mul_assoc, h2, one_mul]
  refine ⟨?_, ?_⟩
  · simp only [mul_assoc, c2]
    rw [← mul_assoc B, hO, one_mul, h2]
  · set w := Ai * Ai * A' * Ai
    have hw : w + st w = -Q1 := by
      have := congrArg (fun x => Ai * (Ai * x)) hd
      simp only [mul_add, add_mul, mul_assoc, c1, c2, mul_zero] at this
      have e : st w = Ai * (A' * (Ai * Ai)) := by simp only [w, hm, sA', sAi, mul_assoc]
      rw [e, eq_neg_iff_add_eq_zero, ← this]
      simp only [w, mul_assoc]
    have e1 : τ (O * (Ai * A')) = τ (A * O * A * w) := by
      have : A * O * A * w = (A * O * (Ai * A')) * Ai := by simp only [w, mul_assoc, c1]
      rw [this, hc _ Ai]
      congr 1
      simp only [mul_assoc, c2]
    have e2 : τ (A * O * A * w) = τ (A * O * A * st w) := by
      rw [← hs, hm, hc]
      congr 2
      simp only [hm, sA, sO, mul_assoc]
    have e3 : τ (A * O * A * Q1) = -(τ (A * O * A * w) + τ (A * O * A * st w)) := by
      rw [← map_add, ← mul_add, hw, mul_neg, map_neg, neg_neg]
    rw [e3, ← e2, e1]; ring

/-! ## The ring of the covariant `t`-kernels of one space -/

section CR

variable {ι : Type} [Fintype ι]

/-- The covariant `t`-kernels from `E` to `E`. -/
def CR (a : Matrix ι ι ℝ) : AddSubgroup (TKernel ι ι) where
  carrier := {O | IsCov a a O}
  add_mem' := YMFlow.Lib.Misc.isCov_add
  zero_mem' := by
    have h := (YMFlow.Lib.Taylor.constCov_of (adE := a) (adE' := a) (O := 0) 0 (by simp) fun n y y' => by simp)
    exact h.imp fun _ h => h.1
  neg_mem' := fun {x} h => by
    have := YMFlow.Lib.Misc.isCov_smul (-1) h
    rwa [neg_smul, one_smul] at this

variable {a : Matrix ι ι ℝ}

theorem CR.kbt (x : CR a) : YMFlow.Lib.Misc.KBt x.1.toC := YMFlow.Lib.Misc.isCov_kbt x.2

variable [DecidableEq ι]

local instance : Ring (CR a) :=
  { (inferInstance : AddCommGroup (CR a)) with
    mul := fun x y => ⟨x.1.mul y.1, YMFlow.Lib.Misc.isCov_mul x.2 y.2⟩
    one := ⟨TKernel.one, YMFlow.Lib.Misc.isCov_one⟩
    left_distrib := fun x y z => Subtype.ext (YMFlow.Lib.Misc.rmul_add (CR.kbt x) (CR.kbt y) (CR.kbt z))
    right_distrib := fun x y z => Subtype.ext (YMFlow.Lib.Misc.radd_mul (CR.kbt x) (CR.kbt y) (CR.kbt z))
    mul_assoc := fun x y z => Subtype.ext (YMFlow.Lib.Misc.rmul_assoc (CR.kbt x) (CR.kbt y) (CR.kbt z))
    one_mul := fun x => Subtype.ext (YMFlow.Lib.Misc.rone_mul (CR.kbt x))
    mul_one := fun x => Subtype.ext (YMFlow.Lib.Misc.rmul_one (CR.kbt x))
    zero_mul := fun x => by
      have h := YMFlow.Lib.Misc.rsub_mul (CR.kbt x) (CR.kbt x) (CR.kbt x)
      rw [sub_self, sub_self] at h
      exact Subtype.ext h
    mul_zero := fun x => by
      have h := YMFlow.Lib.Misc.rmul_sub (CR.kbt x) (CR.kbt x) (CR.kbt x)
      rw [sub_self, sub_self] at h
      exact Subtype.ext h }

/-- `[t²]Tr` on the ring. -/
def CR.tr : CR a →+ ℝ where
  toFun x := x.1.Tr 2
  map_zero' := by simp [TKernel.Tr]
  map_add' x y := YMFlow.Lib.Misc.Tr_add _ _ _

/-- The adjoint on the ring. -/
def CR.st (ha : a.transpose = -a) : CR a →+ CR a where
  toFun x := ⟨x.1.adj, YMFlow.Lib.Misc.isCov_adj ha ha x.2⟩
  map_zero' := Subtype.ext (by funext n y y'; simp [TKernel.adj])
  map_add' x y := Subtype.ext (YMFlow.Lib.SUChart.adj_add _ _)

/-- `ring_red` for `t`-kernels. -/
theorem kernel_red (ha : a.transpose = -a) {A Ai A' Q1 B O : TKernel ι ι} (cA : IsCov a a A) (cAi : IsCov a a Ai)
    (cA' : IsCov a a A') (cQ : IsCov a a Q1) (cB : IsCov a a B) (cO : IsCov a a O) (h1 : A.mul Ai = TKernel.one)
    (h2 : Ai.mul A = TKernel.one) (sA : A.adj = A) (sAi : Ai.adj = Ai) (sA' : A'.adj = A')
    (hO : B.mul O = TKernel.one) (sO : O.adj = O)
    (hd : (A'.mul A + A.mul A').mul (Ai.mul Ai) + (A.mul A).mul Q1 = 0) :
    IsCov a a ((A.mul O).mul A) ∧ ((Ai.mul B).mul Ai).mul ((A.mul O).mul A) = TKernel.one ∧
      2 * (O.mul (Ai.mul A')).Tr 2 = -(((A.mul O).mul A).mul Q1).Tr 2 := by
  have h := ring_red (R := CR a) CR.tr (CR.st ha) (fun x y => YMFlow.Lib.Misc.tr_comm ha ha x.2 y.2 2)
    (fun x => YMFlow.Lib.Misc.Tr_adj _ _) (fun x y => Subtype.ext (YMFlow.Lib.SUChart.adj_mul _ _))
    (A := ⟨A, cA⟩) (Ai := ⟨Ai, cAi⟩) (A' := ⟨A', cA'⟩) (Q1 := ⟨Q1, cQ⟩) (B := ⟨B, cB⟩) (O := ⟨O, cO⟩)
    (Subtype.ext h1) (Subtype.ext h2) (Subtype.ext sA) (Subtype.ext sAi) (Subtype.ext sA') (Subtype.ext hO)
    (Subtype.ext sO) (Subtype.ext hd)
  exact ⟨YMFlow.Lib.Misc.isCov_mul (YMFlow.Lib.Misc.isCov_mul cA cO) cA, congrArg Subtype.val h.1, h.2⟩

/-! ## The inverse square root -/

/-- `M^{-1/2}` of the path (`holoC`, real part). -/
def rsq (M : TKernel ι ι) : TKernel ι ι := (TKernel.holoC (fun z => z ^ (-(1 / 2 : ℂ))) M).re

theorem cpow_diff : DifferentiableOn ℂ (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) Covariant.rhp := fun _ hz =>
  ((differentiableAt_id).cpow_const (Or.inl hz)).differentiableWithinAt

theorem cpow_conj {z : ℂ} (hz : z ∈ Covariant.rhp) :
    (starRingEnd ℂ z) ^ (-(1 / 2 : ℂ)) = starRingEnd ℂ (z ^ (-(1 / 2 : ℂ))) := by
  have h : z.arg ≠ Real.pi := fun h => by
    have := Complex.arg_eq_pi_iff.1 h
    have hz' : 0 < z.re := hz
    linarith [this.1]
  have h1 := Complex.cpow_conj z (-(1 / 2 : ℂ)) h
  have h2 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [map_neg, map_div₀, map_one, map_ofNat]
  rw [h2] at h1
  rw [h1, Complex.conj_conj]

theorem cpow_three {z : ℂ} (hz : 0 < z.re) :
    z ^ (-(1 / 2 : ℂ)) * z ^ (-(1 / 2 : ℂ)) * id z = 1 := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [← Complex.cpow_add _ _ h0, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by norm_num, Complex.cpow_neg_one, id,
    inv_mul_cancel₀ h0]

/-- `M^{-1/2}M^{-1/2}M = 1`. -/
theorem sqrt_sq (hC : Covariant.Stmt) (ha : a.transpose = -a) {M : TKernel ι ι} (hM : IsPosCov a M) :
    ((rsq M).mul (rsq M)).mul M = TKernel.one := by
  rcases isEmpty_or_nonempty ι with hE | hE
  · funext n y y'; ext i; exact (hE.false i).elim
  obtain ⟨Mz, hMz, sM, pM⟩ := hM
  obtain ⟨h1, h2, h3, h4⟩ := hC.2.2.2.1.2.2.1 ι a ha M Mz hMz sM pM
  have dF : DifferentiableOn ℂ (fun z : ℂ => z ^ (-(1 / 2 : ℂ)) * z ^ (-(1 / 2 : ℂ))) Covariant.rhp :=
    cpow_diff.mul cpow_diff
  have dI : DifferentiableOn ℂ (id : ℂ → ℂ) Covariant.rhp := differentiableOn_id
  obtain ⟨cR', -, hi⟩ := h1 _ cpow_diff
  have cR : IsCov a a (rsq M) := cR'
  have er : (rsq M).toC = TKernel.holoC (fun z => z ^ (-(1 / 2 : ℂ))) M := by
    have him := hi fun z hz => cpow_conj hz
    funext n y y'; ext i j
    have := congrFun (congrFun (congrFun (congrFun (congrFun him n) y) y') i) j
    simp only [tkIm, Matrix.map_apply, Pi.zero_apply, Matrix.zero_apply] at this
    simp only [rsq, TKernel.toC, KernelM.toC, TKernelC.re, Matrix.map_apply]
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans this.symm)
  have k1 := YMFlow.Lib.Misc.isCov_kbt cR
  have cM : IsCov a a M := ⟨Mz, hMz⟩
  apply YMFlow.Lib.Misc.toC_injective
  rw [YMFlow.Lib.Misc.toC_mul (YMFlow.Lib.Misc.isCov_kbt (YMFlow.Lib.Misc.isCov_mul cR cR)) (YMFlow.Lib.Misc.isCov_kbt cM),
    YMFlow.Lib.Misc.toC_mul k1 k1, YMFlow.Lib.Misc.one_toC, er, ← h2 _ _ cpow_diff cpow_diff, ← h4,
    ← h2 _ _ dF dI, ← h3]
  exact YMFlow.Lib.Misc.holoC_congr hMz pM fun z hz => cpow_three hz

/-- The derivative of `𝒜_ϑ𝒜_ϑN_ϑ = 1`, and the derivative is self-adjoint. -/
theorem sqrt_deriv {A A' : ℝ → TKernel ι ι} {Q : TKernel ι ι} (hQ : IsCov a a Q)
    (hF : IsCovDiffFamily a a A A' (Set.Icc 0 1)) (hs : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (A θ).adj = A θ)
    (h1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ((A θ).mul (A θ)).mul ((1 - θ) • TKernel.one + θ • Q) = TKernel.one)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ((A' θ).mul (A θ) + (A θ).mul (A' θ)).mul ((1 - θ) • TKernel.one + θ • Q) +
        ((A θ).mul (A θ)).mul (Q - TKernel.one) = 0 ∧ (A' θ).adj = A' θ ∧ IsCov a a (A' θ) := by
  have hL := YMFlow.Lib.Misc.loc_of_family hF
  have hcv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hu := (uniqueDiffOn_Icc (zero_lt_one' ℝ)) θ hθ
  have hN := YMFlow.Lib.Misc.loc_of_family (YMFlow.Lib.Misc.affine_family (YMFlow.Lib.Misc.isCov_one (adE := a))
    (YMFlow.Lib.Misc.isCov_sub hQ YMFlow.Lib.Misc.isCov_one) 0 1)
  have eN : ∀ s : ℝ, (1 - s) • TKernel.one + s • Q = TKernel.one + s • (Q - TKernel.one) := fun s => by module
  have hP := YMFlow.Lib.Misc.family_mul hcv (YMFlow.Lib.Misc.family_mul hcv hL hL) hN
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _, -, -, hd⟩ := hP
    rw [eN]
    funext n y y'; ext i j
    refine hu.eq_deriv _ (hd θ hθ n y y' i j) ?_
    refine (hasDerivWithinAt_const θ _ ((TKernel.one : TKernel ι ι) n y y' i j)).congr_of_mem (fun s hs => ?_) hθ
    beta_reduce
    rw [← eN, h1 s hs]
  · obtain ⟨_, _, -, -, hd⟩ := hL
    funext n y y'; ext i j
    refine hu.eq_deriv _ (hd θ hθ n y' y j i) ((hd θ hθ n y y' i j).congr_of_mem (fun s hs' => ?_) hθ)
    exact congrFun (congrFun (congrFun (congrFun (congrFun (hs s hs') n) y) y') i) j
  · obtain ⟨_, Oz', hc, -, -⟩ := hL
    exact ⟨_, (hc θ hθ).2⟩

/-- The argument `(1-ϑ) + ϑQ` of the calculus. -/
def Nk (θ : ℝ) (Q : TKernel ι ι) : TKernel ι ι := (1 - θ) • TKernel.one + θ • Q

theorem pos_inv (ha : a.transpose = -a) {M : TKernel ι ι} (hM : IsPosCov a M) : IsCov a a M ∧ IsCov a a M.inv ∧
    M.mul M.inv = TKernel.one ∧ M.inv.mul M = TKernel.one ∧ M.inv.adj = M.inv := by
  obtain ⟨Mz, hMz, sM, pM⟩ := hM
  have cM : IsCov a a M := ⟨Mz, hMz⟩
  obtain ⟨c, h1, h2⟩ := YMFlow.Lib.Misc.inv_props cM fun Oz hO k => by
    rw [YMFlow.Lib.Misc.coef_unique hO hMz]; exact pM k
  refine ⟨cM, c, h1, h2, ?_⟩
  refine YMFlow.Lib.Misc.rinv_unique (YMFlow.Lib.Misc.isCov_kbt cM)
    (YMFlow.Lib.Misc.isCov_kbt (YMFlow.Lib.Misc.isCov_adj ha ha c)) (YMFlow.Lib.Misc.isCov_kbt c) ?_ h1
  have := congrArg TKernel.adj h1
  rwa [YMFlow.Lib.SUChart.adj_mul, sM, YMFlow.Lib.Misc.adj_one] at this

/-- The path at one `ϑ`: `A = N^{-1/2}`, `A' = ∂_ϑA`, `Ai = A⁻¹`. -/
structure PA (a : Matrix ι ι ℝ) (Q : TKernel ι ι) (θ : ℝ) (A A' Ai : TKernel ι ι) : Prop where
  cA : IsCov a a A
  cAi : IsCov a a Ai
  cA' : IsCov a a A'
  h1 : A.mul Ai = TKernel.one
  h2 : Ai.mul A = TKernel.one
  sA : A.adj = A
  sAi : Ai.adj = Ai
  sA' : A'.adj = A'
  hN : Ai.mul Ai = Nk θ Q
  hNi : A.mul A = (Nk θ Q).inv
  hd : (A'.mul A + A.mul A').mul (Ai.mul Ai) + (A.mul A).mul (Q - TKernel.one) = 0

theorem pa_of (hC : Covariant.Stmt) (ha : a.transpose = -a) {A A' : ℝ → TKernel ι ι} {Q : TKernel ι ι}
    (hQ : IsCov a a Q) (hF : IsCovDiffFamily a a A A' (Set.Icc 0 1)) (hA : ∀ θ, A θ = rsq (Nk θ Q))
    (hp : ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsPosCov a (Nk θ Q) ∧ IsPosCov a (A θ)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    PA a Q θ (A θ) (A' θ) (A θ).inv := by
  have hs : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (A θ).adj = A θ := fun θ hθ => by
    obtain ⟨_, _, h, _⟩ := (hp θ hθ).2; exact h
  have h1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ((A θ).mul (A θ)).mul (Nk θ Q) = TKernel.one := fun θ hθ => by
    rw [hA θ]; exact sqrt_sq hC ha (hp θ hθ).1
  obtain ⟨hd, sA', cA'⟩ := sqrt_deriv hQ hF hs h1 hθ
  obtain ⟨cA, cAi, e1, e2, sAi⟩ := pos_inv ha (hp θ hθ).2
  obtain ⟨cN, cNi, n1, n2, -⟩ := pos_inv ha (hp θ hθ).1
  have cAA := YMFlow.Lib.Misc.isCov_mul cA cA
  have hNi : (A θ).mul (A θ) = (Nk θ Q).inv := YMFlow.Lib.Misc.rinv_unique (YMFlow.Lib.Misc.isCov_kbt cN)
    (YMFlow.Lib.Misc.isCov_kbt cAA) (YMFlow.Lib.Misc.isCov_kbt cNi) (h1 θ hθ) n1
  have hN : (A θ).inv.mul (A θ).inv = Nk θ Q := by
    have r : ∀ {R : Type} [Ring R] (x y z : R), y * x = 1 → x * x * z = 1 → y * y = z := by
      intro R _ x y z h h'
      calc y * y = y * y * (x * x * z) := by rw [h', mul_one]
        _ = y * (y * x) * x * z := by simp only [mul_assoc]
        _ = z := by rw [h, mul_one, h, one_mul]
    exact congrArg Subtype.val (r (R := CR a) ⟨_, cA⟩ ⟨_, cAi⟩ ⟨_, cN⟩ (Subtype.ext e2) (Subtype.ext (h1 θ hθ)))
  exact ⟨cA, cAi, cA', e1, e2, hs θ hθ, sAi, sA', hN, hNi, by rw [hN]; exact hd⟩

/-- `A⁻¹(A𝒢A + A⁻¹EA⁻¹ + r)A⁻¹ = 𝒢 + NEN + rN`. -/
theorem PA.form1 {Q A A' Ai G E : TKernel ι ι} {θ r : ℝ} (p : PA a Q θ A A' Ai) (cG : IsCov a a G) (cE : IsCov a a E) :
    (Ai.mul (A.mul (G.mul A) + (Ai.mul E).mul Ai + r • TKernel.one)).mul Ai =
      G + ((Nk θ Q).mul E).mul (Nk θ Q) + r • Nk θ Q := by
  have re : ∀ {x : TKernel ι ι}, IsCov a a x → (r • TKernel.one : TKernel ι ι).mul x = r • x ∧
      x.mul (r • TKernel.one) = r • x := fun {x} hx => by
    have k := YMFlow.Lib.Misc.isCov_kbt hx
    have k1 := YMFlow.Lib.Misc.isCov_kbt (YMFlow.Lib.Misc.isCov_one (ι := ι) (adE := a))
    rw [YMFlow.Lib.Misc.rsmul_mul r k1 k, YMFlow.Lib.Misc.rone_mul k, YMFlow.Lib.Misc.rmul_smul r k k1,
      YMFlow.Lib.Misc.rmul_one k]
    exact ⟨rfl, rfl⟩
  have ri : ∀ {R : Type} [Ring R] (x y g f e : R), x * y = 1 → y * x = 1 → y * e = e * y →
      y * (x * (g * x) + y * f * y + e) * y = g + y * y * f * (y * y) + e * (y * y) := by
    intro R _ x y g f e h h' he
    have c1 : y * (x * (g * x)) * y = g := by
      calc _ = (y * x) * g * (x * y) := by simp only [mul_assoc]
        _ = g := by rw [h, h', one_mul, mul_one]
    rw [mul_add, mul_add, add_mul, add_mul, c1, he]; simp only [mul_assoc]
  have cr := YMFlow.Lib.Misc.isCov_smul r (YMFlow.Lib.Misc.isCov_one (ι := ι) (adE := a))
  have h := congrArg Subtype.val (ri (R := CR a) ⟨A, p.cA⟩ ⟨Ai, p.cAi⟩ ⟨G, cG⟩ ⟨E, cE⟩ ⟨_, cr⟩ (Subtype.ext p.h1)
    (Subtype.ext p.h2) (Subtype.ext ((re p.cAi).2.trans (re p.cAi).1.symm)))
  have h' : (Ai.mul (A.mul (G.mul A) + (Ai.mul E).mul Ai + r • TKernel.one)).mul Ai =
      G + ((Ai.mul Ai).mul E).mul (Ai.mul Ai) + (r • TKernel.one : TKernel ι ι).mul (Ai.mul Ai) := h
  rw [h', (re (YMFlow.Lib.Misc.isCov_mul p.cAi p.cAi)).1, p.hN]

/-- `B⁻¹(BSB + r)B⁻¹ = S + rN`. -/
theorem PA.form2 {Q A A' Ai S : TKernel ι ι} {θ r : ℝ} (p : PA a Q θ A A' Ai) (cS : IsCov a a S) :
    (Ai.mul ((A.mul S).mul A + r • TKernel.one)).mul Ai = S + r • Nk θ Q := by
  have c0 : IsCov a a (0 : TKernel ι ι) := (CR a).zero_mem
  have h := p.form1 (r := r) cS c0
  have k := fun {x : TKernel ι ι} (hx : IsCov a a x) => YMFlow.Lib.Misc.isCov_kbt hx
  have z1 : ∀ {x : TKernel ι ι}, IsCov a a x → x.mul 0 = 0 ∧ (0 : TKernel ι ι).mul x = 0 := fun {x} hx =>
    ⟨congrArg Subtype.val (mul_zero (⟨x, hx⟩ : CR a)), congrArg Subtype.val (zero_mul (⟨x, hx⟩ : CR a))⟩
  have cN : IsCov a a (Nk θ Q) := by rw [← p.hN]; exact YMFlow.Lib.Misc.isCov_mul p.cAi p.cAi
  rw [(z1 p.cAi).1, (z1 p.cAi).2, (z1 cN).1, (z1 cN).2, add_zero, add_zero] at h
  rwa [← YMFlow.Lib.Misc.rmul_assoc (k p.cA) (k cS) (k p.cA)] at h

/-- The reduction of one trace: `2Tr(𝒪𝒜⁻¹𝒜') = -Tr(𝒢(Q-1))`, `𝒢 = 𝒜𝒪𝒜` the inverse of `𝒜⁻¹B𝒜⁻¹`. -/
theorem PA.red (ha : a.transpose = -a) {Q A A' Ai B : TKernel ι ι} {θ : ℝ} (p : PA a Q θ A A' Ai) (cQ : IsCov a a Q)
    (hB : IsPosCov a B) : IsCov a a ((A.mul B.inv).mul A) ∧
      ((Ai.mul B).mul Ai).mul ((A.mul B.inv).mul A) = TKernel.one ∧
      2 * (B.inv.mul (Ai.mul A')).Tr 2 = -(((A.mul B.inv).mul A).mul (Q - TKernel.one)).Tr 2 := by
  obtain ⟨cB, cO, o1, -, sO⟩ := pos_inv ha hB
  exact kernel_red ha p.cA p.cAi p.cA' (YMFlow.Lib.Misc.isCov_sub cQ YMFlow.Lib.Misc.isCov_one) cB cO p.h1 p.h2 p.sA
    p.sAi p.sA' o1 sO p.hd

end CR

end YMFlow.M2.Proofs.BlockSymbols
