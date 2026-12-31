module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Tactic.NormNum.Prime
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.M3.Table.Cert
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor09

/-!
# YMFlow.Lib.Laplace.Laplace03

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.TablePoint.Zp`
- `YMFlow.M3.Proofs.Spin.KDterm`
- `YMFlow.M3.Proofs.Spin.KD`
- `YMFlow.M3.Proofs.Spin.TK`
- `YMFlow.M3.Proofs.Spin.Frame`
- `YMFlow.M3.Proofs.Spin.Kappa`
- `YMFlow.M3.Proofs.Spin.Sym0`
- `YMFlow.M3.Proofs.Spin.Ord0`
- `YMFlow.M3.Proofs.Spin.Ord1a`
- `YMFlow.M3.Proofs.Spin.Ord1b`
- `YMFlow.M3.Proofs.Spin.Sym`
- `YMFlow.M3.Proofs.Scaling.LogD`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open YMFlow Filter Topology
variable {N : ℕ}

/-- `κ = (4π²)⁻¹`. -/
def kap : ℝ := 1 / (4 * Real.pi ^ 2)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow
variable {N : ℕ}
variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative of a composition. -/
theorem fderiv_fderiv_comp {G : E → ℝ} {Z : P → E} {x : P} (hG : ContDiffAt ℝ 2 G (Z x))
    (hZ : ContDiffAt ℝ 2 Z x) (u v : P) :
    fderiv ℝ (fderiv ℝ (G ∘ Z)) x u v =
      fderiv ℝ (fderiv ℝ G) (Z x) (fderiv ℝ Z x u) (fderiv ℝ Z x v) +
        fderiv ℝ G (Z x) (fderiv ℝ (fderiv ℝ Z) x u v) := by
  have hG1 : ∀ᶠ y in 𝓝 (Z x), DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hZ1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y :=
    (hZ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hZc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (Z y) := hZ.continuousAt.eventually hG1
  have hEq : fderiv ℝ (G ∘ Z) =ᶠ[𝓝 x] fun y => (fderiv ℝ G (Z y)).comp (fderiv ℝ Z y) :=
    (hZc.and hZ1).mono fun y hy => fderiv_comp y hy.1 hy.2
  rw [hEq.fderiv_eq]
  have hc : HasFDerivAt (fun y => fderiv ℝ G (Z y)) ((fderiv ℝ (fderiv ℝ G) (Z x)).comp (fderiv ℝ Z x)) x :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hZ.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (fun y => fderiv ℝ Z y) (fderiv ℝ (fderiv ℝ Z) x) x :=
    ((hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(hc.clm_comp hd).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

/-- A function which does not change along `v` has derivative `0` along `v`. -/
theorem fderiv_dir_zero {Φ : P → F} {v : P} (h : ∀ x (s : ℝ), Φ (x + s • v) = Φ x) (x : P) :
    fderiv ℝ Φ x v = 0 := by
  by_cases hd : DifferentiableAt ℝ Φ x
  · have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 : (fun s : ℝ => Φ (x + s • v)) = fun _ => Φ x := funext fun s => h x s
    have h3 : HasDerivAt (Φ ∘ fun s : ℝ => x + s • v) 0 0 := by
      rw [show (Φ ∘ fun s : ℝ => x + s • v) = fun _ => Φ x from h2]
      exact hasDerivAt_const _ _
    exact h1.unique h3
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- If the derivative along `v` vanishes everywhere, so does the second derivative `D²Φ[u, v]`. -/
theorem fderiv_fderiv_dir_zero {Φ : P → F} {v : P} (h : ∀ x, fderiv ℝ Φ x v = 0) (y u : P) :
    fderiv ℝ (fderiv ℝ Φ) y u v = 0 := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ Φ) y
  · have h1 := fderiv_clm_apply hd (differentiableAt_const v)
    have h2 : (fun y => fderiv ℝ Φ y v) = fun _ => 0 := funext h
    rw [h2] at h1
    have h3 := DFunLike.congr_fun h1 u
    simp at h3
    simpa [eq_comm] using h3
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

theorem fderiv_10 {z : ℝ × ℝ → F} (hz : DifferentiableAt ℝ z 0) :
    fderiv ℝ z 0 (1, 0) = deriv (fun σ : ℝ => z (σ, 0)) 0 := by
  have hl : HasDerivAt (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact (hz.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rfl)).deriv.symm

theorem fderiv_01 {z : ℝ × ℝ → F} (hz : DifferentiableAt ℝ z 0) :
    fderiv ℝ z 0 (0, 1) = deriv (fun s : ℝ => z (0, s)) 0 := by
  have hl : HasDerivAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  exact (hz.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rfl)).deriv.symm

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- The linear part `(σ,s) ↦ (-s a, σ w)`. -/
def lin3 (a w : Lie N) : ℝ × ℝ →L[ℝ] Lie N × Lie N :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-a)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w)

theorem lin3_apply (a w : Lie N) (x : ℝ × ℝ) : lin3 a w x = ((-x.2) • a, x.1 • w) := by
  simp [lin3, neg_smul, smul_neg]

theorem tendsto_smul_zero (w : Lie N) : Tendsto (fun σ : ℝ => σ • w) (𝓝 0) (𝓝 0) := by
  exact (continuous_id.smul continuous_const : Continuous fun σ : ℝ => σ • w).tendsto' 0 0 (by simp)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `(𝒟_Vφ)_f = Ad(V_f)φ(y_f) - φ(x_f)`. -/
def Dphi (V : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) : Field ℤ (Lie N) := fun f => adSU (V f) (φ f.tgt) - φ f.1

theorem magField_smul (X : Lie N) (r t : ℝ) : magField (r • X) t = magField X (r * t) := by
  funext f
  simp only [magField]
  split_ifs
  · rw [smul_smul]
    congr 2
    ring
  · rfl

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `e₀ = (0,i)`. -/
def eO (i : Dir) : Link ℤ := ((0 : Pt ℤ), i)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem translate_one (u : Pt ℤ) : translate u (1 : Field ℤ (SU N)) = 1 := rfl

theorem wnorm_row_le {F : Form N 2} {ν r : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hF : Form.wnorm ν F ≤ ENNReal.ofReal r) (e : Link ℤ) :
    Summable (fun e' => ‖F ![e, e']‖) ∧ ∑' e', ‖F ![e, e']‖ ≤ r := by
  let g : Link ℤ → NNReal := fun e' => ‖F ![e, e']‖₊
  let ι : Link ℤ → {es : Fin 2 → Link ℤ // es 0 = e} := fun e' => ⟨![e, e'], rfl⟩
  have hι : Function.Injective ι := fun a b h => by
    have := congrArg (fun x => x.1 1) h
    simpa [ι] using this
  have h1 : ∑' e', (g e' : ENNReal) ≤ ENNReal.ofReal r := by
    refine le_trans ?_ hF
    refine le_trans ?_ (le_iSup_of_le e (le_iSup_of_le (0 : Fin 2) le_rfl))
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hι _)
    refine ENNReal.tsum_le_tsum fun e' => ?_
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp (ν * tupleDiam (ι e').1)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _)))
    calc (g e' : ENNReal) = 1 * (‖F (ι e').1‖₊ : ENNReal) := (one_mul _).symm
      _ ≤ _ := by gcongr
  have hfin : ∑' e', (g e' : ENNReal) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 hfin
  refine ⟨NNReal.summable_coe.2 hs, ?_⟩
  rw [← ENNReal.coe_tsum hs] at h1
  have h2 := ENNReal.toReal_le_of_le_ofReal hr h1
  rw [ENNReal.coe_toReal, NNReal.coe_tsum] at h2
  exact h2

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem kernel_eq (Fd : M2.PertFlow K q) [Nonempty (LieIdx N)] (m : ℕ) :
    (Fd.W m 0).kernel = Kseq K.params m := by
  funext e e'
  unfold LocalTerms.kernel scalarPart
  have h0 : (Module.finrank ℝ (Lie N) : ℝ) ≠ 0 := by
    have : 0 < Module.finrank ℝ (Lie N) := Fin.pos_iff_nonempty.2 (inferInstanceAs (Nonempty (LieIdx N)))
    exact_mod_cast this.ne'
  have h1 : ∀ a, (Fd.W m 0).hessian e e' (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a) =
      Kseq K.params m e e' := by
    intro a
    rw [(Fd.isFlow.2.2.2.1 m).1, real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ (Lie N)).orthonormal.1 a]
    ring
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `e^{ik·z}` as in `LocalTerms.symbol`. -/
def Ez (k : Dir → ℝ) (z : Pt ℤ) : ℂ := Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))

theorem Ez_eq (k : Dir → ℝ) (z : Pt ℤ) :
    Ez k z = Complex.exp (Complex.I * ((∑ a, k a * (z a : ℝ) : ℝ) : ℂ)) := by
  unfold Ez
  push_cast
  rfl

theorem norm_Ez (k : Dir → ℝ) (z : Pt ℤ) : ‖Ez k z‖ = 1 := by
  rw [Ez_eq, Complex.norm_exp_I_mul_ofReal]

theorem norm_ofReal_mul_Ez (x : ℝ) (k : Dir → ℝ) (z : Pt ℤ) : ‖(x : ℂ) * Ez k z‖ = |x| := by
  rw [norm_mul, norm_Ez, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem summable_mul_Ez {f : Pt ℤ → ℝ} (hf : Summable f) (k : Dir → ℝ) :
    Summable fun z => (f z : ℂ) * Ez k z :=
  Summable.of_norm_bounded hf.abs fun z => by rw [norm_ofReal_mul_Ez]

theorem norm_tsum_sub_le {f g : Pt ℤ → ℝ} (hf : Summable f) (hg : Summable g) (k : Dir → ℝ) :
    ‖(∑' z, (f z : ℂ) * Ez k z) - ∑' z, (g z : ℂ) * Ez k z‖ ≤ ∑' z, |f z - g z| := by
  rw [← (summable_mul_Ez hf k).tsum_sub (summable_mul_Ez hg k)]
  have h : ∀ z, (f z : ℂ) * Ez k z - (g z : ℂ) * Ez k z = ((f z - g z : ℝ) : ℂ) * Ez k z := fun z => by
    push_cast; ring
  simp only [h]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · exact (summable_mul_Ez (hf.sub hg) k).norm
  · simp only [norm_ofReal_mul_Ez]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem inj_link (i' : Dir) : Function.Injective fun z : Pt ℤ => ((z, i') : Link ℤ) :=
  fun _ _ h => (Prod.mk.inj h).1

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `e^{-i(k_i - k_{i'})/2}`. -/
def phs (k : Dir → ℝ) (i i' : Dir) : ℂ := Complex.exp (-(Complex.I * (((k i - k i') / 2 : ℝ) : ℂ)))

theorem star_hvec (k : Dir → ℝ) (i : Dir) :
    star (hvec k i) = Complex.exp (-(Complex.I * (k i : ℂ))) - 1 := by
  rw [hvec, star_sub, star_one, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]

theorem normSq_hvec (k : Dir → ℝ) (i : Dir) : Complex.normSq (hvec k i) = 2 - 2 * Real.cos (k i) := by
  rw [hvec, Complex.normSq_apply, mul_comm Complex.I]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq (k i)]

theorem abs_hsq_sub_esq {k : Dir → ℝ} (hk : ‖k‖ ≤ 1) : |hsq k - esq k| ≤ ‖k‖ ^ 3 := by
  have hb : ∀ a, |(2 - 2 * Real.cos (k a)) - k a ^ 2| ≤ ‖k‖ ^ 4 * (5 / 48) := by
    intro a
    have ha : |k a| ≤ ‖k‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm k a
    have h1 := Real.cos_bound (ha.trans hk)
    have h2 : |k a| ^ 4 ≤ ‖k‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ha 4
    have e : (2 - 2 * Real.cos (k a)) - k a ^ 2 = -2 * (Real.cos (k a) - (1 - k a ^ 2 / 2)) := by ring
    rw [e, abs_mul, abs_neg, abs_two]
    nlinarith
  unfold hsq esq
  simp only [normSq_hvec]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hb a).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 := norm_nonneg k
  have h3 : ‖k‖ ^ 4 ≤ ‖k‖ ^ 3 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hk
  have h4 : 0 ≤ ‖k‖ ^ 4 := by positivity
  push_cast
  nlinarith

/-- `r(e',x) = (x₁ - m'₁)m'₀`. -/
def rx (f : Link ℤ) (x : Pt ℤ) : ℝ := ((x 1 : ℝ) - midpt f 1) * midpt f 0

theorem mul_diag {M : LieEnd N} {α : LieIdx N} (h : ∀ γ, γ ≠ α → M α γ = 0) (A : LieEnd N) (β : LieIdx N) :
    (M * A) α β = M α α * A α β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single α (fun γ _ hγ => by rw [h γ hγ, zero_mul])
    (fun h' => absurd (Finset.mem_univ α) h')]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem sum_single_mul (a b : Dir) :
    ∑ k, (Pi.single a (1 : ℝ) : Dir → ℝ) k * (Pi.single b (1 : ℝ) : Dir → ℝ) k = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Ne.symm h]

/-- **Sums of the weights `κ(A - d_p)(B - d_r) + λ(C - d_s)`.** -/
theorem hasSum_form {ι : Type*} (c : ι → ℝ) (d : ι → Dir → ℝ) (Q : Dir → Dir → ℝ) (h0 : HasSum c 0)
    (h1 : ∀ a, HasSum (fun e => c e * d e a) 0) (h2 : ∀ a b, HasSum (fun e => c e * d e a * d e b) (Q a b))
    (κ A B l C : ℝ) (p r s : Dir) (ω : ι → ℝ)
    (hω : ∀ e, ω e = c e * (κ * ((A - d e p) * (B - d e r)) + l * (C - d e s))) :
    HasSum ω (κ * Q p r) := by
  have := ((((h0.mul_left (κ * A * B + l * C)).sub ((h1 r).mul_left (κ * A))).sub
    ((h1 p).mul_left (κ * B))).add ((h2 p r).mul_left κ)).sub ((h1 s).mul_left l)
  have e1 : ω = fun e => (κ * A * B + l * C) * c e - κ * A * (c e * d e r) - κ * B * (c e * d e p) +
      κ * (c e * d e p * d e r) - l * (c e * d e s) := funext fun e => by rw [hω]; ring
  rw [e1, show κ * Q p r = (κ * A * B + l * C) * 0 - κ * A * 0 - κ * B * 0 + κ * Q p r - l * 0 by ring]
  exact this

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem shL_eO (e : Link ℤ) : YMFlow.Lib.Misc.tl e.1 (eO e.2) = e := by simp [YMFlow.Lib.Misc.tl, eO]

/-- The translation `e' ↦ e' + u`. -/
def shEquiv (u : Pt ℤ) : Link ℤ ≃ Link ℤ where
  toFun := YMFlow.Lib.Misc.tl u
  invFun := YMFlow.Lib.Misc.tl (-u)
  left_inv f := by simp [YMFlow.Lib.Misc.tl]
  right_inv f := by simp [YMFlow.Lib.Misc.tl]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem eq_zero_of_exp {x A c' : ℝ} (hc : 0 < c') (h : ∀ m : ℕ, |x| ≤ A * Real.exp (-(c' * m))) : x = 0 :=
  abs_nonpos_iff.1 (ge_of_tendsto ((YMFlow.Lib.Misc.tendsto_rate _ _ hc)) (Filter.Eventually.of_forall h))

theorem le_of_exp {x y A c' : ℝ} (hc : 0 < c') (h : ∀ m : ℕ, x ≤ y + A * Real.exp (-(c' * m))) : x ≤ y := by
  have ht := (YMFlow.Lib.Misc.tendsto_rate A _ hc).const_add y
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Filter.Eventually.of_forall h)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem wv_mul_eq (j : Dir) (f : Link ℤ) (x y z : ℝ) (h : f.2 = j → y = z) : YMFlow.Lib.OneStep.wv j f * x * y = YMFlow.Lib.OneStep.wv j f * x * z := by
  by_cases hf : f.2 = j
  · rw [h hf]
  · simp [YMFlow.Lib.OneStep.wv, hf]

theorem norm_pow_le_enorm4 (k : Dir → ℝ) (n : ℕ) : ‖k‖ ^ n ≤ enorm4 k ^ n :=
  pow_le_pow_left₀ (norm_nonneg _) (YMFlow.Lib.Poly.norm_le_enorm4 k) n

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Matrix Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem norm_logCoeff_le (m : ℕ) : ‖YMFlow.Lib.SUChart.logCoeff m‖ ≤ 1 := by
  unfold YMFlow.Lib.SUChart.logCoeff
  split_ifs with h
  · simp
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    exact (div_le_one (by linarith)).2 this

set_option backward.isDefEq.respectTransparency false in
theorem radius_logPS_pos : 0 < (YMFlow.Lib.SUChart.logPS N).radius := by
  have h : ((2⁻¹ : NNReal) : ENNReal) ≤ (YMFlow.Lib.SUChart.logPS N).radius := by
    refine (YMFlow.Lib.SUChart.logPS N).le_radius_of_bound 1 fun m => ?_
    have h1 : ‖YMFlow.Lib.SUChart.logPS N m‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have : YMFlow.Lib.SUChart.logPS N 0 = 0 :=
          FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero _ (by simp [YMFlow.Lib.SUChart.logCoeff])
        rw [this, norm_zero]
        exact zero_le_one
      · exact (FormalMultilinearSeries.ofScalars_norm_le _ YMFlow.Lib.SUChart.logCoeff m hm).trans (norm_logCoeff_le m)
    have h2 : ((2⁻¹ : NNReal) : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc ‖YMFlow.Lib.SUChart.logPS N m‖ * ((2⁻¹ : NNReal) : ℝ) ^ m ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  exact lt_of_lt_of_le (by simp) h

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- `z(σ,s) = Γ(Γ(-s a, σ w), s b)`. -/
def z3 (a w b : Lie N) (x : ℝ × ℝ) : Lie N := YMFlow.Lib.SUChart.Gam (YMFlow.Lib.SUChart.Gam ((-x.2) • a, x.1 • w), x.2 • b)

theorem z3_eq (a w b : Lie N) (x : ℝ × ℝ) : z3 a w b x = YMFlow.Lib.SUChart.Gam (YMFlow.Lib.SUChart.Gam (lin3 a w x), x.2 • b) := by
  rw [lin3_apply]; rfl

/-- `z_f(σ,s)` on the links of `T`. -/
def ZT (T : Finset (Link ℤ)) (a w b : Field ℤ (Lie N)) (x : ℝ × ℝ) : T → Lie N :=
  fun f => z3 (a f) (w f) (b f) x

/-- The mixed derivative `M = ∂_σ∂_s z(0)`. -/
def mixM (a w b : Lie N) : Lie N := fderiv ℝ (fderiv ℝ (z3 a w b)) 0 (1, 0) (0, 1)

theorem contDiffAt_Gam_lin3 (a w : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => YMFlow.Lib.SUChart.Gam (lin3 a w x)) 0 := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.Gam (N := N)) (lin3 a w 0) := by
    rw [map_zero]; exact YMFlow.Lib.SUChart.contDiffAt_Gam
  exact h.comp 0 (lin3 a w).contDiff.contDiffAt

theorem z3_zero (a w b : Lie N) : z3 a w b 0 = 0 := by
  simp only [z3, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_smul]
  have h : YMFlow.Lib.SUChart.Gam ((0 : Lie N), (0 : Lie N)) = 0 := YMFlow.Lib.SUChart.Gam_zero
  rw [h, h]

theorem contDiffAt_z3 (a w b : Lie N) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (z3 a w b) 0 := by
  have hi := contDiffAt_Gam_lin3 a w
  have hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × ℝ => (YMFlow.Lib.SUChart.Gam (lin3 a w x), x.2 • b)) 0 :=
    hi.prodMk (contDiffAt_snd.smul contDiffAt_const)
  have h0 : ((YMFlow.Lib.SUChart.Gam (lin3 a w 0), (0 : ℝ × ℝ).2 • b) : Lie N × Lie N) = 0 := by
    rw [map_zero, YMFlow.Lib.SUChart.Gam_zero]; simp
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.Gam (N := N)) (YMFlow.Lib.SUChart.Gam (lin3 a w 0), (0 : ℝ × ℝ).2 • b) := by
    rw [h0]; exact YMFlow.Lib.SUChart.contDiffAt_Gam
  have := hg.comp (0 : ℝ × ℝ) hp
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact z3_eq a w b x

theorem contDiffAt_ZT (T : Finset (Link ℤ)) (a w b : Field ℤ (Lie N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ZT T a w b) 0 :=
  contDiffAt_pi.2 fun _ => contDiffAt_z3 _ _ _

theorem ZT_zero (T : Finset (Link ℤ)) (a w b : Field ℤ (Lie N)) : ZT T a w b 0 = 0 :=
  funext fun _ => z3_zero _ _ _

theorem fderiv_ZT (T : Finset (Link ℤ)) (a w b : Field ℤ (Lie N)) (u : ℝ × ℝ) :
    fderiv ℝ (ZT T a w b) 0 u = fun f : T => fderiv ℝ (z3 (a f) (w f) (b f)) 0 u := by
  have hd := (contDiffAt_ZT T a w b).differentiableAt (by simp)
  funext f
  have h := (hasFDerivAt_pi'.1 hd.hasFDerivAt f).fderiv
  have h' : fderiv ℝ (z3 (a f) (w f) (b f)) 0 u = ((ContinuousLinearMap.proj f).comp (fderiv ℝ (ZT T a w b) 0)) u :=
    congrArg (fun L => L u) h
  rw [h']
  rfl

theorem expSU_z3 (a w b : Lie N) : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
    expSU (z3 a w b x) = expSU ((-x.2) • a) * expSU (x.1 • w) * expSU (x.2 • b) := by
  have hi : Tendsto (fun x : ℝ × ℝ => lin3 a w x) (𝓝 0) (𝓝 0) := by
    have := (lin3 a w).continuous.tendsto 0; rwa [map_zero] at this
  have hc : ContinuousAt (fun x : ℝ × ℝ => (YMFlow.Lib.SUChart.Gam (lin3 a w x), x.2 • b)) 0 :=
    (contDiffAt_Gam_lin3 a w).continuousAt.prodMk (continuousAt_snd.smul continuousAt_const)
  have h0 : ((YMFlow.Lib.SUChart.Gam (lin3 a w 0), (0 : ℝ × ℝ).2 • b) : Lie N × Lie N) = 0 := by
    rw [map_zero, YMFlow.Lib.SUChart.Gam_zero]; simp
  have ho : Tendsto (fun x : ℝ × ℝ => (YMFlow.Lib.SUChart.Gam (lin3 a w x), x.2 • b)) (𝓝 0) (𝓝 0) := by
    have := hc.tendsto; rwa [h0] at this
  filter_upwards [ho.eventually YMFlow.Lib.SUChart.expSU_Gam, hi.eventually YMFlow.Lib.SUChart.expSU_Gam] with x h1 h2
  rw [z3_eq, h1, h2, lin3_apply]

theorem chart_ZT {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hg : GaugeInv h) (V : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) (w : Lie N) :
    (chart h T V ∘ ZT T (fun f => φ f.1) (atLink e w) (fun f => adSU (V f) (φ f.tgt))) =ᶠ[𝓝 0]
      fun x => h (expMul (x.1 • atLink e w) V) := by
  have hall : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ f : T,
      expSU (z3 (φ f.1.1) (atLink e w f) (adSU (V f) (φ f.1.tgt)) x) =
        expSU ((-x.2) • φ f.1.1) * expSU (x.1 • atLink e w f) * expSU (x.2 • adSU (V f) (φ f.1.tgt)) :=
    Filter.eventually_all.2 fun f => expSU_z3 _ _ _
  filter_upwards [hall] with x hx
  simp only [Function.comp_apply, chart]
  rw [← hg (fun y => expSU ((-x.2) • φ y)) (expMul (x.1 • atLink e w) V)]
  apply hdep
  intro f hf
  have hf' : f ∈ T := hf
  simp only [expMul, extendZero, hf', dite_true, gaugeAct, ZT, Pi.smul_apply]
  rw [hx ⟨f, hf'⟩, ← YMFlow.Lib.SUChart.adSU_smul]
  have h1 : (expSU ((-x.2) • φ f.tgt))⁻¹ = expSU (x.2 • φ f.tgt) := by rw [YMFlow.Lib.SUChart.expSU_inv, neg_neg]
  rw [h1, mul_assoc (expSU ((-x.2) • φ f.1) * expSU (x.1 • atLink e w f)), ← YMFlow.Lib.SUChart.mul_expSU]
  simp only [mul_assoc]

theorem fderiv_Gam_inl (a : Lie N) : fderiv ℝ (YMFlow.Lib.SUChart.Gam (N := N)) 0 (a, 0) = a := by
  have hd : DifferentiableAt ℝ (YMFlow.Lib.SUChart.Gam (N := N)) 0 := YMFlow.Lib.SUChart.contDiffAt_Gam.differentiableAt (by simp)
  have hl : HasFDerivAt (fun c : Lie N => ((c, 0) : Lie N × Lie N)) (ContinuousLinearMap.inl ℝ _ _) 0 :=
    (ContinuousLinearMap.inl ℝ (Lie N) (Lie N)).hasFDerivAt
  have h1 : HasFDerivAt (YMFlow.Lib.SUChart.Gam (N := N) ∘ fun c : Lie N => ((c, 0) : Lie N × Lie N))
      ((fderiv ℝ YMFlow.Lib.SUChart.Gam 0).comp (ContinuousLinearMap.inl ℝ (Lie N) (Lie N))) 0 := HasFDerivAt.comp (0 : Lie N) hd.hasFDerivAt hl
  have h2 : (YMFlow.Lib.SUChart.Gam (N := N) ∘ fun c : Lie N => ((c, 0) : Lie N × Lie N)) =ᶠ[𝓝 0] id :=
    YMFlow.Lib.SUChart.Gam_left.mono fun c hc => hc
  have h3 := (h2.hasFDerivAt_iff).2 (hasFDerivAt_id (𝕜 := ℝ) (0 : Lie N))
  have h4 := congrArg (fun L => L a) (h1.unique h3)
  simpa using h4

theorem fderiv_Gam_inr (b : Lie N) : fderiv ℝ (YMFlow.Lib.SUChart.Gam (N := N)) 0 (0, b) = b := by
  have hd : DifferentiableAt ℝ (YMFlow.Lib.SUChart.Gam (N := N)) 0 := YMFlow.Lib.SUChart.contDiffAt_Gam.differentiableAt (by simp)
  have hl : HasFDerivAt (fun c : Lie N => ((0, c) : Lie N × Lie N)) (ContinuousLinearMap.inr ℝ _ _) 0 :=
    (ContinuousLinearMap.inr ℝ (Lie N) (Lie N)).hasFDerivAt
  have h1 : HasFDerivAt (YMFlow.Lib.SUChart.Gam (N := N) ∘ fun c : Lie N => ((0, c) : Lie N × Lie N))
      ((fderiv ℝ YMFlow.Lib.SUChart.Gam 0).comp (ContinuousLinearMap.inr ℝ (Lie N) (Lie N))) 0 := HasFDerivAt.comp (0 : Lie N) hd.hasFDerivAt hl
  have h2 : (YMFlow.Lib.SUChart.Gam (N := N) ∘ fun c : Lie N => ((0, c) : Lie N × Lie N)) =ᶠ[𝓝 0] id :=
    YMFlow.Lib.SUChart.Gam_right.mono fun c hc => hc
  have h3 := (h2.hasFDerivAt_iff).2 (hasFDerivAt_id (𝕜 := ℝ) (0 : Lie N))
  have h4 := congrArg (fun L => L b) (h1.unique h3)
  simpa using h4

theorem fderiv_Gam (a b : Lie N) : fderiv ℝ (YMFlow.Lib.SUChart.Gam (N := N)) 0 (a, b) = a + b := by
  have : ((a, b) : Lie N × Lie N) = (a, 0) + (0, b) := by simp
  rw [this, map_add, fderiv_Gam_inl, fderiv_Gam_inr]

theorem fderiv_z3_10 (a w b : Lie N) : fderiv ℝ (z3 a w b) 0 (1, 0) = w := by
  rw [fderiv_10 ((contDiffAt_z3 a w b).differentiableAt (by simp))]
  have h : (fun σ : ℝ => z3 a w b (σ, 0)) =ᶠ[𝓝 0] fun σ => σ • w := by
    have h1 := (tendsto_smul_zero w).eventually (YMFlow.Lib.SUChart.Gam_right (N := N))
    have h2 := (tendsto_smul_zero w).eventually (YMFlow.Lib.SUChart.Gam_left (N := N))
    filter_upwards [h1, h2] with σ hσ1 hσ2
    simp only [z3, neg_zero, zero_smul]
    rw [hσ1, hσ2]
  rw [h.deriv_eq]
  have := ((hasDerivAt_id (0 : ℝ)).smul_const w).deriv
  simpa using this

theorem fderiv_z3_01 (a w b : Lie N) : fderiv ℝ (z3 a w b) 0 (0, 1) = b - a := by
  rw [fderiv_01 ((contDiffAt_z3 a w b).differentiableAt (by simp))]
  have h : (fun s : ℝ => z3 a w b (0, s)) =ᶠ[𝓝 0] fun s => YMFlow.Lib.SUChart.Gam ((-s) • a, s • b) := by
    have ht : Tendsto (fun s : ℝ => (-s) • a) (𝓝 0) (𝓝 0) := by
      exact (continuous_neg.smul continuous_const : Continuous fun s : ℝ => (-s) • a).tendsto' 0 0 (by simp)
    filter_upwards [ht.eventually (YMFlow.Lib.SUChart.Gam_left (N := N))] with s hs
    simp only [z3, zero_smul]
    rw [hs]
  rw [h.deriv_eq]
  have hl : HasDerivAt (fun s : ℝ => (((-s) • a, s • b) : Lie N × Lie N)) (-a, b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (-s) • a) (-a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const a)
    have h2 : HasDerivAt (fun s : ℝ => s • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b)
    exact h1.prodMk h2
  have hd : DifferentiableAt ℝ (YMFlow.Lib.SUChart.Gam (N := N)) 0 := YMFlow.Lib.SUChart.contDiffAt_Gam.differentiableAt (by simp)
  have h3 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp; rfl)
  rw [show (fun s : ℝ => YMFlow.Lib.SUChart.Gam ((-s) • a, s • b)) = (YMFlow.Lib.SUChart.Gam ∘ fun s : ℝ => (((-s) • a, s • b) : Lie N × Lie N))
    from rfl, h3.deriv, fderiv_Gam]
  abel

theorem fderiv_fderiv_z3_zero (a b : Lie N) :
    fderiv ℝ (fderiv ℝ (z3 a 0 b)) 0 (1, 0) (0, 1) = 0 := by
  have h1 : ∀ x, fderiv ℝ (z3 a 0 b) x (1, 0) = 0 :=
    fderiv_dir_zero (fun x s => by simp [z3])
  have h2 := fderiv_fderiv_dir_zero h1 0 (0, 1)
  have hs := (contDiffAt_z3 a 0 b).isSymmSndFDerivAt (by simp; exact_mod_cast YMFlow.Lib.Taylor.le_smooth 2) (1, 0) (0, 1)
  rw [hs, h2]

theorem fderiv_fderiv_ZT (T : Finset (Link ℤ)) (a w b : Field ℤ (Lie N)) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (ZT T a w b)) 0 u v =
      fun f : T => fderiv ℝ (fderiv ℝ (z3 (a f) (w f) (b f))) 0 u v := by
  funext f
  have hZ : ContDiffAt ℝ (2 : ℕ) (ZT T a w b) 0 := (contDiffAt_ZT T a w b).of_le (YMFlow.Lib.Taylor.le_smooth 2)
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => Lie N) f).iteratedFDeriv_comp_left hZ
    (i := 2) le_rfl
  have h' := congrArg (fun M => M ![u, v]) h
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    iteratedFDeriv_two_apply] at h'
  exact h'.symm

end YMFlow.Lib.Laplace
