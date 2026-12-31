module

public import YMFlow.M2.Proofs.Polynomials.S2Calc
public import YMFlow.M2.Proofs.Polynomials.MultiBound
public import YMFlow.Lib.Poly.Poly04
public import YMFlow.Lib.Poly.PA1
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# Polynomials, helper (Step 2): `𝓜_𝓡 f` as a sum of products

For a polynomial `f` (degree `d`, kernels `P`), `𝓜_𝓡 f(Y,B) = Σ_{k=(e₁,e₂,α)} Γ(e₁,e₂) p_k(Y) r_k(Y)` with the
polynomial `p_k = br_{e₁α}(Y,B)` (library `fBracket_poly`) and `r_k = D𝓡(Y)[u_α 1_{e₂}]`. The derivatives of `p_k`
along the links are the polynomials `∂_{e,a}br` (`pderiv`), and the derivatives of `r_k` are derivatives of `𝓡`,
bounded by their largest coefficients in the basis (`coordDerivMax`), with the link `e₂` first.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MvPolynomial
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The index `(e₁, e₂, α)` of the terms of `𝓜_𝓡 f`. -/
abbrev TIdx (Lf : ℕ+) (N : ℕ) : Type := Link (Torus Lf) × Link (Torus Lf) × LieIdx N

/-- The polynomial function `Y ↦ q(Y, B)`. -/
def evq (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (YMFlow.Lib.Poly.Sl Lc Lf N) ℝ)
    (Y : Field (Torus Lf) (Lie N)) : ℝ :=
  eval (YMFlow.Lib.Poly.cW Y B) q

theorem temperate_evq (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (YMFlow.Lib.Poly.Sl Lc Lf N) ℝ) :
    Function.HasTemperateGrowth (evq (Lf := Lf) B q) := by
  have hc : ∀ v : YMFlow.Lib.Poly.Sl Lc Lf N,
      Function.HasTemperateGrowth (fun Y : Field (Torus Lf) (Lie N) => YMFlow.Lib.Poly.cW Y B v) := by
    rintro ⟨e | c, α⟩
    · have : (fun Y : Field (Torus Lf) (Lie N) => YMFlow.Lib.Poly.cW Y B (Sum.inl e, α)) =
          ⇑((innerSL ℝ (lieBasis N α)).comp
            (ContinuousLinearMap.proj e : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)) := by
        funext Y; rfl
      rw [this]
      exact ContinuousLinearMap.hasTemperateGrowth _
    · have : (fun Y : Field (Torus Lf) (Lie N) => YMFlow.Lib.Poly.cW Y B (Sum.inr c, α)) =
          fun _ => inner ℝ (lieBasis N α) (B c) := rfl
      rw [this]
      exact Function.HasTemperateGrowth.const _
  exact YMFlow.Lib.Poly.temperate_eval (E := Field (Torus Lf) (Lie N))
    (fun v Y => YMFlow.Lib.Poly.cW Y B v) hc q

theorem contDiff_evq (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (YMFlow.Lib.Poly.Sl Lc Lf N) ℝ)
    (n : ℕ) : ContDiff ℝ n (evq (Lf := Lf) B q) :=
  (temperate_evq B q).1.of_le (by exact_mod_cast le_top)

theorem fderiv_evq (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (YMFlow.Lib.Poly.Sl Lc Lf N) ℝ)
    (Y : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf)) (a : LieIdx N) :
    fderiv ℝ (evq B q) Y (atLink e (lieBasis N a)) = evq B (pderiv (Sum.inl e, a) q) Y := by
  rw [← YMFlow.Lib.Taylor.inner_coordGrad' (((contDiff_evq B q 1).differentiable (by norm_num)) Y) e]
  have h := YMFlow.Lib.Poly.coordGrad_poly q Y B e
  unfold evq at h ⊢
  rw [h, inner_sum]
  simp only [real_inner_smul_right, (lieBasis N).inner_eq_ite]
  simp

theorem fderiv_fderiv_evq (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (YMFlow.Lib.Poly.Sl Lc Lf N) ℝ)
    (Y : Field (Torus Lf) (Lie N)) (e e' : Link (Torus Lf)) (a c : LieIdx N) :
    fderiv ℝ (fderiv ℝ (evq B q)) Y (atLink e' (lieBasis N c)) (atLink e (lieBasis N a)) =
      evq B (pderiv (Sum.inl e', c) (pderiv (Sum.inl e, a) q)) Y := by
  have h1 := hasFDerivAt_fderiv_apply (contDiff_evq B q 2) Y (atLink e (lieBasis N a))
  have hfun : (fun Y => fderiv ℝ (evq B q) Y (atLink e (lieBasis N a))) = evq B (pderiv (Sum.inl e, a) q) :=
    funext fun Y => fderiv_evq B q Y e a
  rw [hfun] at h1
  have h2 := congrArg (fun T => T (atLink e' (lieBasis N c))) h1.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h2
  rw [← h2, fderiv_evq]

/-- The factor `Γ(e₁, e₂)`. -/
def gT (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (k : TIdx Lf N) : ℝ := Γ k.1 k.2.1

/-- The polynomial factor `br_{e₁α}(Y, B)`. -/
def pK (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) (B : Field (Torus Lc) (Lie N)) (k : TIdx Lf N) :
    Field (Torus Lf) (Lie N) → ℝ :=
  evq B (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2)

/-- The factor `D𝓡(Y)[u_α 1_{e₂}]`. -/
def rK (R : Field (Torus Lf) (Lie N) → ℝ) (k : TIdx Lf N) (Y : Field (Torus Lf) (Lie N)) : ℝ :=
  fderiv ℝ R Y (atLink k.2.1 (lieBasis N k.2.2))

theorem sum_TIdx (f : TIdx Lf N → ℝ) :
    ∑ k, f k = ∑ e₁ : Link (Torus Lf), ∑ e₂ : Link (Torus Lf), ∑ α : LieIdx N, f (e₁, e₂, α) := by
  rw [Fintype.sum_prod_type f]
  exact Finset.sum_congr rfl fun e₁ _ =>
    Fintype.sum_prod_type (fun q : Link (Torus Lf) × LieIdx N => f (e₁, q))

/-- **`𝓜_𝓡 f` as a sum of products.** -/
theorem MG_R_eq {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}
    (hP : P.DegLE d) {R : Field (Torus Lf) (Lie N) → ℝ} (hR : Differentiable ℝ R) (B : Field (Torus Lc) (Lie N)) :
    (fun Y => MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) Y B) =
      fun Y => ∑ k : TIdx Lf N, gT Γ k * (pK Γ J P d B k Y * rK R k Y) := by
  funext Y
  unfold MG
  simp only [YMFlow.Lib.Poly.fBracket_poly Γ hΓ hsym J hP, sum_inner, real_inner_smul_left]
  rw [sum_TIdx]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [YMFlow.Lib.Taylor.inner_coordGrad' (hR Y)]
  simp only [gT, pK, rK, evq]

/-- The size of a derivative of `R` at `Y` at the links `es`. -/
def cdm {j : ℕ} (R : Field (Torus Lf) (Lie N) → ℝ) (Y : Field (Torus Lf) (Lie N)) (es : Fin j → Link (Torus Lf)) :
    ℝ≥0∞ :=
  coordDerivMax (fun Xs => dirDeriv R Y es Xs)

theorem enorm_dirDeriv_le_cdm {j : ℕ} (R : Field (Torus Lf) (Lie N) → ℝ) (Y : Field (Torus Lf) (Lie N))
    (es : Fin j → Link (Torus Lf)) (as : Fin j → LieIdx N) :
    ‖dirDeriv R Y es (fun i => lieBasis N (as i))‖ₑ ≤ cdm R Y es :=
  le_iSup (fun as : Fin j → LieIdx N => (‖dirDeriv R Y es fun i => lieBasis N (as i)‖₊ : ℝ≥0∞)) as

theorem enorm_rK_le {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 1 R) (k : TIdx Lf N)
    (Y : Field (Torus Lf) (Lie N)) : ‖rK R k Y‖ₑ ≤ cdm R Y ![k.2.1] := by
  have h : rK R k Y = dirDeriv R Y ![k.2.1] (fun i => lieBasis N ((fun _ : Fin 1 => k.2.2) i)) := by
    rw [dirDeriv_eq_iteratedFDeriv hR, iteratedFDeriv_one_apply]
    rfl
  rw [h]
  exact enorm_dirDeriv_le_cdm R Y ![k.2.1] (fun _ => k.2.2)

theorem fderiv_rK {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 2 R) (k : TIdx Lf N)
    (Y h : Field (Torus Lf) (Lie N)) :
    fderiv ℝ (rK R k) Y h = fderiv ℝ (fderiv ℝ R) Y h (atLink k.2.1 (lieBasis N k.2.2)) := by
  have h1 := (hasFDerivAt_fderiv_apply hR Y (atLink k.2.1 (lieBasis N k.2.2))).fderiv
  have h2 := congrArg (fun T => T h) h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h2
  exact h2

theorem enorm_fderiv_rK_le {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 2 R) (k : TIdx Lf N)
    (Y : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf)) (a : LieIdx N) :
    ‖fderiv ℝ (rK R k) Y (atLink e (lieBasis N a))‖ₑ ≤ cdm R Y ![k.2.1, e] := by
  rw [fderiv_rK hR]
  have h := dirDeriv_eq_iteratedFDeriv hR Y ![k.2.1, e] ![lieBasis N k.2.2, lieBasis N a]
  rw [← YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm 2 R Y hR.contDiffAt (Equiv.swap 0 1),
    iteratedFDeriv_two_apply] at h
  have h2 := enorm_dirDeriv_le_cdm R Y ![k.2.1, e] ![k.2.2, a]
  have hX : (fun i => lieBasis N (![k.2.2, a] i)) = ![lieBasis N k.2.2, lieBasis N a] := by
    funext i; fin_cases i <;> rfl
  rw [hX, h] at h2
  simpa using h2

theorem fderiv_fderiv_rK {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 3 R) (k : TIdx Lf N)
    (Y h' h : Field (Torus Lf) (Lie N)) :
    fderiv ℝ (fderiv ℝ (rK R k)) Y h' h =
      iteratedFDeriv ℝ 3 R Y ![h', h, atLink k.2.1 (lieBasis N k.2.2)] := by
  set v := atLink k.2.1 (lieBasis N k.2.2)
  have hD : ContDiff ℝ 2 (fderiv ℝ R) := hR.fderiv_right (m := 2) (by norm_num)
  have e1 : rK R k = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ R := by
    funext Y; rfl
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (rK R k) Y ![h', h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2, e1,
    (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left (hD.contDiffAt (x := Y)) le_rfl,
    iteratedFDeriv_succ_apply_right]
  have hi : Fin.init ![h', h, v] = ![h', h] := by
    funext i; fin_cases i <;> rfl
  rw [hi]
  rfl

theorem enorm_fderiv_fderiv_rK_le {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 3 R) (k : TIdx Lf N)
    (Y : Field (Torus Lf) (Lie N)) (e e' : Link (Torus Lf)) (a c : LieIdx N) :
    ‖fderiv ℝ (fderiv ℝ (rK R k)) Y (atLink e' (lieBasis N c)) (atLink e (lieBasis N a))‖ₑ ≤
      cdm R Y ![k.2.1, e, e'] := by
  rw [fderiv_fderiv_rK hR]
  have h := dirDeriv_eq_iteratedFDeriv hR Y ![k.2.1, e, e'] ![lieBasis N k.2.2, lieBasis N a, lieBasis N c]
  rw [← YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm 3 R Y hR.contDiffAt (Equiv.swap 0 2)] at h
  have h2 := enorm_dirDeriv_le_cdm R Y ![k.2.1, e, e'] ![k.2.2, a, c]
  have hX : (fun i => lieBasis N (![k.2.2, a, c] i)) = ![lieBasis N k.2.2, lieBasis N a, lieBasis N c] := by
    funext i; fin_cases i <;> rfl
  rw [hX, h] at h2
  have hp : ((fun i => atLink (![k.2.1, e, e'] i) (![lieBasis N k.2.2, lieBasis N a, lieBasis N c] i)) ∘
      (Equiv.swap (0 : Fin 3) 2)) = ![atLink e' (lieBasis N c), atLink e (lieBasis N a),
        atLink k.2.1 (lieBasis N k.2.2)] := by
    funext i; fin_cases i <;> rfl
  rw [hp] at h2
  exact h2

end YMFlow.M2.Proofs.Polynomials
