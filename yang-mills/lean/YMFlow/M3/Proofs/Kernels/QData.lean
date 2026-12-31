module

public import YMFlow.M3.Proofs.Kernels.MatSy
public import YMFlow.Lib.Laplace.Laplace08

/-!
# l.kernels, helper: the symbols of `𝒫` as matrix symbols

`q̂_n(k)` (the frame symbols of `𝒫 = 𝒦 + 𝒟𝒟*` at order `n`, the `(i,α),(i',β)` entry the Fourier series of the
coefficients at `e₀ = (0,i)`; helper Sp.Frame) is smooth, and near `0`: `q̂₀ - |k|²I ∈ S⁴`, `q̂₁ + 2ΩA ∈ S²`,
`q̂₂ ∈ S⁰` (the global bounds of the x.spin helpers Sp.Sym, Sp.Order1).
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The symbol `q̂_n(k)` of `𝒫` at order `n`. -/
def qh (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (k : Dir → ℝ) : Matrix (Lib.Misc.Ix N) (Lib.Misc.Ix N) ℂ :=
  Matrix.of fun p p' => Lib.Torus.gS (Lib.Laplace.cc W X p'.1 n (Lib.Laplace.eO p.1) p.2 p'.2) (Lib.Misc.dv (Lib.Laplace.eO p.1)) k

/-- `-2ΩA` as a matrix. -/
def Bm (X : Lie N) : Matrix (Lib.Misc.Ix N) (Lib.Misc.Ix N) ℂ :=
  Matrix.of fun p p' => ((-2 * OmegaM p.1 p'.1 * adMat X p.2 p'.2 : ℝ) : ℂ)

lemma rpow_le_of_le_one {k : Dir → ℝ} (hk : k ∈ Om) (hk1 : ‖k‖ ≤ 1) (b q : ℕ) :
    ‖k‖ ^ (b - q) ≤ ‖k‖ ^ ((b : ℝ) - q) := by
  rcases le_or_gt q b with h | h
  · rw [← Real.rpow_natCast, Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h.le, pow_zero]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_of_Om hk) hk1
      (by have : (b : ℝ) < q := by exact_mod_cast h
          linarith)

/-- A smooth function with the global bounds `C_m|k|_2^{b-m}` (natural subtraction) is in `S^b`. -/
lemma isSy_of_global {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Dir → ℝ) → F}
    (hf : ContDiff ℝ ∞ f) (b : ℕ) (C : ℕ → ℝ)
    (h : ∀ m k, ‖iteratedFDeriv ℝ m f k‖ ≤ C m * enorm4 k ^ (b - m)) : IsSy b f := by
  refine ⟨hf.contDiffOn, fun q => ⟨|C q| * 2 ^ b, fun k hk hk1 => ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen q isOpen_Om hk]
  have h1 : enorm4 k ^ (b - q) ≤ 2 ^ b * ‖k‖ ^ (b - q) := by
    calc enorm4 k ^ (b - q) ≤ (2 * ‖k‖) ^ (b - q) :=
          pow_le_pow_left₀ (le_trans (norm_nonneg _) (Lib.Poly.norm_le_enorm4 k)) (Lib.Poly.enorm4_le k) _
      _ = 2 ^ (b - q) * ‖k‖ ^ (b - q) := mul_pow _ _ _
      _ ≤ 2 ^ b * ‖k‖ ^ (b - q) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
  calc ‖iteratedFDeriv ℝ q f k‖ ≤ C q * enorm4 k ^ (b - q) := h q k
    _ ≤ |C q| * enorm4 k ^ (b - q) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (le_trans (norm_nonneg _) (Lib.Poly.norm_le_enorm4 k)) _)
    _ ≤ |C q| * (2 ^ b * ‖k‖ ^ (b - q)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |C q| * (2 ^ b * ‖k‖ ^ ((b : ℝ) - q)) := by
        gcongr
        exact rpow_le_of_le_one hk hk1 b q
    _ = _ := by ring

/-- A continuous linear map is in `S¹`. -/
lemma isSy_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (Dir → ℝ) →L[ℝ] F) :
    IsSy 1 fun k => L k := by
  refine ⟨L.contDiff.contDiffOn, fun q => ⟨‖L‖, fun k hk hk1 => ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen q isOpen_Om hk]
  rcases q with _ | _ | q
  · rw [norm_iteratedFDeriv_zero]
    simpa using L.le_opNorm k
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    simp
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun k => L k) = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

variable {ε : ℝ} {K : Construction N ε} {q : ℕ}

lemma hc_qh (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {n : ℕ} (hn : n ≤ 2) (p p' : Lib.Misc.Ix N) :
    ∀ M : ℕ, Summable fun e' => ‖Lib.Laplace.cc W X p'.1 n (Lib.Laplace.eO p.1) p.2 p'.2 e'‖ * ‖Lib.Misc.dv (Lib.Laplace.eO p.1) e'‖ ^ M :=
  Lib.Laplace.hc_cc W hX p'.1 hn (Lib.Laplace.eO p.1) p.2 p'.2

lemma contDiff_qh_entry (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {n : ℕ} (hn : n ≤ 2) (p p' : Lib.Misc.Ix N) :
    ContDiff ℝ ∞ fun k => qh W X n k p p' :=
  Lib.Torus.contDiff_gS _ _ (hc_qh W hX hn p p')

/-- `q̂₀ - |k|²I ∈ S⁴`. -/
theorem isSy_qh0 (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (p p' : Lib.Misc.Ix N) :
    IsSy 4 fun k => qh (Fd.Winf 0).toLocalTerms X 0 k p p' - (esq k : ℂ) * (1 : Matrix (Lib.Misc.Ix N) (Lib.Misc.Ix N) ℂ) p p' := by
  have e : (fun k => qh (Fd.Winf 0).toLocalTerms X 0 k p p' - (esq k : ℂ) * (1 : Matrix (Lib.Misc.Ix N) (Lib.Misc.Ix N) ℂ) p p') =
      fun k => Lib.Torus.gS (Lib.Laplace.cc (Fd.Winf 0).toLocalTerms X p'.1 0 (Lib.Laplace.eO p.1) p.2 p'.2) (Lib.Misc.dv (Lib.Laplace.eO p.1)) k -
        if p.1 = p'.1 ∧ p.2 = p'.2 then (esq k : ℂ) else 0 := by
    funext k
    rw [qh, Matrix.of_apply, Matrix.one_apply]
    by_cases h : p = p'
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Prod.ext h'.1 h'.2)), mul_zero]
  rw [e]
  have hc : ContDiff ℝ ∞ fun k => Lib.Torus.gS (Lib.Laplace.cc (Fd.Winf 0).toLocalTerms X p'.1 0 (Lib.Laplace.eO p.1) p.2 p'.2)
      (Lib.Misc.dv (Lib.Laplace.eO p.1)) k - if p.1 = p'.1 ∧ p.2 = p'.2 then (esq k : ℂ) else 0 := by
    refine (contDiff_qh_entry _ hX (n := 0) (by norm_num) p p').sub ?_
    split_ifs
    · exact Complex.ofRealCLM.contDiff.comp Lib.Torus.contDiff_esq
    · exact contDiff_const
  exact isSy_of_global hc 4 _ fun m k => Lib.Laplace.sym0_bound Fd hX p.1 p'.1 p.2 p'.2 m k

/-- `q̂₁ + 2ΩA ∈ S²`. -/
theorem isSy_qh1 (hI : M2.Image.Stmt N ε K) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (p p' : Lib.Misc.Ix N) :
    IsSy 2 fun k => qh (Fd.Winf 0).toLocalTerms X 1 k p p' - Bm X p p' := by
  refine isSy_of_global ((contDiff_qh_entry _ hX (by norm_num) p p').sub contDiff_const) 2 _
    fun m k => Lib.Laplace.sym1_bound (Fd.Winf 0) hX p.1 p'.1 p.2 p'.2 _ (Lib.Laplace.sum_cc1 hI Fd hX p.1 p'.1 p.2 p'.2) m k

/-- `q̂₂ ∈ S⁰`. -/
theorem isSy_qh2 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (p p' : Lib.Misc.Ix N) :
    IsSy 0 fun k => qh W X 2 k p p' := by
  have := isSy_of_global (contDiff_qh_entry W hX (le_refl 2) p p') 0 (fun m => Lib.Laplace.Bd W (Lib.Laplace.eO p.1) m)
    fun m k => (Lib.Laplace.sym2_bound W hX p.1 p'.1 p.2 p'.2 m k).trans (le_of_eq (by simp))
  simpa using this

end YMFlow.M3.Proofs.Kernels
