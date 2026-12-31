module

public import YMFlow.M2.Proofs.OnEvent.Assemble
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Resolvent.Resolvent03

/-!
# OnEvent: the derivatives at one coarse field (09:336-356)

The formal averages of the local polynomials are those of the operators `D_L`; with `assemble` the derivatives of
`H_{m+1}` at `B(V)` are compared with those of the Gaussian step.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.Lib.Series YMFlow.Lib.Poly

/-! ## Linearity of the formal average -/

section Lin

variable {A R ι : Type*} [CommRing A] [Algebra ℝ A] [CommRing R] [Algebra ℝ R] (F : FormalData A R ι)

/-- `p ↦ ⟨p⟩_j` is linear. -/
def avgL (j : ℕ) : A →ₗ[ℝ] R where
  toFun p := PowerSeries.coeff j (F.avg (PowerSeries.C p))
  map_add' p q := by
    rw [FormalData.avg, FormalData.num, map_add, add_mul, F.Es_add, add_mul, map_add]; rfl
  map_smul' r p := by
    have h : F.num (PowerSeries.C (r • p)) = r • F.num (PowerSeries.C p) := by
      ext k
      rw [FormalData.num, FormalData.num, PowerSeries.coeff_smul, F.coeff_Es, F.coeff_Es, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, smul_mul_assoc, map_smul]
    rw [FormalData.avg, h, smul_mul_assoc, PowerSeries.coeff_smul]; rfl

end Lin

variable {N : ℕ} {Lc Lf : ℕ+}

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {T : Link (Torus Lc) → Link (Torus Lf) → ℝ} {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}

/-- The relations of the Gaussian step on the torus. -/
theorem stepRel_torus (p : BlockParams) (Lc Lf : ℕ+) (Kq : Kern) (hM : (stepMatT p Lc Lf Kq).PosDef) :
    StepRel (gammaT p Lc Lf Kq) (jmapT p Lc Lf Kq) (TbT p Lc Lf) (primeT p Lc Lf Kq) where
  symm := YMFlow.Lib.Resolvent.gammaT_symm p Lc Lf Kq hM
  hJ _ _ := rfl
  hK _ _ := rfl

/-- The fields `JB + Z` vanish on the tree `𝒯`, a set `t` of links. -/
structure TreeZ (N : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (t : Link (Torus Lf) → Prop) : Prop where
  psd : CovPSDT N Γ
  hJ : ∀ e, t e → ∀ f, J e f = 0
  hZ : ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)), ∀ e, t e → fieldOfCoord x e = 0

theorem TreeZ.ae {t : Link (Torus Lf) → Prop} (h : TreeZ N Γ J t) (B : Field (Torus Lc) (Lie N)) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)), ∀ e, t e → (applyJT J B + fieldOfCoord x) e = 0 := by
  filter_upwards [h.hZ] with x hx e he
  rw [Pi.add_apply, hx e he, add_zero, applyJT]
  exact Finset.sum_eq_zero fun f _ => by rw [h.hJ e he f, zero_smul]

/-- **The formal averages of functions which agree off the tree.** -/
theorem eval_avgL {t : Link (Torus Lf) → Prop} (ht : TreeZ N Γ J t) (R : StepRel Γ J T K')
    (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) {Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (hY : ∀ k, 1 ≤ k → ∀ A B, (∀ e, t e → A e = 0) → fP (y k) A B = Y k A B) (p : MvPolynomial (Sl Lc Lf N) ℝ)
    {f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (hf : ∀ A B, (∀ e, t e → A e = 0) → f A B = fP p A B) (B : Field (Torus Lc) (Lie N)) (j : ℕ) :
    MvPolynomial.eval (coordC B) (avgL (fdT R y) j p) = formalAvgT Γ J Y f j B := by
  have num : ∀ (g g' : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ),
      (∀ A B, (∀ e, t e → A e = 0) → g A B = g' A B) → ∀ k,
      formalNum Γ J (fun i => fP (y i)) g' k B = formalNum Γ J Y g k B := by
    intro g g' hg k
    unfold formalNum sumCompositions
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun js _ => ?_
    split_ifs with h
    · refine integral_congr_ae ?_
      filter_upwards [ht.ae B] with x hx
      rw [hg _ _ hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => hY _ (h.1 i) _ _ hx
    · rfl
  rw [show avgL (fdT R y) j p = PowerSeries.coeff j ((fdT R y).avg (PowerSeries.C p)) from rfl, eval_avg ht.psd R]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [formalAvgT, formalAvgT]
    beta_reduce
    rw [num f _ hf]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [num _ _ (fun _ _ _ => rfl), ih i i.2]

/-- The covariance with a polynomial in `s`. -/
theorem cov_sum {h : Field (Torus Lf) (Lie N) → ℝ} {g : ℕ → Field (Torus Lf) (Lie N) → ℝ} (s : ℝ) (n : ℕ)
    (hd : ∀ k ≤ n, M2.GaussCovDomain Γ (g k) h) :
    M2.gaussCovT Γ (fun Z => ∑ k ∈ range (n + 1), s ^ k * g k Z) h =
      ∑ k ∈ range (n + 1), s ^ k * M2.gaussCovT Γ (g k) h := by
  have hk : ∀ k ∈ range (n + 1), k ≤ n := fun k h => Nat.lt_succ_iff.1 (mem_range.1 h)
  unfold M2.gaussCovT gaussExpT
  have e1 : ∫ x, (∑ k ∈ range (n + 1), s ^ k * g k (fieldOfCoord x)) * h (fieldOfCoord x)
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) = ∑ k ∈ range (n + 1), s ^ k *
        ∫ x, g k (fieldOfCoord x) * h (fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun k hk' => ((hd k (hk k hk')).2.2.2).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have e2 : ∫ x, (∑ k ∈ range (n + 1), s ^ k * g k (fieldOfCoord x))
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) = ∑ k ∈ range (n + 1), s ^ k *
        ∫ x, g k (fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
    rw [integral_finsetSum _ fun k hk' => ((hd k (hk k hk')).2.1).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The first term of a polynomial in `s`. -/
theorem abs_sum_sub_zero_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) {a : ℕ → ℝ} {A : ℝ} (ha : ∀ k ≤ n, |a k| ≤ A) :
    |∑ k ∈ range (n + 1), s ^ k * a k - a 0| ≤ s * (((n : ℝ) + 1) * A) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_sub_cancel_right]
  calc |∑ k ∈ range n, s ^ (k + 1) * a (k + 1)| ≤ ∑ k ∈ range n, |s ^ (k + 1) * a (k + 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, s * A := Finset.sum_le_sum fun k hk => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul ?_ (ha _ (by have := mem_range.1 hk; omega)) (abs_nonneg _) hs
        rw [pow_succ]; exact mul_le_of_le_one_left hs (pow_le_one₀ hs hs1)
    _ = s * (n * A) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ s * (((n : ℝ) + 1) * A) := by gcongr; linarith

/-- The data at one coarse field: the polynomials `g L' k` (the coefficients of the local polynomials, as functions),
their formal averages, their covariances with `h = 𝓡(JB+·)`. -/
structure PtData (t : Link (Torus Lf) → Prop) (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (g : List (Cs Lc N) → ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (h : Field (Torus Lf) (Lie N) → ℝ) (n : ℕ) (L : List (Cs Lc N)) (B : Field (Torus Lc) (Lie N)) (P δ : ℝ) :
    Prop where
  tree : TreeZ N Γ J t
  hY : ∀ k, 1 ≤ k → ∀ A B, (∀ e, t e → A e = 0) → fP (y k) A B = Y k A B
  hg : ∀ L' k A B, (∀ e, t e → A e = 0) → g L' k A B = fP (PowerSeries.coeff k (dop (Lam T y) L')) A B
  one_le : 1 ≤ P
  avg_le : ∀ L', L'.Sublist L → ∀ k ≤ n, ∀ j ≤ n, |formalAvgT Γ J Y (g L' k) j B| ≤ P
  dom : ∀ L', L'.Sublist L → ∀ k ≤ n, M2.GaussCovDomain Γ (fun Z => g L' k (applyJT J B + Z) B) h
  cov_le : ∀ L', L'.Sublist L → ∀ k ≤ n, |M2.gaussCovT Γ (fun Z => g L' k (applyJT J B + Z) B) h| ≤ δ

variable {t : Link (Torus Lf) → Prop} {R : StepRel Γ J T K'} {y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ}
  {Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
  {g : List (Cs Lc N) → ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
  {h : Field (Torus Lf) (Lie N) → ℝ} {n : ℕ} {L : List (Cs Lc N)} {B : Field (Torus Lc) (Lie N)} {P δ : ℝ}

/-- The coefficients of the formal averages of `D_{L'}`. -/
theorem PtData.coeff_avg (D : PtData t R y Y g h n L B P δ) (L' : List (Cs Lc N)) (hL3 : L'.length ≤ 3) (k : ℕ) :
    MvPolynomial.eval (coordC B) (PowerSeries.coeff k ((fdT R y).avg ((fdT R y).Dl L'))) =
      ∑ x ∈ antidiagonal k, formalAvgT Γ J Y (g L' x.1) x.2 B := by
  rw [FormalData.coeff_avg, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Dl_fdT R y L' hL3]
  exact eval_avgL D.tree R y D.hY _ (D.hg L' x.1) B x.2

theorem PtData.abs_coeff_le (D : PtData t R y Y g h n L B P δ) (hL3 : L.length ≤ 3) {L' : List (Cs Lc N)}
    (hL' : L'.Sublist L) {k : ℕ} (hk : k ≤ n) :
    |MvPolynomial.eval (coordC B) (PowerSeries.coeff k ((fdT R y).avg ((fdT R y).Dl L')))| ≤ ((n : ℝ) + 1) * P := by
  rw [D.coeff_avg L' (hL'.length_le.trans hL3)]
  have hP := D.one_le
  calc _ ≤ ∑ x ∈ antidiagonal k, |formalAvgT Γ J Y (g L' x.1) x.2 B| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ antidiagonal k, P := Finset.sum_le_sum fun x hx => by
        have := mem_antidiagonal.1 hx
        exact D.avg_le L' hL' _ (by omega) _ (by omega)
    _ = ((k : ℝ) + 1) * P := by rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        gcongr

/-- **The derivatives at one coarse field.** -/
theorem PtData.main (D : PtData t R y Y g h n L B P δ) (hL : L ≠ []) (hL3 : L.length ≤ 3) {s : ℝ} (hs : 0 ≤ s)
    (hs1 : s ≤ 1) {H : Field (Torus Lf) (Lie N) → ℝ} (hH : h = fun Z => H (applyJT J B + Z))
    (hBD : BD 3 fun x => H (applyJT J B + fieldOfCoord x)) (hδ1 : ((n : ℝ) + 1) * δ ≤ 1)
    {Mt av : List (Cs Lc N) → ℝ} {E M x φ : ℝ} (hE : 0 ≤ E) (hE1 : E ≤ 1) (hM : 1 ≤ M) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h1 : ∀ L', L'.Sublist L → |Mt L' - av L'| ≤ E + M * x) (h2 : ∀ L', L'.Sublist L → |av L'| ≤ P)
    (h3 : ∀ L', L'.Sublist L → |av L' - ∑ j ∈ range (n + 1), s ^ j * ∑ k ∈ range (n + 1), s ^ k *
        formalAvgT Γ J Y (g L' k) j B +
      M2.gaussCovT Γ (fun Z => ∑ k ∈ range (n + 1), s ^ k * g L' k (applyJT J B + Z) B) h| ≤ φ) :
    |kapL L Mt - (Tform R y s n L B + ∫ x, ddL (covMatT (N := N) Γ) (tauT T)
        (fun x => H (applyJT J B + fieldOfCoord x)) L x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)))| ≤
      100 * (((n : ℝ) + 1) ^ 2 * P + 1) ^ 2 * (E + M ^ 3 * x + (φ + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * P)) +
        (((n : ℝ) + 1) * δ) ^ 2 + s * (((n : ℝ) + 1) ^ 2 * P) * (((n : ℝ) + 1) * δ) + s * (((n : ℝ) + 1) * δ)) +
      s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * P) ^ 3)) := by
  have hP := D.one_le
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hn2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ hn
  have hnP : 1 ≤ ((n : ℝ) + 1) * P := one_le_mul_of_one_le_of_one_le hn hP
  have hPQ : P ≤ ((n : ℝ) + 1) ^ 2 * P := le_mul_of_one_le_left (by linarith) hn2
  have hlen : ∀ {L' : List (Cs Lc N)}, L'.Sublist L → L'.length ≤ 3 := fun hL' => hL'.length_le.trans hL3
  set G : List (Cs Lc N) → ℝ := fun L' =>
    evn s n (PowerSeries.map (MvPolynomial.eval (coordC B)) ((fdT R y).avg ((fdT R y).Dl L'))) with hG
  set C : List (Cs Lc N) → ℝ := fun L' =>
    ∑ k ∈ range (n + 1), s ^ k * M2.gaussCovT Γ (fun Z => g L' k (applyJT J B + Z) B) h with hC
  set G0 : List (Cs Lc N) → ℝ := fun L' => formalAvgT Γ J Y (g L' 0) 0 B with hG0
  set C0 : List (Cs Lc N) → ℝ := fun L' => M2.gaussCovT Γ (fun Z => g L' 0 (applyJT J B + Z) B) h with hC0
  have hcG : ∀ L', L'.Sublist L → ∀ k ≤ n, |PowerSeries.coeff k (PowerSeries.map (MvPolynomial.eval (coordC B))
      ((fdT R y).avg ((fdT R y).Dl L')))| ≤ ((n : ℝ) + 1) * P := fun L' hL' k hk => by
    rw [PowerSeries.coeff_map]; exact D.abs_coeff_le hL3 hL' hk
  have gG : ∀ L', L'.Sublist L → G L' = ∑ k ∈ range (n + 1), s ^ k *
      ∑ x ∈ antidiagonal k, formalAvgT Γ J Y (g L' x.1) x.2 B := fun L' hL' =>
    Finset.sum_congr rfl fun k _ => by rw [PowerSeries.coeff_map, D.coeff_avg L' (hlen hL')]
  have as := assemble L (Mt := Mt) (a := av) (G := G) (C := C) (G0 := G0) (C0 := C0)
    (P := ((n : ℝ) + 1) ^ 2 * P) (η := φ + s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * P)) (δ := ((n : ℝ) + 1) * δ)
    (ρ := s * (((n : ℝ) + 1) ^ 2 * P)) (σ := s * (((n : ℝ) + 1) * δ))
    (hP.trans hPQ) hE hE1 hM hx hx1 hδ1 h1 (fun L' hL' => (h2 L' hL').trans hPQ) ?_ ?_ ?_ ?_ ?_ ?_
  · have hT := abs_kapL_sub_Tform_le R y hs hs1 n L hL hL3 B hnP fun L' hL' k hk => D.abs_coeff_le hL3 hL' hk
    have hlk : -linK L G0 C0 = ∫ x, ddL (covMatT (N := N) Γ) (tauT T)
        (fun x => H (applyJT J B + fieldOfCoord x)) L x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
      rw [← neg_linK_cov D.tree.psd R y L hL hL3 B hBD]
      have ea : ∀ L', ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)),
          g L' 0 (applyJT J B + fieldOfCoord x) B =
            fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + fieldOfCoord x) B := fun L' => by
        filter_upwards [D.tree.ae B] with x hx using D.hg L' 0 _ _ hx
      congr 2
      · funext L'
        simp only [hG0]
        rw [formalAvgT]
        beta_reduce
        unfold formalNum
        simp only [zero_add, range_one, sum_singleton, univ_eq_empty, sum_empty, sub_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_mul, sumCompositions, Finset.prod_empty, mul_one,
          Finset.univ_unique, IsEmpty.forall_iff, true_and, if_true]
        exact integral_congr_ae (ea L')
      · funext L'
        simp only [hC0, M2.gaussCovT, gaussExpT, hH]
        have i1 := integral_congr_ae (ea L')
        have i2 : ∫ x, g L' 0 (applyJT J B + fieldOfCoord x) B * H (applyJT J B + fieldOfCoord x)
            ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
            ∫ x, fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + fieldOfCoord x) B *
              H (applyJT J B + fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) :=
          integral_congr_ae (by filter_upwards [ea L'] with x hx; rw [hx])
        rw [i1, i2]
    rw [← hlk]
    have e : kapL L Mt - (Tform R y s n L B + -linK L G0 C0) =
        (kapL L Mt - (kapL L G - linK L G0 C0)) + (kapL L G - Tform R y s n L B) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add as hT)
  · intro L' hL'
    have e1 := cov_sum (Γ := Γ) (h := h) (g := fun k Z => g L' k (applyJT J B + Z) B) s n (D.dom L' hL')
    have e2 := abs_tri_sub_le hs hs1 n (fun i j => formalAvgT Γ J Y (g L' i) j B) (M := P)
      fun i hi j hj => D.avg_le L' hL' i hi j hj
    have e3 : ∑ j ∈ range (n + 1), s ^ j * ∑ k ∈ range (n + 1), s ^ k * formalAvgT Γ J Y (g L' k) j B =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), s ^ (i + j) * formalAvgT Γ J Y (g L' i) j B := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    have h3' := h3 L' hL'
    rw [e1, e3] at h3'
    have e4 : av L' - (G L' - C L') = (av L' -
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), s ^ (i + j) * formalAvgT Γ J Y (g L' i) j B + C L') -
        (G L' - ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), s ^ (i + j) * formalAvgT Γ J Y (g L' i) j B) := by ring
    rw [e4]
    refine (abs_sub _ _).trans (add_le_add h3' ?_)
    rw [gG L' hL']; exact e2
  · intro L' hL'
    refine (abs_evn_le hs hs1 n (hcG L' hL')).trans (le_of_eq (by ring))
  · exact fun L' hL' => (D.avg_le L' hL' 0 (Nat.zero_le _) 0 (Nat.zero_le _)).trans hPQ
  · intro L' hL'
    have e := abs_sum_sub_zero_le hs hs1 n (hcG L' hL')
    have e0 : PowerSeries.coeff 0 (PowerSeries.map (MvPolynomial.eval (coordC B))
        ((fdT R y).avg ((fdT R y).Dl L'))) = G0 L' := by
      rw [PowerSeries.coeff_map, D.coeff_avg L' (hlen hL')]; simp [hG0]
    rw [e0] at e
    exact e.trans (le_of_eq (by ring))
  · intro L' hL'
    have h0 : 0 ≤ δ := (abs_nonneg _).trans (D.cov_le L' hL' 0 (Nat.zero_le _))
    calc |C L'| ≤ ∑ k ∈ range (n + 1), |s ^ k * M2.gaussCovT Γ (fun Z => g L' k (applyJT J B + Z) B) h| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range (n + 1), δ := Finset.sum_le_sum fun k hk => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact (mul_le_mul (pow_le_one₀ hs hs1) (D.cov_le L' hL' k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
            (abs_nonneg _) zero_le_one).trans (one_mul δ).le
      _ = ((n : ℝ) + 1) * δ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · exact fun L' hL' => abs_sum_sub_zero_le hs hs1 n (D.cov_le L' hL')

end YMFlow.M2.Proofs.OnEvent
