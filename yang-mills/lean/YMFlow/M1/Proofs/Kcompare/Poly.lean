module

public import YMFlow.M1.Proofs.Kcompare.Tbar
public import YMFlow.M1.Defs.Event
import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# Kcompare, helper: the local polynomials `f_i = ⟨X, B_{e_i} - (T̄A)_{e_i}⟩` (Step 2)

`f_i` and `f_1 f_2`, divided by `M` and `M²`, are local at `𝒴 = {e_1, e_2}` with rate one when
`M ≥ dim·(1 + e^{c_R} C_T)`, by the locality and the row bound of `T̄^Λ` (`Tbar.lean`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow MvPolynomial

variable {N : ℕ} {Lc Lf : ℕ+}

/-! ## A weighted bound for sums of monomials -/

theorem weighted_sum_monomial_le {σ ι : Type*} (T : Finset ι) (s : ι → σ →₀ ℕ) (c : ι → ℝ)
    (w : (σ →₀ ℕ) → ℝ) (hw : ∀ t, 0 ≤ w t) :
    ∑ t ∈ (∑ k ∈ T, monomial (s k) (c k)).support,
        w t * |coeff t (∑ k ∈ T, monomial (s k) (c k))| ≤ ∑ k ∈ T, w (s k) * |c k| := by
  classical
  set P := ∑ k ∈ T, monomial (s k) (c k)
  have hc : ∀ t, |coeff t P| ≤ ∑ k ∈ T, if s k = t then |c k| else 0 := by
    intro t
    simp only [P, coeff_sum, coeff_monomial]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    split_ifs <;> simp
  calc ∑ t ∈ P.support, w t * |coeff t P|
      ≤ ∑ t ∈ P.support, w t * ∑ k ∈ T, (if s k = t then |c k| else 0) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hc t) (hw t)
    _ = ∑ k ∈ T, ∑ t ∈ P.support, (if s k = t then w (s k) * |c k| else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · rw [h]
        · simp
    _ ≤ ∑ k ∈ T, w (s k) * |c k| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hw _) (abs_nonneg _)

/-! ## The polynomials -/

/-- The coefficients of `f(A,B) = ⟨X, B_{f₀}⟩ - Σ_{e∉𝒯} T̄^Λ(f₀,e)⟨X, A_e⟩` in the basis coordinates. -/
def coefF (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) : LocalVar p.b Lc Lf N → ℝ
  | .inl q => -(TbT p Lc Lf f₀ q.1.1 * inner ℝ (lieBasis N q.2) X)
  | .inr q => if q.1 = f₀ then inner ℝ (lieBasis N q.2) X else 0

/-- `f / M` as a polynomial. -/
def polyF (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) (M : ℝ) :
    MvPolynomial (LocalVar p.b Lc Lf N) ℝ :=
  ∑ v, monomial (Finsupp.single v 1) (M⁻¹ * coefF p f₀ X v)

/-- `f₁ f₂ / M²` as a polynomial. -/
def polyF2 (p : BlockParams) (f₁ f₂ : Link (Torus Lc)) (X : Lie N) (M : ℝ) :
    MvPolynomial (LocalVar p.b Lc Lf N) ℝ :=
  ∑ q : LocalVar p.b Lc Lf N × LocalVar p.b Lc Lf N,
    monomial (Finsupp.single q.1 1 + Finsupp.single q.2 1)
      ((M⁻¹ * coefF p f₁ X q.1) * (M⁻¹ * coefF p f₂ X q.2))

theorem polyF2_eq (p : BlockParams) (f₁ f₂ : Link (Torus Lc)) (X : Lie N) (M : ℝ) :
    polyF2 (Lf := Lf) p f₁ f₂ X M = polyF p f₁ X M * polyF p f₂ X M := by
  unfold polyF2 polyF
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [monomial_mul]

/-- The function `f(A,B) = ⟨X, B_{f₀}⟩ - Σ_{e∉𝒯} T̄^Λ(f₀,e)⟨X, A_e⟩`. -/
def fF (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  inner ℝ X (B f₀) - ∑ e : FreeT p.b Lf, TbT p Lc Lf f₀ e.1 * inner ℝ X (A e.1)

theorem localEval_polyF (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) (M : ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    localEval (polyF p f₀ X M) A B = M⁻¹ * fF p f₀ X A B := by
  classical
  unfold localEval polyF fF
  simp only [map_sum, eval_monomial, Finsupp.prod_single_index, pow_one, pow_zero]
  rw [Fintype.sum_sum_type]
  simp only [coefF, LocalVar.val]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ e : FreeT p.b Lf, ∑ a, M⁻¹ * -(TbT p Lc Lf f₀ e.1 * inner ℝ (lieBasis N a) X) *
      inner ℝ (lieBasis N a) (A e.1) = -(M⁻¹ * (TbT p Lc Lf f₀ e.1 * inner ℝ X (A e.1))) := by
    intro e
    rw [← (lieBasis N).sum_inner_mul_inner X (A e.1), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm X]
    ring
  have h2 : ∑ f, ∑ a, M⁻¹ * (if f = f₀ then inner ℝ (lieBasis N a) X else 0) *
      inner ℝ (lieBasis N a) (B f) = M⁻¹ * inner ℝ X (B f₀) := by
    rw [Finset.sum_eq_single f₀]
    · rw [← (lieBasis N).sum_inner_mul_inner X (B f₀), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos rfl, real_inner_comm X]
      ring
    · intro f _ hf
      simp [hf]
    · simp
  rw [Finset.sum_congr rfl fun e _ => h1 e, h2, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem localEval_polyF2 (p : BlockParams) (f₁ f₂ : Link (Torus Lc)) (X : Lie N) (M : ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    localEval (polyF2 p f₁ f₂ X M) A B = M⁻¹ * fF p f₁ X A B * (M⁻¹ * fF p f₂ X A B) := by
  unfold localEval
  rw [polyF2_eq, map_mul]
  exact congrArg₂ (· * ·) (localEval_polyF p f₁ X M A B) (localEval_polyF p f₂ X M A B)

theorem totalDegree_polyF (p : BlockParams) (f₀ : Link (Torus Lc)) (X : Lie N) (M : ℝ) :
    (polyF (Lf := Lf) p f₀ X M).totalDegree ≤ 1 := by
  unfold polyF
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem totalDegree_polyF2 (p : BlockParams) (f₁ f₂ : Link (Torus Lc)) (X : Lie N) (M : ℝ) :
    (polyF2 (Lf := Lf) p f₁ f₂ X M).totalDegree ≤ 2 := by
  rw [polyF2_eq]
  refine (totalDegree_mul _ _).trans ?_
  have := totalDegree_polyF (Lf := Lf) p f₁ X M
  have := totalDegree_polyF (Lf := Lf) p f₂ X M
  omega

/-! ## Locality -/

theorem untopD_min_le {α : Type*} {𝒴 : Finset α} {g : α → ℕ} {y : α} (hy : y ∈ 𝒴) :
    ((𝒴.image g).min).untopD 0 ≤ g y := by
  obtain ⟨a, ha⟩ := Finset.min_of_mem (Finset.mem_image_of_mem g hy)
  have h := Finset.min_le (Finset.mem_image_of_mem g hy)
  rw [ha] at h ⊢
  exact WithTop.coe_le_coe.1 h

/-- The weight of a monomial. -/
def wt {b : ℕ} (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    (t : LocalVar b Lc Lf N →₀ ℕ) : ℝ :=
  Real.exp (ν * (t.support.sup fun v => LocalVar.dist h 𝒴 v : ℕ))

theorem wt_single {b : ℕ} (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ)
    (v : LocalVar b Lc Lf N) : wt h 𝒴 ν (Finsupp.single v 1) = Real.exp (ν * LocalVar.dist h 𝒴 v) := by
  unfold wt
  rw [Finsupp.support_single _ one_ne_zero, Finset.sup_singleton]

theorem wt_pair_le {b : ℕ} (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) {ν : ℝ} (hν : 0 ≤ ν)
    (v w : LocalVar b Lc Lf N) :
    wt h 𝒴 ν (Finsupp.single v 1 + Finsupp.single w 1) ≤
      Real.exp (ν * LocalVar.dist h 𝒴 v) * Real.exp (ν * LocalVar.dist h 𝒴 w) := by
  classical
  unfold wt
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hs : (Finsupp.single v 1 + Finsupp.single w 1).support ⊆ {v, w} := by
    refine Finsupp.support_add.trans ?_
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx <;> simp_all
  have h1 := Finset.sup_mono (f := fun v => LocalVar.dist h 𝒴 v) hs
  rw [Finset.sup_insert, Finset.sup_singleton] at h1
  have h2 : ((Finsupp.single v 1 + Finsupp.single w 1).support.sup fun v => LocalVar.dist h 𝒴 v) ≤
      LocalVar.dist h 𝒴 v + LocalVar.dist h 𝒴 w := h1.trans (max_le_add_of_nonneg (by omega) (by omega))
  have h3 : (((Finsupp.single v 1 + Finsupp.single w 1).support.sup fun v => LocalVar.dist h 𝒴 v : ℕ)
      : ℝ) ≤ LocalVar.dist h 𝒴 v + LocalVar.dist h 𝒴 w := by exact_mod_cast h2
  nlinarith

/-- The locality constant `M = dim (1 + e^{c_R} C_T)`. -/
def Mloc (p : BlockParams) (N : ℕ) : ℝ :=
  (Module.finrank ℝ (Lie N) : ℝ) * (1 + Real.exp (cR p) * CT p)

theorem Mloc_nonneg (p : BlockParams) (N : ℕ) : 0 ≤ Mloc p N := by
  unfold Mloc
  have := CT_nonneg p
  positivity

theorem abs_inner_basis_le {X : Lie N} (hX : ‖X‖ ≤ 1) (a : LieIdx N) :
    |inner ℝ (lieBasis N a) X| ≤ 1 := by
  calc |inner ℝ (lieBasis N a) X| ≤ ‖lieBasis N a‖ * ‖X‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 := by rw [(lieBasis N).orthonormal.1 a, one_mul]; exact hX

theorem weighted_coefF_le (p : BlockParams) (h : (Lf : ℕ) = p.b * Lc) {𝒴 : Finset (Pt (Torus Lc))}
    {f₀ : Link (Torus Lc)} (hf₀ : f₀.1 ∈ 𝒴) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    ∑ v : LocalVar p.b Lc Lf N, Real.exp (1 * LocalVar.dist h 𝒴 v) * |coefF p f₀ X v| ≤ Mloc p N := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [coefF, one_mul]
  have h1 : ∀ (e : FreeT p.b Lf) (a : LieIdx N),
      Real.exp (LocalVar.dist h 𝒴 (Sum.inl (e, a) : LocalVar p.b Lc Lf N)) *
        |-(TbT p Lc Lf f₀ e.1 * inner ℝ (lieBasis N a) X)| ≤ Real.exp (cR p) * |TbT p Lc Lf f₀ e.1| := by
    intro e a
    rw [abs_neg, abs_mul]
    by_cases hT : TbT p Lc Lf f₀ e.1 = 0
    · simp [hT]
    have hd : (LocalVar.dist h 𝒴 (Sum.inl (e, a) : LocalVar p.b Lc Lf N) : ℝ) ≤ cR p := by
      have := (untopD_min_le (g := fun y => pdist e.1.1 (coarsePt h y)) hf₀).trans
        (pdist_of_TbT_ne p h hT)
      exact_mod_cast this
    have ha := abs_inner_basis_le hX a
    calc Real.exp (LocalVar.dist h 𝒴 (Sum.inl (e, a) : LocalVar p.b Lc Lf N)) *
          (|TbT p Lc Lf f₀ e.1| * |inner ℝ (lieBasis N a) X|)
        ≤ Real.exp (cR p) * (|TbT p Lc Lf f₀ e.1| * 1) := by
          gcongr
      _ = Real.exp (cR p) * |TbT p Lc Lf f₀ e.1| := by ring
  have h2 : ∀ (f : Link (Torus Lc)) (a : LieIdx N),
      Real.exp (LocalVar.dist h 𝒴 (Sum.inr (f, a) : LocalVar p.b Lc Lf N)) *
        |if f = f₀ then inner ℝ (lieBasis N a) X else 0| ≤ if f = f₀ then 1 else 0 := by
    intro f a
    split_ifs with hf
    · subst hf
      have hd : LocalVar.dist h 𝒴 (Sum.inr (f, a) : LocalVar p.b Lc Lf N) = 0 := by
        have := untopD_min_le (g := fun y => pdist (coarsePt h f.1) (coarsePt h y)) hf₀
        simp only [Lib.LatticeSym.pdist_self] at this
        exact Nat.le_zero.1 this
      rw [hd, Nat.cast_zero, Real.exp_zero, one_mul]
      exact abs_inner_basis_le hX a
    · simp
  have hfree : ∑ e : FreeT p.b Lf, |TbT p Lc Lf f₀ e.1| ≤ CT p := by
    refine le_trans ?_ (sum_abs_TbT_le p Lc Lf f₀)
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => |TbT p Lc Lf f₀ e|)
      (Finset.subset_univ (Finset.univ.map (Function.Embedding.subtype fun e => ¬ inTreeT p.b e)))
      (fun _ _ _ => abs_nonneg _)
    simpa using this
  calc ∑ e : FreeT p.b Lf, ∑ a, Real.exp (LocalVar.dist h 𝒴 (Sum.inl (e, a) : LocalVar p.b Lc Lf N)) *
          |-(TbT p Lc Lf f₀ e.1 * inner ℝ (lieBasis N a) X)| +
        ∑ f, ∑ a, Real.exp (LocalVar.dist h 𝒴 (Sum.inr (f, a) : LocalVar p.b Lc Lf N)) *
          |if f = f₀ then inner ℝ (lieBasis N a) X else 0|
      ≤ ∑ e : FreeT p.b Lf, ∑ _a : LieIdx N, Real.exp (cR p) * |TbT p Lc Lf f₀ e.1| +
        ∑ f, ∑ _a : LieIdx N, (if f = f₀ then (1 : ℝ) else 0) :=
        add_le_add (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => h1 e a)
          (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun a _ => h2 f a)
    _ = (Module.finrank ℝ (Lie N) : ℝ) * (Real.exp (cR p) * ∑ e : FreeT p.b Lf, |TbT p Lc Lf f₀ e.1|) +
        (Module.finrank ℝ (Lie N) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
        ring
    _ ≤ Mloc p N := by
        unfold Mloc
        have hd : (0 : ℝ) ≤ Module.finrank ℝ (Lie N) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfree (Real.exp_pos (cR p)).le) hd
        nlinarith

theorem isLocalAt_polyF (p : BlockParams) (h : (Lf : ℕ) = p.b * Lc) {𝒴 : Finset (Pt (Torus Lc))}
    {f₀ : Link (Torus Lc)} (hf₀ : f₀.1 ∈ 𝒴) {X : Lie N} (hX : ‖X‖ ≤ 1) {M : ℝ}
    (hM : Mloc p N ≤ M) (hM0 : 0 < M) :
    IsLocalAt h (polyF (Lf := Lf) p f₀ X M) 𝒴 1 := by
  unfold IsLocalAt polyF
  have := weighted_sum_monomial_le (Finset.univ : Finset (LocalVar p.b Lc Lf N))
    (fun v => Finsupp.single v 1) (fun v => M⁻¹ * coefF p f₀ X v) (wt h 𝒴 1)
    (fun _ => (Real.exp_pos _).le)
  refine this.trans ?_
  simp only [wt_single, abs_mul, abs_inv, abs_of_pos hM0]
  have hw := weighted_coefF_le p h hf₀ hX
  calc ∑ v, Real.exp (1 * LocalVar.dist h 𝒴 v) * (M⁻¹ * |coefF p f₀ X v|)
      = M⁻¹ * ∑ v, Real.exp (1 * LocalVar.dist h 𝒴 v) * |coefF p f₀ X v| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hw.trans hM) (inv_nonneg.2 hM0.le)
    _ = 1 := inv_mul_cancel₀ hM0.ne'

theorem isLocalAt_polyF2 (p : BlockParams) (h : (Lf : ℕ) = p.b * Lc) {𝒴 : Finset (Pt (Torus Lc))}
    {f₁ f₂ : Link (Torus Lc)} (hf₁ : f₁.1 ∈ 𝒴) (hf₂ : f₂.1 ∈ 𝒴) {X : Lie N} (hX : ‖X‖ ≤ 1) {M : ℝ}
    (hM : Mloc p N ≤ M) (hM0 : 0 < M) :
    IsLocalAt h (polyF2 (Lf := Lf) p f₁ f₂ X M) 𝒴 1 := by
  unfold IsLocalAt polyF2
  have := weighted_sum_monomial_le (Finset.univ : Finset (LocalVar p.b Lc Lf N × LocalVar p.b Lc Lf N))
    (fun q => Finsupp.single q.1 1 + Finsupp.single q.2 1)
    (fun q => (M⁻¹ * coefF p f₁ X q.1) * (M⁻¹ * coefF p f₂ X q.2)) (wt h 𝒴 1)
    (fun _ => (Real.exp_pos _).le)
  refine this.trans ?_
  have hw1 := weighted_coefF_le p h hf₁ hX
  have hw2 := weighted_coefF_le p h hf₂ hX
  set w := fun v : LocalVar p.b Lc Lf N => Real.exp (1 * LocalVar.dist h 𝒴 v)
  calc ∑ q : LocalVar p.b Lc Lf N × LocalVar p.b Lc Lf N,
        wt h 𝒴 1 (Finsupp.single q.1 1 + Finsupp.single q.2 1) *
          |(M⁻¹ * coefF p f₁ X q.1) * (M⁻¹ * coefF p f₂ X q.2)|
      ≤ ∑ q : LocalVar p.b Lc Lf N × LocalVar p.b Lc Lf N,
          (M⁻¹ * (w q.1 * |coefF p f₁ X q.1|)) * (M⁻¹ * (w q.2 * |coefF p f₂ X q.2|)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have h1 := wt_pair_le h 𝒴 zero_le_one q.1 q.2
        rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hM0]
        calc wt h 𝒴 1 (Finsupp.single q.1 1 + Finsupp.single q.2 1) *
              (M⁻¹ * |coefF p f₁ X q.1| * (M⁻¹ * |coefF p f₂ X q.2|))
            ≤ (w q.1 * w q.2) * (M⁻¹ * |coefF p f₁ X q.1| * (M⁻¹ * |coefF p f₂ X q.2|)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
    _ = (M⁻¹ * ∑ v, w v * |coefF p f₁ X v|) * (M⁻¹ * ∑ v, w v * |coefF p f₂ X v|) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum, ← Finset.univ_product_univ,
          Finset.sum_product]
    _ ≤ (M⁻¹ * M) * (M⁻¹ * M) := by
        have hMi : 0 ≤ M⁻¹ := inv_nonneg.2 hM0.le
        have hs1 : 0 ≤ ∑ v, w v * |coefF p f₁ X v| :=
          Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        have hs2 : 0 ≤ ∑ v, w v * |coefF p f₂ X v| :=
          Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hw1.trans hM) hMi)
          (mul_le_mul_of_nonneg_left (hw2.trans hM) hMi) (mul_nonneg hMi hs2) (by positivity)
    _ = 1 := by rw [inv_mul_cancel₀ hM0.ne']; ring

end YMFlow.M1.Kcompare
