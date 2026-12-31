module
public import SigmaModel.Proofs.Screen.Decrease.Adjoint
public import SigmaModel.Statements.Bg.Forms.Complex

/-! Complexification of the real cutoff test for L6055–L6068. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenDecrease

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

/-- The degree-wise complexification and its real-coordinate formula. -/
structure ComplexForms (ν : Measure (Config ι n)) where
  C : ∀ p, FormSp ℝ ν p × FormSp ℝ ν p → FormSp ℂ ν p
  bij : ∀ p, Function.Bijective (C p)
  ae : ∀ p V, ∀ᵐ q ∂ν, ∀ I, (C p V).val q I =
    (V.1.val q I : ℂ) + Complex.I * (V.2.val q I : ℂ)
  norm_sq : ∀ p V, ‖C p V‖ ^ 2 = ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2
  graph : ∀ p (w : ι → ℝ) (V : FormSp ℝ ν p × FormSp ℝ ν p)
    (T : FormSp ℝ ν (p + 1) × FormSp ℝ ν (p + 1)),
    (WithLp.toLp 2 (C p V, C (p+1) T) ∈ extGraph ℂ ν w p ↔
      WithLp.toLp 2 (V.1,T.1) ∈ extGraph ℝ ν w p ∧
      WithLp.toLp 2 (V.2,T.2) ∈ extGraph ℝ ν w p) ∧
    (GraphAdjoint (extGraph ℂ ν w p) (C (p+1) T) (C p V) ↔
      GraphAdjoint (extGraph ℝ ν w p) T.1 V.1 ∧
      GraphAdjoint (extGraph ℝ ν w p) T.2 V.2) ∧
    minPair (extGraph ℂ ν w p) (C p V) = WithLp.toLp 2
      (C p ((minPair (extGraph ℝ ν w p) V.1).fst, (minPair (extGraph ℝ ν w p) V.2).fst),
       C (p+1) ((minPair (extGraph ℝ ν w p) V.1).snd,
         (minPair (extGraph ℝ ν w p) V.2).snd))

namespace ComplexForms

variable (c : ComplexForms ν)

noncomputable def real (p : ℕ) (V : FormSp ℝ ν p) := c.C p (V, 0)

theorem real_ae (p : ℕ) (V : FormSp ℝ ν p) :
    ∀ᵐ q ∂ν, ∀ I, (c.real p V).val q I = (V.val q I : ℂ) := by
  filter_upwards [c.ae p (V, 0), Lp.coeFn_zero (Arr ℝ ι n p) 2 ν] with q hq hz I
  rw [real, hq I]
  change (V.val q I : ℂ) + Complex.I * (((0 : Lp (Arr ℝ ι n p) 2 ν) q I : ℝ) : ℂ) = _
  rw [hz]
  simp

theorem real_norm (p : ℕ) (V : FormSp ℝ ν p) : ‖c.real p V‖ = ‖V‖ := by
  have h := c.norm_sq p (V, 0)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem real_add (p : ℕ) (u v : FormSp ℝ ν p) :
    c.real p (u + v) = c.real p u + c.real p v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [c.real_ae p (u+v), c.real_ae p u, c.real_ae p v,
    Lp.coeFn_add u.val v.val, Lp.coeFn_add (c.real p u).val (c.real p v).val] with q h h₁ h₂ hr hc
  apply PiLp.ext
  intro I
  change (c.real p (u+v)).val q I = ((c.real p u).val + (c.real p v).val) q I
  rw [h I]
  change (((u.val + v.val) q I : ℝ) : ℂ) = _
  have hrI : (u.val + v.val) q I = u.val q I + v.val q I := congrArg (fun z => z I) hr
  have hcI : ((c.real p u).val + (c.real p v).val) q I =
      (c.real p u).val q I + (c.real p v).val q I := congrArg (fun z => z I) hc
  rw [hrI, hcI, Complex.ofReal_add, h₁ I, h₂ I]

theorem real_smul (p : ℕ) (a : ℝ) (u : FormSp ℝ ν p) :
    c.real p (a • u) = (a : ℂ) • c.real p u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [c.real_ae p (a • u), c.real_ae p u,
    Lp.coeFn_smul a u.val, Lp.coeFn_smul (a : ℂ) (c.real p u).val] with q h h₁ hr hc
  apply PiLp.ext
  intro I
  change (c.real p (a • u)).val q I = ((a : ℂ) • (c.real p u).val) q I
  rw [h I]
  change ((((a : ℝ) • u.val) q I : ℝ) : ℂ) = _
  have hrI : (a • u.val) q I = a * u.val q I := congrArg (fun z => z I) hr
  have hcI : ((a : ℂ) • (c.real p u).val) q I =
      (a : ℂ) * (c.real p u).val q I := congrArg (fun z => z I) hc
  rw [hrI, hcI, Complex.ofReal_mul, h₁ I]

theorem real_inner (p : ℕ) (u v : FormSp ℝ ν p) :
    ⟪c.real p u, c.real p v⟫_ℂ = (⟪u,v⟫_ℝ : ℂ) := by
  change ⟪(c.real p u).val, (c.real p v).val⟫_ℂ = (⟪u.val, v.val⟫_ℝ : ℂ)
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [c.real_ae p u, c.real_ae p v] with q hu hv
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro I _
  change (c.real p v).val q I * star ((c.real p u).val q I) = _
  rw [hu I, hv I, Complex.star_def, Complex.conj_ofReal]

theorem real_graph (p : ℕ) (w : ι → ℝ) (V : FormSp ℝ ν p) (T : FormSp ℝ ν (p+1))
    (h : WithLp.toLp 2 (V,T) ∈ extGraph ℝ ν w p) :
    WithLp.toLp 2 (c.real p V, c.real (p+1) T) ∈ extGraph ℂ ν w p :=
  (c.graph p w (V,0) (T,0)).1.mpr ⟨h, (extGraph ℝ ν w p).zero_mem⟩

theorem real_adjoint (p : ℕ) (w : ι → ℝ) (V : FormSp ℝ ν p) (T : FormSp ℝ ν (p+1))
    (h : GraphAdjoint (extGraph ℝ ν w p) T V) :
    GraphAdjoint (extGraph ℂ ν w p) (c.real (p+1) T) (c.real p V) :=
  (c.graph p w (V,0) (T,0)).2.1.mpr ⟨h, fun _ _ => by simp⟩

theorem real_hodge (p : ℕ) (w : ι → ℝ) (V : FormSp ℝ ν (p+1)) (D : PairSp ℝ ν p)
    (h : WithLp.toLp 2 (V,D) ∈ hodgeGraph ℝ ν w p) :
    WithLp.toLp 2 (c.real (p+1) V, WithLp.toLp 2 (c.real p D.fst, c.real (p+2) D.snd)) ∈
      hodgeGraph ℂ ν w p :=
  ⟨c.real_adjoint p w D.fst V h.1, c.real_graph (p+1) w V D.snd h.2⟩

theorem real_minPair_norm (p : ℕ) (w : ι → ℝ) (V : FormSp ℝ ν p) :
    ‖minPair (extGraph ℂ ν w p) (c.real p V)‖ = ‖minPair (extGraph ℝ ν w p) V‖ := by
  have hz : minPair (extGraph ℝ ν w p) 0 = 0 := by
    unfold minPair
    change (extGraph ℝ ν w p).starProjection 0 = 0
    exact map_zero _
  change ‖minPair (extGraph ℂ ν w p) (c.C p (V,0))‖ = _
  rw [(c.graph p w (V,0) (0,0)).2.2, hz]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.zero_fst, WithLp.zero_snd, c.norm_sq, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

theorem real_label (p : ℕ) (Φ : (Fin p → ι) → ℝ) (V V' : FormSp ℝ ν p)
    (h : IsLabelMul Φ V V') : IsLabelMul Φ (c.real p V) (c.real p V') := by
  filter_upwards [c.real_ae p V, c.real_ae p V', h] with q hq hq' he I
  rw [hq I, hq' I, he I, Complex.ofReal_mul]
  rfl


/-- The integral of a real array paired against real and imaginary form components. -/
theorem integral_complex_pair (p : ℕ) (W : Config ι n → Idx ι n p → ℝ)
    (hW : MemLp (fun q => arr (W q)) 2 ν) (u v : FormSp ℝ ν p) :
    (∫ q, ⟪arr (fun I => (W q I : ℂ)), (c.C p (u,v)).val q⟫_ℂ ∂ν) =
      (((∫ q, ⟪arr (W q), u.val q⟫_ℝ ∂ν) : ℝ) : ℂ) +
        Complex.I * (((∫ q, ⟪arr (W q), v.val q⟫_ℝ ∂ν) : ℝ) : ℂ) := by
  have he (z : FormSp ℝ ν p) :
      Integrable (fun q => ⟪arr (W q), z.val q⟫_ℝ) ν := by
    apply (L2.integrable_inner (hW.toLp _) z.val).congr
    filter_upwards [hW.coeFn_toLp] with q hq
    rw [hq]
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul]
  have hI : Integrable (fun q => (Complex.I * (⟪arr (W q), v.val q⟫_ℝ : ℂ))) ν :=
    ((he v).ofReal).const_mul _
  have hU : Integrable (fun q => (⟪arr (W q), u.val q⟫_ℝ : ℂ)) ν := (he u).ofReal
  rw [← integral_add hU hI]
  apply integral_congr_ae
  filter_upwards [c.ae p (u,v)] with q hq
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hq,
    arr, RCLike.ofReal_real_eq_id, id_eq, star_trivial, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  change ((u.val q I : ℂ) + Complex.I * (v.val q I : ℂ)) *
      star ((((√(p.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (W q I : ℂ)) = _
  rw [← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- A real source projected onto the forms agrees with the complex projection of its cast. -/
theorem real_cls (p : ℕ) (W : Config ι n → Idx ι n p → ℝ)
    (hW : MemLp (fun q => arr (W q)) 2 ν)
    (hWc : MemLp (fun q => arr (fun I => (W q I : ℂ))) 2 ν) :
    c.real p (cls ν W) = cls ν (fun q I => (W q I : ℂ)) := by
  have hpair (z : FormSp ℂ ν p) :
      ⟪c.real p (cls ν W), z⟫_ℂ = ⟪cls ν (fun q I => (W q I : ℂ)), z⟫_ℂ := by
    obtain ⟨⟨u,v⟩, rfl⟩ := (c.bij p).2 z
    rw [inner_cls_array hWc, c.integral_complex_pair p W hW,
      ← inner_cls_array hW u, ← inner_cls_array hW v]
    change ⟪(c.real p (cls ν W)).val, (c.C p (u,v)).val⟫_ℂ = _
    rw [L2.inner_def, show ⟪cls ν W, u⟫_ℝ = ⟪(cls ν W).val, u.val⟫_ℝ from rfl,
      show ⟪cls ν W, v⟫_ℝ = ⟪(cls ν W).val, v.val⟫_ℝ from rfl,
      L2.inner_def, L2.inner_def, ← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_const_mul]
    have hI : Integrable (fun q => (Complex.I *
        (⟪(cls ν W).val q, v.val q⟫_ℝ : ℂ))) ν :=
      ((L2.integrable_inner (cls ν W).val v.val).ofReal).const_mul _
    have hU : Integrable (fun q => (⟪(cls ν W).val q, u.val q⟫_ℝ : ℂ)) ν :=
      (L2.integrable_inner (cls ν W).val u.val).ofReal
    rw [← integral_add hU hI]
    apply integral_congr_ae
    filter_upwards [c.real_ae p (cls ν W), c.ae p (u,v)] with q hq hq'
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hq',
      star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    change ((u.val q I : ℂ) + Complex.I * (v.val q I : ℂ)) *
      star ((c.real p (cls ν W)).val q I) = _
    rw [hq I, Complex.star_def, Complex.conj_ofReal]
    ring
  apply sub_eq_zero.mp
  have h := hpair (c.real p (cls ν W) - cls ν (fun q I => (W q I : ℂ)))
  rw [← sub_eq_zero, ← inner_sub_left, inner_self_eq_zero] at h
  exact h


end ComplexForms

end SigmaModel.ScreenDecrease
