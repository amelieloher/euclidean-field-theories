module

public import YMFlow.M1.Proofs.Fe.LieG
public import YMFlow.M1.Proofs.Fe.Bound
import YMFlow.Lib.SUChart.SUChart08

public section

namespace YMFlow.M1.Fe

open YMFlow MvPolynomial MeasureTheory

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The Gaussian and kernel data of the proof: the moments of the coordinates of `Z^Λ` and the
row sums of `J^Λ`. -/
structure GData (jm : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (K : ℕ → ℝ) (CJ : ℝ) : Prop where
  zok : ZetaOK (zeta (b := b) (Lf := Lf) (N := N))
    (ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ))
  mom : ∀ (p : FreeT b Lf × LieIdx N) (l : ℕ),
    ∫ x, |zeta p x| ^ l ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)) ≤ K l
  K0 : ∀ l, 0 ≤ K l
  CJ0 : 0 ≤ CJ
  row : ∀ e, ∑ f, |jm e f| ≤ CJ

theorem abs_aco_le (A : Field (Torus Lf) (Lie N)) {R : ℝ} (hA : ∀ e, ‖A e‖ ≤ R)
    (p : FreeT b Lf × LieIdx N) : |aco A p| ≤ R := by
  unfold aco
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).norm_eq_one, one_mul]
  exact hA _

theorem abs_bco_le (B : Field (Torus Lc) (Lie N)) {R : ℝ} (hB : ∀ f, ‖B f‖ ≤ R)
    (q : Link (Torus Lc) × LieIdx N) : |bco B q| ≤ R := by
  unfold bco
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).norm_eq_one, one_mul]
  exact hB _

theorem abs_jb_le {jm : Link (Torus Lf) → Link (Torus Lc) → ℝ} {CJ R : ℝ} (h0 : 0 ≤ R)
    (hrow : ∀ e, ∑ f, |jm e f| ≤ CJ) (B : Field (Torus Lc) (Lie N)) (hB : ∀ f, ‖B f‖ ≤ R)
    (p : FreeT b Lf × LieIdx N) : |∑ q, Jmat (b := b) jm p q * bco B q| ≤ CJ * R := by
  rw [Jmat_sum]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).norm_eq_one, one_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun f _ => ?_) (?_ : ∑ f, |jm p.1.1 f| * R ≤ CJ * R)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow _) h0

variable {jm : Link (Torus Lf) → Link (Torus Lc) → ℝ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {K : ℕ → ℝ} {CJ : ℝ}

theorem T_bound (hG : GData (N := N) (b := b) jm Γ K CJ) (P : MvPolynomial (LocalVar b Lc Lf N) ℝ) {d : ℕ}
    (hd : P.totalDegree ≤ d) {R : ℝ} (hR : 0 ≤ R) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ R) (hB : ∀ f, ‖B f‖ ≤ R) :
    |∫ θ in (0 : ℝ)..1, ∫ x, eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ (aco A) (bco B)) P
        ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ))| ≤
      l1 P * Mb K d (R + CJ * R) R := by
  refine abs_interval_le fun θ hθ => ?_
  refine (bound_path (Jmat (b := b) jm) hG.zok K hG.mom hG.K0 (by have := hG.CJ0; positivity) hR P hd
    hθ (aco A) (bco B) (fun p => ?_) (fun q => abs_bco_le B hB q)).2
  exact add_le_add (abs_aco_le A hA p) (abs_jb_le hR hG.row B hB p)

theorem interp_norm_le (hG : GData (N := N) (b := b) jm Γ K CJ) (f : MvPolynomial (LocalVar b Lc Lf N) ℝ)
    {d : ℕ} (hd : f.totalDegree ≤ d) {ν : ℝ} (hν : 0 ≤ ν) (dist : LocalVar b Lc Lf N → ℕ)
    (hloc : LocalSum dist ν f) (e : Link (Torus Lf)) (he : ¬ inTreeT b e) (r : ℕ)
    (hr : ∀ a : LieIdx N, dist (Sum.inl (⟨e, he⟩, a)) = r) {R : ℝ} (hR : 0 ≤ R)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ R)
    (hB : ∀ f, ‖B f‖ ≤ R) :
    ‖interpG jm Γ f e A B‖ ≤ (Fintype.card (LieIdx N) : ℝ) * (d * Real.exp (-(ν * r))) *
      Mb K d (R + CJ * R) R := by
  refine (Lib.SUChart.norm_le_sum_inner _).trans ?_
  have : ∀ a : LieIdx N, |inner ℝ (lieBasis N a) (interpG jm Γ f e A B)| ≤
      d * Real.exp (-(ν * r)) * Mb K d (R + CJ * R) R := fun a => by
    rw [interp_inner jm Γ hG.zok f e he a A B]
    refine (T_bound hG _ (totalDegree_pderiv_le _ f hd) hR A B hA hB).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (Mb_ge_one K hG.K0
      (by have := hG.CJ0; positivity) hR d))
    have := hloc.l1_pderiv_le hν hd (Sum.inl (⟨e, he⟩, a))
    rwa [hr a] at this
  refine (Finset.sum_le_sum fun a _ => this a).trans ?_
  simp [Finset.sum_const, mul_assoc]

theorem aco_add (A A' : Field (Torus Lf) (Lie N)) :
    (aco (b := b) (A + A')) = aco A + aco A' := by
  funext p; simp [aco, inner_add_right]

theorem abs_aco_atLink (e' : Link (Torus Lf)) (X : Lie N) (p : FreeT b Lf × LieIdx N) :
    |aco (atLink e' X : Field (Torus Lf) (Lie N)) p| ≤ ‖X‖ := by
  classical
  unfold aco atLink
  by_cases h : p.1.1 = e'
  · simp only [h, Pi.single_eq_same]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).norm_eq_one, one_mul]
  · simp [h, norm_nonneg]

theorem sum_abs_aco_atLink (e' : Link (Torus Lf)) (he' : ¬ inTreeT b e') (X : Lie N) :
    ∑ p : FreeT b Lf × LieIdx N, |aco (atLink e' X : Field (Torus Lf) (Lie N)) p| ≤
      (Fintype.card (LieIdx N) : ℝ) * ‖X‖ := by
  classical
  rw [Fintype.sum_prod_type]
  have h1 : ∀ p1 : FreeT b Lf, ∑ a : LieIdx N, |aco (atLink e' X : Field (Torus Lf) (Lie N)) (p1, a)| ≤
      if p1 = ⟨e', he'⟩ then (Fintype.card (LieIdx N) : ℝ) * ‖X‖ else 0 := fun p1 => by
    by_cases h : p1 = ⟨e', he'⟩
    · rw [if_pos h]
      refine le_trans (Finset.sum_le_sum fun a _ => abs_aco_atLink e' X (p1, a)) ?_
      simp
    · rw [if_neg h]
      refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
      have : p1.1 ≠ e' := fun h' => h (Subtype.ext h')
      simp [aco, atLink, this]
  refine (Finset.sum_le_sum fun p1 _ => h1 p1).trans ?_
  simp

theorem interp_diff_le (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) {d : ℕ} (hd : f.totalDegree ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    (dist : LocalVar b Lc Lf N → ℕ) (hloc : LocalSum dist ν f) (e : Link (Torus Lf))
    (he : ¬ inTreeT b e) (r : ℕ) (hr : ∀ a : LieIdx N, dist (Sum.inl (⟨e, he⟩, a)) = r)
    (e' : Link (Torus Lf)) (he' : ¬ inTreeT b e') {R : ℝ} (hR : 0 ≤ R)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, ‖A e‖ ≤ R)
    (hB : ∀ f, ‖B f‖ ≤ R) (X : Lie N) (hX : ‖X‖ ≤ 1) :
    ‖interpG jm Γ f e (A + atLink e' X) B - interpG jm Γ f e A B‖ ≤
      ‖X‖ * ((Fintype.card (LieIdx N) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) *
        Mb K d (R + CJ * R + 1) R) := by
  have hc0 : 0 ≤ R + CJ * R + 1 := by have := hG.CJ0; positivity
  have hM1 := Mb_ge_one K hG.K0 hc0 hR d
  refine (Lib.SUChart.norm_le_sum_inner _).trans ?_
  have key : ∀ a : LieIdx N, |inner ℝ (lieBasis N a)
      (interpG jm Γ f e (A + atLink e' X) B - interpG jm Γ f e A B)| ≤
      ‖X‖ * ((Fintype.card (LieIdx N) : ℝ) * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) *
        Mb K d (R + CJ * R + 1) R) := fun a => by
    set P := pderiv (Sum.inl (⟨e, he⟩, a) : LocalVar b Lc Lf N) f with hP
    obtain ⟨q, hq⟩ := path_expect hG.zok (Jmat (b := b) jm) P
    have h1 := hq (aco (A + atLink e' X)) (bco B)
    have h2 := hq (aco A) (bco B)
    rw [inner_sub_right, interp_inner jm Γ hG.zok f e he a (A + atLink e' X) B,
      interp_inner jm Γ hG.zok f e he a A B,
      ← intervalIntegral.integral_sub (h1.2.1.intervalIntegrable _ _) (h2.2.1.intervalIntegrable _ _)]
    have hsub : ∀ θ : ℝ, ∫ x, eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ
        (aco (A + atLink e' X)) (bco B)) P
          ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)) -
        ∫ x, eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ (aco A) (bco B)) P
          ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)) =
        ∫ x, (eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ
          (aco (A + atLink e' X)) (bco B)) P -
          eval (pathVal (Jmat (b := b) jm) (fun p => zeta p x) θ (aco A) (bco B)) P)
          ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ)) := fun θ =>
      (integral_sub (h1.1 θ) (h2.1 θ)).symm
    simp_rw [hsub]
    refine abs_interval_le fun θ hθ => ?_
    have hinc := (incr_bound (Jmat (b := b) jm) hG.zok K hG.mom hG.K0 hc0 hR P
      (totalDegree_pderiv_le _ f hd) hθ (aco A) (bco B) (aco (atLink e' X : Field (Torus Lf) (Lie N)))
      (fun p => ?_) (fun q => abs_bco_le B hB q)).2
    · rw [aco_add] at *
      refine hinc.trans ?_
      have hl1 : ∀ p, l1 (pderiv (Sum.inl p : LocalVar b Lc Lf N) P) ≤
          (d : ℝ) ^ 2 * Real.exp (-(ν * r)) := fun p => by
        have := hloc.l1_pderiv2_le hν hd (Sum.inl (⟨e, he⟩, a)) (Sum.inl p)
        rwa [hr a] at this
      have hS0 : 0 ≤ ∑ p, |aco (atLink e' X : Field (Torus Lf) (Lie N)) p| *
          l1 (pderiv (Sum.inl p : LocalVar b Lc Lf N) P) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (l1_nonneg _)
      have hS : ∑ p, |aco (atLink e' X : Field (Torus Lf) (Lie N)) p| *
          l1 (pderiv (Sum.inl p : LocalVar b Lc Lf N) P) ≤
          (Fintype.card (LieIdx N) : ℝ) * ‖X‖ * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) := by
        refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hl1 p) (abs_nonneg _)).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_abs_aco_atLink e' he' X) (by positivity)
      calc (θ * ∑ p, |aco (atLink e' X : Field (Torus Lf) (Lie N)) p| *
              l1 (pderiv (Sum.inl p : LocalVar b Lc Lf N) P)) * Mb K d (R + CJ * R + 1) R
          ≤ ((Fintype.card (LieIdx N) : ℝ) * ‖X‖ * ((d : ℝ) ^ 2 * Real.exp (-(ν * r)))) *
              Mb K d (R + CJ * R + 1) R := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            calc θ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hθ.2 hS0
              _ = _ := one_mul _
              _ ≤ _ := hS
        _ = _ := by ring
    · have := abs_aco_le A hA p
      have := abs_aco_atLink (b := b) e' X p
      have := abs_jb_le hR hG.row B hB p
      linarith
  refine (Finset.sum_le_sum fun a _ => key a).trans ?_
  simp [Finset.sum_const]
  exact le_of_eq (by ring)

end YMFlow.M1.Fe
