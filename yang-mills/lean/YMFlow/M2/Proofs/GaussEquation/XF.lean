module

public import YMFlow.M2.Proofs.GaussEquation.HS3
public import YMFlow.M2.Proofs.GaussEquation.PartI
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor09

/-!
# x.gaussequation, helper: the vector field `𝖷^f` and its divergence (09:129-133)

`𝖷^f = Γ (f_{[e]})_e` is the image of `Fb = (f_{[e]})_{e ∉ 𝒯}` under the linear map `Lx = Γ·`; so `𝖷^f ∘ zeroTree` is
`C¹` and grows at most polynomially with its derivative. At a field `A` which vanishes on `𝒯`, with `MΓ = 1` on the
free links, `⟨M(A-JB), 𝖷^f⟩ - Σ_e ∂_e·𝖷^f_e = f(A) - E f(JB+Z)` by (e.interpolation) (`div_Xf`).
-/

@[expose] public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

section Generic

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ι : Type} [Fintype ι]

omit [NormedSpace ℝ E] [NormedSpace ℝ W] in
theorem PG.pi {g : E → ι → W} (h : ∀ i, PG (fun x => g x i)) : PG g := by
  have hs : PG (fun x => ∑ i, ‖g x i‖) :=
    PG.sum _ fun i _ => (h i).of_le 1 zero_le_one fun x => by simp
  refine hs.of_le 1 zero_le_one fun x => ?_
  have h0 : 0 ≤ ∑ i, ‖g x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  rw [one_mul, Real.norm_of_nonneg h0]
  exact (pi_norm_le_iff_of_nonneg h0).2 fun i =>
    Finset.single_le_sum (f := fun j => ‖g x j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem PG_fderiv_pi {g : E → ι → W} (hd : ∀ i, Differentiable ℝ (fun x => g x i))
    (h1 : ∀ i, PG (fderiv ℝ (fun x => g x i))) : PG (fderiv ℝ g) := by
  have hfd : ∀ x, fderiv ℝ g x = ContinuousLinearMap.pi fun i => fderiv ℝ (fun x => g x i) x :=
    fun x => (hasFDerivAt_pi.2 fun i => (hd i x).hasFDerivAt).fderiv
  have hs : PG (fun x => ∑ i, ‖fderiv ℝ (fun x => g x i) x‖) :=
    PG.sum _ fun i _ => (h1 i).of_le 1 zero_le_one fun x => by simp
  refine hs.of_le 1 zero_le_one fun x => ?_
  have h0 : 0 ≤ ∑ i, ‖fderiv ℝ (fun x => g x i) x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  rw [one_mul, Real.norm_of_nonneg h0, hfd x]
  exact ContinuousLinearMap.norm_pi_le_of_le (fun i => Finset.single_le_sum
    (f := fun j => ‖fderiv ℝ (fun x => g x j) x‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)) h0

end Generic

/-- `v ↦ Γv`, `(Γv)_e = Σ_{e'} Γ(e,e') v_{e'}`. -/
def Lx (N : ℕ) (Γ : Link (Torus L) → Link (Torus L) → ℝ) :
    Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e => ∑ e', Γ e e' •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e'

theorem Lx_apply (Γ : Link (Torus L) → Link (Torus L) → ℝ) (v : Field (Torus L) (Lie N))
    (e : Link (Torus L)) : Lx N Γ v e = ∑ e', Γ e e' • v e' := by
  simp [Lx]

open Classical in
/-- `(f_{[e]})_e` on the free links, `0` on `𝒯`. -/
def Fb (b : ℕ) (Γ : Link (Torus L) → Link (Torus L) → ℝ) (J : Link (Torus L) → Link (Torus Lc) → ℝ)
    (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
    (A : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) :=
  fun e => if inTreeT b e then 0 else fBracket Γ J f e A B

theorem Fb_free {Γ : Link (Torus L) → Link (Torus L) → ℝ} {J : Link (Torus L) → Link (Torus Lc) → ℝ}
    {f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ} {B : Field (Torus Lc) (Lie N)}
    (A : Field (Torus L) (Lie N)) (e : FreeT b L) : Fb b Γ J f B A e.1 = fBracket Γ J f e.1 A B := by
  simp [Fb, e.2]

theorem Fb_tree {Γ : Link (Torus L) → Link (Torus L) → ℝ} {J : Link (Torus L) → Link (Torus Lc) → ℝ}
    {f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ} {B : Field (Torus Lc) (Lie N)}
    (A : Field (Torus L) (Lie N)) {e : Link (Torus L)} (he : inTreeT b e) : Fb b Γ J f B A e = 0 := by
  simp [Fb, he]

section Setting

variable {Γ : Link (Torus L) → Link (Torus L) → ℝ}
  (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
  (hsym : ∀ e e', Γ e e' = Γ e' e)
  (J : Link (Torus L) → Link (Torus Lc) → ℝ)
  (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
  (hJ : ∀ e, inTreeT b e → applyJT J B e = 0)
  {C : ℝ} {q : ℕ} (hh : ContDiff ℝ 2 (fun A => f (zeroTree b A) B))
  (h1 : Lib.Taylor.PB (fderiv ℝ (fun A => f (zeroTree b A) B)) C q)
  (hC : 0 ≤ C) (h2 : Lib.Taylor.PB2 (fun A => f (zeroTree b A) B) C q)

include hΓt hsym in
theorem Xf_eq (A : Field (Torus L) (Lie N)) : XfField Γ J f A B = Lx N Γ (Fb b Γ J f B A) := by
  funext e
  rw [Lx_apply]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases he' : inTreeT b e'
  · rw [hsym, hΓt e' he', zero_smul, zero_smul]
  · rw [Fb_free A ⟨e', he'⟩]

include hΓt hsym in
theorem Xf_free (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    XfField Γ J f A B e = ∑ e'' : FreeT b L, Γ e e''.1 • fBracket Γ J f e''.1 A B :=
  Lib.Series.sum_free b (fun e'' => Γ e e'' • fBracket Γ J f e'' A B) fun e'' he'' => by
    rw [hsym, hΓt e'' he'', zero_smul]

include hS hΓt J hJ hh h1 hC h2 in
/-- `Fb ∘ zeroTree` is `C¹` with polynomial bounds. -/
theorem Fb_facts : ContDiff ℝ 1 (fun A => Fb b Γ J f B (zeroTree b A)) ∧
    PG (fun A => Fb b Γ J f B (zeroTree b A)) ∧ PG (fderiv ℝ (fun A => Fb b Γ J f B (zeroTree b A))) := by
  have hcomp : ∀ e, ContDiff ℝ 1 (fun A => Fb b Γ J f B (zeroTree b A) e) ∧
      PG (fun A => Fb b Γ J f B (zeroTree b A) e) ∧
      PG (fderiv ℝ (fun A => Fb b Γ J f B (zeroTree b A) e)) := by
    intro e
    by_cases he : inTreeT b e
    · have h0 : (fun A => Fb b Γ J f B (zeroTree b A) e) = fun _ => 0 :=
        funext fun A => Fb_tree _ he
      rw [h0, fderiv_fun_const]
      exact ⟨contDiff_const, ⟨0, 0, fun x => by simp⟩, ⟨0, 0, fun x => by
        rw [Pi.zero_apply, zero_mul]; exact le_of_eq ContinuousLinearMap.opNorm_zero⟩⟩
    · have h0 : (fun A => Fb b Γ J f B (zeroTree b A) e) =
          fun A => fBracket Γ J f e (zeroTree b A) B := funext fun A => Fb_free _ ⟨e, he⟩
      rw [h0]
      have hc : ContDiff ℝ 1 (fun A => fBracket Γ J f e (zeroTree b A) B) :=
        contDiff_fBracket_zt hS hΓt J f B hJ hh h1 hC h2 ⟨e, he⟩
      obtain ⟨C', k, hb⟩ := bound_fBracket hS hΓt J f B hJ hh h1 hC h2 ⟨e, he⟩
      have hb0 : ∀ A : Field (Torus L) (Lie N), (∀ e'', inTreeT b e'' → A e'' = 0) →
          ‖fBracket Γ J f e A B‖ ≤ C' * (1 + ‖A‖) ^ k := fun A hA => (hb A hA).1
      have hb1 : ∀ A : Field (Torus L) (Lie N), (∀ e'', inTreeT b e'' → A e'' = 0) →
          ‖fderiv ℝ (fun A' => fBracket Γ J f e (zeroTree b A') B) A‖ ≤ C' * (1 + ‖A‖) ^ k :=
        fun A hA => (hb A hA).2
      have hC' : 0 ≤ C' := by
        have := hb0 0 fun _ _ => rfl
        rw [norm_zero, add_zero, one_pow, mul_one] at this
        exact (norm_nonneg _).trans this
      exact ⟨hc, PG_zt (g := fun A => fBracket Γ J f e A B) hC' hb0,
        PG_fderiv_zt (g := fun A => fBracket Γ J f e A B) (hc.differentiable one_ne_zero) hC' hb1⟩
  refine ⟨contDiff_pi.2 fun e => (hcomp e).1, PG.pi fun e => (hcomp e).2.1,
    PG_fderiv_pi (fun e => ((hcomp e).1.differentiable one_ne_zero)) fun e => (hcomp e).2.2⟩

include hS hΓt hsym J hJ hh h1 hC h2 in
/-- `𝖷^f ∘ zeroTree` is `C¹` with polynomial bounds (09:133). -/
theorem Xf_facts : ContDiff ℝ 1 (fun A => XfField Γ J f (zeroTree b A) B) ∧
    PG (fun A => XfField Γ J f (zeroTree b A) B) ∧
    PG (fderiv ℝ (fun A => XfField Γ J f (zeroTree b A) B)) := by
  have hfun : (fun A => XfField Γ J f (zeroTree b A) B) =
      fun A => Lx N Γ (Fb b Γ J f B (zeroTree b A)) := funext fun A => Xf_eq hΓt hsym J f B _
  obtain ⟨hc, h0, h1'⟩ := Fb_facts hS hΓt J f B hJ hh h1 hC h2
  rw [hfun]
  exact ⟨(Lx N Γ).contDiff.comp hc, h0.clm _, PG_fderiv_clm_comp _ (hc.differentiable one_ne_zero) h1'⟩

end Setting

end YMFlow.M2.Proofs.GaussEquation
