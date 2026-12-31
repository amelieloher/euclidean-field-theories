module

public import YMFlow.M3.Proofs.FieldEnergyS.LimF
public import YMFlow.Lib.Laplace.Laplace01

/-!
# l.fieldenergy, Part B: the sum of `f₂` over the translates, and the end (B:71-79)

If `F₂,m(B) = Σ_y E_m(θ_y B) + κ_m` near `B = 0` and the second derivatives of `F₂,m` converge to `K_{W₂} + aK_{W₀}`, then
`Σ_x f₂(e - x, e' - x) = K_{W₂} + aK_{W₀}` (`DFam.qF_sum`), and `2 e(A^{(1)}) = a` by the end step (`DFam.final`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

section One

variable {L : ℕ+}

/-- The translation as a linear map. -/
def trL (y : Pt (Torus L)) : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) (e.1 + y, e.2)

theorem trL_apply (y : Pt (Torus L)) (B : Field (Torus L) (Lie N)) : trL y B = translate y B := rfl

/-- The second derivative of a sum over the translates. -/
theorem dir_sum {E F : Field (Torus L) (Lie N) → ℝ} {κ : ℝ} (hE : ContDiffAt ℝ 2 E 0)
    (hF : ∀ᶠ B in 𝓝 0, F B = ∑ y : Pt (Torus L), E (translate y B) + κ) (es : Fin 2 → Link (Torus L)) (Ys : Fin 2 → Lie N) :
    dirDeriv F 0 es Ys = ∑ y : Pt (Torus L), fderiv ℝ (fderiv ℝ E) 0 (atLink ((es 0).1 - y, (es 0).2) (Ys 0))
      (atLink ((es 1).1 - y, (es 1).2) (Ys 1)) := by
  have h1 : ∀ y : Pt (Torus L), ContDiffAt ℝ 2 (fun B => E (0 + trL y B)) 0 := fun y =>
    ContDiffAt.comp (g := E) (f := fun B => 0 + trL y B) (0 : Field (Torus L) (Lie N))
      (by simpa using hE) (contDiffAt_const.add (trL y).contDiff.contDiffAt)
  have h2 : F =ᶠ[𝓝 0] fun B => ∑ y : Pt (Torus L), E (0 + trL y B) + κ := by
    filter_upwards [hF] with B hB
    rw [hB]
    simp only [zero_add, trL_apply]
  have h3 : ContDiffAt ℝ 2 (fun B => ∑ y : Pt (Torus L), E (0 + trL y B)) 0 := ContDiffAt.sum fun y _ => h1 y
  have h4 : ContDiffAt ℝ 2 F 0 := (h3.add contDiffAt_const).congr_of_eventuallyEq h2
  have h5 : (fun B : Field (Torus L) (Lie N) => ∑ y : Pt (Torus L), E (0 + trL y B) + κ) =
      (fun B => ∑ y : Pt (Torus L), E (0 + trL y B)) + fun _ => κ := rfl
  rw [YMFlow.Lib.Critical.dirDeriv_eq_iter h4, Filter.EventuallyEq.eq_of_nhds (h2.iteratedFDeriv ℝ 2),
    h5, iteratedFDeriv_add_apply h3 contDiffAt_const, iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, add_zero,
    iteratedFDeriv_fun_sum_apply fun y _ => h1 y, _root_.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : ∀ r, trL y (atLink (es r) (Ys r)) = atLink ((es r).1 - y, (es r).2) (Ys r) := fun r => by
    funext f
    simp only [trL_apply, translate, atLink, Pi.single_apply, Prod.ext_iff, eq_sub_iff_add_eq]
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine (φ := E) (p := 0) (trL y) (by simpa using hE),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero, iteratedFDeriv_two_apply,
    hs, hs]

end One

/-- The points. -/
def pLft {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) : YMFlow.Lib.Critical.Lft (Pt ℤ) fun m => Pt (Torus (L m)) where
  pr m x := proj (L m) x
  lf _ y := YMFlow.Lib.Torus.lft y
  pr_lf _ y := YMFlow.Lib.Torus.proj_lft y
  lf_ev x := YMFlow.Lib.Critical.lft_proj_ev hL x

variable {Lc : ℕ → ℕ+} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {θ θ' : ℝ}
  {E : ∀ m, Field (Torus (Lc m)) (Lie N) → ℝ} {e : (FLab N → ℝ) → ℝ} (h : DFam hL θ E e)
include h

/-- The bound of the second derivatives at two links. -/
theorem DFam.dec_at : ∃ C : ℝ, 0 ≤ C ∧ ∀ Ys : Fin 2 → Lie N, ∀ᶠ m in atTop, ∀ e e' : Link (Torus (Lc m)),
    |fderiv ℝ (fderiv ℝ (E m)) 0 (atLink e (Ys 0)) (atLink e' (Ys 1))| ≤
      C * (‖Ys 0‖ * ‖Ys 1‖) * Real.exp (-(θ * ((pdist e.1 0 : ℝ) + (pdist e'.1 0 : ℝ)))) := by
  obtain ⟨C, hC, hd⟩ := h.dec
  refine ⟨Fintype.card (LieIdx N × LieIdx N) * C, by positivity, fun Ys => ?_⟩
  filter_upwards [hd] with m hm e e'
  have hi : ∀ (α : LieIdx N) (Y : Lie N), |inner ℝ (lieBasis N α) Y| ≤ ‖Y‖ := fun α Y => by
    have h1 := abs_real_inner_le_norm (lieBasis N α) Y
    rwa [(lieBasis N).orthonormal.1, one_mul] at h1
  rw [D2_atLink]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (C * Real.exp (-(θ * ((pdist e.1 0 : ℝ) + (pdist e'.1 0 : ℝ)))) * (‖Ys 0‖ * ‖Ys 1‖)) fun p _ => ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring)))
  rw [abs_mul, abs_mul]
  exact mul_le_mul (hm (e, p.1) (e', p.2)) (mul_le_mul (hi _ _) (hi _ _) (abs_nonneg _) (norm_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hC (Real.exp_pos _).le)

/-- The sum over the translates converges to the sum of the limit form. -/
theorem DFam.sum_lim (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    Tendsto (fun m => ∑ y : Pt (Torus (Lc m)), fderiv ℝ (fderiv ℝ (E m)) 0
      (atLink ((projLink (Lc m) (es 0)).1 - y, (es 0).2) (Ys 0)) (atLink ((projLink (Lc m) (es 1)).1 - y, (es 1).2) (Ys 1)))
      atTop (𝓝 (∑' x : Pt ℤ, qF h.q (fun i => (es i).shiftBy x) Ys)) := by
  obtain ⟨C, hC, hd⟩ := h.dec_at
  have hθ := h.θ0
  set W : ℝ := C * (‖Ys 0‖ * ‖Ys 1‖) * Real.exp (θ * (pdist (es 0).1 0 : ℝ))
  have hW : 0 ≤ W := by positivity
  refine Tendsto.congr (fun m => tsum_fintype (L := SummationFilter.unconditional _) fun y : Pt (Torus (Lc m)) =>
    fderiv ℝ (fderiv ℝ (E m)) 0 (atLink ((projLink (Lc m) (es 0)).1 - y, (es 0).2) (Ys 0))
      (atLink ((projLink (Lc m) (es 1)).1 - y, (es 1).2) (Ys 1))) ?_
  refine (pLft hL).tannery (w := fun x => W * Real.exp (-(θ * (pdist x 0 : ℝ))))
    ((YMFlow.Lib.Ward.summable_exp_pdist hθ 0).mul_left W) (fun _ => by positivity) ?_ fun x => ?_
  · filter_upwards [hd Ys] with m hm y
    refine (hm _ _).trans ?_
    have e1 : pdist (YMFlow.Lib.Torus.lft y) 0 = pdist y 0 := YMFlow.Lib.Critical.pdist_lft y
    show _ ≤ W * Real.exp (-(θ * (pdist (YMFlow.Lib.Torus.lft y) 0 : ℝ)))
    rw [e1]
    simp only [W, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (norm_nonneg _)) hC
    rw [← Real.exp_add, Real.exp_le_exp]
    set x₀ := (projLink (Lc m) (es 0)).1
    have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps y x₀ 0
    have h2 : pdist y x₀ = pdist (x₀ - y) 0 := by
      rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps]
      unfold pdist; simp
    have h3 : pdist x₀ 0 ≤ pdist (es 0).1 0 := by
      have h4 := YMFlow.Lib.LatticeSym.pdist_proj_le (Lc m) (es 0).1 0
      have h0 : proj (Lc m) (0 : Pt ℤ) = 0 := by funext k; simp [proj]
      rwa [h0] at h4
    have h5 : (pdist y 0 : ℝ) ≤ pdist (x₀ - y) 0 + pdist (es 0).1 0 := by
      rw [h2] at h1; exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h6 : (0 : ℝ) ≤ pdist ((projLink (Lc m) (es 1)).1 - y) 0 := Nat.cast_nonneg _
    nlinarith
  · refine (h.qF_lim (fun i => (es i).shiftBy x) Ys).congr fun m => ?_
    simp only [projLink, Link.shiftBy, Lib.Misc.proj_sub, pLft]

omit h in
theorem shift_weight {θ C : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C) (x y z : Pt ℤ) :
    C * Real.exp (-(θ * ((pdist (y - x) 0 : ℝ) + pdist (z - x) 0))) ≤
      C * Real.exp (θ * (pdist y 0 : ℝ)) * Real.exp (-(θ * (pdist x 0 : ℝ))) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x y 0
  have h2 : pdist x y = pdist (y - x) 0 := by
    rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps]
    unfold pdist; simp
  have h5 : (pdist x 0 : ℝ) ≤ pdist (y - x) 0 + pdist y 0 := by rw [h2] at h1; exact_mod_cast h1
  have h6 : (0 : ℝ) ≤ pdist (z - x) 0 := Nat.cast_nonneg _
  nlinarith

theorem DFam.qF_shift_le : ∃ C : ℝ, ∀ (es : Fin 2 → Link ℤ) (x : Pt ℤ), ‖qF h.q fun i => (es i).shiftBy x‖ ≤
    C * Real.exp (θ * (pdist (es 0).1 0 : ℝ)) * Real.exp (-(θ * (pdist x 0 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := h.qF_bound
  exact ⟨C, fun es x => (hC fun i => (es i).shiftBy x).trans (shift_weight h.θ0.le hC0 x (es 0).1 (es 1).1)⟩

theorem DFam.qF_summable (es : Fin 2 → Link ℤ) : Summable fun x : Pt ℤ => ‖qF h.q fun i => (es i).shiftBy x‖ := by
  obtain ⟨C, hC⟩ := h.qF_shift_le
  exact ((YMFlow.Lib.Ward.summable_exp_pdist h.θ0 0).mul_left _).of_nonneg_of_le
    (fun _ => ContinuousMultilinearMap.opNorm_nonneg _) (hC es)

theorem DFam.qF_sum_apply (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    (∑' x : Pt ℤ, qF h.q fun i => (es i).shiftBy x) Ys = ∑' x : Pt ℤ, qF h.q (fun i => (es i).shiftBy x) Ys :=
  YMFlow.Lib.Laplace.tsum_apply_eq _ (h.qF_summable es) Ys

/-- **The end**: the coefficient at `A^{(1)}`. -/
theorem DFam.final (hFM : M2.FieldMaxwell.Stmt N) {X : Lie N} (hX : ‖X‖ = 1) {c c' : ℝ} {Cj Cj' : ℕ → ℝ}
    (W0 : LocalAction N c Cj) (W2 : LocalAction N c' Cj') (h0 : W0.HasMaxwell 1) (h2 : W2.HasMaxwell 0) (a : ℝ)
    (hg : ∀ m (φ : Pt (Torus (Lc m)) → Lie N) (A : Field (Torus (Lc m)) (Lie N)),
      fderiv ℝ (fderiv ℝ (E m)) 0 (grad φ) A = 0)
    {F : ∀ m, Field (Torus (Lc m)) (Lie N) → ℝ} {κ : ℕ → ℝ}
    (hF : ∀ m, ∀ᶠ B in 𝓝 0, F m B = ∑ y : Pt (Torus (Lc m)), E m (translate y B) + κ m)
    (hl : ∀ (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N), Tendsto (fun m => dirDeriv (F m) 0 (fun r => projLink (Lc m) (es r)) Ys)
      atTop (𝓝 (coverForm W2.a 2 one_le_two es Ys + a * coverForm W0.a 2 one_le_two es Ys))) :
    2 * e (fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ) = a := by
  obtain ⟨C, -, hC⟩ := h.qF_bound
  rw [h.qF_insert (θ' := θ / 2) (by have := h.θ0; positivity) (by linarith) (YMFlow.Lib.Critical.LG_A1 hX)]
  refine end_step hFM hX W0 W2 h0 h2 a (qF_symm h.q_symm) h.θ0 hC (h.qF_grad hg) fun es Ys => ?_
  rw [h.qF_sum_apply]
  refine tendsto_nhds_unique (h.sum_lim es Ys) ((hl es Ys).congr fun m => ?_)
  rw [dir_sum (h.sm m) (hF m)]
  rfl

end YMFlow.M3.Proofs.FieldEnergyS
