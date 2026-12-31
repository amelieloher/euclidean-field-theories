module

public import YMFlow.M456.Proofs.MovingMoments.Hess
public import YMFlow.M456.Proofs.MovingMoments.Tree
public import YMFlow.M456.Proofs.MovingMoments.Steps

/-!
# l.movingmoments: the Hessian term of the energy of `𝖵`

For `2r < L/ℓ_m` the links `z + e`, `e ∈ Y_r`, are distinct, the torus field `F̃ = torusF z r f` has
`F̃(z + e) = f(e)`, and sums over the links of the torus of terms vanishing off `F̃` are sums over `Y_r`.
`Hess H(U)(𝖵,𝖵) = α^{-1} Hess H(U^♮)(F̃,F̃)` for a gauge invariant smooth `H` (13:268), and this differs from
`Σ_{e,e' ∈ Y_r} K(e,e')⟨f_e, f_{e'}⟩` by at most `Σ |f_e||f_{e'}| ‖[α^{-1}Hess H(U^♮)](e,e') - K(e,e')‖`, the
quantity of (e.rootmatrix) (13:270).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

theorem linkAt_injOn (z : Pt (Torus L)) {r : ℕ} (hr : 2 * r < (L : ℕ)) :
    Set.InjOn (linkAt z) {e : Link ℤ | InBox r e} := by
  intro e he e' he' h
  simp only [linkAt, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext ?_ h2
  funext k
  have hk := congrFun h1 k
  simp only [Pi.add_apply, proj, add_right_inj] at hk
  have hd : ((L : ℕ) : ℤ) ∣ e'.1 k - e.1 k := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hk
  have a1 := inCube_iff.mp he.1 k
  have a2 := inCube_iff.mp he'.1 k
  have hL : |e'.1 k - e.1 k| < ((L : ℕ) : ℤ) := by
    rw [abs_le] at a1 a2
    rw [abs_lt]
    constructor <;> omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hL)).symm

theorem torusF_linkAt (z : Pt (Torus L)) {r : ℕ} (hr : 2 * r < (L : ℕ)) (f : Field ℤ (Lie N))
    {e : Link ℤ} (he : InBox r e) : torusF z r f (linkAt z e) = f e := by
  simp only [torusF, Finset.sum_apply]
  rw [Finset.sum_eq_single e (fun e' he' hne => Pi.single_eq_of_ne
    (fun h => hne (linkAt_injOn z hr (YMFlow.Lib.Misc.mem_boxLinks.mp he') he h.symm)) _)
    (fun h => absurd (YMFlow.Lib.Misc.mem_boxLinks.mpr he) h), Pi.single_eq_same]

theorem torusF_eq_zero (z : Pt (Torus L)) (r : ℕ) (f : Field ℤ (Lie N)) (t : Link (Torus L))
    (ht : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, linkAt z e ≠ t) : torusF z r f t = 0 := by
  simp only [torusF, Finset.sum_apply]
  exact Finset.sum_eq_zero fun e he => Pi.single_eq_of_ne (ht e he).symm _

/-- A sum over the links of the torus of terms vanishing off `z + Y_r` is a sum over `Y_r`. -/
theorem sum_torus_eq_box {M : Type} [AddCommMonoid M] (z : Pt (Torus L)) {r : ℕ}
    (hr : 2 * r < (L : ℕ)) (g : Link (Torus L) → M)
    (hg : ∀ t, (∀ e ∈ YMFlow.Lib.Misc.boxLinks r, linkAt z e ≠ t) → g t = 0) :
    ∑ t, g t = ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, g (linkAt z e) := by
  have hinj : Set.InjOn (linkAt z) (YMFlow.Lib.Misc.boxLinks r : Set (Link ℤ)) := fun e he e' he' h =>
    linkAt_injOn z hr (YMFlow.Lib.Misc.mem_boxLinks.mp he) (YMFlow.Lib.Misc.mem_boxLinks.mp he') h
  rw [← Finset.sum_image (fun e he e' he' h => hinj he he' h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hg t fun e he h => ?_).symm
  exact ht (Finset.mem_image.mpr ⟨e, he, h⟩)

/-- The quadratic form of a matrix at `F̃` against a kernel on `Y_r`, block by block. -/
theorem abs_quad_box_sub_le (z : Pt (Torus L)) {r : ℕ} (hr : 2 * r < (L : ℕ))
    (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) (k : Link ℤ → Link ℤ → ℝ) (f : Field ℤ (Lie N)) :
    |∑ a, ∑ b, cmp (torusF z r f) a * cmp (torusF z r f) b * M a b -
        ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e')| ≤
      ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ *
        matOpNorm (blockOf M (linkAt z e) (linkAt z e') - k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
  classical
  set S : Set (Link ℤ) := {e | InBox r e}
  set ι := Function.invFunOn (linkAt (L := L) z) S
  have hι : ∀ e, InBox r e → ι (linkAt z e) = e := fun e he =>
    (linkAt_injOn z hr).leftInvOn_invFunOn he
  set F := torusF z r f
  have h := abs_quad_sub_le M (fun t t' => k (ι t) (ι t')) F
  have hF : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, F (linkAt z e) = f e := fun e he => torusF_linkAt z hr f (YMFlow.Lib.Misc.mem_boxLinks.mp he)
  have s1 : ∑ t, ∑ t', k (ι t) (ι t') * inner ℝ (F t) (F t') =
      ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e') := by
    rw [sum_torus_eq_box z hr]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [sum_torus_eq_box z hr]
      · refine Finset.sum_congr rfl fun e' he' => ?_
        rw [hι e (YMFlow.Lib.Misc.mem_boxLinks.mp he), hι e' (YMFlow.Lib.Misc.mem_boxLinks.mp he'), hF e he, hF e' he']
      · intro t ht
        rw [show F t = 0 from torusF_eq_zero z r f t ht, inner_zero_right, mul_zero]
    · intro t ht
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [show F t = 0 from torusF_eq_zero z r f t ht, inner_zero_left, mul_zero]
  have s2 : ∑ t, ∑ t', ‖F t‖ * ‖F t'‖ *
        matOpNorm (blockOf M t t' - k (ι t) (ι t') • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) =
      ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ *
        matOpNorm (blockOf M (linkAt z e) (linkAt z e') - k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) := by
    rw [sum_torus_eq_box z hr]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [sum_torus_eq_box z hr]
      · refine Finset.sum_congr rfl fun e' he' => ?_
        rw [hι e (YMFlow.Lib.Misc.mem_boxLinks.mp he), hι e' (YMFlow.Lib.Misc.mem_boxLinks.mp he'), hF e he, hF e' he']
      · intro t ht
        rw [show F t = 0 from torusF_eq_zero z r f t ht, norm_zero, mul_zero, zero_mul]
    · intro t ht
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [show F t = 0 from torusF_eq_zero z r f t ht, norm_zero, zero_mul, zero_mul]
  rw [s1, s2] at h
  exact h

/-- 13:268-270: `Hess H(U)(𝖵,𝖵) = c² Hess H(U^♮)(F,F)`, read by the matrix of `Hess H(U^♮)`. -/
theorem vHess_Vf_eq {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H) (hG : GaugeInv H) (c : ℝ)
    (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    HS.vHess H U (Vf c z R F U) = ∑ a, ∑ b, cmp F a * cmp F b *
      (c ^ 2 • formMat (fun B => HS.vHess H (rootedField z R U) B)) a b := by
  rw [vHess_Vf hG, vHess_eq_formMat hH]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [cmp_smul, cmp_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end YMFlow.M456.Proofs.MovingMoments
