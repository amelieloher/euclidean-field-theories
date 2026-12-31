module

public import YMFlow.M1.Proofs.Fluctuation.PullB
public import YMFlow.M1.Proofs.Fluctuation.FourA
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc03
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13

/-!
# The first variation `K·JB = T*K'B` (helper of Fluctuation)

`JB` minimizes the energy over all square summable fields, so `K JB = T̄*(B - T̄JB) = T̄*K'B`;
`K'B` is orthogonal to the gradients, so `T̄*K'B = T*K'B`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem quad_zero {L c : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * c) : L = 0 := by
  set d := |c| + 1 with hd
  have hd0 : 0 < d := by positivity
  have h1 := h (-L / d)
  have h2 : (-L / d) ^ 2 * c ≤ (-L / d) ^ 2 * |c| :=
    mul_le_mul_of_nonneg_left (le_abs_self c) (sq_nonneg _)
  have e : 2 * (-L / d) * L + (-L / d) ^ 2 * |c| = L ^ 2 * (|c| - 2 * d) / d ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ L ^ 2 * (|c| - 2 * d) / d ^ 2 := by linarith
  have h4 : 0 ≤ L ^ 2 * (|c| - 2 * d) := by
    have := mul_nonneg h3 (sq_nonneg d)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have h5 : |c| - 2 * d < 0 := by rw [hd]; linarith [abs_nonneg c]
  have h6 : L ^ 2 ≤ 0 := by nlinarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h6 (sq_nonneg L))

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

/-- The residual `B - T̄ JB = K'B` in `ℓ²`. -/
def res (B : Field ℤ ℝ) (hB : Memℓ2 B) : Lib.Misc.LL := Lib.Misc.ofF B hB - D.Top (D.jB B hB)

theorem energy_line (B : Field ℤ ℝ) (hB : Memℓ2 B) (a v : Lib.Misc.LL) (t : ℝ) :
    2 * stepEnergy p K B ⇑(a + t • v) - 2 * stepEnergy p K B ⇑a =
      2 * t * (inner ℝ v ((YMFlow.M1.Fluctuation.KData.op G) a) - inner ℝ (D.Top v) (Lib.Misc.ofF B hB - D.Top a)) +
        t ^ 2 * (inner ℝ v ((YMFlow.M1.Fluctuation.KData.op G) v) + ‖D.Top v‖ ^ 2) := by
  rw [(YMFlow.M1.Fluctuation.KData.energy_eq' G) p D.hb B hB, (YMFlow.M1.Fluctuation.KData.energy_eq' G) p D.hb B hB]
  have hT : TopP p D.hb = D.Top := rfl
  rw [hT]
  have e1 : Lib.Misc.ofF B hB - D.Top (a + t • v) = (Lib.Misc.ofF B hB - D.Top a) - t • D.Top v := by
    rw [map_add, map_smul]; abel
  rw [e1, map_add, map_smul]
  have hs : inner ℝ a ((YMFlow.M1.Fluctuation.KData.op G) v) = inner ℝ v ((YMFlow.M1.Fluctuation.KData.op G) a) := by
    rw [← (YMFlow.M1.Fluctuation.KData.op_symm G), real_inner_comm]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs]
  rw [real_inner_comm (D.Top v) (Lib.Misc.ofF B hB - D.Top a)]
  ring

include G in
/-- The first variation at the minimizer `JB`. -/
theorem first_var_inner (hg : TbGrad p) (B : Field ℤ ℝ) (hB : Memℓ2 B) (v : Lib.Misc.LL) :
    inner ℝ v ((YMFlow.M1.Fluctuation.KData.op G) (D.jB B hB)) = inner ℝ (D.Top v) (D.res B hB) := by
  have h : ∀ t : ℝ, 0 ≤ 2 * t * (inner ℝ v ((YMFlow.M1.Fluctuation.KData.op G) (D.jB B hB)) - inner ℝ (D.Top v) (D.res B hB)) +
      t ^ 2 * (inner ℝ v ((YMFlow.M1.Fluctuation.KData.op G) v) + ‖D.Top v‖ ^ 2) := fun t => by
    rw [res, ← D.energy_line G B hB]
    have h1 := (YMFlow.M1.Fluctuation.KData.stepInf_le G) p D.hb hg B hB _ (Lib.Misc.memℓ2_coe (D.jB B hB + t • v))
    rw [← D.stepEnergy_jB B hB] at h1
    linarith
  exact sub_eq_zero.1 (quad_zero h)

include G in
theorem first_var (hg : TbGrad p) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    (YMFlow.M1.Fluctuation.KData.op G) (D.jB B hB) = D.Tad (D.res B hB) := by
  set w := (YMFlow.M1.Fluctuation.KData.op G) (D.jB B hB) - D.Tad (D.res B hB)
  have h := D.first_var_inner G hg B hB w
  rw [D.Top_adj, ← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h))

end Setup

/-! ## Block constant extensions of finitely supported functions -/

theorem bar_support {b : ℕ} (hb : 1 ≤ b) (φ : Pt ℤ →₀ ℝ) (x : Pt ℤ) (hx : Lib.Misc.bar b ⇑φ x ≠ 0) :
    x ∈ (φ.support ×ˢ Lib.Misc.boxN b).image fun yr => coarseZ b yr.1 + yr.2 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine Finset.mem_image.2 ⟨(fun α => x α / (b : ℤ), fun α => x α % (b : ℤ)), ?_, ?_⟩
  · refine Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 hx, ?_⟩
    exact Fintype.mem_piFinset.2 fun α =>
      Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩
  · funext α
    simp only [coarseZ, Pi.add_apply]
    have := Int.emod_add_mul_ediv (x α) b
    linarith

/-- `φ̄`, finitely supported. -/
def barFin {b : ℕ} (hb : 1 ≤ b) (φ : Pt ℤ →₀ ℝ) : Pt ℤ →₀ ℝ := finOf (Lib.Misc.bar b ⇑φ) _ (bar_support hb φ)

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

include G in
/-- `K'B ⊥ ∇φ` for finitely supported `φ`. -/
theorem res_ortho (hg : TbGrad p) (B : Field ℤ ℝ) (hB : Memℓ2 B) (φ : Pt ℤ →₀ ℝ) :
    inner ℝ (Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ)) (D.res B hB) = 0 := by
  set ψ := barFin D.hb φ
  have h := D.first_var_inner G hg B hB (Lib.Misc.ofF (grad ⇑ψ) (memℓ2_grad ψ))
  rw [← (YMFlow.M1.Fluctuation.KData.op_symm G), (YMFlow.M1.Fluctuation.KData.op_grad G), inner_zero_left] at h
  have hT : D.Top (Lib.Misc.ofF (grad ⇑ψ) (memℓ2_grad ψ)) = Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ) := by
    ext e
    rw [← D.Tb_eq (grad ⇑ψ) (memℓ2_grad ψ), hg]
    show grad (fun y => Lib.Misc.bar p.b ⇑φ (coarseZ p.b y)) e = grad (⇑φ) e
    simp only [bar_coarse D.hb]
  rw [hT] at h
  exact h.symm

end Setup

/-! ## `T̄*` and `T*` on fields orthogonal to the gradients -/

theorem chiP_support (p : BlockParams) (hb : 1 ≤ p.b) (A : Link ℤ →₀ ℝ) (y : Pt ℤ)
    (hy : chiP p ⇑A y ≠ 0) :
    y ∈ (A.support ×ˢ ballLinks (p.R₀ * p.b)).image
      fun ef => fun α => (ef.1.1 α - ef.2.1 α) / (p.b : ℤ) := by
  unfold chiP at hy
  obtain ⟨f, hf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hA : A (f.1 + coarseZ p.b y, f.2) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  refine Finset.mem_image.2 ⟨((f.1 + coarseZ p.b y, f.2), f), Finset.mem_product.2
    ⟨Finsupp.mem_support_iff.2 hA, hf⟩, ?_⟩
  funext α
  simp only [Pi.add_apply, coarseZ, add_sub_cancel_left]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (show p.b ≠ 0 by omega))

/-- `χ_A`, finitely supported. -/
def chiF (p : BlockParams) (hb : 1 ≤ p.b) (A : Link ℤ →₀ ℝ) : Pt ℤ →₀ ℝ :=
  finOf (chiP p ⇑A) _ (chiP_support p hb A)

theorem TbKern_split (p : BlockParams) (f e : Link ℤ) :
    p.TbKern f e = Tker p.b p.r f e + grad (chiP p (unitField e)) f := by
  unfold BlockParams.TbKern
  rw [Tb_split]
  rfl

theorem kact_TbT (p : BlockParams) (hb : 1 ≤ p.b) (g : Field ℤ ℝ)
    (hortho : ∀ φ : Pt ℤ →₀ ℝ, ∑' f, grad ⇑φ f * g f = 0) :
    Lib.Misc.kact (Lib.Misc.ktr p.TbKern) g = (Tker p.b p.r).transpose.act g := by
  funext e
  have hu : unitField e = ⇑(Finsupp.single e (1 : ℝ)) := by
    rw [Finsupp.single_eq_pi_single]; rfl
  have hχ : chiP p (unitField e) = ⇑(chiF p hb (Finsupp.single e 1)) := by rw [hu]; rfl
  have h1 : Summable fun f => Tker p.b p.r f e * g f := by
    refine summable_of_ne_finset_zero (s := colT p.b p.r e) fun f hf => ?_
    have : Tker p.b p.r f e = 0 := by
      by_contra h; exact hf (mem_colT hb p.r h)
    rw [this, zero_mul]
  have h2 : Summable fun f => grad (chiP p (unitField e)) f * g f := by
    rw [hχ, grad_fin]
    refine summable_of_ne_finset_zero (s := (gradFin (chiF p hb (Finsupp.single e 1))).support)
      fun f hf => ?_
    rw [Finsupp.notMem_support_iff.1 hf, zero_mul]
  unfold Lib.Misc.kact Lib.Misc.ktr
  simp only [TbKern_split, add_mul]
  rw [h1.tsum_add h2, hχ, hortho, add_zero, act_eq_kact]
  rfl

end YMFlow.M1.Fluctuation
