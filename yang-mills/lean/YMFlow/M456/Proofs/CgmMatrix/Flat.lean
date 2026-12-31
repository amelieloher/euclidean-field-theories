module

public import YMFlow.M456.Proofs.CgmMatrix.Delta
public import YMFlow.M456.Statements.Matrix
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.RR2

/-!
# c.matrix, helper: part (ii) and its case `q = 0`

At the flat field `H(exp A) = (S_m - S̄_m)(exp A) + 𝓡(β^{1/2}A) + Σ_{h ≤ q+1} β^{1-h} w_h(A) + const`, for the
perturbative flow of order `q + 1`; the three errors are at most `Cβ^{-q}` in the weighted row norm.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The row bound of the omitted terms at any field. -/
theorem delta_row (hO : YMFlow.M2.Omission.Difference N ε K) {D : ℝ} (hD : 1 ≤ D) {u : ℝ} (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (V : Field (Torus (F.side m)) (SU N)),
      ContDiffAt ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
        F.S m hm (expMul y V) - F.Sbar m hm (expMul y V)) 0 → ∀ e : Link (Torus (F.side m)),
      ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize (iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
        F.S m hm (expMul y V) - F.Sbar m hm (expMul y V)) 0) e f ≤ C * F.βs m ^ (-u) := by
  obtain ⟨C, hC⟩ := hO D hD u hu
  refine ⟨(Fintype.card (LieIdx N) : ℝ) ^ 2 * max C 0, by positivity, fun F m hm V hP e => ?_⟩
  have hβ : 0 ≤ F.βs m ^ (-u) := Real.rpow_nonneg (by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]) _
  rw [mul_assoc]
  refine bsize_row _ e fun a b => ?_
  refine grp_row (f := fun V => F.S m hm V - F.Sbar m hm V) hP e (by linarith)
    (mul_nonneg (le_max_right _ _) hβ) ?_ a b
  exact (hC F m hm V e 1 (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ))

/-- `y ↦ S̄_m(exp(y))` is the sum of `Sbar_eq`: regularity and second derivative at a point. -/
theorem Sbar_hess (hPer : YMFlow.M2.Remainder.Periodisation N ε K) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c Cj)
    (x : Field (Torus (F.side m)) (Lie N))
    (hW : ∀ h, ContDiffAt ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => (W h).onTorus (expField A)) x) :
    ContDiffAt ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) x ∧
    (∀ v, fderiv ℝ (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) x v =
      F.βs m ^ (1 / 2 : ℝ) * fderiv ℝ (remainderR F m hm W) (F.βs m ^ (1 / 2 : ℝ) • x) v +
        ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) *
          fderiv ℝ (fun A : Field (Torus (F.side m)) (Lie N) => (W h).onTorus (expField A)) x v) ∧
    ∀ v w, iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) x ![v, w] =
      F.βs m * iteratedFDeriv ℝ 2 (remainderR F m hm W) (F.βs m ^ (1 / 2 : ℝ) • x) ![v, w] +
        ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) *
          iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => (W h).onTorus (expField A)) x ![v, w] := by
  have hβ : 0 < F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
  have hR : ContDiffAt ℝ 2 (remainderR F m hm W) (F.βs m ^ (1 / 2 : ℝ) • x) :=
    ((YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hPer q c Cj F m hm W 0).1).of_le (by norm_num)).contDiffAt
  obtain ⟨h1, h2, h3⟩ := scaled (F.βs m ^ (1 / 2 : ℝ)) x hR
  have ht : (F.βs m ^ (1 / 2 : ℝ)) ^ 2 = F.βs m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
  rw [ht] at h3
  have e : (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) =
      (fun A => remainderR F m hm W (F.βs m ^ (1 / 2 : ℝ) • A)) +
        fun A => ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField A) :=
    funext fun A => Sbar_eq F m hm W A
  have hWs : ∀ h : Fin (q + 1), ContDiffAt ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) =>
      F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField A)) x := fun h => contDiffAt_const.mul (hW h)
  have hsum : ContDiffAt ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) =>
      ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField A)) x :=
    ContDiffAt.sum fun h _ => hWs h
  rw [e]
  refine ⟨h1.add hsum, fun v => ?_, fun v w => ?_⟩
  · rw [fderiv_add (h1.differentiableAt (by norm_num)) (hsum.differentiableAt (by norm_num)),
      add_apply, h2, fderiv_fun_sum fun h _ => (hWs h).differentiableAt (by norm_num), sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [fderiv_const_mul ((hW h).differentiableAt (by norm_num)), smul_apply, smul_eq_mul]
  · rw [iteratedFDeriv_add_apply h1 hsum, add_apply, h3, iteratedFDeriv_fun_sum_apply fun h _ => hWs h,
      sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have h5 : (fun A : Field (Torus (F.side m)) (Lie N) => F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField A)) =
      F.βs m ^ ((1 : ℝ) - h) • fun A : Field (Torus (F.side m)) (Lie N) => (W h).onTorus (expField A) := rfl
    rw [h5, iteratedFDeriv_const_smul_apply (hW h), smul_apply, smul_eq_mul]

theorem expMul_one_right {L : ℕ+} (y : Field (Torus L) (Lie N)) :
    expMul y (1 : Field (Torus L) (SU N)) = expField y := by
  funext e; simp [expMul, expField]

/-- The matrix of `Hess H(1)` is `D²[S(exp ·)](0)`. -/
theorem formMat_flat (hN : 2 ≤ N) (F : Flow K) (m : ℕ) (hm : F.Def m) (e f : Link (Torus (F.side m)))
    (a b : LieIdx N) : blockOf (formMat (vHess (F.energyAt m hm) 1)) e f a b =
      iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y 1)) 0
        ![atLink e (lieBasis N a), atLink f (lieBasis N b)] := by
  have hc := K.c_pos
  have h1 : vHess (F.energyAt m hm) 1 = fun B => iteratedFDeriv ℝ 2
      (YMFlow.Lib.Taylor.psiS (F.adm m hm)) 0 ![B, B] :=
    funext fun B => YMFlow.Lib.Taylor.vHess_eq_psiS hN hc (F.adm m hm) B
  have h2 : (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y 1)) = fun y =>
      YMFlow.Lib.Taylor.psiS (F.adm m hm) y + -(F.βs m * (F.adm m hm).W.onTorus (1 : Field (Torus (F.side m)) (SU N))) := by
    funext y
    simp only [expMul_one_right, Flow.S, Flow.Wt, Flow.Em, YMFlow.Lib.Taylor.psiS]
    ring
  have hψ := YMFlow.Lib.Taylor.contDiffAt_psiS (F.adm m hm)
  unfold blockOf formMat
  rw [h1, YMFlow.Lib.Taylor.bilinOf_hess hψ, h2,
    YMFlow.Lib.Taylor.iteratedFDeriv_add_const_at (i := 2) (by norm_num) hψ]
  rfl

/-- The forms `h ≤ q` of any perturbative flow of order `q' ≥ q` are those of the flow of order `q + 1`. -/
theorem forms_eq (hU : YMFlow.M2.FlowUnique K) {q q' : ℕ} (Fd₁ : YMFlow.M2.PertFlow K (q + 1))
    (Fd : YMFlow.M2.PertFlow K q') (hq : q ≤ q') (m : ℕ) {L : ℕ+} (β : ℝ) (e f : Link (Torus L)) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q' + 1) => (h : ℕ) ≤ q),
        β ^ (1 - (h : ℝ)) • perFormBlock L (coverForm (Fd.W m h).a 2 (by norm_num)) e f =
      ∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) •
        perFormBlock L (coverForm (Fd₁.W m h.castSucc).a 2 (by norm_num)) e f := by
  symm
  refine Finset.sum_bij (fun h _ => (⟨h, by omega⟩ : Fin (q' + 1))) (fun h _ => ?_)
    (fun h _ h' _ hh => Fin.ext (by simpa using hh)) (fun h hh => ?_) (fun h _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact ⟨⟨h, by omega⟩, Finset.mem_univ _, rfl⟩
  · have h2 := (hU (q + 1) q' _ _ _ _ _ _ _ _ Fd₁.isFlow Fd.isFlow).2 m h (by omega) (by omega) 2
      (by norm_num) (by omega)
    have e1 : (h.castSucc : Fin (q + 1 + 1)) = ⟨h, by omega⟩ := rfl
    rw [e1, h2]

/-- The sum of `β^{1-h}D²w_h(0)` in the entries. -/
theorem forms_entry {c : ℝ} {Cj : ℕ → ℝ} {n : ℕ} (W : Fin n → LocalAction N c Cj) {L : ℕ+} (β : ℝ)
    (e f : Link (Torus L)) (a b : LieIdx N) :
    (∑ h : Fin n, β ^ ((1 : ℝ) - h) • perFormBlock L (coverForm (W h).a 2 (by norm_num)) e f) a b =
      ∑ h : Fin n, β ^ ((1 : ℝ) - h) *
        iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => (W h).onTorus (expField A)) 0
          ![atLink e (lieBasis N a), atLink f (lieBasis N b)] := by
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, perFormBlock_eq, YMFlow.Lib.OneStep.psi_hess_atLink]

/-- The three errors at the flat field, entry by entry. -/
theorem flat_entry (hN : 2 ≤ N) (hPer : YMFlow.M2.Remainder.Periodisation N ε K) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 2) → LocalAction N c Cj) (e f : Link (Torus (F.side m)))
    (a b : LieIdx N) :
    ContDiffAt ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
      F.S m hm (expMul y 1) - F.Sbar m hm (expMul y 1)) 0 ∧
    (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f - ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) •
        perFormBlock (F.side m) (coverForm (W h.castSucc).a 2 (by norm_num)) e f) a b =
      iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
          F.S m hm (expMul y 1) - F.Sbar m hm (expMul y 1)) 0 ![atLink e (lieBasis N a), atLink f (lieBasis N b)] +
        F.βs m * iteratedFDeriv ℝ 2 (remainderR F m hm W) 0 ![atLink e (lieBasis N a), atLink f (lieBasis N b)] +
        F.βs m ^ (-(q : ℝ)) * iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) =>
          (W (Fin.last (q + 1))).onTorus (expField A)) 0 ![atLink e (lieBasis N a), atLink f (lieBasis N b)] := by
  obtain ⟨hS1, -, hS2⟩ := Sbar_hess hPer F m hm W 0 fun h => YMFlow.Lib.OneStep.psi_contDiffAt_zero _ _
  have hS := S_smooth F m hm 1
  have e0 : (fun y : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expMul y 1)) =
      fun y => F.Sbar m hm (expField y) := funext fun y => by rw [expMul_one_right]
  have hS1' : ContDiffAt ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expMul y 1)) 0 := by
    rw [e0]; exact hS1
  refine ⟨hS.sub hS1', ?_⟩
  have hsub : iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y 1)) 0 =
      iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
          F.S m hm (expMul y 1) - F.Sbar m hm (expMul y 1)) 0 +
        iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField y)) 0 := by
    rw [← e0, ← iteratedFDeriv_add_apply (hS.sub hS1') hS1']
    congr 1
    funext y
    simp
  rw [Matrix.sub_apply, formMat_flat hN, forms_entry (fun h : Fin (q + 1) => W h.castSucc), hsub, add_apply, hS2,
    Fin.sum_univ_castSucc, smul_zero]
  have hlast : (1 : ℝ) - ((Fin.last (q + 1) : Fin (q + 2)) : ℕ) = -(q : ℝ) := by
    rw [Fin.val_last]; push_cast; ring
  rw [hlast]
  simp only [Fin.val_castSucc]
  ring

/-- The norm of a block at the flat field. -/
theorem flat_block (hN : 2 ≤ N) (hPer : YMFlow.M2.Remainder.Periodisation N ε K) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 2) → LocalAction N c Cj) (e f : Link (Torus (F.side m))) :
    matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f - ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) •
        perFormBlock (F.side m) (coverForm (W h.castSucc).a 2 (by norm_num)) e f) ≤
      bsize (iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
          F.S m hm (expMul y 1) - F.Sbar m hm (expMul y 1)) 0) e f +
        F.βs m * bsize (iteratedFDeriv ℝ 2 (remainderR F m hm W) 0) e f +
        F.βs m ^ (-(q : ℝ)) * bsize (iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) =>
          (W (Fin.last (q + 1))).onTorus (expField A)) 0) e f := by
  have hβ : 0 < F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
  refine (Lib.Misc.matOpNorm_le _).trans ?_
  unfold bsize
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [(flat_entry hN hPer F m hm W e f a b).2]
  refine (abs_add_three _ _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (Real.rpow_pos_of_pos hβ _)]

/-- **Part (ii)** with the flow of order `q + 1` chosen before the constant. -/
theorem flat_core (hN : 2 ≤ N) (hE : YMFlow.M2.Energy.Orders N ε K)
    (hPer : YMFlow.M2.Remainder.Periodisation N ε K) (hO : YMFlow.M2.Omission.Difference N ε K)
    {q : ℕ} (Fd₁ : YMFlow.M2.PertFlow K (q + 1)) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ f, (1 + (ldist e f : ℝ)) ^ D * matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
        ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) •
          perFormBlock (F.side m) (coverForm (Fd₁.W m h.castSucc).a 2 (by norm_num)) e f) ≤
        C * F.βs m ^ (-(q : ℝ)) := by
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := delta_row hO hD (u := (q : ℝ)) (Nat.cast_nonneg q)
  obtain ⟨-, -, hR⟩ := hE (q + 1) Fd₁
  obtain ⟨C₂, h2⟩ := hR D hD (1 / 2) (by norm_num)
  obtain ⟨⟨C₃, hC₃, h3⟩, hcd⟩ := And.intro
    (kern_row (N := N) (Fd₁.W 0 0).c_pos Fd₁.Cj hD0) (sq_nonneg (Fintype.card (LieIdx N) : ℝ))
  set d2 : ℝ := (Fintype.card (LieIdx N) : ℝ) ^ 2 with hd2
  refine ⟨C₁ + d2 * max C₂ 0 + d2 * C₃, fun F m hm e => ?_⟩
  have hβ3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hβ : 0 < F.βs m := by linarith
  set β := F.βs m with hβd
  set TΔ := iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
          F.S m hm (expMul y 1) - F.Sbar m hm (expMul y 1)) 0 with hTΔ
  set TR := iteratedFDeriv ℝ 2 (remainderR F m hm (Fd₁.W m)) 0 with hTR
  set Tw := iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) =>
          (Fd₁.W m (Fin.last (q + 1))).onTorus (expField A)) 0 with hTw
  have hpq : 0 < β ^ (-(q : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hblock := fun f => flat_block hN hPer F m hm (Fd₁.W m) e f
  -- the rows
  have a₀ := Classical.choice (YMFlow.Lib.Misc.exists_idx hN)
  have r1 := h1 F m hm 1 (flat_entry hN hPer F m hm (Fd₁.W m) e e a₀ a₀).1 e
  have hexp : 0 ≤ β ^ (-(((q + 1 : ℕ) : ℝ) + 1) + 1 / 2) := Real.rpow_nonneg hβ.le _
  have hlog : 0 ≤ Real.log β ^ D := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have r2 : ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize TR e f ≤
      d2 * (max C₂ 0 * β ^ (-(((q + 1 : ℕ) : ℝ) + 1) + 1 / 2)) := by
    refine bsize_row TR e fun a b => ?_
    refine rem_row hPer F m hm (Fd₁.W m) hD0 (mul_nonneg (le_max_right _ _) hexp) ?_ 0
      (fun e => by simpa using hlog) e a b
    exact (h2 F m hm).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp))
  have r3 : ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize Tw e f ≤ d2 * C₃ := by
    refine bsize_row Tw e fun a b => le_trans (Finset.sum_le_sum fun f _ => ?_)
      (h3 (Fd₁.W m (Fin.last (q + 1))).toLocalTerms (F.side m) e)
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_weight _ hD0))
    have h := w_hess_le (Fd₁.W m (Fin.last (q + 1))).toLocalTerms (F.side m) e f (lieBasis N a) (lieBasis N b)
    rwa [(lieBasis N).orthonormal.1 a, (lieBasis N).orthonormal.1 b, one_mul, mul_one] at h
  have hpow : β * β ^ (-(((q + 1 : ℕ) : ℝ) + 1) + 1 / 2) ≤ β ^ (-(q : ℝ)) := by
    nth_rewrite 1 [← Real.rpow_one β]
    rw [← Real.rpow_add hβ]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    push_cast; linarith
  calc _ ≤ ∑ f, ((1 + (ldist e f : ℝ)) ^ D * bsize TΔ e f + β * ((1 + (ldist e f : ℝ)) ^ D * bsize TR e f) +
        β ^ (-(q : ℝ)) * ((1 + (ldist e f : ℝ)) ^ D * bsize Tw e f)) := by
        refine Finset.sum_le_sum fun f _ => ?_
        refine (mul_le_mul_of_nonneg_left (hblock f) (zero_le_one.trans (one_le_weight _ hD0))).trans
          (le_of_eq (by ring))
    _ = ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize TΔ e f + β * ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize TR e f +
        β ^ (-(q : ℝ)) * ∑ f, (1 + (ldist e f : ℝ)) ^ D * bsize Tw e f := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ C₁ * β ^ (-(q : ℝ)) + β * (d2 * (max C₂ 0 * β ^ (-(((q + 1 : ℕ) : ℝ) + 1) + 1 / 2))) +
        β ^ (-(q : ℝ)) * (d2 * C₃) :=
        add_le_add (add_le_add r1 (mul_le_mul_of_nonneg_left r2 hβ.le)) (mul_le_mul_of_nonneg_left r3 hpq.le)
    _ = C₁ * β ^ (-(q : ℝ)) + d2 * max C₂ 0 * (β * β ^ (-(((q + 1 : ℕ) : ℝ) + 1) + 1 / 2)) +
        d2 * C₃ * β ^ (-(q : ℝ)) := by ring
    _ ≤ C₁ * β ^ (-(q : ℝ)) + d2 * max C₂ 0 * β ^ (-(q : ℝ)) + d2 * C₃ * β ^ (-(q : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hcd (le_max_right C₂ 0))
        linarith
    _ = _ := by ring

theorem flat (hN : 2 ≤ N) (hE : YMFlow.M2.Energy.Orders N ε K)
    (hPer : YMFlow.M2.Remainder.Periodisation N ε K) (hO : YMFlow.M2.Omission.Difference N ε K)
    (hP : YMFlow.M2.PerturbativeForm K) : YMFlow.M456.CgmMatrix.Flat N ε K := by
  intro q D hD
  obtain ⟨Fd₁⟩ := hP.1 (q + 1) (by omega)
  obtain ⟨C, hC⟩ := flat_core hN hE hPer hO Fd₁ hD
  refine ⟨C, fun q' Fd hq F m hm e => le_trans (le_of_eq ?_) (hC F m hm e)⟩
  exact Finset.sum_congr rfl fun f _ => by rw [forms_eq hP.2 Fd₁ Fd hq m (F.βs m) e f]

theorem flatK (hN : 2 ≤ N) (hE : YMFlow.M2.Energy.Orders N ε K)
    (hPer : YMFlow.M2.Remainder.Periodisation N ε K) (hO : YMFlow.M2.Omission.Difference N ε K)
    (hP : YMFlow.M2.PerturbativeForm K) : YMFlow.M456.CgmMatrix.FlatK N ε K := by
  intro D hD
  haveI := YMFlow.Lib.Misc.exists_idx hN
  obtain ⟨Fd₁⟩ := hP.1 1 le_rfl
  obtain ⟨C, hC⟩ := flat_core (q := 0) hN hE hPer hO Fd₁ hD
  refine ⟨C, fun F m hm e => le_trans (le_of_eq ?_) ((hC F m hm e).trans (le_of_eq (by simp)))⟩
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 3
  ext a b
  have hk : (Fd₁.W m 0).kernel = Kseq K.params m := YMFlow.Lib.Laplace.kernel_eq Fd₁ m
  have h1 := (orthonormal_iff_ite.1 (lieBasis N).orthonormal) a b
  refine Eq.symm ((forms_entry (n := 0 + 1) (fun h => Fd₁.W m h.castSucc) (F.βs m) e f a b).trans
    ((Fin.sum_univ_one _).trans ?_))
  have h0 : ((0 : Fin 1).castSucc : Fin (0 + 1 + 1)) = 0 := rfl
  have h2 : (((0 : Fin 1) : ℕ) : ℝ) = 0 := by simp
  rw [YMFlow.Lib.OneStep.psi_hess_atLink, h1, h0, h2, hk, sub_zero, Real.rpow_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

end YMFlow.M456.Proofs.CgmMatrix
