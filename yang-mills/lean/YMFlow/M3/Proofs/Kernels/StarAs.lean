module

public import YMFlow.M3.Proofs.Kernels.StarDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# l.kernels, helper: calculus of matrix symbols for the star product

Smooth matrix functions on `Om`, the product rule for `pdM` at first and second order, the symmetry of the second
derivatives, and the derivatives of `M₁`.
-/

@[expose] public section

noncomputable section

open Set Filter

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Kernels

lemma contDiffOn_pdir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Dir → ℝ) → E}
    (h : ContDiffOn ℝ ∞ f Om) (v : Dir → ℝ) : ContDiffOn ℝ ∞ (fun k => fderiv ℝ f k v) Om := by
  have h1 : ContDiffOn ℝ ∞ (fun k => fderiv ℝ f k) Om := h.fderiv_of_isOpen isOpen_Om (by simp)
  exact h1.clm_apply contDiffOn_const

lemma differentiableAt_fderiv_of_Om {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Dir → ℝ) → E}
    (h : ContDiffOn ℝ ∞ f Om) {k : Dir → ℝ} (hk : k ∈ Om) : DifferentiableAt ℝ (fderiv ℝ f) k :=
  ((h.fderiv_of_isOpen isOpen_Om (m := ∞) (by simp)).differentiableOn (by simp) k hk).differentiableAt
    (isOpen_Om.mem_nhds hk)

lemma isSymm_of_Om {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Dir → ℝ) → E}
    (h : ContDiffOn ℝ ∞ f Om) {k : Dir → ℝ} (hk : k ∈ Om) (b c : Dir → ℝ) :
    fderiv ℝ (fun k => fderiv ℝ f k b) k c = fderiv ℝ (fun k => fderiv ℝ f k c) k b := by
  have hc : ContDiffAt ℝ 2 f k := (h.contDiffAt (isOpen_Om.mem_nhds hk)).of_le (le_infty 2)
  have hs := ContDiffAt.isSymmSndFDerivAt hc (by simp)
  have hd := differentiableAt_fderiv_of_Om h hk
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero,
    zero_add, ContinuousLinearMap.flip_apply]
  exact hs c b

section Calc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Smooth on `Om`. -/
def Sm (σ : (Dir → ℝ) → Matrix ι ι ℂ) : Prop := ContDiffOn ℝ ∞ σ Om

variable {F J : (Dir → ℝ) → Matrix ι ι ℂ} {k : Dir → ℝ}

lemma Sm.dAt (h : Sm F) (hk : k ∈ Om) : DifferentiableAt ℝ F k :=
  (h.differentiableOn (by simp) k hk).differentiableAt (isOpen_Om.mem_nhds hk)

lemma Sm.pdM (h : Sm F) (b : Dir) : Sm (pdM b F) := contDiffOn_pdir h _

lemma Sm.mul (hF : Sm F) (hJ : Sm J) : Sm fun k => F k * J k := ContDiffOn.mul hF hJ

lemma Sm.add (hF : Sm F) (hJ : Sm J) : Sm fun k => F k + J k := ContDiffOn.add hF hJ

lemma Sm.sub (hF : Sm F) (hJ : Sm J) : Sm fun k => F k - J k := ContDiffOn.sub hF hJ

lemma Sm.cmul (hF : Sm F) (M : Matrix ι ι ℂ) : Sm fun k => M * F k := contDiffOn_const.mul hF

lemma sm_const (M : Matrix ι ι ℂ) : Sm fun _ => M := contDiffOn_const

lemma pdM_mul_at (hF : DifferentiableAt ℝ F k) (hJ : DifferentiableAt ℝ J k) (b : Dir) :
    pdM b (fun k => F k * J k) k = pdM b F k * J k + F k * pdM b J k := by
  have h2 := hF.hasFDerivAt.mul' hJ.hasFDerivAt
  simp only [Kernels.pdM]
  refine (congrArg (fun L => L (Pi.single b 1)) h2.fderiv).trans ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  exact add_comm _ _

lemma pdM_add_at (hF : DifferentiableAt ℝ F k) (hJ : DifferentiableAt ℝ J k) (b : Dir) :
    pdM b (fun k => F k + J k) k = pdM b F k + pdM b J k := by
  exact congrArg (fun L => L (Pi.single b 1)) (fderiv_fun_add hF hJ)

lemma pdM_sub_at (hF : DifferentiableAt ℝ F k) (hJ : DifferentiableAt ℝ J k) (b : Dir) :
    pdM b (fun k => F k - J k) k = pdM b F k - pdM b J k := by
  exact congrArg (fun L => L (Pi.single b 1)) (fderiv_fun_sub hF hJ)

lemma pdM_cmul_at (hF : DifferentiableAt ℝ F k) (M : Matrix ι ι ℂ) (b : Dir) :
    pdM b (fun k => M * F k) k = M * pdM b F k := by
  have h2 := hF.hasFDerivAt.const_mul M
  simp only [Kernels.pdM]
  refine (congrArg (fun L => L (Pi.single b 1)) h2.fderiv).trans ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pdM_const (M : Matrix ι ι ℂ) (b : Dir) (k : Dir → ℝ) : pdM b (fun _ => M) k = 0 := by
  simp [Kernels.pdM]

lemma pdM_mul_on (hF : Sm F) (hJ : Sm J) (b : Dir) :
    EqOn (pdM b fun k => F k * J k) (fun k => pdM b F k * J k + F k * pdM b J k) Om := fun _ hk =>
  pdM_mul_at (hF.dAt hk) (hJ.dAt hk) b

lemma pdM2_mul (hF : Sm F) (hJ : Sm J) (b c : Dir) (hk : k ∈ Om) :
    pdM c (pdM b fun k => F k * J k) k = pdM c (pdM b F) k * J k + pdM b F k * pdM c J k +
      (pdM c F k * pdM b J k + F k * pdM c (pdM b J) k) := by
  rw [pdM_congr (pdM_mul_on hF hJ b) c hk,
    pdM_add_at (((hF.pdM b).mul hJ).dAt hk) ((hF.mul (hJ.pdM b)).dAt hk),
    pdM_mul_at ((hF.pdM b).dAt hk) (hJ.dAt hk), pdM_mul_at (hF.dAt hk) ((hJ.pdM b).dAt hk)]

/-- Symmetry of the second derivatives. -/
lemma pdM_comm (hF : Sm F) (b c : Dir) (hk : k ∈ Om) : pdM c (pdM b F) k = pdM b (pdM c F) k :=
  isSymm_of_Om hF hk _ _

/-- `Am` commutes with the derivatives of a function commuting with `Am`. -/
lemma pdM_commute {Am : Matrix ι ι ℂ} (hF : Sm F) (hA : ∀ k ∈ Om, Am * F k = F k * Am) (b : Dir) (hk : k ∈ Om) :
    Am * pdM b F k = pdM b F k * Am := by
  have h1 : EqOn (fun k => Am * F k) (fun k => F k * Am) Om := hA
  have h2 := pdM_congr h1 b hk
  rw [pdM_cmul_at (hF.dAt hk), pdM_mul_at (hF.dAt hk) (differentiableAt_const _), pdM_const] at h2
  simpa using h2

/-- The derivative of `M₁`. -/
lemma pdM_M1 (Am : Matrix ι ι ℂ) (hF : Sm F) (hJ : Sm J) (c : Dir) (hk : k ∈ Om) :
    pdM c (M1 Am F J) k = ((-(1 / 2 : ℂ)) • Am) * (pdM c (pdM 0 F) k * pdM 1 J k + pdM 0 F k * pdM c (pdM 1 J) k -
      (pdM c (pdM 1 F) k * pdM 0 J k + pdM 1 F k * pdM c (pdM 0 J) k)) := by
  have hd := (((hF.pdM 0).mul (hJ.pdM 1)).sub ((hF.pdM 1).mul (hJ.pdM 0)))
  have e : M1 Am F J = fun k => ((-(1 / 2 : ℂ)) • Am) * (pdM 0 F k * pdM 1 J k - pdM 1 F k * pdM 0 J k) := rfl
  rw [e, pdM_cmul_at (hd.dAt hk), pdM_sub_at (((hF.pdM 0).mul (hJ.pdM 1)).dAt hk) (((hF.pdM 1).mul (hJ.pdM 0)).dAt hk),
    pdM_mul_at ((hF.pdM 0).dAt hk) ((hJ.pdM 1).dAt hk), pdM_mul_at ((hF.pdM 1).dAt hk) ((hJ.pdM 0).dAt hk)]

lemma Sm.M1 (Am : Matrix ι ι ℂ) (hF : Sm F) (hJ : Sm J) : Sm (M1 Am F J) :=
  (((hF.pdM 0).mul (hJ.pdM 1)).sub ((hF.pdM 1).mul (hJ.pdM 0))).cmul _

end Calc

section Assoc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **The truncated star product** `(F⋆J)_n = Σ_{a+b+e=n} M_e(F_a,J_b)`, `n ≤ 2`. -/
def stp (Am : Matrix ι ι ℂ) (F J : ℕ → (Dir → ℝ) → Matrix ι ι ℂ) : ℕ → (Dir → ℝ) → Matrix ι ι ℂ
  | 0 => fun k => F 0 k * J 0 k
  | 1 => fun k => F 0 k * J 1 k + F 1 k * J 0 k + M1 Am (F 0) (J 0) k
  | 2 => fun k => F 0 k * J 2 k + F 1 k * J 1 k + F 2 k * J 0 k + M1 Am (F 0) (J 1) k + M1 Am (F 1) (J 0) k +
      M2 Am (F 0) (J 0) k
  | _ => fun _ => 0

variable {Am : Matrix ι ι ℂ} {F J K : ℕ → (Dir → ℝ) → Matrix ι ι ℂ} {k : Dir → ℝ}

omit [DecidableEq ι] in
lemma stp_assoc0 : stp Am (stp Am F J) K 0 k = stp Am F (stp Am J K) 0 k := by
  simp only [stp, mul_assoc]

lemma comm_smul {x y : Matrix ι ι ℂ} (h : Am * x = x * Am) (c : ℂ) :
    x * (c • (Am * y)) = c • (Am * (x * y)) := by
  rw [mul_smul_comm, ← mul_assoc, ← h, mul_assoc]

lemma stp_assoc1 (hF : ∀ a, Sm (F a)) (hJ : ∀ a, Sm (J a)) (hK : ∀ a, Sm (K a))
    (hA : ∀ a, ∀ k ∈ Om, Am * F a k = F a k * Am) (hk : k ∈ Om) :
    stp Am (stp Am F J) K 1 k = stp Am F (stp Am J K) 1 k := by
  simp only [stp, Kernels.M1]
  rw [pdM_mul_at ((hF 0).dAt hk) ((hJ 0).dAt hk), pdM_mul_at ((hF 0).dAt hk) ((hJ 0).dAt hk),
    pdM_mul_at ((hJ 0).dAt hk) ((hK 0).dAt hk), pdM_mul_at ((hJ 0).dAt hk) ((hK 0).dAt hk)]
  simp only [smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, comm_smul (hA 0 k hk)]
  module

lemma pdM_stp0 (hF : ∀ a, Sm (F a)) (hJ : ∀ a, Sm (J a)) (b : Dir) (hk : k ∈ Om) :
    pdM b (stp Am F J 0) k = pdM b (F 0) k * J 0 k + F 0 k * pdM b (J 0) k :=
  pdM_mul_at ((hF 0).dAt hk) ((hJ 0).dAt hk) b

lemma pdM2_stp0 (hF : ∀ a, Sm (F a)) (hJ : ∀ a, Sm (J a)) (b c : Dir) (hk : k ∈ Om) :
    pdM c (pdM b (stp Am F J 0)) k = pdM c (pdM b (F 0)) k * J 0 k + pdM b (F 0) k * pdM c (J 0) k +
      (pdM c (F 0) k * pdM b (J 0) k + F 0 k * pdM c (pdM b (J 0)) k) :=
  pdM2_mul (hF 0) (hJ 0) b c hk

lemma pdM_stp1 (hF : ∀ a, Sm (F a)) (hJ : ∀ a, Sm (J a)) (b : Dir) (hk : k ∈ Om) :
    pdM b (stp Am F J 1) k = pdM b (F 0) k * J 1 k + F 0 k * pdM b (J 1) k +
      (pdM b (F 1) k * J 0 k + F 1 k * pdM b (J 0) k) +
      ((-(1 / 2 : ℂ)) • Am) * (pdM b (pdM 0 (F 0)) k * pdM 1 (J 0) k + pdM 0 (F 0) k * pdM b (pdM 1 (J 0)) k -
        (pdM b (pdM 1 (F 0)) k * pdM 0 (J 0) k + pdM 1 (F 0) k * pdM b (pdM 0 (J 0)) k)) := by
  have e : stp Am F J 1 = fun k => (F 0 k * J 1 k + F 1 k * J 0 k) + M1 Am (F 0) (J 0) k := rfl
  rw [e, pdM_add_at ((((hF 0).mul (hJ 1)).add ((hF 1).mul (hJ 0))).dAt hk) (((hF 0).M1 Am (hJ 0)).dAt hk),
    pdM_add_at (((hF 0).mul (hJ 1)).dAt hk) (((hF 1).mul (hJ 0)).dAt hk),
    pdM_mul_at ((hF 0).dAt hk) ((hJ 1).dAt hk), pdM_mul_at ((hF 1).dAt hk) ((hJ 0).dAt hk),
    pdM_M1 Am (hF 0) (hJ 0) b hk]

lemma stp_assoc2 (hF : ∀ a, Sm (F a)) (hJ : ∀ a, Sm (J a)) (hK : ∀ a, Sm (K a))
    (hA : ∀ a, ∀ k ∈ Om, Am * F a k = F a k * Am) (hk : k ∈ Om) :
    stp Am (stp Am F J) K 2 k = stp Am F (stp Am J K) 2 k := by
  rw [stp.eq_3 Am (stp Am F J) K, stp.eq_3 Am F (stp Am J K)]
  beta_reduce
  unfold Kernels.M1 Kernels.M2
  rw [pdM_stp0 hF hJ 0 hk, pdM_stp0 hF hJ 1 hk, pdM_stp1 hF hJ 0 hk, pdM_stp1 hF hJ 1 hk,
    pdM2_stp0 hF hJ 0 0 hk, pdM2_stp0 hF hJ 1 1 hk, pdM2_stp0 hF hJ 1 0 hk,
    pdM_stp0 hJ hK 0 hk, pdM_stp0 hJ hK 1 hk, pdM_stp1 hJ hK 0 hk, pdM_stp1 hJ hK 1 hk,
    pdM2_stp0 hJ hK 0 0 hk, pdM2_stp0 hJ hK 1 1 hk, pdM2_stp0 hJ hK 1 0 hk]
  simp only [stp, Kernels.M1, Kernels.M2]
  rw [pdM_comm (hF 0) 0 1 hk, pdM_comm (hJ 0) 0 1 hk, pdM_comm (hK 0) 0 1 hk]
  have c0 := fun y c => comm_smul (y := y) (hA 0 k hk) c
  have c1 := fun y c => comm_smul (y := y) (hA 1 k hk) c
  have d0 := fun y c => comm_smul (y := y) (pdM_commute (hF 0) (hA 0) 0 hk) c
  have d1 := fun y c => comm_smul (y := y) (pdM_commute (hF 0) (hA 0) 1 hk) c
  have p0 : ∀ y, F 0 k * (Am * y) = Am * (F 0 k * y) := fun y => by rw [← mul_assoc, ← hA 0 k hk, mul_assoc]
  simp only [← Complex.coe_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_add, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    c0, c1, d0, d1, p0, smul_smul]
  module

/-! ## Units, congruence, cancellation -/

/-- The unit `1 + 0t + 0t²`. -/
def one3 : ℕ → (Dir → ℝ) → Matrix ι ι ℂ := fun n _ => if n = 0 then 1 else 0

omit [Fintype ι] in
lemma one3_zero : (one3 0 : (Dir → ℝ) → Matrix ι ι ℂ) = fun _ => 1 := by funext k; simp [one3]

omit [Fintype ι] in
lemma one3_succ (n : ℕ) : (one3 (n + 1) : (Dir → ℝ) → Matrix ι ι ℂ) = fun _ => 0 := by funext k; simp [one3]

omit [Fintype ι] [DecidableEq ι] in
lemma pdM_fun_const (M : Matrix ι ι ℂ) (b : Dir) : pdM b (fun _ : Dir → ℝ => M) = fun _ => 0 :=
  funext fun k => pdM_const M b k

lemma stp_one_left (n : ℕ) (hn : n ≤ 2) (k : Dir → ℝ) : stp Am one3 K n k = K n k := by
  interval_cases n <;> simp [stp, one3_zero, one3_succ, Kernels.M1, Kernels.M2, pdM_fun_const]

lemma stp_one_right (n : ℕ) (hn : n ≤ 2) (k : Dir → ℝ) : stp Am F one3 n k = F n k := by
  interval_cases n <;> simp [stp, one3_zero, one3_succ, Kernels.M1, Kernels.M2, pdM_fun_const]

omit [DecidableEq ι] in
lemma stp_congr {F' J' : ℕ → (Dir → ℝ) → Matrix ι ι ℂ} (hF : ∀ n, EqOn (F n) (F' n) Om)
    (hJ : ∀ n, EqOn (J n) (J' n) Om) (n : ℕ) : EqOn (stp Am F J n) (stp Am F' J' n) Om := fun k hk => by
  have d1 : ∀ (G G' : (Dir → ℝ) → Matrix ι ι ℂ), EqOn G G' Om → ∀ b, pdM b G k = pdM b G' k :=
    fun G G' h b => pdM_congr h b hk
  have d2 : ∀ (G G' : (Dir → ℝ) → Matrix ι ι ℂ), EqOn G G' Om → ∀ b c, pdM c (pdM b G) k = pdM c (pdM b G') k :=
    fun G G' h b c => pdM_congr (pdM_congr h b) c hk
  match n with
  | 0 => simp only [stp, hF 0 hk, hJ 0 hk]
  | 1 => simp only [stp, Kernels.M1, hF 0 hk, hF 1 hk, hJ 0 hk, hJ 1 hk, d1 _ _ (hF 0), d1 _ _ (hJ 0)]
  | 2 => simp only [stp, Kernels.M1, Kernels.M2, hF 0 hk, hF 1 hk, hF 2 hk, hJ 0 hk, hJ 1 hk, hJ 2 hk,
      d1 _ _ (hF 0), d1 _ _ (hJ 0), d1 _ _ (hF 1), d1 _ _ (hJ 1), d2 _ _ (hF 0), d2 _ _ (hJ 0)]
  | n + 3 => rfl

lemma eq_of_mul_left {q x y : Matrix ι ι ℂ} (hq : IsUnit q) (h : q * x = q * y) : x = y := by
  obtain ⟨u, rfl⟩ := hq
  have := congrArg (fun z => (↑u⁻¹ : Matrix ι ι ℂ) * z) h
  simpa [← mul_assoc] using this

/-- **Cancellation**: `q⋆Y = q⋆Z` with `q₀` invertible gives `Y = Z`. -/
lemma stp_inj {q Y Z : ℕ → (Dir → ℝ) → Matrix ι ι ℂ} (hq0 : ∀ k ∈ Om, IsUnit (q 0 k))
    (h : ∀ n ≤ 2, EqOn (stp Am q Y n) (stp Am q Z n) Om) : ∀ n ≤ 2, EqOn (Y n) (Z n) Om := by
  have h0 : EqOn (Y 0) (Z 0) Om := fun k hk => eq_of_mul_left (hq0 k hk) (h 0 (by norm_num) hk)
  have h1 : EqOn (Y 1) (Z 1) Om := fun k hk => by
    have e := h 1 (by norm_num) hk
    simp only [stp, Kernels.M1, h0 hk, pdM_congr h0 0 hk, pdM_congr h0 1 hk, add_left_inj] at e
    exact eq_of_mul_left (hq0 k hk) e
  have h2 : EqOn (Y 2) (Z 2) Om := fun k hk => by
    have e := h 2 (by norm_num) hk
    simp only [stp, Kernels.M1, Kernels.M2, h0 hk, h1 hk, pdM_congr h0 0 hk, pdM_congr h0 1 hk,
      pdM_congr h1 0 hk, pdM_congr h1 1 hk, pdM_congr (pdM_congr h0 0) 0 hk, pdM_congr (pdM_congr h0 1) 1 hk,
      pdM_congr (pdM_congr h0 1) 0 hk, add_left_inj] at e
    exact eq_of_mul_left (hq0 k hk) e
  intro n hn
  interval_cases n
  · exact h0
  · exact h1
  · exact h2

/-- **The right inverse is a left inverse.** -/
theorem stp_left_inv {q g : ℕ → (Dir → ℝ) → Matrix ι ι ℂ} (hq : ∀ a, Sm (q a)) (hg : ∀ a, Sm (g a))
    (hA : ∀ a, ∀ k ∈ Om, Am * q a k = q a k * Am) (hq0 : ∀ k ∈ Om, IsUnit (q 0 k))
    (hr : ∀ n, EqOn (stp Am q g n) (one3 n) Om) : ∀ n ≤ 2, EqOn (stp Am g q n) (one3 n) Om := by
  refine stp_inj (Am := Am) hq0 fun n hn k hk => ?_
  have e1 : stp Am q (stp Am g q) n k = stp Am (stp Am q g) q n k := by
    interval_cases n
    · exact stp_assoc0.symm
    · exact (stp_assoc1 hq hg hq hA hk).symm
    · exact (stp_assoc2 hq hg hq hA hk).symm
  rw [e1, stp_congr hr (fun _ _ _ => rfl) n hk, stp_one_left n hn, stp_one_right n hn]

/-- **Intertwining**: `q⋆V = V⋆q` and `g` the inverse of `q` give `g⋆V = V⋆g`. -/
theorem stp_intertwine {q g V : ℕ → (Dir → ℝ) → Matrix ι ι ℂ} (hq : ∀ a, Sm (q a)) (hg : ∀ a, Sm (g a))
    (hV : ∀ a, Sm (V a)) (hA : ∀ a, ∀ k ∈ Om, Am * q a k = q a k * Am)
    (hAV : ∀ a, ∀ k ∈ Om, Am * V a k = V a k * Am) (hq0 : ∀ k ∈ Om, IsUnit (q 0 k))
    (hr : ∀ n, EqOn (stp Am q g n) (one3 n) Om) (hqV : ∀ n, EqOn (stp Am q V n) (stp Am V q n) Om) :
    ∀ n ≤ 2, EqOn (stp Am g V n) (stp Am V g n) Om := by
  refine stp_inj (Am := Am) hq0 fun n hn k hk => ?_
  have e1 : stp Am q (stp Am g V) n k = stp Am (stp Am q g) V n k := by
    interval_cases n
    · exact stp_assoc0.symm
    · exact (stp_assoc1 hq hg hV hA hk).symm
    · exact (stp_assoc2 hq hg hV hA hk).symm
  have e2 : stp Am q (stp Am V g) n k = stp Am V (stp Am q g) n k := by
    have a1 : stp Am q (stp Am V g) n k = stp Am (stp Am q V) g n k := by
      interval_cases n
      · exact stp_assoc0.symm
      · exact (stp_assoc1 hq hV hg hA hk).symm
      · exact (stp_assoc2 hq hV hg hA hk).symm
    have a2 : stp Am (stp Am V q) g n k = stp Am V (stp Am q g) n k := by
      interval_cases n
      · exact stp_assoc0
      · exact stp_assoc1 hV hq hg hAV hk
      · exact stp_assoc2 hV hq hg hAV hk
    rw [a1, stp_congr hqV (fun _ _ _ => rfl) n hk, a2]
  rw [e1, e2, stp_congr hr (fun _ _ _ => rfl) n hk, stp_congr (fun _ _ _ => rfl) hr n hk,
    stp_one_left n hn, stp_one_right n hn]

end Assoc

end YMFlow.M3.Proofs.Kernels
