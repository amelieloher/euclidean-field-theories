module

public import YMFlow.Lib.Taylor.PI1

/-!
# l.annulus, helper: the ghost vertex `𝒟_i` at every `t` (B:275, B:982)

At `U^{(t)}` in transport coordinates the derivative at `A = 0` of `A ↦ 𝒟(A)φ` at the link `k` in the direction
`Y` at the link `k` is `½[Y, P(Z)]`, `P` the transport of the values `Z` of `φ` at the ends of `k` to the midpoint
(`Gd_one_t`; at `t = 0` this is `Lib.Taylor.Gd_one`). Every other link gives `0`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.Taylor

variable {N : ℕ}

/-- The values of `φ = Z1_x` at the ends of `k`, the second one conjugated by `U_k`. -/
def endsU (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : Lie N × Lie N :=
  ((Pi.single x Z : Pt ℤ → Lie N) k.1, adSU (magField X t k) ((Pi.single x Z : Pt ℤ → Lie N) k.tgt))

lemma MY_eq_cZ (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (s : ℝ) (Y : Lie N) :
    MY X t x Z k (s, Y) = ((cZ (endsU X t x Z k) Y s : SU N) : YMFlow.Lib.SUChart.Mat N) := by
  rw [cZ_val]
  unfold MY endsU
  set U := magField X t k
  set Z₂ := (Pi.single x Z : Pt ℤ → Lie N) k.tgt
  have h1 : ((U : SU N) : YMFlow.Lib.SUChart.Mat N) * NormedSpace.exp (s • Z₂.mat) *
      star ((U : SU N) : YMFlow.Lib.SUChart.Mat N) = NormedSpace.exp (s • (adSU U Z₂).mat) := by
    rw [← YMFlow.Lib.SUChart.expSU_smul_mat, ← YMFlow.Lib.SUChart.expSU_smul_mat, ← YMFlow.Lib.SUChart.adSU_smul,
      ← Submonoid.coe_mul, YMFlow.Lib.SUChart.mul_expSU, Submonoid.coe_mul, mul_assoc,
      YMFlow.Lib.SUChart.self_mul_star_SU, mul_one]
  simp only []
  rw [← h1, EL]
  simp only [mul_assoc]

/-- **`𝒟(A)φ` near `A = 0`** at every `t`: `Υ(m_k,x_k)w_{(Z₁,U_kZ₂U_k⁻¹)}(A'_k)`. -/
lemma transDA_t (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (k : Link ℤ)
    (hA : GoodA (trA X t A k)) :
    transDA X t A (Pi.single x Z) k = matAct (Upsilon X t (midpt k) (ptR k.1)) (ww (endsU X t x Z k) (trA X t A k)) := by
  rw [transDA_eq_FY, ← (hA.hasDerivAt_log (endsU X t x Z k)).deriv]
  congr 2
  funext s
  unfold FY
  rw [MY_eq_cZ]

/-- **`Gd` with one direction at every `t`.** -/
lemma Gd_one_t (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    Gd X t x Z k γ [(e, Y)] = if k = e then
      (1 / 2 : ℝ) * inner ℝ (lieBasis N γ) (matAct (Upsilon X t (midpt k) (ptR k.1))
        (YMFlow.Lib.SUChart.br (matAct (Upsilon X t (ptR k.1) (midpt k)) Y)
          ((endsU X t x Z k).1 + (endsU X t x Z k).2))) else 0 := by
  set V : Lie N := matAct (Upsilon X t (ptR k.1) (midpt k)) ((Pi.single e Y : Field ℤ (Lie N)) k) with hV
  set M := Upsilon X t (midpt k) (ptR k.1)
  set Z' := endsU X t x Z k
  have h1 := hasDerivAt_dD_cons (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single x Z) k)) 0 (e, Y) []
    (D_SmL X t x Z k γ _ _)
  simp only [dD_nil, zero_add] at h1
  have hl : HasDerivAt (fun s : ℝ => s • V) V 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const V
  have hw : HasFDerivAt (ww Z') (fderiv ℝ (ww Z') 0) ((0 : ℝ) • V) := by
    rw [zero_smul]; exact ((contDiffAt_ww _ 1).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (innerSL ℝ (lieBasis N γ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((YMFlow.Lib.SUChart.matActLin M).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hw.comp_hasDerivAt (0 : ℝ) hl))
  have hg : ∀ᶠ s in 𝓝 (0 : ℝ), GoodA (s • V) := by
    have ht : Tendsto (fun s : ℝ => s • V) (𝓝 0) (𝓝 0) := by
      have := hl.continuousAt.tendsto; rwa [zero_smul] at this
    exact ht.eventually eventually_good
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hg.mono fun s hs => ?_))
  · unfold Gd
    rw [h3]
    simp only [innerSL_apply_apply]
    rw [dww_at_zero]
    split_ifs with hk
    · rw [hV, hk, Pi.single_eq_same]
      show inner ℝ (lieBasis N γ) (matAct M _) = _
      rw [YMFlow.Lib.SUChart.matAct_smul, inner_smul_right]
    · rw [hV, Pi.single_eq_of_ne hk, YMFlow.Lib.Misc.matAct_zero]
      have : YMFlow.Lib.SUChart.br (0 : Lie N) (Z'.1 + Z'.2) = 0 :=
        YMFlow.Lib.SUChart.lie_ext (by rw [YMFlow.Lib.SUChart.br_mat, YMFlow.Lib.SUChart.mat_zero]; simp)
      show inner ℝ (lieBasis N γ) (matAct M _) = _
      rw [this, smul_zero, YMFlow.Lib.Misc.matAct_zero, inner_zero_right]
  · have e1 : trA X t (s • atI e Y : Field ℤ (Lie N)) k = s • V := by
      simp only [trA, hV, Pi.smul_apply, YMFlow.Lib.SUChart.matAct_smul]
    simp only [Function.comp_apply, innerSL_apply_apply]
    rw [transDA_t X t x Z _ k (by rw [e1]; exact hs), e1]
    rfl

end YMFlow.M3.Proofs.Annulus

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart

variable {N : ℕ}

lemma adSU_br (g : SU N) (Y Z : Lie N) : adSU g (br Y Z) = br (adSU g Y) (adSU g Z) := by
  refine lie_ext ?_
  rw [adSU_mat, br_mat, br_mat, adSU_mat, adSU_mat]
  have h : star (g : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have e : ∀ A B : Matrix (Fin N) (Fin N) ℂ, (g : Matrix (Fin N) (Fin N) ℂ) * A * star (g : Matrix (Fin N) (Fin N) ℂ) *
      ((g : Matrix (Fin N) (Fin N) ℂ) * B * star (g : Matrix (Fin N) (Fin N) ℂ)) =
      (g : Matrix (Fin N) (Fin N) ℂ) * (A * B) * star (g : Matrix (Fin N) (Fin N) ℂ) := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star _) (g : Matrix (Fin N) (Fin N) ℂ), h, Matrix.one_mul]
  rw [e, e, Matrix.mul_sub, Matrix.sub_mul]

/-- `E(r)` is an automorphism of the bracket. -/
lemma matAct_Ex_br (X : Lie N) (r : ℝ) (Y Z : Lie N) :
    matAct (Ex X r) (br Y Z) = br (matAct (Ex X r) Y) (matAct (Ex X r) Z) := by
  rw [← adSU_expSU_eq, ← adSU_expSU_eq, ← adSU_expSU_eq, adSU_br]

lemma Upsilon_m_tgt (X : Lie N) (t : ℝ) (f : Link ℤ) :
    Upsilon X t (midpt f) (ptR f.tgt) = Ex X (theta f * t) := by
  rw [Upsilon_eq_Ex, midpt_zero, midpt_one]
  congr 1
  unfold theta YMFlow.Lib.Laplace.th1
  have e10 : ((1 : Dir) = 0) ↔ False := by decide
  have e01 : ((0 : Dir) = 1) ↔ False := by decide
  by_cases h : f.2 = 1
  · simp [ptR, Link.tgt, unit, h, e10]; left; ring
  · by_cases h0 : f.2 = 0
    · simp [ptR, Link.tgt, unit, h0, e01]
    · simp [ptR, Link.tgt, unit, h, h0, Ne.symm h, Ne.symm h0]

/-- The transport of the values at the ends of `k` to its midpoint, `Σ_{y ∈ ∂k}[y = x]Υ(m_k,y)`. -/
def Pv (X : Lie N) (t : ℝ) (k : Link ℤ) (x : Pt ℤ) : LieEnd N :=
  (if k.1 = x then Upsilon X t (midpt k) (ptR k.1) else 0) + (if k.tgt = x then Upsilon X t (midpt k) (ptR k.tgt) else 0)

/-- **The vertex `𝒟_i` at every `t`**: `½⟨u_γ,[Y, P_k(x)Z]⟩` at `k = e`. -/
lemma Gd_one_P (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    Gd X t x Z k γ [(e, Y)] = if k = e then
      (1 / 2 : ℝ) * inner ℝ (lieBasis N γ) (br Y (matAct (Pv X t k x) Z)) else 0 := by
  rw [Gd_one_t]
  split_ifs with hk
  · congr 2
    rw [Upsilon_m_x, Upsilon_x_m, matAct_Ex_br, ← matAct_mul, Ex_neg_mul, matAct_one]
    congr 1
    unfold endsU Pv
    rw [YMFlow.Lib.Misc.magField_th1, adSU_expSU_eq, matAct_add, ← matAct_mul, ← Ex_add,
      matAct_add_left, Pi.single_apply, Pi.single_apply, Upsilon_m_x, Upsilon_m_tgt]
    have hth : -(theta k * t) + t * YMFlow.Lib.Laplace.th1 k = theta k * t := by unfold theta; ring
    rw [hth]
    have h0 : ∀ Y : Lie N, matAct (0 : LieEnd N) Y = 0 := fun Y => by simp [matAct]
    split_ifs <;> simp [YMFlow.Lib.Misc.matAct_zero, h0]
  · rfl

end YMFlow.M3.Proofs.Annulus
