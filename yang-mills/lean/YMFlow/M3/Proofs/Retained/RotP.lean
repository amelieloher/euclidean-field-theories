module

public import YMFlow.M3.Proofs.Retained.RotV
public import YMFlow.M3.Proofs.Retained.LimD
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Ward.Ward12

/-!
# x.retained, stage L3: the rotation of the labels

The rotation `rJ` of a joint label is `exp(κ t ad X)` with one angle `κ` for every label (`rJ_ex`), so it is orthogonal (`rv_inv`) and its
coefficients grow polynomially (`rT_le`): it maps the weight classes into themselves (`rv_vd`). With this the sums over the vertices at
`(Ũ^{(t)}, U^{(t)})` are the energies of the rotated vectors (`eV3_tree`, `eV4_tree`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.Lib.Ward VX
open YMFlow.Lib.SUChart (ex ex_add ex_zero ex_transpose)

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The angle of a label. -/
def ang : JLink → ℝ
  | .inl e => (YMFlow.Lib.Misc.kU (midpt e) (ptR e.1) - YMFlow.Lib.Taylor.phB K.b e.1) / (K.b : ℝ) ^ 2
  | .inr f => YMFlow.Lib.Misc.kU (midpt f) (ptR f.1)

theorem rJ_ex (t : ℝ) (i : JLink) : rJ K X t i = ex (adMat X) (ang K i * t) := by
  cases i with
  | inl e =>
    show Upsilon (((K.b : ℝ) ^ 2)⁻¹ • X) t (midpt e) (ptR e.1) * adSUMat (gTree K X t e.1)⁻¹ = _
    rw [gTree_eq, ← YMFlow.Lib.SUChart.expSU_neg, ← neg_smul, YMFlow.Lib.SUChart.adSUMat_expSU_Scaling, YMFlow.Lib.SUChart.Upsilon_eq,
      YMFlow.Lib.SUChart.adMat_smul]
    have e1 : ∀ (A : LieEnd N) (a r : ℝ), ex (a • A) r = ex A (a * r) := fun A a r => by unfold ex; rw [smul_smul, mul_comm]
    rw [e1, ← ex_add]
    congr 1
    show _ = (_ - _) / (K.b : ℝ) ^ 2 * t
    ring
  | inr f => exact YMFlow.Lib.SUChart.Upsilon_eq X t _ _

/-- The inverse rotation. -/
def rI (i : JLink) (β α : LieIdx N) : T3 := rT K X i α β

theorem ex_c2 (a : ℝ) (α β : LieIdx N) : ContDiffAt ℝ 2 (fun t => ex (adMat X) (a * t) α β) 0 :=
  (YMFlow.Lib.Taylor.smM_ex (adMat X) a α β).contDiffAt

theorem rT_eq (i : JLink) (β α : LieIdx N) : rT K X i β α = tT fun t => ex (adMat X) (ang K i * t) β α :=
  congrArg tT (funext fun t => by rw [rJ_ex])

theorem rI_eq (i : JLink) (β α : LieIdx N) : rI K X i β α = tT fun t => ex (adMat X) (-ang K i * t) β α := by
  refine (rT_eq K X i α β).trans (congrArg tT (funext fun t => ?_))
  rw [neg_mul, ← ex_transpose]; rfl

theorem rot_one (a : ℝ) (α β : LieIdx N) : ∑ γ, tT (fun t => ex (adMat X) (a * t) α γ) * tT (fun t => ex (adMat X) (-a * t) γ β) =
    if α = β then 1 else 0 := by
  simp only [← tT_mul (ex_c2 X _ _ _) (ex_c2 X _ _ _)]
  rw [← tT_sum _ _ fun γ => (ex_c2 X _ _ _).mul (ex_c2 X _ _ _)]
  have e : (fun t => ∑ γ, ex (adMat X) (a * t) α γ * ex (adMat X) (-a * t) γ β) = fun _ => if α = β then 1 else 0 := funext fun t => by
    rw [← Matrix.mul_apply, ← ex_add, show a * t + -a * t = 0 by ring, ex_zero, Matrix.one_apply]
  rw [e, tT_const]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

theorem rv_comp {S C : Type} [Fintype C] [DecidableEq C] {R R' : S → C → C → T3} (h : ∀ i α β, ∑ γ, R i α γ * R' i γ β = if α = β then 1 else 0)
    (x : S × C → T3) : rv R (rv R' x) = x := by
  funext ⟨i, α⟩
  show ∑ γ, R i α γ * ∑ β, R' i γ β * x (i, β) = _
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h]
  rw [Finset.sum_eq_single α (fun β _ hb => by rw [if_neg hb.symm, zero_mul]) (by simp), if_pos rfl, one_mul]

/-- **The rotation and its inverse.** -/
theorem rv_inv (x : JLab N → T3) : rv (rT K X) (rv (rI K X) x) = x := by
  classical
  refine rv_comp (fun i α β => ?_) x
  simp only [rT_eq, rI_eq]
  exact rot_one X _ α β

theorem rv_inv' (x : JLab N → T3) : rv (rI K X) (rv (rT K X) x) = x := by
  classical
  refine rv_comp (fun i α β => ?_) x
  simp only [rT_eq, rI_eq]
  have h := rot_one X (-ang K i) α β
  rwa [neg_neg] at h

/-- The weight of a joint link. -/
def wJ (i : JLink) : ℝ := 1 + enorm4 ((jointLinkSites K.b).pos i)

theorem one_le_wJ (i : JLink) : 1 ≤ wJ K i := by unfold wJ; linarith [YMFlow.Lib.Misc.enorm4_nonneg ((jointLinkSites K.b).pos i)]

theorem kU_near (e : Link ℤ) : |YMFlow.Lib.Misc.kU (midpt e) (ptR e.1)| ≤ 4 * (1 + enorm4 (midpt e)) ^ 4 := by
  have h1 := abs_kU_le' (midpt e) (ptR e.1)
  have h2 := YMFlow.Lib.Ward.ptR_le_midpt e
  have h3 := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
  have h4 := YMFlow.Lib.Misc.enorm4_nonneg (ptR e.1)
  have h5 : (1 + enorm4 (midpt e)) * (1 + enorm4 (ptR e.1)) ≤ (1 + enorm4 (midpt e)) * (2 * (1 + enorm4 (midpt e))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  nlinarith

theorem phB_near (e : Link ℤ) : |YMFlow.Lib.Taylor.phB K.b e.1| ≤ (1 + enorm4 (midpt e)) * K.b := by
  have hb : (0 : ℤ) < K.b := by exact_mod_cast Lib.Misc.K_b_pos K
  unfold YMFlow.Lib.Taylor.phB
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e)])
  · exact (YMFlow.Lib.Misc.abs_le_enorm4 (ptR e.1) 0).trans (by linarith [YMFlow.Lib.Ward.ptR_le_midpt e])
  · have h1 := Int.emod_nonneg (e.1 1) hb.ne'
    have h2 := Int.emod_lt_of_pos (e.1 1) hb
    rw [abs_of_nonneg (by exact_mod_cast h1)]
    exact_mod_cast h2.le

/-- The angles grow polynomially. -/
theorem ang_le (i : JLink) : |ang K i| ≤ 5 * (K.b : ℝ) ^ 5 * wJ K i ^ 4 := by
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast Lib.Misc.K_b_pos K
  have hb5 : (1 : ℝ) ≤ (K.b : ℝ) ^ 5 := one_le_pow₀ hb
  cases i with
  | inl e =>
    have h3 := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
    have e1 : wJ K (.inl e) = 1 + (K.b : ℝ)⁻¹ * enorm4 (midpt e) := by
      show 1 + enorm4 ((K.b : ℝ)⁻¹ • midpt e) = _
      rw [YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    have e2 : 1 + enorm4 (midpt e) ≤ K.b * wJ K (.inl e) := by
      rw [e1, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]; linarith
    set u := 1 + enorm4 (midpt e)
    have hu : 1 ≤ u := by simp only [u]; linarith
    have h4 : u ^ 4 ≤ (K.b : ℝ) ^ 4 * wJ K (.inl e) ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) e2 4
    have h5 : u ≤ u ^ 4 := le_self_pow₀ hu (by norm_num)
    have h6 : |YMFlow.Lib.Misc.kU (midpt e) (ptR e.1) - YMFlow.Lib.Taylor.phB K.b e.1| ≤ 5 * K.b * u ^ 4 := by
      refine (abs_sub _ _).trans ((add_le_add (kU_near e) (phB_near K e)).trans ?_)
      have : u * K.b ≤ u ^ 4 * K.b := mul_le_mul_of_nonneg_right h5 (by linarith)
      have : u ^ 4 * 1 ≤ u ^ 4 * K.b := mul_le_mul_of_nonneg_left hb (by positivity)
      nlinarith
    show |(_ - _) / (K.b : ℝ) ^ 2| ≤ _
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K.b : ℝ) ^ 2)]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ hb)).trans (h6.trans ?_)
    calc 5 * (K.b : ℝ) * u ^ 4 ≤ 5 * K.b * ((K.b : ℝ) ^ 4 * wJ K (.inl e) ^ 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  | inr f =>
    refine (kU_near f).trans ?_
    show 4 * wJ K (.inr f) ^ 4 ≤ _
    have := one_le_pow₀ (one_le_wJ K (.inr f)) (n := 4)
    nlinarith

/-- **The coefficients of the rotation grow polynomially.** -/
theorem rT_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ i α β, n3 (rT K X i α β) ≤ C * wJ K i ^ 8 := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  refine ⟨3 * (1 + 5 * (K.b : ℝ) ^ 5) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X), by positivity, fun i α β => ?_⟩
  rw [rT_eq]
  refine (n3_tT_ex _ _ _ _).trans ?_
  have h1 := ang_le K i
  have h2 : 1 ≤ wJ K i ^ 4 := one_le_pow₀ (one_le_wJ K i)
  have h3 : 1 + |ang K i| ≤ (1 + 5 * (K.b : ℝ) ^ 5) * wJ K i ^ 4 := by nlinarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  calc 3 * (1 + |ang K i|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)
      ≤ 3 * ((1 + 5 * (K.b : ℝ) ^ 5) * wJ K i ^ 4) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hc
    _ = _ := by ring

/-- Rotations keep the decaying vectors. -/
theorem rv_vd_of {R : JLink → LieIdx N → LieIdx N → T3} {C : ℝ} (hC : 0 ≤ C) (hR : ∀ i α β, n3 (R i α β) ≤ C * wJ K i ^ 8) {x : JLab N → T3}
    (hx : Vd (wS (jointLinkSites K.b)) x) : Vd (wS (jointLinkSites K.b)) (rv R x) := fun k => by
  obtain ⟨D, hD, h1⟩ := hx (k + 8)
  refine ⟨∑ _α : LieIdx N, C * D, Finset.sum_nonneg fun _ _ => mul_nonneg hC hD, fun i => ?_⟩
  have hw : 0 ≤ wS (jointLinkSites K.b) i ^ k := pow_nonneg (zero_le_one.trans (wS_one_le _ i)) k
  refine (mul_le_mul_of_nonneg_right (n3_sum_le _ _) hw).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  have h2 := h1 (i.1, α)
  have h3 := hR i.1 i.2 α
  have p : 0 ≤ wJ K i.1 := zero_le_one.trans (one_le_wJ K i.1)
  calc n3 (R i.1 i.2 α * x (i.1, α)) * wJ K i.1 ^ k ≤ (C * wJ K i.1 ^ 8 * n3 (x (i.1, α))) * wJ K i.1 ^ k :=
        mul_le_mul_of_nonneg_right ((n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right h3 (n3_nonneg _))) (pow_nonneg p k)
    _ = C * (n3 (x (i.1, α)) * wJ K i.1 ^ (k + 8)) := by rw [pow_add]; ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left h2 hC

theorem rv_vd {x : JLab N → T3} (hx : Vd (wS (jointLinkSites K.b)) x) : Vd (wS (jointLinkSites K.b)) (rv (rT K X) x) := by
  obtain ⟨C, hC, h⟩ := rT_le K X
  exact rv_vd_of K hC h hx

end YMFlow.M3.Proofs.Retained
