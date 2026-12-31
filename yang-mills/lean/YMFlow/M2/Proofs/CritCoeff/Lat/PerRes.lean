module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Per
public import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06

/-!
# The kernels on a covered lattice

The critical field of a periodic coarse field is periodic, and the operators on a covered lattice are the operators on the
covering one, applied to periodic sequences. Hence their kernels are sums over the fibres, and differ from the kernel on
the covering lattice by the contributions of the other points of the fibre (`ker_per`, `obs_per`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

/-! ## Kernels -/

section Ker

variable {ι κ : Type}

/-- The operators `A`, `B` are intertwined by the pull back. -/
def Tw (π : ι → κ) (A : Lib.Resolvent.AK ι) (B : Lib.Resolvent.AK κ) : Prop := ∀ y : Lib.Resolvent.CE κ, A (pull ℂ π y) = pull ℂ π (B y)

theorem Tw.res {π : ι → κ} {A : Lib.Resolvent.AK ι} {B : Lib.Resolvent.AK κ} (h : Tw π A B) {z : ℂ} (hA : z ∈ resolventSet ℂ A)
    (hB : z ∈ resolventSet ℂ B) : Tw π (resolvent A z) (resolvent B z) := fun y => by
  have hA' : IsUnit (algebraMap ℂ (Lib.Resolvent.AK ι) z - A) := hA
  have hB' : IsUnit (algebraMap ℂ (Lib.Resolvent.AK κ) z - B) := hB
  have e1 : (algebraMap ℂ (Lib.Resolvent.AK κ) z - B) (resolvent B z y) = y :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hB') y
  have e2 : ∀ x : Lib.Resolvent.CE κ, (algebraMap ℂ (Lib.Resolvent.AK ι) z - A) (pull ℂ π x) = pull ℂ π ((algebraMap ℂ (Lib.Resolvent.AK κ) z - B) x) := fun x => by
    have e3 : (algebraMap ℂ (Lib.Resolvent.AK ι) z - A) (pull ℂ π x) = z • pull ℂ π x - A (pull ℂ π x) := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one]; rfl
    have e4 : (algebraMap ℂ (Lib.Resolvent.AK κ) z - B) x = z • x - B x := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one]; rfl
    rw [e3, e4, h x, map_sub, map_smul]
  have e5 := e2 (resolvent B z y)
  rw [e1] at e5
  rw [← e5]
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hA') (pull ℂ π (resolvent B z y))

/-- **The kernel on the covered lattice**: the other points of the fibre contribute little. -/
theorem ker_per {π : ι → κ} {d : ι → ι → ℝ} {Sd : ℝ → ℝ} (hS : Lib.Resolvent.ERows d Sd) {k : ι → ι → ℂ} {C l X : ℝ} (hC : 0 ≤ C)
    (hl : 0 < l) (hk : Lib.Resolvent.KDec d k C l) {B : Lib.Resolvent.AK κ} (hB : Tw π (Lib.Resolvent.opK k) B) {p q : ι}
    (hX : ∀ q₁, π q₁ = π q → q₁ ≠ q → X ≤ d p q₁) :
    ‖k p q - Lib.Resolvent.entC B (π p) (π q)‖ ≤ C * Sd (l / 2) * Real.exp (-(l / 2 * X)) := by
  classical
  have hRS := hk.rs hS hC hl
  have e1 : Lib.Resolvent.entC B (π p) (π q) = ∑' q₁, k p q₁ * (if π q₁ = π q then 1 else 0) := by
    have h1 : Lib.Resolvent.entC B (π p) (π q) = Lib.Resolvent.opK k (pull ℂ π (Lib.Resolvent.unitV (π q))) p := by rw [hB]; rfl
    rw [h1, Lib.Resolvent.opK_apply hRS]
    refine tsum_congr fun q₁ => ?_
    rw [pull_apply, Lib.Resolvent.unitV_apply]
  have s1 : Summable fun q₁ => k p q₁ * (if π q₁ = π q then 1 else 0) :=
    Summable.of_norm_bounded (hRS.summ p) fun q₁ => by
      rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
      split_ifs <;> simp
  have s2 : Summable fun q₁ => if q₁ = q then k p q else 0 := (hasSum_ite_eq q _).summable
  have e2 : k p q = ∑' q₁, if q₁ = q then k p q else 0 := (tsum_ite_eq q fun _ => k p q).symm
  obtain ⟨t0, t1⟩ := hS (l / 2) (half_pos hl)
  rw [e1]
  conv_lhs => rw [e2]
  rw [← s2.tsum_sub s1]
  have hb : ∀ q₁, ‖(if q₁ = q then k p q else 0) - k p q₁ * (if π q₁ = π q then 1 else 0)‖ ≤
      C * Real.exp (-(l / 2 * X)) * Real.exp (-(l / 2 * d p q₁)) := fun q₁ => by
    have h0 : 0 ≤ C * Real.exp (-(l / 2 * X)) * Real.exp (-(l / 2 * d p q₁)) :=
      mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
    by_cases h1 : q₁ = q
    · subst h1
      rw [if_pos rfl, if_pos rfl, mul_one, sub_self, norm_zero]; exact h0
    · rw [if_neg h1, zero_sub, norm_neg]
      by_cases h2 : π q₁ = π q
      · rw [if_pos h2, mul_one, mul_assoc, ← Real.exp_add]
        refine (hk p q₁).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
        have := hX q₁ h2 h1
        nlinarith
      · rw [if_neg h2, mul_zero, norm_zero]; exact h0
  refine (tsum_of_norm_bounded ((t1 p).1.mul_left _).hasSum hb).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ C * Real.exp (-(l / 2 * X)) * Sd (l / 2) :=
        mul_le_mul_of_nonneg_left (t1 p).2 (mul_nonneg hC (Real.exp_pos _).le)
    _ = _ := by ring

theorem KDec.weaken {d : ι → ι → ℝ} (hd : ∀ p q, 0 ≤ d p q) {k : ι → ι → ℂ} {C l l' : ℝ} (hk : Lib.Resolvent.KDec d k C l) (hC : 0 ≤ C)
    (hl : l' ≤ l) : Lib.Resolvent.KDec d k C l' := fun p q => (hk p q).trans (mul_le_mul_of_nonneg_left
  (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hl (hd p q)))) hC)

/-- Two logarithms over the same circle. -/
theorem logE_diff {H : ι → ι → ℝ} {H' : κ → κ → ℝ} {d : ι → ι → ℝ} {d' : κ → κ → ℝ} {Sd Sd' : ℝ → ℝ}
    {M ν M' ν' cH c₁ Cl B : ℝ} (h : Lib.Resolvent.HData d Sd H M ν cH c₁) (h' : Lib.Resolvent.HData d' Sd' H' M' ν' cH c₁)
    (hCl : ∀ z ∈ Metric.sphere (c₁ : ℂ) (c₁ - cH / 2), ‖Complex.log z‖ ≤ Cl) (p q : ι) (p' q' : κ)
    (hB : ∀ z ∈ Metric.sphere (c₁ : ℂ) (c₁ - cH / 2),
      ‖Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H) z) p q - Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H') z) p' q'‖ ≤ B) :
    ‖Lib.Resolvent.logE H cH c₁ p q - Lib.Resolvent.logE H' cH c₁ p' q'‖ ≤ (c₁ - cH / 2) * (Cl * B) := by
  have e : Lib.Resolvent.logE H cH c₁ p q - Lib.Resolvent.logE H' cH c₁ p' q' = (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C((c₁ : ℂ), c₁ - cH / 2),
      (Complex.log z * Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H) z) p q - Complex.log z * Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H') z) p' q') := by
    rw [circleIntegral.integral_sub (h.circle_int p q) (h'.circle_int p' q'), smul_sub]
    rfl
  rw [e]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h.radius.1.le fun z hz => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hCl z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hCl z hz))

end Ker

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc R' Rc' : Type} [CommRing R] [CommRing Rc] [CommRing R'] [CommRing Rc']
  [DecidableEq R] [DecidableEq R'] {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁}
  {D : Lib.Critical.JetC K h} {LZ : Lib.Critical.Lat R Rc} {LT : Lib.Critical.Lat R' Rc'} {A : CP} {ΓZ : Lib.Critical.FE LZ.Fr (Lie N) →L[ℝ] Lib.Critical.FE LZ.Fr (Lie N)}
  {ΓT : Lib.Critical.FE LT.Fr (Lie N) →L[ℝ] Lib.Critical.FE LT.Fr (Lie N)} {ΨZ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}
  {ΨT : Field Rc' (SU N) → Field R' (SU N) → Field R' (SU N) → ℝ}

namespace CovL

variable (V : CovL LZ LT)

omit [DecidableEq R] [DecidableEq R'] in
theorem pull_lt {B : lp (fun _ : Link Rc' => Lie N) ∞} {ρ : ℝ} (hB : ‖B‖ < ρ) : ‖pull ℝ V.pc B‖ < ρ :=
  (norm_pull_le ℝ _ _).trans_lt hB

/-- **The critical field of a periodic coarse field.** -/
theorem sol_per (PZ : Pack K W D LZ A.Sd A.G A.cM A.r A.ρB ΓZ ΨZ) (PT : Pack K W D LT A.Sd A.G A.cM A.r A.ρB ΓT ΨT)
    {B : lp (fun _ : Link Rc' => Lie N) ∞} (hB : ‖B‖ < A.ρB) :
    PZ.sol (pull ℝ V.pc B) = pull ℝ V.pF (PT.sol B) := by
  obtain ⟨h1, h2⟩ := PT.sol_spec hB
  have hr := PT.hr.r_pos
  have h3 : ‖PT.sol B‖ ≤ 2 * A.r := by linarith
  refine (PZ.rad.eq_sol (V.pull_lt hB) ((norm_pull_le ℝ _ _).trans h3) ?_).symm
  rw [Lib.Critical.gAB_apply] at h2 ⊢
  have h4 : V.perZ N (PT.sol B, (0, B)) = (pull ℝ V.pF (PT.sol B), (0, pull ℝ V.pc B)) := by
    rw [perZ_apply]
    exact Prod.ext rfl (Prod.ext (map_zero _) rfl)
  rw [← h4, V.grad_per (PT.memE h3 hB), h2, map_zero]

theorem zs_per (PZ : Pack K W D LZ A.Sd A.G A.cM A.r A.ρB ΓZ ΨZ) (PT : Pack K W D LT A.Sd A.G A.cM A.r A.ρB ΓT ΨT)
    {B : lp (fun _ : Link Rc' => Lie N) ∞} (hB : ‖B‖ < A.ρB) : PZ.zs (pull ℝ V.pc B) = V.perZ N (PT.zs B) := by
  unfold Pack.zs
  rw [V.sol_per PZ PT hB, perZ_apply]
  exact Prod.ext (map_zero _).symm rfl

omit [DecidableEq R] [DecidableEq R'] in
theorem coordJ_per (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (y : Lib.Resolvent.CE (LT.FL N)) :
    coordJ N LZ φ hφ (pull ℂ V.pL y) = pull ℝ V.pF (coordJ N LT φ hφ y) := by
  ext1; funext e
  rw [coordJ_apply, pull_apply, coordJ_apply]
  rfl

/-- The operators of the second derivatives are intertwined. -/
theorem opR_per (PZ : Pack K W D LZ A.Sd A.G A.cM A.r A.ρB ΓZ ΨZ) (PT : Pack K W D LT A.Sd A.G A.cM A.r A.ρB ΓT ΨT)
    {B : lp (fun _ : Link Rc' => Lie N) ∞} (hB : ‖B‖ < A.ρB) :
    Tw (V.pL (N := N)) (Lib.Resolvent.opR (PZ.Hker (PZ.zs (pull ℝ V.pc B)))) (Lib.Resolvent.opR (PT.Hker (PT.zs B))) := fun y => by
  rw [PZ.opR_eq (V.pull_lt hB), PT.opR_eq hB, V.zs_per PZ PT hB]
  apply lp.ext; funext p
  have key : ∀ (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1),
      thR N LZ φ hφ (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ LZ).grad (V.perZ N (PT.zs B))) (pull ℂ V.pL y) p =
        thR N LT φ hφ (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ LT).grad (PT.zs B)) y (V.pL p) := fun φ hφ => by
    unfold thR
    rw [V.coordJ_per, V.dx_per (PT.zs_mem hB)]
    rfl
  rw [pull_apply]
  refine (thL_apply N LZ _ _ p).trans (Eq.trans ?_ (thL_apply N LT _ _ _).symm)
  exact Complex.ext (key _ _) (key _ _)

end CovL

/-- The constant of the comparison of the kernels. -/
def cPr (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (A : CP) : ℝ :=
  max (Lib.Critical.decM K W D.KJ D.CQ 2 * SdF N A.Sd (lO K W D A / 2)) (max (4 / (A.cM / 2) * SdF N A.Sd (lO K W D A / 2))
    (rU K W D A * (cLg K W D A * (4 / (A.cM / 2) * SdF N A.Sd (lO K W D A / 2)))))

/-- **The four functions of a periodic coarse field.** -/
theorem CovL.obs_per (V : CovL LZ LT) (PZ : Pack K W D LZ A.Sd A.G A.cM A.r A.ρB ΓZ ΨZ)
    (PT : Pack K W D LT A.Sd A.G A.cM A.r A.ρB ΓT ΨT) (F : FlatW LZ A.G A.l₀ ΓZ)
    {B : lp (fun _ : Link Rc' => Lie N) ∞} (hB : ‖B‖ < A.ρB) {p q : LZ.FL N} {X : ℝ}
    (hX : ∀ q₁ : LZ.FL N, V.pL q₁ = V.pL q → q₁ ≠ q → X ≤ (YMFlow.M2.Proofs.CritCoeff.Lat.dFL LZ) N p q₁) :
    |PZ.Hker (PZ.zs (pull ℝ V.pc B)) p q - PT.Hker (PT.zs B) (V.pL p) (V.pL q)| ≤
      cPr K W D A * Real.exp (-(lO K W D A / 2 * X)) ∧
    |PZ.Cv (pull ℝ V.pc B) p q - PT.Cv B (V.pL p) (V.pL q)| ≤ cPr K W D A * Real.exp (-(lO K W D A / 2 * X)) ∧
    |PZ.Lv (pull ℝ V.pc B) p q - PT.Lv B (V.pL p) (V.pL q)| ≤ cPr K W D A * Real.exp (-(lO K W D A / 2 * X)) := by
  have hl := PZ.lO_pos F
  have hdZ := PZ.hdata (V.pull_lt hB)
  have hdT := PT.hdata hB
  have hTw := V.opR_per PZ PT hB
  have hE := erows_FL (N := N) LZ PZ.hS
  have hd0 : ∀ p q, 0 ≤ (YMFlow.M2.Proofs.CritCoeff.Lat.dFL LZ) N p q := fun p q => (YMFlow.M2.Proofs.CritCoeff.Lat.pdFL LZ).nonneg p q
  have hex := (Real.exp_pos (-(lO K W D A / 2 * X))).le
  have hres : ∀ z : ℂ, cUp K W D A.Sd A.cM - A.cM / 2 / 2 ≤ ‖z - (cUp K W D A.Sd A.cM : ℝ)‖ →
      ‖Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (PZ.Hker (PZ.zs (pull ℝ V.pc B)))) z) p q -
        Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (PT.Hker (PT.zs B))) z) (V.pL p) (V.pL q)‖ ≤
        4 / (A.cM / 2) * SdF N A.Sd (lO K W D A / 2) * Real.exp (-(lO K W D A / 2 * X)) := fun z hz => by
    obtain ⟨a1, a2, -, a4, -⟩ := hdZ.res hz
    have b1 := (hdT.res hz).1
    have hc : 0 ≤ 4 / (A.cM / 2) := by have := PZ.hcM; positivity
    have hTw' := hTw.res a1 b1
    rw [a4] at hTw'
    exact ker_per hE hc hl ((YMFlow.M2.Proofs.CritCoeff.KDec.weaken hd0 a2 hc PZ.lO_lt.le)) hTw' hX
  refine ⟨?_, ?_, ?_⟩
  · have h0 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
    have hc4 := (Pack.lO_le (K := K) (W := W) (D := D) (A := A)).1
    have hcp := W.c_pos
    have h1 := ker_per hE h0 hl ((YMFlow.M2.Proofs.CritCoeff.KDec.weaken hd0 hdZ.kdec h0 (by linarith))) hTw hX
    have h2 : Lib.Resolvent.entC (Lib.Resolvent.opR (PT.Hker (PT.zs B))) (V.pL p) (V.pL q) = (PT.Hker (PT.zs B) (V.pL p) (V.pL q) : ℂ) :=
      Lib.Resolvent.entC_opK hdT.rs _ _
    rw [h2, ← Complex.ofReal_sub, Complex.norm_real] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hex)
  · have h1 := hres 0 PZ.zero_out
    unfold Pack.Cv
    rw [← neg_sub', abs_neg, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h1.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hex))
  · have h1 := logE_diff hdZ hdT PZ.cLg_spec.2 p q (V.pL p) (V.pL q) fun z hz =>
      hres z (by rw [mem_sphere_iff_norm.1 hz])
    unfold Pack.Lv
    rw [← neg_sub', abs_neg, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h1.trans ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hex)))
    unfold rU; ring

end YMFlow.M2.Proofs.CritCoeff
