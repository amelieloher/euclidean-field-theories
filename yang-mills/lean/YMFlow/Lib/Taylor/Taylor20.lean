module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus01

/-!
# YMFlow.Lib.Taylor.Taylor20

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.PerRule.Hat`
- `YMFlow.M1.Proofs.Normal.WSmooth`
- `YMFlow.M1.Proofs.PerRule.Expand`
- `YMFlow.M1.Proofs.Interpolation.Assemble`
- `YMFlow.M1.Proofs.PerRule.Lifts`
- `YMFlow.M1.Proofs.PerRule.Mix`
- `YMFlow.M2.Proofs.Curls.FormClosed`
- `YMFlow.M1.Proofs.PerRule.AsmMix`
- `YMFlow.M2.Proofs.LaplaceRadius.Class`
- `YMFlow.M1.Proofs.Fluctuation.Axial`
- `YMFlow.M1.Proofs.Fluctuation.TorB`
- `YMFlow.M1.Proofs.Chessboard.PullComp`
- `YMFlow.M1.Proofs.Km.Legendre`
- `YMFlow.M1.Proofs.Scaling.Grow`
- `YMFlow.M1.Proofs.Scaling.Trunc`
- `YMFlow.M1.Proofs.Scaling.Vanish`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem iteratedFDeriv_family {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y)
    (V : Field ℤ (SU N)) {l : ℕ} (Xs : Fin l → Lie N)
    (κ : (Fin l → ℝ) →L[ℝ] (Y → (Fin l → ℝ))) (Wf : (Fin l → ℝ) → Field ℤ (SU N))
    (hW : ∀ s (e : Link ℤ) (he : e ∈ Y), Wf s e = YMFlow.Lib.SUChart.Psu Xs (κ s ⟨e, he⟩) * V e) :
    iteratedFDeriv ℝ l (fun s => G (Wf s)) 0 (fun i => Pi.single i 1) =
      iteratedFDeriv ℝ l (ghat G Y V Xs) 0 (fun i => κ (Pi.single i 1)) := by
  have h : (fun s => G (Wf s)) =ᶠ[nhds (0 : Fin l → ℝ)] (ghat G Y V Xs ∘ κ) :=
    eventually_ghat hdep V Xs κ Wf hW
  rw [(h.iteratedFDeriv ℝ l).eq_of_nhds]
  have hc : ContDiffAt ℝ l (ghat G Y V Xs) (κ 0) := by
    rw [map_zero]; exact (contDiffAt_ghat hCk V Xs).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_comp_clm_at κ hc le_rfl, map_zero]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem hol_mat (B : Field ℤ (Lie N)) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    ((hol (expMul B U) p : SU N) : YMFlow.Lib.SUChart.Mat N) =
      exp (B (p.links 0)).mat * (U (p.links 0) : YMFlow.Lib.SUChart.Mat N) * exp (B (p.links 1)).mat *
        (U (p.links 1) : YMFlow.Lib.SUChart.Mat N) * star (U (p.links 2) : YMFlow.Lib.SUChart.Mat N) * exp (-(B (p.links 2)).mat) *
        star (U (p.links 3) : YMFlow.Lib.SUChart.Mat N) * exp (-(B (p.links 3)).mat) := by
  simp only [hol, expMul, Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_inv_rev, ← YMFlow.Lib.SUChart.expSU_neg, Submonoid.coe_mul, YMFlow.Lib.SUChart.coe_inv_SU, YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.lie_mat_neg]
  simp only [mul_assoc]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

open Classical in
/-- `κ_P s e k = s_k` if `P k e`, else `0`. -/
def kapP (Y : Finset (Link ℤ)) {l : ℕ} (P : Fin l → Y → Prop) :
    (Fin l → ℝ) →L[ℝ] (Y → (Fin l → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s e k => if P k e then s k else 0
      map_add' := fun s s' => by funext e k; by_cases h : P k e <;> simp [h]
      map_smul' := fun a s => by funext e k; by_cases h : P k e <;> simp [h] }

open Classical in
theorem kapP_apply (Y : Finset (Link ℤ)) {l : ℕ} (P : Fin l → Y → Prop) (s : Fin l → ℝ) (e : Y)
    (k : Fin l) : kapP Y P s e k = if P k e then s k else 0 := rfl

open Classical in
theorem psu_kapP (Y : Finset (Link ℤ)) {l : ℕ} (Xs : Fin l → Lie N) (P : Fin l → Y → Prop)
    (As : Fin l → Lie N) (e : Y) (s : Fin l → ℝ)
    (hA : ∀ k, As k = if P k e then Xs k else 0) :
    YMFlow.Lib.SUChart.Psu As s = YMFlow.Lib.SUChart.Psu Xs (kapP Y P s e) := by
  apply YMFlow.Lib.SUChart.Psu_congr
  intro k
  rw [kapP_apply, hA k]
  by_cases h : P k e <;> simp [h]

open Classical in
/-- The hypothesis `hW` of `iteratedFDeriv_family` for the parameters `κ_P`. -/
theorem hW_kapP (Y : Finset (Link ℤ)) {l : ℕ} (Xs : Fin l → Lie N) (P : Fin l → Y → Prop)
    (V : Field ℤ (SU N)) (Wf : (Fin l → ℝ) → Field ℤ (SU N)) (s : Fin l → ℝ)
    (hWf : ∀ (e : Link ℤ) (he : e ∈ Y), Wf s e =
      YMFlow.Lib.SUChart.Psu (fun k => if P k ⟨e, he⟩ then Xs k else 0) s * V e) (e : Link ℤ) (he : e ∈ Y) :
    Wf s e = YMFlow.Lib.SUChart.Psu Xs (kapP Y P s ⟨e, he⟩) * V e := by
  rw [hWf e he, psu_kapP Y Xs P _ ⟨e, he⟩ s (fun k => rfl)]

open Classical in
theorem kapP_single (Y : Finset (Link ℤ)) {l : ℕ} (P : Fin l → Y → Prop) (i : Fin l) :
    kapP Y P (Pi.single i 1) = ∑ e0 : {e : Y // P i e}, Pi.single e0.1 (Pi.single i 1) := by
  funext e k
  rw [kapP_apply, Finset.sum_apply, Finset.sum_apply]
  by_cases h : P i e
  · have h1 : ∑ e0 : {e : Y // P i e}, (Pi.single e0.1 (Pi.single i (1 : ℝ)) : Y → (Fin l → ℝ)) e k =
        (Pi.single i (1 : ℝ) : Fin l → ℝ) k := by
      rw [Finset.sum_eq_single ⟨e, h⟩]
      · simp
      · intro b _ hb
        have : b.1 ≠ e := fun hh => hb (Subtype.ext hh)
        simp [this]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    rw [h1]
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [hk]
  · have : ∀ e0 : {e : Y // P i e}, (Pi.single e0.1 (Pi.single i (1 : ℝ)) : Y → (Fin l → ℝ)) e k = 0 := by
      intro e0
      have : e0.1 ≠ e := fun hh => h (hh ▸ e0.2)
      simp [this.symm]
    simp only [this, Finset.sum_const_zero]
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [hk]

open Classical in
theorem iteratedFDeriv_expand (Y : Finset (Link ℤ)) {l : ℕ} (P : Fin l → Y → Prop)
    (F : (Y → (Fin l → ℝ)) → ℝ) :
    iteratedFDeriv ℝ l F 0 (fun i => kapP Y P (Pi.single i 1)) =
      ∑ r : (∀ i, {e : Y // P i e}),
        iteratedFDeriv ℝ l F 0 (fun i => Pi.single (r i).1 (Pi.single i 1)) := by
  simp only [kapP_single]
  exact ContinuousMultilinearMap.map_sum _ (fun i (e0 : {e : Y // P i e}) =>
    (Pi.single e0.1 (Pi.single i 1) : Y → (Fin l → ℝ)))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval
variable {N : ℕ} {ε : ℝ}

theorem Phi_zero {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (EuclideanSpace ℝ ι)) (h : W → ℝ) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
    (A : W) : YMFlow.Lib.Taylor.Phi_Interpolation μ h J T A 0 = 0 := by
  simp [YMFlow.Lib.Taylor.Phi_Interpolation]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

open Classical in
theorem kapP_eq_single (Y : Finset (Link ℤ)) {l : ℕ} (c : Fin l → Y) (i : Fin l) :
    kapP Y (fun k e => e = c k) (Pi.single i 1) = Pi.single (c i) (Pi.single i 1) := by
  funext e k
  rw [kapP_apply]
  by_cases h : e = c k
  · by_cases hk : k = i
    · subst hk; subst h; simp
    · by_cases hc : c k = c i <;> simp [h, hk, hc]
  · by_cases hi : e = c i
    · have : k ≠ i := fun hk => h (hk ▸ hi)
      simp [hi, this]
    · simp [h, hi]

open Classical in
theorem mixedDeriv_eq_hat {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y)
    (V : Field ℤ (SU N)) {l : ℕ} (Xs : Fin l → Lie N) (c : Fin l → Y) :
    mixedDeriv G (fun i => atLink (c i).1 (Xs i)) V =
      iteratedFDeriv ℝ l (ghat G Y V Xs) 0 (fun i => Pi.single (c i) (Pi.single i 1)) := by
  unfold mixedDeriv
  have h1 : (fun i => (Pi.single (c i) (Pi.single i 1) : Y → (Fin l → ℝ))) =
      fun i => kapP Y (fun k e => e = c k) (Pi.single i 1) := funext fun i => (kapP_eq_single Y c i).symm
  rw [h1]
  refine iteratedFDeriv_family hdep hCk V Xs (kapP Y (fun k e => e = c k))
    (fun s => expSeq (fun i => atLink (c i).1 (Xs i)) s V) ?_
  intro s e he
  rw [YMFlow.Lib.SUChart.expSeq_apply, psu_kapP Y Xs (fun k e => e = c k) _ ⟨e, he⟩ s]
  intro k
  simp only [atLink, Pi.single_apply, Subtype.ext_iff]

open Classical in
theorem deriv_lift {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y)
    (V : Field ℤ (SU N)) {l : ℕ} (Xs : Fin l → Lie N) (P : Fin l → Y → Prop)
    (Wf : (Fin l → ℝ) → Field ℤ (SU N))
    (hWf : ∀ s (e : Link ℤ) (he : e ∈ Y),
      Wf s e = YMFlow.Lib.SUChart.Psu (fun k => if P k ⟨e, he⟩ then Xs k else 0) s * V e) :
    iteratedFDeriv ℝ l (fun s => G (Wf s)) 0 (fun i => Pi.single i 1) =
      ∑ r : (∀ i, {e : Y // P i e}),
        mixedDeriv G (fun i => atLink (r i).1.1 (Xs i)) V := by
  rw [iteratedFDeriv_family hdep hCk V Xs (kapP Y P) Wf (fun s e he => hW_kapP Y Xs P V Wf s
    (fun e he => hWf s e he) e he), iteratedFDeriv_expand]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (mixedDeriv_eq_hat hdep hCk V Xs (fun i => (r i).1)).symm

/-- The mixed derivative vanishes if a direction acts at a link outside `Y`. -/
theorem mixedDeriv_eq_zero_of_not_mem {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y)
    (V : Field ℤ (SU N)) {l : ℕ} (f : Fin l → Link ℤ) (Xs : Fin l → Lie N) (k : Fin l)
    (hk : f k ∉ Y) : mixedDeriv G (fun i => atLink (f i) (Xs i)) V = 0 := by
  classical
  set As : Fin l → Field ℤ (Lie N) := fun i => atLink (f i) (Xs i) with hAs
  let P : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun s i => if i = k then 0 else s i
      map_add' := fun s s' => by funext i; by_cases h : i = k <;> simp [h]
      map_smul' := fun a s => by funext i; by_cases h : i = k <;> simp [h] }
  have hP : ∀ s i, P s i = if i = k then 0 else s i := fun s i => rfl
  have hF : (fun s => G (expSeq As s V)) = (fun s => G (expSeq As s V)) ∘ P := by
    funext s
    apply hdep
    intro e he
    have hne : e ≠ f k := fun h => hk (h ▸ he)
    show expSeq As s V e = expSeq As (P s) V e
    rw [YMFlow.Lib.SUChart.expSeq_apply, YMFlow.Lib.SUChart.expSeq_apply]
    congr 1
    apply YMFlow.Lib.SUChart.Psu_congr
    intro i
    by_cases hi : i = k
    · subst hi; simp [hAs, atLink, hne]
    · rw [hP, if_neg hi]
  have hc : ContDiffAt ℝ l (fun s => G (expSeq As s V)) (P 0) := by
    rw [map_zero]
    exact (contDiffAt_expSeq hdep hCk As V).of_le (by exact_mod_cast le_top)
  unfold mixedDeriv
  rw [hF, iteratedFDeriv_comp_clm_at P hc le_rfl]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ k ?_
  funext i
  rw [hP]
  by_cases hi : i = k <;> simp [hi]

theorem mixedDeriv_smul {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y)
    (V : Field ℤ (SU N)) {l : ℕ} (c : Fin l → ℝ) (As : Fin l → Field ℤ (Lie N)) :
    mixedDeriv G (fun i => c i • As i) V = (∏ i, c i) * mixedDeriv G As V := by
  let D : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun s i => c i * s i
      map_add' := fun s s' => by funext i; simp [mul_add]
      map_smul' := fun a s => by funext i; simp [mul_left_comm] }
  have hD : ∀ s i, D s i = c i * s i := fun s i => rfl
  have hF : (fun s => G (expSeq (fun i => c i • As i) s V)) =
      (fun s => G (expSeq As s V)) ∘ D := by
    funext s
    show G _ = G _
    congr 1
    funext e
    rw [YMFlow.Lib.SUChart.expSeq_apply, YMFlow.Lib.SUChart.expSeq_apply]
    congr 1
    apply YMFlow.Lib.SUChart.Psu_congr
    intro i
    simp only [Pi.smul_apply, smul_smul, hD, mul_comm]
  have hc : ContDiffAt ℝ l (fun s => G (expSeq As s V)) (D 0) := by
    rw [map_zero]
    exact (contDiffAt_expSeq hdep hCk As V).of_le (by exact_mod_cast le_top)
  unfold mixedDeriv
  rw [hF, iteratedFDeriv_comp_clm_at D hc le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hu : (fun i => D (Pi.single i (1 : ℝ))) = fun i => c i • (Pi.single i (1 : ℝ) : Fin l → ℝ) := by
    funext i k
    rw [hD]
    by_cases h : k = i <;> simp [h]
  rw [hu, ContinuousMultilinearMap.map_smul_univ]
  simp

theorem abs_derivX_le {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (V : Field ℤ (SU N)) {i : ℕ}
    (At : Fin i → Y → Lie N) (h : ∀ k e, ‖At k e‖ ≤ 1) :
    |derivX G Y V i At| ≤ ‖derivX G Y V i‖ := by
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun k _ => (pi_norm_le_iff_of_nonneg zero_le_one).2 (h k))

theorem abs_mixedDeriv_le {l : ℕ} {C : ℝ} (hB : _root_.YMFlow.Mixed.Bound N l C)
    {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y)
    (V : Field ℤ (SU N)) (f : Fin l → Link ℤ) (Xs : Fin l → Lie N) {M : ℝ}
    (hM : ∀ i : ℕ, 1 ≤ i → i ≤ l → ‖derivX G Y V i‖ ≤ M) :
    |mixedDeriv G (fun i => atLink (f i) (Xs i)) V| ≤ C * M * ∏ i, ‖Xs i‖ := by
  classical
  set Xh : Fin l → Lie N := fun i => if Xs i = 0 then 0 else (‖Xs i‖⁻¹) • Xs i with hXh
  have hXs : ∀ i, Xs i = ‖Xs i‖ • Xh i := by
    intro i
    by_cases h : Xs i = 0
    · simp [hXh, h]
    · simp [hXh, h, smul_smul]
  have hXn : ∀ i, ‖Xh i‖ ≤ 1 := by
    intro i
    by_cases h : Xs i = 0
    · simp [hXh, h]
    · simp [hXh, h, norm_smul]
  have e1 : (fun i => atLink (f i) (Xs i)) = fun i => ‖Xs i‖ • atLink (f i) (Xh i) := by
    funext i
    rw [atLink, atLink, ← Pi.single_smul, ← hXs]
  have hP : 0 ≤ ∏ i, ‖Xs i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  rw [e1, mixedDeriv_smul hdep (hCk) V, abs_mul, abs_of_nonneg hP]
  have hb := hB ℤ Y G hdep (fun U => (hCk U).of_le (by exact_mod_cast le_top)) f
    (fun i => atLink (f i) (Xh i)) (fun i => ⟨fun g hg => by simp [atLink, hg], by simpa [atLink] using hXn i⟩)
    V M (fun i hi1 hil At hAt _ => (abs_derivX_le V At hAt).trans (hM i hi1 hil))
  calc _ ≤ (∏ i, ‖Xs i‖) * (C * M) := mul_le_mul_of_nonneg_left hb hP
    _ = _ := by ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- The gradient of `single y X` as a sum of single links. -/
theorem gradFin_single (y : Pt ℤ) (X : Lie N) :
    gradFin (Finsupp.single y X) =
      ∑ i' : Dir, Finsupp.single (y - unit i', i') X - ∑ i' : Dir, Finsupp.single (y, i') X := by
  ext ⟨x, i⟩
  rw [gradFin_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp only [grad, Link.tgt, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_true]
  congr 1
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, add_sub_cancel_right]
  · rw [← h, sub_add_cancel]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term of the cover sum, as a function of `(x', fs)` and `X`. -/
def thetaM (W : LocalTerms N c Cj) {l : ℕ} (Xs : Fin l → Lie N) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) (f : Fin l → Link ℤ) (X : Finset (Link ℤ)) : ℝ :=
  mixedDeriv (W.a X) (fun i => atLink (f i) (Xs i)) (fun e => U (YMFlow.Lib.SUChart.tau L x e))

theorem thetaM_vanish (W : LocalTerms N c Cj) {l : ℕ} (Xs : Fin l → Lie N)
    (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) (f : Fin l → Link ℤ) (X : Finset (Link ℤ))
    (h : ∃ i, f i ∉ X) : thetaM W Xs U x f X = 0 := by
  obtain ⟨i, hi⟩ := h
  exact mixedDeriv_eq_zero_of_not_mem (W.dep X) (W.smooth X) _ f Xs i hi

theorem thetaM_bound {C : ℝ} {l : ℕ} (hB : _root_.YMFlow.Mixed.Bound N l C) (W : LocalTerms N c Cj)
    (Xs : Fin l → Lie N) (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) (f : Fin l → Link ℤ)
    (X : Finset (Link ℤ)) :
    |thetaM W Xs U x f X| ≤ C * (cNorm (W.a X) X l).toReal * ∏ i, ‖Xs i‖ :=
  abs_mixedDeriv_le hB (W.dep X) (W.smooth X) _ f Xs
    (fun _ _ hil => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.OneStep.cNorm_ne_top W X l) _ hil)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow

/-- The corner of the cell of `x`. -/
def cornerP (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun i => x i - x i % (b : ℤ)

/-- The axial gauge function: the sum of `A` along the tree path from the corner of the cell. -/
def lamA (b : ℕ) (A : Field ℤ ℝ) (x : Pt ℤ) : ℝ :=
  pathSum (YMFlow.Lib.Misc.modP b x) (fun g => A (g.1 + cornerP b x, g.2))

theorem modP_add_corner (b : ℕ) (x : Pt ℤ) : YMFlow.Lib.Misc.modP b x + cornerP b x = x := by
  funext i; simp [YMFlow.Lib.Misc.modP, cornerP]

theorem sPt_succ_of_le (r : Pt ℤ) {α β : Dir} (h : β ≤ α) : sPt (r + unit α : Pt ℤ) β = sPt r β := by
  funext l
  simp only [sPt, Pi.add_apply, YMFlow.Lib.Misc.unit_apply]
  split_ifs with h1 h2
  · exact absurd (h2 ▸ h1) (not_lt.2 h)
  · ring
  · rfl

theorem pathSum_row (r : Pt ℤ) (α β : Dir) (hr : ∀ l, 0 ≤ r l) (h0 : ∀ l, α < l → r l = 0)
    (A : Field ℤ ℝ) :
    ∑ t ∈ Finset.range ((r + unit α : Pt ℤ) β).toNat, A (pathL (r + unit α : Pt ℤ) β t) =
      ∑ t ∈ Finset.range (r β).toNat, A (pathL r β t) + if β = α then A (r, α) else 0 := by
  rcases lt_trichotomy β α with hlt | heq | hgt
  · have hrb : (r + unit α : Pt ℤ) β = r β := by
      simp [Pi.add_apply, YMFlow.Lib.Misc.unit_apply, ne_of_lt hlt]
    rw [hrb, if_neg (ne_of_lt hlt), add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pathL, sPt_succ_of_le r hlt.le]
  · subst heq
    have hrb : (r + unit β : Pt ℤ) β = r β + 1 := by simp [Pi.add_apply, YMFlow.Lib.Misc.unit_apply]
    rw [hrb, if_pos rfl, Int.toNat_add (hr β) zero_le_one, Int.toNat_one, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp only [pathL, sPt_succ_of_le r (le_refl β)]
    · simp only [pathL, sPt_succ_of_le r (le_refl β)]
      congr 2
      funext l
      simp only [sPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, YMFlow.Lib.Misc.unit_apply,
        Int.toNat_of_nonneg (hr β)]
      rcases lt_trichotomy l β with h1 | h1 | h1
      · simp [h1, ne_of_lt h1]
      · subst h1; simp
      · simp [not_lt.2 h1.le, ne_of_gt h1, h0 l h1]
  · have hrb : (r + unit α : Pt ℤ) β = r β := by
      simp [Pi.add_apply, YMFlow.Lib.Misc.unit_apply, ne_of_gt hgt]
    rw [hrb, if_neg (ne_of_gt hgt), add_zero, h0 β hgt]
    simp

theorem pathSum_succ (r : Pt ℤ) (α : Dir) (hr : ∀ l, 0 ≤ r l) (h0 : ∀ l, α < l → r l = 0)
    (A : Field ℤ ℝ) : pathSum (r + unit α) A = pathSum r A + A (r, α) := by
  unfold pathSum
  simp only [pathSum_row r α _ hr h0 A, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem modP_tgt {b : ℕ} (hb : 1 ≤ b) {e : Link ℤ} (he : inTree b e) :
    YMFlow.Lib.Misc.modP b e.tgt = YMFlow.Lib.Misc.modP b e.1 + unit e.2 ∧ cornerP b e.tgt = cornerP b e.1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have key : ∀ l, (e.1 l + (unit e.2 : Pt ℤ) l) % (b : ℤ) = e.1 l % b + (unit e.2 : Pt ℤ) l := by
    intro l
    rw [YMFlow.Lib.Misc.unit_apply]
    split_ifs with hl
    · subst hl
      have h1 := he.1
      have h2 := Int.emod_nonneg (e.1 e.2) hb'.ne'
      rw [Int.add_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp
  constructor
  · funext l; simp only [YMFlow.Lib.Misc.modP, Link.tgt, Pi.add_apply, key]
  · funext l; simp only [cornerP, Link.tgt, Pi.add_apply, key]; ring

theorem grad_lamA_tree {b : ℕ} (hb : 1 ≤ b) (A : Field ℤ ℝ) {e : Link ℤ} (he : inTree b e) :
    grad (lamA b A) e = A e := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  obtain ⟨h1, h2⟩ := modP_tgt hb he
  unfold grad lamA
  rw [h1, h2, pathSum_succ (YMFlow.Lib.Misc.modP b e.1) e.2 (fun l => Int.emod_nonneg _ hb'.ne')
    (fun l hl => he.2 l hl)]
  simp only [modP_add_corner, add_sub_cancel_left]

theorem inCell_modP {b : ℕ} (hb : 1 ≤ b) (x : Pt ℤ) : InCell b (YMFlow.Lib.Misc.modP b x) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  intro l
  exact ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩

/-- The points near the links of a finite set. -/
def nearPts (b : ℕ) (S : Finset (Link ℤ)) : Finset (Pt ℤ) :=
  S.biUnion fun e => (Fintype.piFinset fun _ : Dir => Finset.Icc (-(b : ℤ)) b).image fun d => e.1 + d

theorem lamA_support {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ →₀ ℝ) (x : Pt ℤ) (hx : lamA b ⇑A x ≠ 0) :
    x ∈ nearPts b A.support := by
  unfold lamA pathSum at hx
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  have hr := inCell_modP hb x
  have hc := pathL_coord hr α t (Finset.mem_range.1 ht)
  unfold nearPts
  refine Finset.mem_biUnion.2 ⟨((pathL (YMFlow.Lib.Misc.modP b x) α t).1 + cornerP b x, (pathL (YMFlow.Lib.Misc.modP b x) α t).2),
    Finsupp.mem_support_iff.2 hne, Finset.mem_image.2 ⟨YMFlow.Lib.Misc.modP b x - (pathL (YMFlow.Lib.Misc.modP b x) α t).1, ?_, ?_⟩⟩
  · refine Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 ?_
    have := hc l; have := hr l
    simp only [Pi.sub_apply]
    constructor <;> omega
  · have h := modP_add_corner b x
    funext l
    have := congrFun h l
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega

/-- The axial gauge function as a finitely supported function. -/
def lamF {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ →₀ ℝ) : Pt ℤ →₀ ℝ :=
  Finsupp.ofSupportFinite (lamA b ⇑A)
    ((nearPts b A.support).finite_toSet.subset fun x hx => lamA_support hb A x hx)

theorem lamF_apply {b : ℕ} (hb : 1 ≤ b) (A : Link ℤ →₀ ℝ) (x : Pt ℤ) :
    lamF hb A x = lamA b ⇑A x := rfl

theorem proj_add_smul (L : ℕ+) (x v : Pt ℤ) : proj L (x + (L : ℤ) • v) = proj L x := by
  funext α; simp [proj]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {R : Type} [CommRing R]

theorem apply_add_unit_false {Φ : Sym R} (hΦ : Φ.perm = 1) (w : Pt R) {j : Dir}
    (h : Φ.flip j = false) : Φ.apply (w + unit j) = Φ.apply w + unit j := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, unit, Pi.add_apply, Pi.single_eq_same,
      sgn_false h]
    ring
  · simp [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, unit, hk]

theorem apply_add_unit_true {Φ : Sym R} (hΦ : Φ.perm = 1) (w : Pt R) {j : Dir}
    (h : Φ.flip j = true) : Φ.apply (w + unit j) = Φ.apply w - unit j := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, unit, Pi.sub_apply, Pi.single_eq_same,
      sgn_true h, Pi.add_apply]
    ring
  · simp [Sym.apply, hΦ, YMFlow.Lib.Torus.perm_one_symm, unit, hk]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem symbolK_add_int (K : Kern) (k : Dir → ℝ) (n : Pt ℤ) : K.symbolK (k + YMFlow.Lib.Misc.shv n) = K.symbolK k := by
  ext i i'
  simp only [YMFlow.Lib.Torus.symbolK_apply, ewave_add_int]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow

theorem mem_Bset {R : ℕ} {x : Pt ℤ} : x ∈ YMFlow.Lib.Torus.cubeN R ↔ pdist x 0 ≤ R := by
  unfold YMFlow.Lib.Torus.cubeN pdist
  rw [Fintype.mem_piFinset, Finset.sup_le_iff]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_Icc, CoordAbs.cabs, Pi.zero_apply, sub_zero, Finset.mem_univ, true_implies]
  omega

/-- `f` on the box `[-R, R]⁴`, zero outside. -/
def trunc (R : ℕ) (f : Pt ℤ → ℝ) : Pt ℤ → ℝ := fun x => if x ∈ YMFlow.Lib.Torus.cubeN R then f x else 0

/-- The truncated fields: the gradient of the truncated `φ` for the index `i`, the truncation to the
links based in the box for the others. -/
def uR {l : ℕ} (R : ℕ) (i : Fin l) (φ : Pt ℤ → ℝ) (u : Fin l → Link ℤ → ℝ) (t : Fin l)
    (e : Link ℤ) : ℝ :=
  if t = i then grad (trunc R φ) e else if e.1 ∈ YMFlow.Lib.Torus.cubeN R then u t e else 0

theorem uR_ne_zero_mem {l : ℕ} {R : ℕ} {i : Fin l} {φ : Pt ℤ → ℝ} {u : Fin l → Link ℤ → ℝ}
    {t : Fin l} {e : Link ℤ} (h : uR R i φ u t e ≠ 0) : e.1 ∈ YMFlow.Lib.Torus.cubeN (R + 1) := by
  unfold uR at h
  split_ifs at h with h1 h2
  · simp only [grad, trunc] at h
    have hs := pdist_src_le e
    by_cases h3 : e.tgt ∈ YMFlow.Lib.Torus.cubeN R
    · rw [mem_Bset] at h3 ⊢; omega
    · by_cases h4 : e.1 ∈ YMFlow.Lib.Torus.cubeN R
      · rw [mem_Bset] at h4 ⊢; omega
      · simp [h3, h4] at h
  · rw [mem_Bset] at h2 ⊢; omega
  · exact absurd rfl h

theorem trunc_sum_zero {N l : ℕ} (F : Form N l) (hv : F.VanishesOnGrad) (i : Fin l) (φ : Pt ℤ → ℝ)
    (u : Fin l → Link ℤ → ℝ) (X : Fin l → Lie N) (R : ℕ) :
    ∑' es : Fin l → Link ℤ, F es (fun t => uR R i φ u t (es t) • X t) = 0 := by
  classical
  let A : Fin l → (Link ℤ →₀ Lie N) := fun t =>
    Finsupp.onFinset (YMFlow.Lib.Torus.cubeN (R + 1) ×ˢ Finset.univ) (fun e => uR R i φ u t e • X t) (by
      intro e he
      have : uR R i φ u t e ≠ 0 := fun h0 => he (by rw [h0, zero_smul])
      simp [uR_ne_zero_mem this])
  let ψ : Pt ℤ →₀ Lie N :=
    Finsupp.onFinset (YMFlow.Lib.Torus.cubeN R) (fun x => trunc R φ x • X i) (by
      intro x hx
      by_contra hxR
      exact hx (by simp [trunc, hxR]))
  have hgrad : gradFin ψ = A i := by
    refine Finsupp.ext fun e => ?_
    rw [gradFin_apply]
    simp [grad, ψ, A, uR, sub_smul]
  have h0 := hv A i ψ
  rw [hgrad, Function.update_eq_self] at h0
  rw [← h0]
  unfold Form.evalFin
  refine tsum_eq_sum fun es hes => ?_
  rw [Fintype.mem_piFinset] at hes
  push Not at hes
  obtain ⟨t, ht⟩ := hes
  have : uR R i φ u t (es t) • X t = 0 := by
    have := Finsupp.notMem_support_iff.1 ht
    simpa [A] using this
  exact (F es).map_coord_zero t this

theorem uR_eventually {l : ℕ} {R : ℕ} {i : Fin l} {φ : Pt ℤ → ℝ} {u : Fin l → Link ℤ → ℝ}
    (hui : u i = grad φ) (es : Fin l → Link ℤ) (hR : tupleRadius es + 1 ≤ R) (t : Fin l) :
    uR R i φ u t (es t) = u t (es t) := by
  have h1 : pdist (es t).1 0 ≤ tupleRadius es :=
    Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ t)
  have hsrc : (es t).1 ∈ YMFlow.Lib.Torus.cubeN R := by rw [mem_Bset]; omega
  unfold uR
  by_cases ht : t = i
  · subst ht
    have h2 := YMFlow.Lib.LatticeSym.pdist_tgt (es t)
    have htgt : (es t).tgt ∈ YMFlow.Lib.Torus.cubeN R := by rw [mem_Bset]; omega
    simp [grad, trunc, hsrc, htgt, hui]
  · simp [ht, hsrc]

theorem uR_abs_le {l : ℕ} {R : ℕ} {i : Fin l} {φ : Pt ℤ → ℝ} {u : Fin l → Link ℤ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ t e, |u t e| ≤ M) (hφ : ∀ x, |φ x| ≤ 4 * M * (pdist x 0 : ℝ))
    (t : Fin l) (e : Link ℤ) : |uR R i φ u t e| ≤ 8 * M * (1 + (pdist e.1 0 : ℝ)) := by
  have hr : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
  have htr : ∀ x, |trunc R φ x| ≤ 4 * M * (pdist x 0 : ℝ) := by
    intro x
    unfold trunc
    split_ifs
    · exact hφ x
    · simp only [abs_zero]; positivity
  unfold uR
  split_ifs with h1 h2
  · have h3 : (pdist e.tgt 0 : ℝ) ≤ pdist e.1 0 + 1 := by exact_mod_cast YMFlow.Lib.LatticeSym.pdist_tgt e
    calc |grad (trunc R φ) e| = |trunc R φ e.tgt - trunc R φ e.1| := rfl
      _ ≤ |trunc R φ e.tgt| + |trunc R φ e.1| := abs_sub _ _
      _ ≤ 4 * M * (pdist e.tgt 0 : ℝ) + 4 * M * (pdist e.1 0 : ℝ) := add_le_add (htr _) (htr _)
      _ ≤ 8 * M * (1 + (pdist e.1 0 : ℝ)) := by nlinarith
  · calc |u t e| ≤ M := hu t e
      _ ≤ 8 * M * (1 + (pdist e.1 0 : ℝ)) := by nlinarith
  · simp only [abs_zero]; positivity

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow

theorem vanish_core {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 < ν)
    (hF : Summable fun es : Fin l → Link ℤ => Real.exp (ν * (tupleRadius es : ℝ)) * ‖F es‖)
    (hv : F.VanishesOnGrad) (i : Fin l) (φ : Pt ℤ → ℝ) (u : Fin l → Link ℤ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ t e, |u t e| ≤ M) (hφ : ∀ x, |φ x| ≤ 4 * M * (pdist x 0 : ℝ))
    (hui : u i = grad φ) (X : Fin l → Lie N) :
    ∑' es : Fin l → Link ℤ, F es (fun t => u t (es t) • X t) = 0 := by
  have hl : 1 ≤ l := Fin.pos i
  set c : ℝ := 8 * M with hc
  set K : ℝ := c ^ l * (max 1 ((l : ℝ) / ν)) ^ l * ∏ t, ‖X t‖ with hK
  let bound : (Fin l → Link ℤ) → ℝ := fun es =>
    ‖F es‖ * ((c * (1 + (tupleRadius es : ℝ))) ^ l * ∏ t, ‖X t‖)
  have hbound_le : ∀ es, bound es ≤ K * (Real.exp (ν * (tupleRadius es : ℝ)) * ‖F es‖) := by
    intro es
    have h1 := pow_le_exp hl hν (Nat.cast_nonneg (tupleRadius es))
    have h2 : 0 ≤ ∏ t, ‖X t‖ := Finset.prod_nonneg fun t _ => norm_nonneg _
    have h3 : (c * (1 + (tupleRadius es : ℝ))) ^ l ≤
        c ^ l * ((max 1 ((l : ℝ) / ν)) ^ l * Real.exp (ν * (tupleRadius es : ℝ))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc bound es = ‖F es‖ * ((c * (1 + (tupleRadius es : ℝ))) ^ l) * ∏ t, ‖X t‖ := by
          simp only [bound]; ring
      _ ≤ ‖F es‖ * (c ^ l * ((max 1 ((l : ℝ) / ν)) ^ l * Real.exp (ν * (tupleRadius es : ℝ)))) *
          ∏ t, ‖X t‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) h2
      _ = _ := by simp only [hK]; ring
  have hsum : Summable bound := by
    refine Summable.of_nonneg_of_le (fun es => ?_) hbound_le (hF.mul_left K)
    have : 0 ≤ c := by positivity
    positivity
  have hlim : Tendsto (fun R : ℕ => ∑' es : Fin l → Link ℤ,
      F es (fun t => uR R i φ u t (es t) • X t)) atTop
      (𝓝 (∑' es : Fin l → Link ℤ, F es (fun t => u t (es t) • X t))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := bound) hsum (fun es => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (tupleRadius es + 1)] with R hR
      have : (fun t => uR R i φ u t (es t) • X t) = fun t => u t (es t) • X t :=
        funext fun t => by rw [uR_eventually hui es hR t]
      rw [this]
    · refine Eventually.of_forall fun R es => ?_
      calc ‖F es (fun t => uR R i φ u t (es t) • X t)‖
          ≤ ‖F es‖ * ∏ t, ‖uR R i φ u t (es t) • X t‖ := (F es).le_opNorm _
        _ ≤ ‖F es‖ * ∏ t : Fin l, (c * (1 + (tupleRadius es : ℝ)) * ‖X t‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun t _ => norm_nonneg _)
            fun t _ => ?_) (by positivity)
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 := uR_abs_le (R := R) (i := i) hM hu hφ t (es t)
          have h2 : (pdist (es t).1 0 : ℝ) ≤ tupleRadius es := by
            exact_mod_cast Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ t)
          calc |uR R i φ u t (es t)| ≤ 8 * M * (1 + (pdist (es t).1 0 : ℝ)) := h1
            _ ≤ c * (1 + (tupleRadius es : ℝ)) := by
              rw [hc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = bound es := by
          simp only [bound, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, mul_pow]
  have h0 : ∀ R : ℕ, ∑' es : Fin l → Link ℤ, F es (fun t => uR R i φ u t (es t) • X t) = 0 :=
    fun R => trunc_sum_zero F hv i φ u X R
  simp_rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A form of finite weighted sum which vanishes on gradients vanishes on a bounded field and a
bounded gradient (of a function of linear growth). -/
theorem vanish {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 < ν) (hF : F.onorm ν ≠ ⊤)
    (hv : F.VanishesOnGrad) (i : Fin l) (φ : Pt ℤ → ℝ) (u : Fin l → Link ℤ → ℝ) {M : ℝ}
    (hu : ∀ t e, |u t e| ≤ M) (hui : u i = grad φ) (X : Fin l → Lie N) :
    ∑' es : Fin l → Link ℤ, (∏ t, u t (es t)) * F es X = 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu i (0, 0))
  set φ' : Pt ℤ → ℝ := fun x => φ x - φ 0 with hφ'
  have hg : grad φ' = grad φ := by
    funext e; simp [grad, hφ']
  have hgr : ∀ e : Link ℤ, |grad φ e| ≤ M := fun e => by rw [← hui]; exact hu i e
  have h1 := vanish_core F hν (YMFlow.Lib.Series.summable_of_onorm_ne_top F hF) hv i φ' u hM hu
    (fun x => grad_growth' φ hgr x) (hui.trans hg.symm) X
  rw [← h1]
  refine tsum_congr fun es => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

end YMFlow.Lib.Taylor
