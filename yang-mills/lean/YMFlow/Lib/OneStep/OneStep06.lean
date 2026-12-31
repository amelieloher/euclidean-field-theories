module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.OneStep.OneStep06

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Data.WInst`
- `YMFlow.M1.Proofs.Data.Realize`
- `YMFlow.M1.Proofs.Normal.WSmooth`
- `YMFlow.M1.Proofs.Normal.WHess2`
- `YMFlow.M1.Proofs.KForm.Cover`
- `YMFlow.M2.Proofs.LaplaceRadius.WHess`
- `YMFlow.M2.Proofs.LaplaceRadius.WPart`
- `YMFlow.M2.Proofs.LaplaceRadius.WSeries`
- `YMFlow.M1.Proofs.Byparts.Geom`
- `YMFlow.M1.Proofs.Byparts.WeightHyp`
- `YMFlow.M1.Proofs.Byparts.Near`
- `YMFlow.M1.Proofs.Normal.Cover`
- `YMFlow.M1.Proofs.Normal.Avg`
- `YMFlow.M1.Proofs.Normal.Form`
- `YMFlow.M1.Proofs.Normal.Conv`
- `YMFlow.M1.Proofs.Normal.WTerms`
- `YMFlow.M1.Proofs.Normal.WHess3`
- `YMFlow.M1.Proofs.Normal.WHess4`
- `YMFlow.M1.Proofs.Normal.WHess5`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem Dsum_torus_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+} (x : Pt (Torus L))
    (Y : Finset (Link ℤ)) (k : ℕ) :
    Dsum (torusTerm (W.a Y) x) (torusImage x Y) k ≤ (k : ℝ≥0∞) * cNorm (W.a Y) Y k :=
  Dsum_le_mul _ _ k _ fun l hl => (supDeriv_torusTerm_le (W.a Y) Y (W.dep Y) x
    (contDiffAt_of_isCk W Y · l)).trans (supDeriv_le_cNorm _ _ (Finset.mem_Icc.1 hl).2)

theorem W_fin {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (l : ℕ) :
    ∑' i : Pt (Torus L) × Finset (Link ℤ), supDeriv (torusTerm (W.a i.2) i.1) (torusImage i.1 i.2) l ≠ ⊤ := by
  have hpt : ∀ i : Pt (Torus L) × Finset (Link ℤ),
      supDeriv (torusTerm (W.a i.2) i.1) (torusImage i.1 i.2) l ≤
        ENNReal.ofReal (Real.exp (c0 * dOrigin i.2)) * cNorm (W.a i.2) i.2 l := by
    intro i
    refine (supDeriv_torusTerm_le (W.a i.2) i.2 (W.dep i.2) i.1 (contDiffAt_of_isCk W i.2 · l)).trans ?_
    refine (supDeriv_le_cNorm _ _ le_rfl).trans ?_
    calc cNorm (W.a i.2) i.2 l = 1 * cNorm (W.a i.2) i.2 l := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by
          have := W.c_pos
          positivity))) le_rfl
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hpt)
  rw [tsum_pt_prod]
  refine ENNReal.sum_ne_top.2 fun x _ => ?_
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable l)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem contDiff_Psi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Psi (N := N) ·) := by
  have hE : ∀ k : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin 4 → Lie N) × (Fin 4 → YMFlow.Lib.SUChart.Mat N) => exp (YMFlow.Lib.SUChart.iota N (z.1 k))) := fun k =>
    YMFlow.Lib.Taylor.contDiff_expM.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp ((contDiff_apply ℝ _ k).comp contDiff_fst))
  have hE' : ∀ k : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin 4 → Lie N) × (Fin 4 → YMFlow.Lib.SUChart.Mat N) => exp (-(YMFlow.Lib.SUChart.iota N (z.1 k)))) := fun k =>
    YMFlow.Lib.Taylor.contDiff_expM.comp (((YMFlow.Lib.SUChart.iota N).contDiff.comp ((contDiff_apply ℝ _ k).comp contDiff_fst)).neg)
  have hM : ∀ k : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin 4 → Lie N) × (Fin 4 → YMFlow.Lib.SUChart.Mat N) => z.2 k) := fun k =>
    (contDiff_apply ℝ _ k).comp contDiff_snd
  unfold Psi
  exact contDiff_const.sub (((trRe N).contDiff.comp
    ((((((((hE 0).mul (hM 0)).mul (hE 1)).mul (hM 1)).mul (hM 2)).mul (hE' 2)).mul (hM 3)).mul
      (hE' 3))).div_const _)

theorem contDiff_GG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (GG N) :=
  contDiff_Psi.comp (contDiff_id.prodMk contDiff_const)

theorem fderiv2_GG_diag (h : Fin 4 → Lie N) :
    fderiv ℝ (fderiv ℝ (GG N)) 0 h h = inner ℝ (Sv h) (Sv h) := by
  have key := ContinuousLinearMap.iteratedFDeriv_comp_right
    (ContinuousLinearMap.toSpanSingleton ℝ h) (contDiff_GG (N := N)) (0 : ℝ) (i := 2)
    h2top
  have e1 : iteratedDeriv 2 (fun t : ℝ => Psi N (t • h, m1 N)) 0 =
      iteratedFDeriv ℝ 2 (GG N) 0 (fun _ => h) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have : (fun t : ℝ => Psi N (t • h, m1 N)) =
        (GG N) ∘ ⇑(ContinuousLinearMap.toSpanSingleton ℝ h) := by
      funext t; simp [GG, ContinuousLinearMap.toSpanSingleton_apply]
    rw [this, key]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [← iteratedDeriv_Psi_line, e1, iteratedFDeriv_two_apply]

theorem fderiv2_GG (h k : Fin 4 → Lie N) :
    fderiv ℝ (fderiv ℝ (GG N)) 0 h k = inner ℝ (Sv h) (Sv k) := by
  have hs : IsSymmSndFDerivAt ℝ (GG N) 0 :=
    ((contDiff_GG (N := N)).of_le (m := 2)
      h2top).contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 := fderiv2_GG_diag (h + k)
  have h2 := fderiv2_GG_diag h
  have h3 := fderiv2_GG_diag k
  have hsy := hs h k
  simp only [map_add, add_apply] at h1
  have e : Sv (h + k) = Sv h + Sv k := by
    simp only [Sv, Pi.add_apply]; abel
  rw [e, inner_add_left, inner_add_right, inner_add_right, h2, h3] at h1
  have hc := real_inner_comm (Sv k) (Sv h)
  linarith

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ}

theorem coverForm_adSU (hgi : ∀ Y, GaugeInv (a Y)) (hl : 1 ≤ 2) {es : Fin 2 → Link ℤ}
    (hs : CoverFormSummable a 2 es) (V : SU N) (x : Fin 2 → Lie N) :
    coverForm a 2 hl es (fun i => adSU V (x i)) = coverForm a 2 hl es x := by
  rw [coverForm_apply hl hs, coverForm_apply hl hs]
  refine tsum_congr fun t => ?_
  exact YMFlow.Lib.SUChart.derivForm_adSU _ (gaugeInv_shift (hgi t.2) t.1) V _ es x

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem coverForm_one_zero (W : LocalTerms N c Cj) (hl : 1 ≤ 1) (es : Fin 1 → Link ℤ) :
    coverForm W.a 1 hl es = 0 := by
  unfold coverForm
  simp only [YMFlow.Lib.SUChart.derivForm_one_zero _ (gaugeInv_shift (W.gauge _) _), tsum_zero]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}

/-- The bound on one term. -/
theorem wterm_bound {r C : ℝ}
    (hch : ∀ (R : Type) [CommRing R] [DecidableEq R] (Y : Finset (Link R)) (f : Field R (SU N) → ℝ),
      DependsOn f (Y : Set (Link R)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y →
      ∀ (V : Field R (SU N)) (M : ℝ), (∀ (V' : Field R (SU N)) (m : ℕ), m ≤ 3 →
        ‖derivX f Y V' m‖ ≤ M) →
      ∀ b : Y → Lie N, ‖b‖ < r → ContDiffAt ℝ (3 : ℕ) (chart f Y V) b ∧
        ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (chart f Y V) b‖ ≤ C * M)
    {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+} (p : Pt (Torus L) × Finset (Link ℤ))
    {b : Field (Torus L) (Lie N)} (hb : ‖b‖ < r) :
    ContDiffAt ℝ (3 : ℕ) (wterm W p) b ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (wterm W p) b‖ ≤ C * (cNorm (W.a p.2) p.2 3).toReal := by
  have hM : ∀ (V' : Field ℤ (SU N)) (m : ℕ), m ≤ 3 →
      ‖derivX (W.a p.2) p.2 V' m‖ ≤ (cNorm (W.a p.2) p.2 3).toReal :=
    fun V' m hm => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (cNorm_ne_top W p.2 3) V' hm
  obtain ⟨h1, h2⟩ := hch ℤ p.2 (W.a p.2) (W.dep p.2) (W.smooth p.2) 1 _ hM (piX p.1 p.2 b)
    ((norm_piX_apply_le _ _ b).trans_lt hb)
  refine ⟨h1.comp b (piX p.1 p.2).contDiff.contDiffAt, fun k hk => ?_⟩
  have e := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (piX p.1 p.2) h1 hk
  unfold wterm
  change ‖iteratedFDeriv ℝ k (chart (W.a p.2) p.2 1 ∘ piX p.1 p.2) b‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin k, ‖(piX p.1 p.2 : Field (Torus L) (Lie N) →L[ℝ] _)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => by positivity) fun _ _ => norm_piX_le _ _
  calc ‖iteratedFDeriv ℝ k (chart (W.a p.2) p.2 1) (piX p.1 p.2 b)‖ * _
      ≤ ‖iteratedFDeriv ℝ k (chart (W.a p.2) p.2 1) (piX p.1 p.2 b)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h2 k hk

theorem abs_le_cNorm {R : Type} [CommRing R] [DecidableEq R] {f : Field R (SU N) → ℝ}
    {Y : Finset (Link R)} {n : ℕ} (h : cNorm f Y n ≠ ⊤) (U : Field R (SU N)) :
    |f U| ≤ (cNorm f Y n).toReal := by
  have h1 := YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule h U (Nat.zero_le n)
  have e : f U = derivX f Y U 0 (fun i => Fin.elim0 i) := by
    simp only [derivX, iteratedFDeriv_zero_apply, chart]
    congr 1
    funext e
    simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']
  rw [e, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa using h1

theorem abs_wterm_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+}
    (p : Pt (Torus L) × Finset (Link ℤ)) (A : Field (Torus L) (Lie N)) :
    |wterm W p A| ≤ (cNorm (W.a p.2) p.2 3).toReal :=
  abs_le_cNorm (cNorm_ne_top W p.2 3) _

theorem psi_eq_tsum {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+) :
    (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) =
      fun A => ∑' p : Pt (Torus L) × Finset (Link ℤ), wterm W p A := by
  funext A
  refine onTorus_eq_tsum W A (Summable.of_norm_bounded (g := fun p : Pt (Torus L) ×
    Finset (Link ℤ) => 1 * ((cNorm (W.a p.2) p.2 3).toReal * (p.2.card : ℝ) ^ 0))
    (summable_pair_weight W L 1 zero_le_one 0) fun p => ?_)
  simpa [Real.norm_eq_abs] using abs_wterm_le W p A

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}
variable {r C : ℝ} (hch : ChartBound N r C) (hC : 0 ≤ C)
  {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+)

include hch hC in
/-- The derivatives of `ψ` on the ball are the series of the derivatives of the terms. -/
theorem psi_iteratedFDeriv {b : Field (Torus L) (Lie N)} (hb : ‖b‖ < r) {k : ℕ} (hk : k ≤ 3) :
    iteratedFDeriv ℝ k (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) b =
      ∑' p, iteratedFDeriv ℝ k (wterm W p) b := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg b) hb
  rw [psi_eq_tsum W L]
  refine (YMFlow.Lib.Series.iteratedFDeriv_tsum_ball (f := wterm W) hr 3
    (fun p b' hb' => (wterm_bound hch W p (by simpa using hb')).1)
    (v := fun _ p => C * ((cNorm (W.a p.2) p.2 3).toReal * (p.2.card : ℝ) ^ 0))
    (fun _ _ => summable_pair_weight W L C hC 0)
    (fun k hk p b' hb' => by
      simpa using (wterm_bound hch W p (by simpa using hb')).2 k hk)).1 k hk b
    (by simpa using hb)

include hch hC in
theorem summable_wterm_deriv {b : Field (Torus L) (Lie N)} (hb : ‖b‖ < r) {k : ℕ} (hk : k ≤ 3) :
    Summable fun p : Pt (Torus L) × Finset (Link ℤ) => ‖iteratedFDeriv ℝ k (wterm W p) b‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => by simpa using (wterm_bound hch W p hb).2 k hk)
    (summable_pair_weight W L C hC 0)

include hch hC in
/-- `ψ` is `C²` on the ball. -/
theorem psi_contDiffAt {A : Field (Torus L) (Lie N)} (hA : ‖A‖ < r) :
    ContDiffAt ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A := by
  have hr : 0 < r - ‖A‖ := by linarith
  have hball : ∀ b ∈ Metric.ball (0 : Field (Torus L) (Lie N)) (r - ‖A‖), ‖A + b‖ < r := by
    intro b hb
    have : ‖b‖ < r - ‖A‖ := by simpa using hb
    linarith [norm_add_le A b]
  have h := (YMFlow.Lib.Series.iteratedFDeriv_tsum_ball (f := fun p h => wterm W p (A + h)) hr 2
    (fun p b hb => by
      have h1 : ContDiffAt ℝ (2 : ℕ) (wterm W p) (A + b) :=
        ((wterm_bound hch W p (hball b hb)).1).of_le (by norm_num)
      exact h1.comp b ((contDiff_const.add contDiff_id).contDiffAt))
    (v := fun _ p => C * ((cNorm (W.a p.2) p.2 3).toReal * (p.2.card : ℝ) ^ 0))
    (fun _ _ => summable_pair_weight W L C hC 0)
    (fun k hk p b hb => by
      rw [iteratedFDeriv_comp_add_left]
      simpa using (wterm_bound hch W p (hball b hb)).2 k (by omega))).2
  rw [psi_eq_tsum W L]
  have e : (fun y : Field (Torus L) (Lie N) => ∑' p, wterm W p y) =
      (fun h => ∑' p, wterm W p (A + h)) ∘ fun y => y - A := by
    funext y; simp
  rw [e]
  have h2 : ContDiffAt ℝ 2 (fun y : Field (Torus L) (Lie N) => y - A) A :=
    contDiffAt_id.sub contDiffAt_const
  have h' : ContDiffAt ℝ 2 (fun h => ∑' p, wterm W p (A + h)) (A - A) := by simpa using h
  exact ContDiffAt.comp (g := fun h => ∑' p, wterm W p (A + h)) (f := fun y => y - A) A h' h2

include hch in
theorem wterm_d2_eq (p : Pt (Torus L) × Finset (Link ℤ)) {b : Field (Torus L) (Lie N)}
    (hb : ‖b‖ < r) (D : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 (wterm W p) b ![D, D] =
      iteratedFDeriv ℝ 2 (chart (W.a p.2) p.2 1) (piX p.1 p.2 b)
        ![piX p.1 p.2 D, piX p.1 p.2 D] := by
  have hM : ∀ (V' : Field ℤ (SU N)) (m : ℕ), m ≤ 3 →
      ‖derivX (W.a p.2) p.2 V' m‖ ≤ (cNorm (W.a p.2) p.2 3).toReal :=
    fun V' m hm => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (cNorm_ne_top W p.2 3) V' hm
  have h1 := (hch ℤ p.2 (W.a p.2) (W.dep p.2) (W.smooth p.2) 1 _ hM (piX p.1 p.2 b)
    ((norm_piX_apply_le _ _ b).trans_lt hb)).1
  have e := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (piX p.1 p.2) h1 (i := 2) (by norm_num)
  unfold wterm
  change iteratedFDeriv ℝ 2 (chart (W.a p.2) p.2 1 ∘ piX p.1 p.2) b ![D, D] = _
  rw [e, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

include hch hC in
theorem wterm_lip (p : Pt (Torus L) × Finset (Link ℤ)) {A : Field (Torus L) (Lie N)}
    (hA : ‖A‖ < r) (D : Field (Torus L) (Lie N)) :
    |iteratedFDeriv ℝ 2 (wterm W p) A ![D, D] - iteratedFDeriv ℝ 2 (wterm W p) 0 ![D, D]| ≤
      C * (cNorm (W.a p.2) p.2 3).toReal * ‖A‖ *
        ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg A) hA
  have h0 : ‖(0 : Field (Torus L) (Lie N))‖ < r := by simpa using hr
  rw [wterm_d2_eq hch W L p hA, wterm_d2_eq hch W L p h0, map_zero]
  have hM : ∀ (V' : Field ℤ (SU N)) (m : ℕ), m ≤ 3 →
      ‖derivX (W.a p.2) p.2 V' m‖ ≤ (cNorm (W.a p.2) p.2 3).toReal :=
    fun V' m hm => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (cNorm_ne_top W p.2 3) V' hm
  have hb := fun (a : p.2 → Lie N) (ha : a ∈ Metric.ball (0 : p.2 → Lie N) r) =>
    hch ℤ p.2 (W.a p.2) (W.dep p.2) (W.smooth p.2) 1 _ hM a (by simpa using ha)
  have hpA : piX p.1 p.2 A ∈ Metric.ball (0 : p.2 → Lie N) r := by
    simpa using (norm_piX_apply_le _ _ A).trans_lt hA
  have key := YMFlow.Lib.Misc.d2_lip (F := chart (W.a p.2) p.2 1) (r := r)
    (M := C * (cNorm (W.a p.2) p.2 3).toReal) (fun a ha => (hb a ha).1)
    (fun a ha => (hb a ha).2 3 le_rfl) hpA (piX p.1 p.2 D)
  refine key.trans ?_
  have hCM : 0 ≤ C * (cNorm (W.a p.2) p.2 3).toReal := mul_nonneg hC ENNReal.toReal_nonneg
  have hcm : 0 ≤ C := hC
  have h1 := norm_piX_apply_le p.1 p.2 A
  have h2 := norm_piX_sq_le p.1 p.2 D
  calc C * (cNorm (W.a p.2) p.2 3).toReal * ‖piX p.1 p.2 A‖ * ‖piX p.1 p.2 D‖ ^ 2
      ≤ C * (cNorm (W.a p.2) p.2 3).toReal * ‖A‖ * ‖piX p.1 p.2 D‖ ^ 2 := by gcongr
    _ ≤ _ := by gcongr

include hch hC in
/-- **The second derivative of the action part is Lipschitz**, uniformly in the torus. -/
theorem psi_lip {A : Field (Torus L) (Lie N)} (hA : ‖A‖ < r) (D : Field (Torus L) (Lie N)) :
    |iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A ![D, D] -
      iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0 ![D, D]| ≤
      C * (∑' X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * X.card) * ‖A‖ *
        ∑ e, ‖D e‖ ^ 2 := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg A) hA
  have h0 : ‖(0 : Field (Torus L) (Lie N))‖ < r := by simpa using hr
  rw [psi_iteratedFDeriv hch hC W L hA (by norm_num), psi_iteratedFDeriv hch hC W L h0 (by norm_num)]
  have hn1 := summable_wterm_deriv hch hC W L hA (k := 2) (by norm_num)
  have hn0 := summable_wterm_deriv hch hC W L h0 (k := 2) (by norm_num)
  rw [eval_tsum _ hn1.of_norm, eval_tsum _ hn0.of_norm]
  have hv1 : Summable fun p : Pt (Torus L) × Finset (Link ℤ) =>
      iteratedFDeriv ℝ 2 (wterm W p) A ![D, D] :=
    Summable.of_norm_bounded (hn1.mul_right (‖D‖ ^ 2)) fun p => by
      simpa [Real.norm_eq_abs] using YMFlow.Lib.Misc.abs_eval_two_le (iteratedFDeriv ℝ 2 (wterm W p) A) D
  have hv0 : Summable fun p : Pt (Torus L) × Finset (Link ℤ) =>
      iteratedFDeriv ℝ 2 (wterm W p) 0 ![D, D] :=
    Summable.of_norm_bounded (hn0.mul_right (‖D‖ ^ 2)) fun p => by
      simpa [Real.norm_eq_abs] using YMFlow.Lib.Misc.abs_eval_two_le (iteratedFDeriv ℝ 2 (wterm W p) 0) D
  rw [← hv1.tsum_sub hv0]
  have hg := summable_gamma W L D
  have hβ : Summable fun p : Pt (Torus L) × Finset (Link ℤ) => C * ‖A‖ *
      ((cNorm (W.a p.2) p.2 3).toReal * ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2) :=
    hg.mul_left _
  have hle : ∀ p : Pt (Torus L) × Finset (Link ℤ),
      ‖iteratedFDeriv ℝ 2 (wterm W p) A ![D, D] - iteratedFDeriv ℝ 2 (wterm W p) 0 ![D, D]‖ ≤
        C * ‖A‖ * ((cNorm (W.a p.2) p.2 3).toReal *
          ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2) := fun p => by
    rw [Real.norm_eq_abs]
    refine (wterm_lip hch hC W L p hA D).trans (le_of_eq ?_)
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hβ)).trans ?_
  refine (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hβ)
    hβ).trans ?_
  rw [tsum_mul_left]
  have hCA : 0 ≤ C * ‖A‖ := mul_nonneg hC (norm_nonneg A)
  calc C * ‖A‖ * _ ≤ C * ‖A‖ * ((∑' X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * X.card) *
        ∑ e, ‖D e‖ ^ 2) := mul_le_mul_of_nonneg_left (tsum_gamma_le W L D) hCA
    _ = _ := by ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {b : ℕ} {Lc Lf : ℕ+}

theorem inCells_of_near (h : (Lf : ℕ) = b * Lc) (hb : 2 < b) (o : Pt (Torus Lc)) (R : ℕ)
    (x : Pt (Torus Lf)) (δ : Pt ℤ) (R₀ : ℕ) (hδ : ∀ α, |δ α| ≤ (R₀ : ℤ) * b + 1)
    (hx : x = coarsePt h o + proj Lf δ) (hR : R₀ + 1 ≤ R) : InCellsT h o R x := by
  have hb0 : (0 : ℤ) < b := by omega
  refine ⟨o + proj Lc (fun α => δ α / b), ⟨_, fun α => ?_, rfl⟩,
    fun α => (δ α % b).toNat, fun α => ?_, ?_⟩
  · have h2 : |δ α / b| ≤ (R₀ : ℤ) + 1 := by
      have := hδ α
      rw [abs_le] at this ⊢
      have hb' : (3 : ℤ) ≤ b := by omega
      constructor
      · have := (Int.le_ediv_iff_mul_le hb0).2 (show (-((R₀ : ℤ) + 1)) * b ≤ δ α by nlinarith [this.1])
        linarith
      · have := (Int.ediv_lt_iff_lt_mul hb0).2 (show δ α < ((R₀ : ℤ) + 2) * b by nlinarith [this.2])
        linarith
    have : ((R₀ + 1 : ℕ) : ℤ) ≤ R := by exact_mod_cast hR
    push_cast at this
    linarith
  · show (δ α % b).toNat < b
    have : δ α % b < b := Int.emod_lt_of_pos _ hb0
    have h0 : 0 ≤ δ α % b := Int.emod_nonneg _ hb0.ne'
    omega
  · rw [hx, YMFlow.Lib.Taylor.coarsePt_add_proj]
    funext α
    have h0 : 0 ≤ δ α % b := Int.emod_nonneg _ hb0.ne'
    have h1 : (((δ α % b).toNat : ℕ) : Torus Lf) = (((δ α % b : ℤ)) : Torus Lf) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have h2 : ((δ α : ℤ) : Torus Lf) =
        ((b * (δ α / b) : ℤ) : Torus Lf) + ((δ α % b : ℤ) : Torus Lf) := by
      rw [← Int.cast_add, Int.mul_ediv_add_emod]
    simp only [Pi.add_apply, proj, coarseZ]
    rw [h1, h2]
    push_cast
    ring

/-- The fine links within `(R - 1) b` of `b o` are links of `bY`. -/
theorem linkOfCells_of_pdist (h : (Lf : ℕ) = b * Lc) (hb : 2 < b) (o : Pt (Torus Lc)) {R R₀ : ℕ}
    (hR : R₀ + 1 ≤ R) (f : Link (Torus Lf)) (hf : pdist f.1 (coarsePt h o) ≤ R₀ * b) :
    LinkOfCellsT h o R f := by
  obtain ⟨δ, hδ, hx⟩ := YMFlow.Lib.LatticeSym.exists_lift hf
  refine ⟨inCells_of_near h hb o R f.1 δ R₀ (fun α => ?_) hx hR,
    inCells_of_near h hb o R f.tgt (δ + unit f.2) R₀ (fun α => ?_) ?_ hR⟩
  · have := hδ α
    push_cast at this
    linarith
  · have h1 := hδ α
    have h2 : |(unit f.2 : Pt ℤ) α| ≤ 1 := by
      by_cases hα : α = f.2 <;> simp [unit, hα]
    calc |((δ + unit f.2 : Pt ℤ) α)| ≤ |δ α| + |(unit f.2 : Pt ℤ) α| := abs_add_le _ _
      _ ≤ (R₀ : ℤ) * b + 1 := by push_cast at h1; linarith
  · unfold Link.tgt
    rw [hx, YMFlow.Lib.LatticeSym.proj_add_unit]
    abel

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The fine links near `bf` for a near coarse link `f` are links of `bY`. -/
theorem cells_of_near {e' : Link (Torus (F.side m))} {Rf : ℕ}
    (he' : pdist e'.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf) (hR : 2 * K.R₀ + Rf + 1 ≤ S.RY)
    {f : Link (Torus (F.side (m + 1)))} (hf : f ∈ NearSet (hm1 := hm1) e')
    {g : Link (Torus (F.side m))} (hg : ldist g (coarsePos (F.side_succ hm1) f) ≤ K.R₀ * K.b) :
    LinkOfCellsT (F.side_succ hm1) S.o S.RY g := by
  have hb := K.three_le_b
  have hf' : ldist e' (coarsePos (F.side_succ hm1) f) ≤ K.R₀ * K.b := (Finset.mem_filter.1 hf).2
  refine linkOfCells_of_pdist (F.side_succ hm1) (by omega) S.o (R₀ := 2 * K.R₀ + Rf) hR g ?_
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_Realise g.1 (coarsePt (F.side_succ hm1) f.1) (coarsePt (F.side_succ hm1) S.o)
  have h2 := YMFlow.Lib.LatticeSym.pdist_triangle_Realise (coarsePt (F.side_succ hm1) f.1) e'.1 (coarsePt (F.side_succ hm1) S.o)
  have h3 : pdist (coarsePt (F.side_succ hm1) f.1) e'.1 = ldist e' (coarsePos (F.side_succ hm1) f) :=
    YMFlow.Lib.LatticeSym.pdist_comm _ _
  have h4 : ldist g (coarsePos (F.side_succ hm1) f) = pdist g.1 (coarsePt (F.side_succ hm1) f.1) := rfl
  nlinarith

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

/-- A link at distance `≤ R_f ≤ (R_Y - 1)b` of the coarse point is in `bY`, at distance
`≥ (R_Y - 1)b - R_f` of every link outside. -/
theorem near_geom {Lf Lc : ℕ+} {b : ℕ} (h : (Lf : ℕ) = b * Lc) (hb : 2 < b) (o : Pt (Torus Lc))
    {RY Rf : ℕ} (hRY : 1 ≤ RY) (hRf : Rf ≤ (RY - 1) * b) (e' : Link (Torus Lf))
    (he' : pdist e'.1 (coarsePt h o) ≤ Rf) :
    LinkOfCellsT h o RY e' ∧ ∀ f, ¬ LinkOfCellsT h o RY f →
      (((RY - 1) * b : ℕ) : ℝ) - Rf ≤ (ldist e' f : ℝ) := by
  refine ⟨linkOfCells_of_pdist h hb o (R₀ := RY - 1) (by omega) e' (he'.trans hRf), fun f hf => ?_⟩
  by_contra hlt
  have h0 : (ldist e' f : ℝ) + Rf < (((RY - 1) * b : ℕ) : ℝ) := by linarith [not_le.1 hlt]
  have h1 : ldist e' f + Rf < (RY - 1) * b := by exact_mod_cast h0
  have h2 : pdist f.1 (coarsePt h o) ≤ ldist e' f + Rf := by
    have := YMFlow.Lib.LatticeSym.pdist_triangle_Realise f.1 e'.1 (coarsePt h o)
    rw [YMFlow.Lib.LatticeSym.pdist_comm f.1 e'.1] at this
    exact this.trans (by unfold ldist; omega)
  exact hf (linkOfCells_of_pdist h hb o (R₀ := RY - 1) (by omega) f (by omega))

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sm_eq_zero {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {l : ℕ} {es : Fin l → Link ℤ}
    {t : Pt ℤ × Finset (Link ℤ)} (h : ¬ ∀ i, es i ∈ shiftLinks t.1 t.2) : sm a l es t = 0 :=
  YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h

theorem derivForm_comb {ι : Type} (s : Finset ι) (g : ι → Field ℤ (SU N) → ℝ) (r : ℝ)
    (Y : Finset (Link ℤ)) (l : ℕ) (es : Fin l → Link ℤ)
    (hg : ∀ σ ∈ s, ContDiffAt ℝ l (chart (g σ) Y 1) 0) :
    derivForm (fun V => r * ∑ σ ∈ s, g σ V) Y l es = r • ∑ σ ∈ s, derivForm (g σ) Y l es := by
  by_cases h : ∀ i, es i ∈ Y
  · ext Z
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h, derivX_comb s g r Y 1 l hg]
    simp only [smul_apply, sum_apply,
      smul_eq_mul, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    simp [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]

theorem derivForm_sub_const (g : Field ℤ (SU N) → ℝ) (k : ℝ) (Y : Finset (Link ℤ)) (l : ℕ)
    (hl : 1 ≤ l) (es : Fin l → Link ℤ) (hg : ContDiffAt ℝ l (chart g Y 1) 0) :
    derivForm (fun V => g V - k) Y l es = derivForm g Y l es := by
  by_cases h : ∀ i, es i ∈ Y
  · ext Z
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    unfold derivX
    have hc : chart (fun V => g V - k) Y 1 = chart g Y 1 - fun _ => k := by
      funext a
      rfl
    rw [hc, iteratedFDeriv_sub_apply hg contDiffAt_const, iteratedFDeriv_const_of_ne (by omega)]
    simp
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h, YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- The derivative form of a pulled function (at the flat field the isometry of the chart is a sign). -/
theorem derivForm_pull (σ : PointSym) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hG : DependsOn G (X : Set (Link ℤ))) (l : ℕ) (fs : Fin l → Link ℤ) (Z : Fin l → Lie N) :
    derivForm (fun V => G ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X) l (fun i => YMFlow.Lib.LatticeSym.linkMap σ (fs i)) Z =
      (∏ i, YMFlow.Lib.LatticeSym.sg σ (fs i)) * derivForm G X l fs Z := by
  by_cases h : ∀ i, fs i ∈ X
  · have h' : ∀ i, YMFlow.Lib.LatticeSym.linkMap σ (fs i) ∈ σ.imageSet X := fun i => Finset.mem_image_of_mem _ (h i)
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h', YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    unfold derivX
    rw [chart_pull σ hG 1, YMFlow.Lib.LatticeSym.pull_one']
    have h1 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_equiv_right (pullL σ X (1 : Field ℤ (SU N))).toContinuousLinearEquiv
      (chart G X 1) 0 l
    rw [show ((pullL σ X (1 : Field ℤ (SU N))).toContinuousLinearEquiv : _ → _) =
      pullL σ X (1 : Field ℤ (SU N)) from rfl] at h1
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h2 : ∀ i, (pullL σ X (1 : Field ℤ (SU N)))
        (Pi.single (⟨YMFlow.Lib.LatticeSym.linkMap σ (fs i), h' i⟩ : σ.imageSet X) (Z i)) =
        YMFlow.Lib.LatticeSym.sg σ (fs i) • Pi.single (⟨fs i, h i⟩ : X) (Z i) := fun i => by
      rw [pullL_single σ X (fs i) (h i) (h' i), Pi.single_smul]
    have h0 : (pullL σ X (1 : Field ℤ (SU N))) 0 = 0 := map_zero _
    rw [h0]
    change (iteratedFDeriv ℝ l (chart G X 1) 0) (fun i => (pullL σ X (1 : Field ℤ (SU N)))
        (Pi.single (⟨YMFlow.Lib.LatticeSym.linkMap σ (fs i), h' i⟩ : σ.imageSet X) (Z i))) = _
    rw [show (fun i => (pullL σ X (1 : Field ℤ (SU N)))
        (Pi.single (⟨YMFlow.Lib.LatticeSym.linkMap σ (fs i), h' i⟩ : σ.imageSet X) (Z i))) =
        fun i => YMFlow.Lib.LatticeSym.sg σ (fs i) • Pi.single (⟨fs i, h i⟩ : X) (Z i) from funext h2]
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  · have h' : ¬ ∀ i, YMFlow.Lib.LatticeSym.linkMap σ (fs i) ∈ σ.imageSet X := by
      intro h2
      apply h
      intro i
      have := h2 i
      rw [YMFlow.Lib.LatticeSym.imageSet_eq, Finset.mem_image] at this
      obtain ⟨e, he, he'⟩ := this
      rwa [← YMFlow.Lib.LatticeSym.lk_injective σ he']
    rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h', YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    simp

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}

theorem exists_chartBound (N : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ChartBound N r C := by
  obtain ⟨r, hr, C, hC, h⟩ := YMFlow.Lib.SUChart.exists_chart_bound (N := N) 3
  exact ⟨r, hr, C, hC, fun R _ _ Y f hd hk V M hM b hb => h R Y f hd hk V M hM b hb⟩

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `|a_X(V)| ≤ ‖a_X‖_{C^0}`. -/
theorem norm_le_cNorm (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    ‖W.a X V‖ ≤ (cNorm (W.a X) X 0).toReal := by
  have h := YMFlow.Lib.Taylor.norm_derivX_le W X V (le_refl 0)
  rwa [derivX, norm_iteratedFDeriv_zero, chart_zero'] at h

/-- `∑_X |a_X(V)|` converges for every field `V`. -/
theorem summable_a (W : LocalTerms N c Cj) (V : Field ℤ (SU N)) :
    Summable fun X : Finset (Link ℤ) => ‖W.a X V‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun X => norm_le_cNorm W X V)
    (by simpa using YMFlow.Lib.Graphs.summable_card_pow_mul W 0 0)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem chart_wil (p : Plaq ℤ) (U : Field ℤ (SU N)) (a : (linkOf p) → Lie N) :
    chart (wilsonCoverTerm (N := N) p) (linkOf p) U a = Psi N (Tp p a, mU p U) := by
  have hk : ∀ k, extendZero (linkOf p) a (p.links k) = Tp p a k := fun k => by
    simp [extendZero, links_mem, Tp_apply]
  unfold chart wilsonCoverTerm rho Psi
  rw [YMFlow.Lib.Taylor.hol_mat, hk, hk, hk, hk]
  simp only [mU, YMFlow.Lib.SUChart.iota_apply, trRe_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem chart_wil_eq (p : Plaq ℤ) (U : Field ℤ (SU N)) :
    chart (wilsonCoverTerm (N := N) p) (linkOf p) U =
      (fun z => Psi N (((0 : Fin 4 → Lie N), mU p U) + z)) ∘
        (ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tp p) := by
  funext a
  rw [chart_wil]
  simp

theorem contDiff_chart_wil (p : Plaq ℤ) (U : Field ℤ (SU N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (wilsonCoverTerm (N := N) p) (linkOf p) U) := by
  rw [chart_wil_eq]
  exact (contDiff_Psi.comp (contDiff_const.add contDiff_id)).comp
    ((ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tp p)).contDiff

theorem isCk_wil (p : Plaq ℤ) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (wilsonCoverTerm (N := N) p) (linkOf p) := by
  intro U
  exact (contDiff_chart_wil p U).contDiffAt

theorem norm_derivX_wil (p : Plaq ℤ) (U : Field ℤ (SU N)) (j : ℕ) :
    ‖derivX (wilsonCoverTerm (N := N) p) (linkOf p) U j‖ ≤
      ‖iteratedFDeriv ℝ j (Psi N) ((0 : Fin 4 → Lie N), mU p U)‖ := by
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => Psi N (((0 : Fin 4 → Lie N), mU p U) + z)) :=
    contDiff_Psi.comp (contDiff_const.add contDiff_id)
  have key := ContinuousLinearMap.iteratedFDeriv_comp_right
    ((ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tp p)) hg
    (0 : (linkOf p) → Lie N) (i := j) (by exact_mod_cast le_top)
  rw [map_zero, iteratedFDeriv_comp_add_left] at key
  have e1 : derivX (wilsonCoverTerm (N := N) p) (linkOf p) U j =
      (iteratedFDeriv ℝ j (Psi N) (((0 : Fin 4 → Lie N), mU p U) + 0)).compContinuousLinearMap
        fun _ => (ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tp p) := by
    unfold derivX
    rw [chart_wil_eq p U]
    exact key
  rw [e1]
  have h1 : ∀ a : (linkOf p) → Lie N,
      ‖((ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tp p)) a‖ ≤ ‖a‖ := fun a => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Prod.norm_def]
    have h2 : ‖Tp (N := N) p a‖ ≤ ‖a‖ := (Tp (N := N) p).le_opNorm a |>.trans
      (by simpa using mul_le_of_le_one_left (norm_nonneg _) (norm_Tp_le p))
    simpa using h2
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ j (Psi N) (((0 : Fin 4 → Lie N), mU p U) + 0)).le_opNorm _).trans ?_
  simp only [add_zero]
  gcongr with i
  exact h1 _

theorem exists_bound_wil (p : Plaq ℤ) (j : ℕ) :
    ∃ B : ℝ, ∀ U : Field ℤ (SU N), ‖derivX (wilsonCoverTerm (N := N) p) (linkOf p) U j‖ ≤ B := by
  have hc : Continuous fun V : Fin 4 → SU N =>
      ‖iteratedFDeriv ℝ j (Psi N) ((0 : Fin 4 → Lie N), mm N V)‖ :=
    (contDiff_Psi.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).norm.comp
      (continuous_const.prodMk continuous_mm)
  obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
  refine ⟨B, fun U => (norm_derivX_wil p U j).trans ?_⟩
  rw [mU_eq]
  exact hB ⟨_, rfl⟩

theorem exists_bound_wil' (p : Plaq ℤ) (j : ℕ) :
    ∃ B : ℝ, ∀ U : Field ℤ (SU N), ∀ k ≤ j,
      ‖derivX (wilsonCoverTerm (N := N) p) (linkOf p) U k‖ ≤ B := by
  choose B hB using fun k => exists_bound_wil (N := N) p k
  refine ⟨∑ k ∈ Finset.range (j + 1), |B k|, fun U k hk => ?_⟩
  refine (hB k U).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- The canonical Wilson family is a family of local terms with some constants `Bj`. -/
theorem exists_canonLT (c : ℝ) (hc : 0 < c) :
    ∃ (Bj : ℕ → ℝ) (W : LocalTerms N c Bj), W.a = canonicalWilsonTerm := by
  let g : {ij : Dir × Dir // ij.1 < ij.2} → Finset (Link ℤ) := fun ij =>
    linkOf (((0 : Pt ℤ), ij) : Plaq ℤ)
  let f : {ij : Dir × Dir // ij.1 < ij.2} → Field ℤ (SU N) → ℝ := fun ij =>
    wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ)
  choose Bd hBd using fun (ij : {ij : Dir × Dir // ij.1 < ij.2}) (j : ℕ) =>
    exists_bound_wil' (N := N) (((0 : Pt ℤ), ij) : Plaq ℤ) j
  let S : ℕ → ℝ≥0∞ := fun j => ∑ i, ENNReal.ofReal (Real.exp (c * dOrigin (g i))) *
    ENNReal.ofReal (Bd i j)
  have hS : ∀ j, S j ≠ ⊤ := fun j =>
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨fun j => (S j).toReal, ?_⟩
  refine ⟨LocalTerms.mk hc canonicalWilsonTerm ?_ ?_ ?_ ?_, rfl⟩
  · intro X
    rw [canon_eq_fam]
    exact dependsOn_fam g f (fun ij => dependsOn_wilsonCoverTerm _) X
  · intro X U
    rw [canon_eq_fam]
    exact contDiffAt_fam g f X U (fun ij => contDiff_chart_wil _ U)
  · intro X
    rw [canon_eq_fam]
    exact gauge_fam g f (fun ij => gauge_wilsonCoverTerm _) X
  · intro j
    rw [ENNReal.ofReal_toReal (hS j), canon_eq_fam]
    exact tsum_fam_le g f c j (fun ij U => contDiff_chart_wil _ U) (fun i => Bd i j)
      (fun i U k hk => hBd i j U k hk)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem chart_wil_one (p : Plaq ℤ) :
    chart (wilsonCoverTerm (N := N) p) (linkOf p) 1 = (GG N) ∘ ⇑(Tp p) := by
  funext a
  rw [chart_wil, mU_one]
  rfl

theorem derivX_wil_two (p : Plaq ℤ) (a b : (linkOf p) → Lie N) :
    derivX (wilsonCoverTerm (N := N) p) (linkOf p) 1 2 ![a, b] =
      inner ℝ (Sv (Tp p a)) (Sv (Tp p b)) := by
  unfold derivX
  rw [chart_wil_one, ContinuousLinearMap.iteratedFDeriv_comp_right (Tp p) contDiff_GG 0
    (i := 2) h2top]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  rw [iteratedFDeriv_two_apply, fderiv2_GG]
  simp

theorem derivForm_wil (p : Plaq ℤ) (fs : Fin 2 → Link ℤ) (Z : Fin 2 → Lie N) :
    derivForm (wilsonCoverTerm (N := N) p) (linkOf p) 2 fs Z =
      curl (unitField (fs 0)) p * curl (unitField (fs 1)) p * inner ℝ (Z 0) (Z 1) := by
  by_cases h : ∀ i, fs i ∈ linkOf p
  · rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    have e : (fun i => (Pi.single ⟨fs i, h i⟩ (Z i) : (linkOf p) → Lie N)) =
        ![Pi.single ⟨fs 0, h 0⟩ (Z 0), Pi.single ⟨fs 1, h 1⟩ (Z 1)] := by
      funext i; fin_cases i <;> rfl
    rw [e, derivX_wil_two, Sv_Tp_single, Sv_Tp_single, real_inner_smul_left,
      real_inner_smul_right]
    ring
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have : curl (unitField (fs i)) p = 0 := curl_unitField_of_not_mem _ _ hi
    fin_cases i
    · simp only [Fin.zero_eta] at this
      simp [this]
    · simp only [Fin.mk_one] at this
      simp [this]

theorem derivForm_canon (X : Finset (Link ℤ)) (fs : Fin 2 → Link ℤ) (Z : Fin 2 → Lie N) :
    derivForm (canonicalWilsonTerm X) X 2 fs Z =
      ∑ ij : PI, if linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = X then
        curl (unitField (fs 0)) (((0 : Pt ℤ), ij) : Plaq ℤ) *
          curl (unitField (fs 1)) (((0 : Pt ℤ), ij) : Plaq ℤ) * inner ℝ (Z 0) (Z 1) else 0 := by
  have hc : ∀ ij : PI, derivForm (wilsonCoverTerm (N := N) (((0 : Pt ℤ), ij) : Plaq ℤ))
      (linkOf (((0 : Pt ℤ), ij) : Plaq ℤ)) 2 fs Z = curl (unitField (fs 0))
        (((0 : Pt ℤ), ij) : Plaq ℤ) * curl (unitField (fs 1)) (((0 : Pt ℤ), ij) : Plaq ℤ) *
          inner ℝ (Z 0) (Z 1) := fun ij => derivForm_wil _ fs Z
  by_cases h : ∀ i, fs i ∈ X
  · rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    rw [canon_eq_fam, derivX_fam (fun ij : PI => linkOf (((0 : Pt ℤ), ij) : Plaq ℤ))
      (fun ij => wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ)) X 1 2
      (fun ij => contDiff_chart_wil _ 1)]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun ij _ => ?_
    by_cases hX : linkOf (((0 : Pt ℤ), ij) : Plaq ℤ) = X
    · subst hX
      rw [if_pos rfl, if_pos rfl, ← hc ij, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    · rw [if_neg hX, if_neg hX]
      rfl
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    refine (Finset.sum_eq_zero fun ij _ => ?_).symm
    split_ifs with hX
    · subst hX
      rw [← hc ij, YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
      rfl
    · rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ}

theorem coverForm_swap (hck : ∀ Y, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a Y) Y) (hl : 1 ≤ 2) {e e' : Link ℤ}
    (h1 : CoverFormSummable a 2 ![e', e]) (h2 : CoverFormSummable a 2 ![e, e']) (X X' : Lie N) :
    coverForm a 2 hl ![e', e] ![X', X] = coverForm a 2 hl ![e, e'] ![X, X'] := by
  rw [coverForm_apply hl h1, coverForm_apply hl h2]
  refine tsum_congr fun t => ?_
  exact YMFlow.Lib.Taylor.derivForm_swap _ _ (YMFlow.Lib.Torus.isCk_shift (hck t.2) t.1) e e' X X'

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

def shiftL (v : Pt ℤ) (X : Finset (Link ℤ)) : (shiftLinks v X → Lie N) ≃ₗᵢ[ℝ] (X → Lie N) :=
  YMFlow.Lib.SUChart.reindexLIE (YMFlow.Lib.Torus.shiftEquiv_Normal v X) fun _ => LinearIsometryEquiv.refl ℝ (Lie N)

theorem chart_translate (v : Pt ℤ) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hG : DependsOn G (X : Set (Link ℤ))) (U : Field ℤ (SU N)) :
    chart (fun V => G (translate v V)) (shiftLinks v X) U =
      chart G X (translate v U) ∘ shiftL v X := by
  funext a
  unfold chart
  simp only [Function.comp_apply]
  apply hG
  intro e he
  have he' : e ∈ X := he
  have hm : YMFlow.Lib.Misc.tl v e ∈ shiftLinks v X := (YMFlow.Lib.Misc.mem_shiftLinks v X e).2 he'
  simp only [expMul, extendZero, he', dif_pos, shiftL, YMFlow.Lib.SUChart.reindexLIE_apply, translate]
  have hm' : (e.1 + v, e.2) ∈ shiftLinks v X := hm
  rw [dif_pos hm']
  rfl

theorem shiftL_single (v : Pt ℤ) (X : Finset (Link ℤ)) (f : Link ℤ) (hf : f ∈ X)
    (hf' : YMFlow.Lib.Misc.tl v f ∈ shiftLinks v X) (Z : Lie N) :
    shiftL v X (Pi.single ⟨YMFlow.Lib.Misc.tl v f, hf'⟩ Z) = Pi.single ⟨f, hf⟩ Z := by
  funext e
  rw [shiftL, YMFlow.Lib.SUChart.reindexLIE_apply]
  by_cases h : e = ⟨f, hf⟩
  · subst h
    have h3 : YMFlow.Lib.Torus.shiftEquiv_Normal v X ⟨f, hf⟩ = ⟨YMFlow.Lib.Misc.tl v f, hf'⟩ := Subtype.ext rfl
    simp [h3]
  · have h' : YMFlow.Lib.Torus.shiftEquiv_Normal v X e ≠ ⟨YMFlow.Lib.Misc.tl v f, hf'⟩ := by
      intro h2
      apply h
      exact (YMFlow.Lib.Torus.shiftEquiv_Normal v X).injective (h2.trans (Subtype.ext rfl))
    simp [h, h']

theorem derivForm_translate (v : Pt ℤ) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hG : DependsOn G (X : Set (Link ℤ))) (l : ℕ) (fs : Fin l → Link ℤ) (Z : Fin l → Lie N) :
    derivForm (fun V => G (translate v V)) (shiftLinks v X) l (fun i => YMFlow.Lib.Misc.tl v (fs i)) Z =
      derivForm G X l fs Z := by
  by_cases h : ∀ i, fs i ∈ X
  · have h' : ∀ i, YMFlow.Lib.Misc.tl v (fs i) ∈ shiftLinks v X := fun i => (YMFlow.Lib.Misc.mem_shiftLinks v X _).2 (h i)
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h', YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    unfold derivX
    rw [chart_translate v hG 1]
    have h1 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_equiv_right (shiftL v X).toContinuousLinearEquiv
      (chart G X (translate v (1 : Field ℤ (SU N)))) 0 l
    rw [show ((shiftL v X (N := N)).toContinuousLinearEquiv : _ → _) = shiftL v X from rfl] at h1
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h2 : ∀ i, shiftL v X (Pi.single (⟨YMFlow.Lib.Misc.tl v (fs i), h' i⟩ : shiftLinks v X) (Z i)) =
        Pi.single (⟨fs i, h i⟩ : X) (Z i) := fun i => shiftL_single v X (fs i) (h i) (h' i) (Z i)
    have h0 : (shiftL v X (N := N)) 0 = 0 := map_zero _
    rw [h0]
    change (iteratedFDeriv ℝ l (chart G X (translate v (1 : Field ℤ (SU N)))) 0)
      (fun i => shiftL v X (Pi.single (⟨YMFlow.Lib.Misc.tl v (fs i), h' i⟩ : shiftLinks v X) (Z i))) = _
    rw [show (fun i => shiftL v X (Pi.single (⟨YMFlow.Lib.Misc.tl v (fs i), h' i⟩ : shiftLinks v X) (Z i))) =
      fun i => Pi.single (⟨fs i, h i⟩ : X) (Z i) from funext h2]
    rfl
  · have h' : ¬ ∀ i, YMFlow.Lib.Misc.tl v (fs i) ∈ shiftLinks v X := fun h2 =>
      h fun i => (YMFlow.Lib.Misc.mem_shiftLinks v X _).1 (h2 i)
    rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h', YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sm_eq (W : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hdep : ∀ X, DependsOn (W X) (X : Set (Link ℤ))) (l : ℕ) (fs : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) :
    sm W l (fun i => YMFlow.Lib.Misc.tl t.1 (fs i)) t = derivForm (W t.2) t.2 l fs := by
  ext Z
  exact derivForm_translate t.1 (hdep t.2) l fs Z

theorem norm_sm_le (W : LocalTerms N c Cj) (l : ℕ) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) :
    ‖sm W.a l es t‖ ≤ (cNorm (W.a t.2) t.2 l).toReal := by
  by_cases h : ∀ i, es i ∈ shiftLinks t.1 t.2
  · have hes : es = fun i => YMFlow.Lib.Misc.tl t.1 (((es i).1 - t.1, (es i).2)) := by
      funext i; simp [YMFlow.Lib.Misc.tl]
    rw [hes, sm_eq W.a W.dep]
    exact (YMFlow.Lib.Torus.norm_derivForm_le _ _ _ _).trans (YMFlow.Lib.Taylor.norm_derivX_le W _ _ le_rfl)
  · rw [sm_eq_zero h, norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)]
    exact ENNReal.toReal_nonneg

end YMFlow.Lib.OneStep
