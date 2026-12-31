module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Derivative
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor23

/-!
# YMFlow.Lib.Taylor.Taylor24

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Cut`
- `YMFlow.M2.Proofs.HeatGauss.PartG`
- `YMFlow.M2.Proofs.PertStep.Lin`
- `YMFlow.M2.Proofs.CovOps.HessD`
- `YMFlow.M2.Proofs.CriticalField.CutEq`
- `YMFlow.M2.Proofs.ThirdGauge.Pair`
- `YMFlow.M2.Proofs.CovOps.HessS`
- `YMFlow.M2.Proofs.CriticalField.Weights`
- `YMFlow.M2.Proofs.CriticalField.Lim`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The cutoff `A_R` of `A = magA1 X` as a bounded field. -/
def cutL (R : ℕ) (X : Lie N) (hX : ‖X‖ = 1) : Linf N :=
  ⟨cutF R (magA1 X), memℓp_infty ⟨1 + R, by
    rintro _ ⟨f, rfl⟩
    simp only [cutF]
    split_ifs with h
    · have := YMFlow.Lib.Taylor.norm_magA1_le_CriticalField X hX f
      have h' : (pdist f.1 0 : ℝ) ≤ R := by exact_mod_cast h
      simp only [one_mul, pow_one] at this
      linarith
    · rw [norm_zero]; positivity⟩⟩

theorem cutL_apply (R : ℕ) (X : Lie N) (hX : ‖X‖ = 1) (f : Link ℤ) : cutL R X hX f = cutF R (magA1 X) f := rfl

/-- `G_{l,α}(B) = ⟨u_α, log U_*(exp(B))_l⟩`. -/
def Gα (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (l : Link ℤ) (α : LieIdx N) : Field ℤ (Lie N) → ℝ :=
  M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V l))) 1

/-- The jets `𝔞_k(B)_l = Σ_α taylorInsert G_{l,α} B k u_α`. -/
def jetI (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (B : Field ℤ (Lie N)) (k : ℕ) : Field ℤ (Lie N) :=
  fun l => ∑ α, M2.taylorInsert (Gα Ustar l α) B k • lieBasis N α

theorem expField_eq_expMul (B : Field ℤ (Lie N)) : expField B = expMul B 1 := by
  funext l; simp [expField, expMul]

/-- **The jets of the cutoff curve are the insertions.** -/
theorem jet_cut (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) {r' : ℝ} (Lg : Linf N → Linf N)
    (hLg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Lg (Metric.ball 0 r'))
    (hLgeq : ∀ B ∈ Metric.ball (0 : Linf N) r', ∀ e, Lg B e = logSU (Ustar (expField fun f => B f) e))
    (hr' : 0 < r')
    (hslice : ∀ l α k, SmoothSlicesAt k (Gα Ustar l α) 0)
    (A : Linf N) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → A f = 0) (k : ℕ) (l : Link ℤ) :
    taylorCoeffV k (fun t => Lg (t • A)) l = jetI Ustar (fun f => A f) k l := by
  have hline : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => t • A) := contDiff_id.smul contDiff_const
  have hγ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => Lg (t • A)) 0 := by
    have h0 : (0 : ℝ) • A ∈ Metric.ball (0 : Linf N) r' := by rw [zero_smul]; exact Metric.mem_ball_self hr'
    exact (hLg.contDiffAt (Metric.isOpen_ball.mem_nhds h0)).comp 0 hline.contDiffAt
  have hγk : ContDiffAt ℝ k (fun t : ℝ => Lg (t • A)) 0 := hγ.of_le (by exact_mod_cast le_top)
  rw [← evL_apply, taylorCoeffV_clm _ hγk]
  set v := taylorCoeffV k (fun t => evL N l (Lg (t • A)))
  rw [← (lieBasis N).sum_repr' v]
  unfold jetI
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  have hev : ContDiffAt ℝ k (fun t : ℝ => evL N l (Lg (t • A))) 0 :=
    (evL N l).contDiff.contDiffAt.comp (0 : ℝ) hγk
  rw [show inner ℝ (lieBasis N α) v = innerSL ℝ (lieBasis N α) v from rfl, taylorCoeffV_clm _ hev,
    taylorCoeffV_real]
  have hB : ∀ f, f ∉ S → (fun f => A f) f = 0 := hS
  rw [M2.taylorInsert, ← taylorCoeff_line (Gα Ustar l α) 0 (fun f => A f) S hB k (hslice l α k)]
  refine YMFlow.Lib.Misc.taylorCoeff_congr ?_ k
  have hball : ∀ᶠ t : ℝ in 𝓝 0, t • A ∈ Metric.ball (0 : Linf N) r' := by
    have hc : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by
      simpa using (hline.continuous.tendsto (0 : ℝ))
    exact hc.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'))
  filter_upwards [hball] with t ht
  simp only [innerSL_apply_apply, evL_apply, Gα, M2.coarseChart]
  rw [hLgeq _ ht, zero_add, expField_eq_expMul]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Finset
open YMFlow YMFlow.M2
variable {N : ℕ} {Co : Type} [Fintype Co] {l : ℕ}

/-- `K'[B^2] = Σ_{f,f'} K'(f,f') ⟨B_f, B_{f'}⟩`. -/
theorem formE_primeCoord (Kp : Co → Co → ℝ) (B : Co → Lie N) :
    formE (primeCoord Kp 2) B = ∑ f, ∑ f', Kp f f' * inner ℝ (B f) (B f') := by
  unfold formE primeCoord
  rw [← (piFinTwoEquiv fun _ => Co).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  rw [← (piFinTwoEquiv fun _ => LieIdx N).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.prod_univ_two, dif_pos, Fin.zero_eta, Fin.mk_one, Fin.cons_zero, Fin.cons_one, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  congr 1
  rw [← (lieBasis N).sum_inner_mul_inner (B f) (B f')]
  exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (B f)]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem wnorm_add_le {l : ℕ} (F G : Form N l) (ν : ℝ) : (F + G).wnorm ν ≤ F.wnorm ν + G.wnorm ν := by
  unfold Form.wnorm
  refine iSup_le fun e => iSup_le fun i => ?_
  calc ∑' es : {es : Fin l → Link ℤ // es i = e},
        ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖(F + G) es.1‖₊ : ℝ≥0∞)
      ≤ ∑' es : {es : Fin l → Link ℤ // es i = e},
        (ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞) +
          ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖G es.1‖₊ : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← mul_add, Pi.add_apply, ← ENNReal.coe_add]
        gcongr
        exact nnnorm_add_le (F es.1) (G es.1)
    _ = _ := ENNReal.tsum_add
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) => ∑' es : {es : Fin l → Link ℤ // es i = e},
          ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e i)
        (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) => ∑' es : {es : Fin l → Link ℤ // es i = e},
          ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖G es.1‖₊ : ℝ≥0∞)) e i)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem iteratedFDeriv_affine {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → ℝ} (hF : ContDiff ℝ 4 F) (J : G →L[ℝ] E) (c : E) {n : ℕ} (hn : n ≤ 4)
    (v : Fin n → G) :
    iteratedFDeriv ℝ n (fun τ => F (J τ + c)) 0 v = iteratedFDeriv ℝ n F c (fun i => J (v i)) := by
  have h1 : (fun τ => F (J τ + c)) = (fun y => F (y + c)) ∘ J := rfl
  have h2 : ContDiff ℝ 4 (fun y => F (y + c)) := hF.comp (contDiff_id.add contDiff_const)
  rw [h1, J.iteratedFDeriv_comp_right h2 0 (by exact_mod_cast hn), map_zero, iteratedFDeriv_comp_add_right,
    zero_add]
  rfl

theorem hasDerivAt_iterLine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : ContDiff ℝ 4 F) {m : ℕ} (hm : m < 4) (v : Fin m → E) (w : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m F (s • w) v)
      (iteratedFDeriv ℝ (m + 1) F (s • w) (Fin.cons w v)) s := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) := hF.differentiable_iteratedFDeriv (by exact_mod_cast hm)
  have hl : HasDerivAt (fun s : ℝ => s • w) w s := by
    simpa using (hasDerivAt_id s).smul_const w
  have h1 := (hd (s • w)).hasFDerivAt.comp_hasDerivAt s hl
  have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ v).hasFDerivAt.comp_hasDerivAt s h1
  have h3 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m F (s • w) v)
      (fderiv ℝ (iteratedFDeriv ℝ m F) (s • w) w v) s := h2
  refine h3.congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left]
  simp [Fin.tail_cons]

theorem iteratedFDeriv_proj_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : ContDiff ℝ 4 F) (P : E →L[ℝ] E) (hP : ∀ x, F (P x) = F x) {n : ℕ} (hn : n ≤ 4) (x : E)
    (v : Fin n → E) (k : Fin n) (hk : P (v k) = 0) : iteratedFDeriv ℝ n F x v = 0 := by
  have h1 : F = F ∘ P := funext fun x => (hP x).symm
  rw [h1, P.iteratedFDeriv_comp_right hF x (by exact_mod_cast hn)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact (iteratedFDeriv ℝ n F (P x)).map_coord_zero k hk

/-- The basis vectors of `ℝ³`. -/
abbrev E3_CovOps (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The linear map `x ↦ (x₀ r_e X' + x₁ r_{e'} Y', x₂ θ(l+p) X)_{l ∈ S}`. -/
def hlin (θ : Link ℤ → ℝ) (X : Lie N) (p : Pt ℤ) (S : Finset (Link ℤ)) (e e' : Link ℤ) (X' Y' : Lie N) :
    (Fin 3 → ℝ) →L[ℝ] (S → Lie N × Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x l => (x 0 • YMFlow.Lib.Taylor.rv_CovOps S p e X' l + x 1 • YMFlow.Lib.Taylor.rv_CovOps S p e' Y' l, (x 2 * θ (l.1.1 + p, l.1.2)) • X)
      map_add' := fun x y => by
        funext l
        refine Prod.ext ?_ ?_
        · simp only [Pi.add_apply, add_smul, Prod.fst_add]; abel
        · simp only [Pi.add_apply, add_mul, add_smul, Prod.snd_add]
      map_smul' := fun a x => by
        funext l
        refine Prod.ext ?_ ?_
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, smul_add, mul_smul]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd, mul_assoc, mul_smul] }

theorem hlin_apply (θ : Link ℤ → ℝ) (X : Lie N) (p : Pt ℤ) (S : Finset (Link ℤ)) (e e' : Link ℤ)
    (X' Y' : Lie N) (x : Fin 3 → ℝ) (l : S) :
    hlin θ X p S e e' X' Y' x l = (x 0 • YMFlow.Lib.Taylor.rv_CovOps S p e X' l + x 1 • YMFlow.Lib.Taylor.rv_CovOps S p e' Y' l, (x 2 * θ (l.1.1 + p, l.1.2)) • X) :=
  rfl

theorem norm_hlin_le (θ : Link ℤ → ℝ) (X : Lie N) (p : Pt ℤ) (S : Finset (Link ℤ)) (e e' : Link ℤ)
    (X' Y' : Lie N) {Θ : ℝ} (hΘ : 0 ≤ Θ) (hθ : ∀ l ∈ S, |θ (l.1 + p, l.2)| ≤ Θ) :
    ‖hlin θ X p S e e' X' Y'‖ ≤ ‖X'‖ + ‖Y'‖ + ‖X‖ * Θ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [hlin_apply, Prod.norm_def]
  have h0 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 1
  have h2 : |x 2| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 2
  have hr0 := YMFlow.Lib.Taylor.norm_rv_le_CovOps S p e X'
  have hr1 := YMFlow.Lib.Taylor.norm_rv_le_CovOps S p e' Y'
  have hr0' : ‖YMFlow.Lib.Taylor.rv_CovOps S p e X' l‖ ≤ ‖X'‖ := (norm_le_pi_norm _ l).trans hr0
  have hr1' : ‖YMFlow.Lib.Taylor.rv_CovOps S p e' Y' l‖ ≤ ‖Y'‖ := (norm_le_pi_norm _ l).trans hr1
  have hx := norm_nonneg x
  refine max_le ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := hθ l.1 l.2
    have a0 := mul_le_mul h0 hr0' (norm_nonneg _) hx
    have a1 := mul_le_mul h1 hr1' (norm_nonneg _) hx
    have a2 := mul_nonneg (mul_nonneg (norm_nonneg X) hΘ) hx
    nlinarith
  · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have := hθ l.1 l.2
    have e1 : |x 2| * |θ (l.1.1 + p, l.1.2)| ≤ ‖x‖ * Θ := mul_le_mul h2 this (abs_nonneg _) hx
    nlinarith [norm_nonneg X', norm_nonneg Y', norm_nonneg X, abs_nonneg (x 2),
      abs_nonneg (θ (l.1.1 + p, l.1.2))]

/-- `F_t`. -/
def hF (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (x : Fin 3 → ℝ) : ℝ :=
  W.a q.2 (pfield (hlin θ X q.1 q.2 e e' X' Y') (translate q.1 (YMFlow.Lib.Taylor.linF_CovOps θ X t)) x)

theorem contDiff_hF (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) : ContDiff ℝ 4 (hF W θ X t e e' X' Y' q) :=
  contDiff_pfield (W.smooth q.2) (W.dep q.2) _ _

theorem hF_shift (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t s : ℝ) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) (x : Fin 3 → ℝ) :
    hF W θ X (t + s) e e' X' Y' q x = hF W θ X t e e' X' Y' q (x + s • YMFlow.Lib.Taylor.E3_CovOps 2) := by
  unfold hF
  apply W.dep q.2
  intro l hl
  have hl' : l ∈ q.2 := hl
  simp only [pfield, dif_pos hl', hlin_apply, translate, YMFlow.Lib.Taylor.linF_CovOps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, YMFlow.Lib.Taylor.E3_CovOps,
    Pi.single_apply]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false, if_true,
    mul_zero, add_zero, mul_one]
  rw [mul_assoc, mul_assoc, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
  congr 3
  ring

theorem hterm_eq_hF (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t s : ℝ) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) :
    YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X (t + s)) e e' X' Y' q =
      iteratedFDeriv ℝ 2 (hF W θ X t e e' X' Y' q) (s • YMFlow.Lib.Taylor.E3_CovOps 2) ![YMFlow.Lib.Taylor.E3_CovOps 0, YMFlow.Lib.Taylor.E3_CovOps 1] := by
  set J : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (YMFlow.Lib.Taylor.E3_CovOps 0) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (YMFlow.Lib.Taylor.E3_CovOps 1)
  have hfun : (fun τ : Fin 2 → ℝ => W.a q.2 (translate q.1 (expMul ((0 : Field ℤ (Lie N)) +
      ∑ i, τ i • atLink (![e, e'] i) (![X', Y'] i)) (YMFlow.Lib.Taylor.linF_CovOps θ X (t + s))))) =
      fun τ => hF W θ X t e e' X' Y' q (J τ + s • YMFlow.Lib.Taylor.E3_CovOps 2) := by
    funext τ
    apply W.dep q.2
    intro l hl
    have hl' : l ∈ q.2 := hl
    have hJ : ∀ i : Fin 3, (J τ + s • YMFlow.Lib.Taylor.E3_CovOps 2) i = if i = 0 then τ 0 else if i = 1 then τ 1 else s := by
      intro i
      fin_cases i <;> simp [J, YMFlow.Lib.Taylor.E3_CovOps]
    simp only [pfield, dif_pos hl', hlin_apply, hJ, translate, expMul, YMFlow.Lib.Taylor.linF_CovOps, Fin.sum_univ_two, Pi.zero_apply,
      zero_add, Pi.add_apply, Pi.smul_apply, atLink, Matrix.cons_val_zero, Matrix.cons_val_one, YMFlow.Lib.Taylor.rv_CovOps]
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, if_true, if_false]
    rw [mul_assoc, YMFlow.Lib.SUChart.expSU_mul_smul]
    congr 2
    · simp only [Pi.single_apply]
    · congr 1; ring
  unfold YMFlow.Lib.Taylor.hterm_CovOps dirDeriv
  simp only
  rw [hfun, iteratedFDeriv_affine (contDiff_hF W θ X t e e' X' Y' q) J _ (by norm_num)]
  congr 1
  funext i
  fin_cases i <;> simp [J, YMFlow.Lib.Taylor.E3_CovOps]

/-- `∂_t` of the term. -/
def hT1 (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (t : ℝ) : ℝ :=
  iteratedFDeriv ℝ 3 (hF W θ X t e e' X' Y' q) 0 ![YMFlow.Lib.Taylor.E3_CovOps 2, YMFlow.Lib.Taylor.E3_CovOps 0, YMFlow.Lib.Taylor.E3_CovOps 1]

/-- `∂²_t` of the term. -/
def hT2 (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (t : ℝ) : ℝ :=
  iteratedFDeriv ℝ 4 (hF W θ X t e e' X' Y' q) 0 ![YMFlow.Lib.Taylor.E3_CovOps 2, YMFlow.Lib.Taylor.E3_CovOps 2, YMFlow.Lib.Taylor.E3_CovOps 0, YMFlow.Lib.Taylor.E3_CovOps 1]

theorem hasDerivAt_hterm (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) (t : ℝ) :
    HasDerivAt (fun t => YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' X' Y' q) (hT1 W θ X e e' X' Y' q t) t := by
  have h := hasDerivAt_iterLine (contDiff_hF W θ X t e e' X' Y' q) (m := 2) (by norm_num)
    ![YMFlow.Lib.Taylor.E3_CovOps 0, YMFlow.Lib.Taylor.E3_CovOps 1] (YMFlow.Lib.Taylor.E3_CovOps 2) (t - t)
  rw [sub_self, zero_smul] at h
  have h2 := HasDerivAt.comp_sub_const (x := t) (a := t) (by rw [sub_self]; exact h)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_) |>.congr_deriv ?_
  · show YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X t') e e' X' Y' q = iteratedFDeriv ℝ 2 (hF W θ X t e e' X' Y' q) ((t' - t) • YMFlow.Lib.Taylor.E3_CovOps 2) _
    rw [← hterm_eq_hF, add_sub_cancel]
  · rfl

theorem hT1_shift (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) (t s : ℝ) :
    hT1 W θ X e e' X' Y' q (t + s) = iteratedFDeriv ℝ 3 (hF W θ X t e e' X' Y' q) (s • YMFlow.Lib.Taylor.E3_CovOps 2)
      ![YMFlow.Lib.Taylor.E3_CovOps 2, YMFlow.Lib.Taylor.E3_CovOps 0, YMFlow.Lib.Taylor.E3_CovOps 1] := by
  unfold hT1
  have : hF W θ X (t + s) e e' X' Y' q = fun x => hF W θ X t e e' X' Y' q (x + s • YMFlow.Lib.Taylor.E3_CovOps 2) :=
    funext fun x => hF_shift W θ X t s e e' X' Y' q x
  rw [this, iteratedFDeriv_comp_add_right, zero_add]

theorem hasDerivAt_hT1 (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) (t : ℝ) :
    HasDerivAt (hT1 W θ X e e' X' Y' q) (hT2 W θ X e e' X' Y' q t) t := by
  have h := hasDerivAt_iterLine (contDiff_hF W θ X t e e' X' Y' q) (m := 3) (by norm_num)
    ![YMFlow.Lib.Taylor.E3_CovOps 2, YMFlow.Lib.Taylor.E3_CovOps 0, YMFlow.Lib.Taylor.E3_CovOps 1] (YMFlow.Lib.Taylor.E3_CovOps 2) (t - t)
  rw [sub_self, zero_smul] at h
  have h2 := HasDerivAt.comp_sub_const (x := t) (a := t) (by rw [sub_self]; exact h)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_) |>.congr_deriv ?_
  · show hT1 W θ X e e' X' Y' q t' = iteratedFDeriv ℝ 3 (hF W θ X t e e' X' Y' q) ((t' - t) • YMFlow.Lib.Taylor.E3_CovOps 2) _
    rw [← hT1_shift, add_sub_cancel]
  · rfl

theorem norm_E3 (i : Fin 3) : ‖YMFlow.Lib.Taylor.E3_CovOps i‖ = 1 := by
  rw [YMFlow.Lib.Taylor.E3_CovOps, Pi.norm_single, norm_one]

theorem abs_iter_le {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin 3 → ℝ) ℝ) (v : Fin n → Fin 3)
    : |M (fun i => YMFlow.Lib.Taylor.E3_CovOps (v i))| ≤ ‖M‖ := by
  rw [← Real.norm_eq_abs]
  refine (M.le_opNorm _).trans ?_
  simp [norm_E3]

theorem norm_hF_le (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hθ : ∀ l ∈ q.2, |θ (l.1 + q.1, l.2)| ≤ Θ) {n : ℕ} (hn : n ≤ 4) :
    ‖iteratedFDeriv ℝ n (hF W θ X t e e' X' Y' q) 0‖ ≤
      n.factorial * (cNorm (W.a q.2) q.2 4).toReal * (Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * Θ)) ^ n :=
  norm_param_le (W.smooth q.2) (W.dep q.2) _ _ hn (by positivity) (norm_hlin_le θ X q.1 q.2 e e' X' Y' hΘ hθ)
    fun i hi => norm_derivX_le W q.2 _ (hi.trans hn)

/-- The projection killing the coordinate `k` of `ℝ³`. -/
def kill (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).smulRight (YMFlow.Lib.Taylor.E3_CovOps k)

theorem kill_apply (k : Fin 3) (x : Fin 3 → ℝ) (i : Fin 3) : kill k x i = if i = k then 0 else x i := by
  simp only [kill, FunLike.coe_sub, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, YMFlow.Lib.Taylor.E3_CovOps,
    Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

theorem kill_self (k : Fin 3) : kill k (YMFlow.Lib.Taylor.E3_CovOps k) = 0 := by
  funext i
  rw [kill_apply]
  split_ifs with h
  · rfl
  · simp [YMFlow.Lib.Taylor.E3_CovOps, h]

theorem hF_kill (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) (k : Fin 3) (hk : k ≠ 2)
    (h0 : (k = 0 → YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X' = 0) ∧ (k = 1 → YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e' Y' = 0)) (x : Fin 3 → ℝ) :
    hF W θ X t e e' X' Y' q (kill k x) = hF W θ X t e e' X' Y' q x := by
  unfold hF
  congr 1
  funext l
  simp only [pfield]
  split_ifs with hl
  · congr 3
    · simp only [hlin_apply, kill_apply]
      fin_cases k
      · simp [h0.1 rfl]
      · simp [h0.2 rfl]
      · exact absurd rfl hk
    · simp only [hlin_apply, kill_apply]
      have : (2 : Fin 3) ≠ k := Ne.symm hk
      simp [this]
  · rfl

/-- Outside `e, e' ∈ S + p` the derivatives vanish. -/
theorem hT_zero (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (h : ((e.1 - q.1, e.2) : Link ℤ) ∉ q.2 ∨ ((e'.1 - q.1, e'.2) : Link ℤ) ∉ q.2)
    (t : ℝ) : hT1 W θ X e e' X' Y' q t = 0 ∧ hT2 W θ X e e' X' Y' q t = 0 := by
  rcases h with h | h
  · have hk := hF_kill W θ X t e e' X' Y' q 0 (by decide)
      ⟨fun _ => YMFlow.Lib.Taylor.rv_eq_zero_CovOps _ _ _ _ h, fun h' => absurd h' (by decide)⟩
    exact ⟨iteratedFDeriv_proj_zero (contDiff_hF W θ X t e e' X' Y' q) (kill 0) hk (by norm_num) 0 _ 1
        (kill_self 0),
      iteratedFDeriv_proj_zero (contDiff_hF W θ X t e e' X' Y' q) (kill 0) hk (by norm_num) 0 _ 2
        (kill_self 0)⟩
  · have hk := hF_kill W θ X t e e' X' Y' q 1 (by decide)
      ⟨fun h' => absurd h' (by decide), fun _ => YMFlow.Lib.Taylor.rv_eq_zero_CovOps _ _ _ _ h⟩
    exact ⟨iteratedFDeriv_proj_zero (contDiff_hF W θ X t e e' X' Y' q) (kill 1) hk (by norm_num) 0 _ 2
        (kill_self 1),
      iteratedFDeriv_proj_zero (contDiff_hF W θ X t e e' X' Y' q) (kill 1) hk (by norm_num) 0 _ 3
        (kill_self 1)⟩

theorem abs_hT1_le (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) {Θ : ℝ} (hΘ : 0 ≤ Θ) (hθ : ∀ l ∈ q.2, |θ (l.1 + q.1, l.2)| ≤ Θ) (t : ℝ) :
    |hT1 W θ X e e' X' Y' q t| ≤
      (3 : ℕ).factorial * (cNorm (W.a q.2) q.2 4).toReal * (Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * Θ)) ^ 3 := by
  refine le_trans ?_ (norm_hF_le W θ X t e e' X' Y' q hΘ hθ (n := 3) (by norm_num))
  have h : hT1 W θ X e e' X' Y' q t =
      iteratedFDeriv ℝ 3 (hF W θ X t e e' X' Y' q) 0 (fun i => YMFlow.Lib.Taylor.E3_CovOps (![2, 0, 1] i)) := by
    unfold hT1; congr 1; funext i; fin_cases i <;> rfl
  rw [h]
  exact abs_iter_le _ _

theorem abs_hT2_le (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) {Θ : ℝ} (hΘ : 0 ≤ Θ) (hθ : ∀ l ∈ q.2, |θ (l.1 + q.1, l.2)| ≤ Θ) (t : ℝ) :
    |hT2 W θ X e e' X' Y' q t| ≤
      (4 : ℕ).factorial * (cNorm (W.a q.2) q.2 4).toReal * (Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * Θ)) ^ 4 := by
  refine le_trans ?_ (norm_hF_le W θ X t e e' X' Y' q hΘ hθ (n := 4) le_rfl)
  have h : hT2 W θ X e e' X' Y' q t =
      iteratedFDeriv ℝ 4 (hF W θ X t e e' X' Y' q) 0 (fun i => YMFlow.Lib.Taylor.E3_CovOps (![2, 2, 0, 1] i)) := by
    unfold hT2; congr 1; funext i; fin_cases i <;> rfl
  rw [h]
  exact abs_iter_le _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The facts about `U_*` used along the cutoff curves. -/
structure CutHyp (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ)
    (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (Lg : Linf N → Linf N) : Prop where
  r'_pos : 0 < r'
  crit : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → IsCriticalZ K W0 r V (Ustar V)
  small : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → ∀ e, absSU (Ustar V e) ≤ r / 2
  explog : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Lg (Metric.ball 0 r')
  eq : ∀ B ∈ Metric.ball (0 : Linf N) r', ∀ e, Lg B e = logSU (Ustar (expField fun f => B f) e)
  slice : ∀ l α k, SmoothSlicesAt k (Gα Ustar l α) 0
  one : Ustar 1 = 1

theorem Lg_zero {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg) :
    Lg 0 = 0 := by
  have h1 : (expField fun f => (0 : Linf N) f) = 1 := by
    funext l; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
  ext1; funext l
  rw [hC.eq 0 (Metric.mem_ball_self hC.r'_pos) l, h1, hC.one]
  exact YMFlow.Lib.SUChart.logSU_one

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- `Σ_fs Π_s a_s(f_s) D³𝓡(Y)(fs)[Ys]`. -/
def qform {β : ℝ} (R : WeaklyLocal N β) (Y : Field ℤ (Lie N)) (a : Fin 3 → Link ℤ → ℝ)
    (Ys : Fin 3 → Lie N) : ℝ :=
  ∑' fs : Fin 3 → Link ℤ, (∏ s, a s (fs s)) * R.deriv Y fs Ys

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

theorem enorm_deriv_le_tsum {j : ℕ} (hj : j ≤ 3) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Ys : Fin j → Lie N) :
    ‖R.deriv A es Ys‖ₑ ≤ (∏ i, ‖Ys i‖ₑ) * ∑' t, dirDerivSup (R.term t) A es := by
  unfold WeaklyLocal.deriv
  refine enorm_tsum_le_tsum_enorm.trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun t => enorm_dirDeriv_term_le R hj t A es Ys

theorem deriv_smul {j : ℕ} (hj : j ≤ 3) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (c : Fin j → ℝ)
    (Ys : Fin j → Lie N) :
    R.deriv A es (fun i => c i • Ys i) = (∏ i, c i) * R.deriv A es Ys := by
  unfold WeaklyLocal.deriv
  rw [← tsum_mul_left]
  exact tsum_congr fun t => dirDeriv_term_smul R hj t A es c Ys

theorem measurable_deriv {j : ℕ} (hj : j ≤ 3) (es : Fin j → Link ℤ) (Ys : Fin j → Lie N) :
    Measurable fun A : Field ℤ (Lie N) => R.deriv A es Ys :=
  Measurable.tsum fun t => measurable_dirDeriv_term R hj t es Ys

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem act_atLink (Kn : Kern) (e : Link ℤ) (X : Lie N) (f : Link ℤ) :
    Kn.act (atLink e X) f = Kn f e • X := by
  unfold Kern.act atLink
  rw [tsum_eq_single e fun g hg => by simp [hg]]
  simp

/-- `D³𝓡(Y)[A_1, A_2, A_3]` with `A_s = J_{m',n}B_s` is `qform` with the columns `J_{m',n}(·, e_s)`. -/
theorem pairing3_slot {β : ℝ} (R : WeaklyLocal N β) (p : BlockParams) (m' n : ℕ) (Y : Field ℤ (Lie N))
    (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    YMFlow.M2.pairing3 R Y (YMFlow.M2.slotFields p m' n es Xs) = qform R Y (fun s f => Jmulti p m' n f (es s)) Xs := by
  unfold YMFlow.M2.pairing3 qform YMFlow.M2.slotFields
  refine tsum_congr fun fs => ?_
  simp_rw [act_atLink]
  exact deriv_smul R le_rfl Y fs (fun s => Jmulti p m' n (fs s) (es s)) Xs

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem pdist_le_dOrigin_CovOps {S : Finset (Link ℤ)} {l l' : Link ℤ} (hl : l ∈ S) (hl' : l' ∈ S) :
    pdist l.1 l'.1 ≤ dOrigin S := by
  have h1 : ldist l l' ≤ sdiam S := by
    unfold sdiam
    exact Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) (b := (l, l'))
      (Finset.mem_product.2 ⟨hl, hl'⟩)
  exact h1.trans (le_max_left _ _)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The links of a term are within `d(S)` of each other. -/
theorem pdist_le_of_mem_CriticalField {S : Finset (Link ℤ)} {p : Pt ℤ} {e f : Link ℤ} (he : ((e.1 - p, e.2) : Link ℤ) ∈ S)
    (hf : ((f.1 - p, f.2) : Link ℤ) ∈ S) : pdist e.1 f.1 ≤ dOrigin S := by
  have h := YMFlow.Lib.Taylor.pdist_le_dOrigin_CovOps he hf
  have e1 : pdist e.1 f.1 = pdist (e.1 - p) (f.1 - p) := by
    unfold pdist
    congr 1; funext i; simp
  rw [e1]; exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `h(S) = (1 + d(S))⁴ e^{c d(S)/2} ‖a_S‖_{C⁴}`. -/
def hW (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) : ℝ :=
  (1 + (dOrigin S : ℝ)) ^ 4 * Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S 4).toReal

theorem hW_nonneg (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) : 0 ≤ hW W S := by
  unfold hW; positivity

theorem summable_hW (W : LocalTerms N c Cj) :
    Summable fun σ : (Σ S : Finset (Link ℤ), ↥S) => hW W σ.1 := by
  refine (summable_sigma_of_nonneg fun σ => hW_nonneg W σ.1).2 ⟨fun _ => Summable.of_finite, ?_⟩
  have h : ∀ S : Finset (Link ℤ), ∑' _ : ↥S, hW W S = (S.card : ℝ) * hW W S := fun S => by
    rw [tsum_fintype]; simp
  simp only [h]
  have hs := ENNReal.summable_toReal (YMFlow.Lib.OneStep.weighted_ne_top W 4)
  have hc := W.c_pos
  refine Summable.of_nonneg_of_le (fun S => mul_nonneg (Nat.cast_nonneg _) (hW_nonneg W S)) (fun S => ?_)
    (hs.mul_left (64 * YMFlow.Lib.Series.powA 8 (c / 2)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  set d : ℝ := (dOrigin S : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 := YMFlow.Lib.Series.pow_exp_le 8 (c := c / 2) (by positivity) hd
  have h2 : Real.exp (-(c / 2 / 2 * d)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hp := YMFlow.Lib.Series.powA_nonneg 8 (c := c / 2) (by positivity)
  have h3 : (1 + d) ^ 8 * Real.exp (c / 2 * d) ≤ YMFlow.Lib.Series.powA 8 (c / 2) * Real.exp (c * d) := by
    have e1 : Real.exp (c * d) = Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(c / 2 * d)) * Real.exp (c / 2 * d) = 1 := by
      rw [← Real.exp_add]; simp
    have e3 : (1 + d) ^ 8 = (1 + d) ^ 8 * Real.exp (-(c / 2 * d)) * Real.exp (c / 2 * d) := by
      rw [mul_assoc, e2, mul_one]
    rw [e3, e1]
    have : (1 + d) ^ 8 * Real.exp (-(c / 2 * d)) ≤ YMFlow.Lib.Series.powA 8 (c / 2) := by nlinarith
    have hE := Real.exp_pos (c / 2 * d)
    calc (1 + d) ^ 8 * Real.exp (-(c / 2 * d)) * Real.exp (c / 2 * d) * Real.exp (c / 2 * d)
        ≤ YMFlow.Lib.Series.powA 8 (c / 2) * Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by gcongr
      _ = _ := by ring
  have hcard := YMFlow.Lib.Graphs.card_le_ball_CriticalField S
  have hN := ENNReal.toReal_nonneg (a := cNorm (W.a S) S 4)
  unfold hW
  calc (S.card : ℝ) * ((1 + d) ^ 4 * Real.exp (c / 2 * d) * (cNorm (W.a S) S 4).toReal)
      ≤ 64 * (1 + d) ^ 4 * ((1 + d) ^ 4 * Real.exp (c / 2 * d) * (cNorm (W.a S) S 4).toReal) := by
        gcongr
    _ = 64 * ((1 + d) ^ 8 * Real.exp (c / 2 * d)) * (cNorm (W.a S) S 4).toReal := by ring
    _ ≤ 64 * (YMFlow.Lib.Series.powA 8 (c / 2) * Real.exp (c * d)) * (cNorm (W.a S) S 4).toReal := by gcongr
    _ = _ := by ring

/-- The constant `M = Σ_S |S| h(S)`. -/
def MW (W : LocalTerms N c Cj) : ℝ := ∑' σ : (Σ S : Finset (Link ℤ), ↥S), hW W σ.1

theorem MW_nonneg (W : LocalTerms N c Cj) : 0 ≤ MW W := tsum_nonneg fun σ => hW_nonneg W σ.1

/-- `(1 + d(S))⁴ ‖a_S‖_{C⁴}` on the terms with `e - p, e' - p ∈ S`. -/
def wt (W : LocalTerms N c Cj) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2 then
    (1 + (dOrigin q.2 : ℝ)) ^ 4 * (cNorm (W.a q.2) q.2 4).toReal else 0

theorem wt_nonneg (W : LocalTerms N c Cj) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : 0 ≤ wt W e e' q := by
  unfold wt; split_ifs <;> positivity

/-- `h` on the terms with `e - p ∈ S`. -/
def hQ (W : LocalTerms N c Cj) (e : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 then hW W q.2 else 0

theorem hQ_sum (W : LocalTerms N c Cj) (e : Link ℤ) :
    Summable (hQ W e) ∧ ∑' q, hQ W e q ≤ MW W := by
  let T := {q : Pt ℤ × Finset (Link ℤ) // ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2}
  let j : T → (Σ S : Finset (Link ℤ), ↥S) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2⟩⟩
  have hj : Function.Injective j := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [j, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  have hcoe : Function.Injective (fun t : T => t.1) := Subtype.val_injective
  have hrange : ∀ q ∉ Set.range (fun t : T => t.1), hQ W e q = 0 := by
    intro q hq
    unfold hQ
    rw [if_neg]
    intro hm
    exact hq ⟨⟨q, hm⟩, rfl⟩
  have hcomp : (hQ W e ∘ fun t : T => t.1) = (fun σ : (Σ S : Finset (Link ℤ), ↥S) => hW W σ.1) ∘ j := by
    funext t
    simp only [Function.comp, hQ, j, if_pos t.2]
  have hs : Summable (hQ W e ∘ fun t : T => t.1) := by
    rw [hcomp]
    exact (summable_hW W).comp_injective hj
  refine ⟨(hcoe.summable_iff hrange).1 hs, ?_⟩
  have hsupp : Function.support (hQ W e) ⊆ Set.range (fun t : T => t.1) := by
    intro q hq
    by_contra h
    exact hq (hrange q h)
  rw [← hcoe.tsum_eq hsupp]
  change ∑' t : T, (hQ W e ∘ fun t : T => t.1) t ≤ _
  rw [hcomp]
  exact (summable_hW W).comp_injective hj |>.tsum_le_tsum_of_inj j hj
    (fun σ _ => hW_nonneg W σ.1) (fun _ => le_rfl) (summable_hW W)

theorem wt_le (W : LocalTerms N c Cj) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) :
    wt W e e' q ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) * hQ W e q := by
  unfold wt hQ
  by_cases h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2
  · rw [if_pos h, if_pos h.1]
    have hd := YMFlow.Lib.Taylor.pdist_le_dOrigin_CovOps h.1 h.2
    have he : pdist e.1 e'.1 = pdist (e.1 - q.1) (e'.1 - q.1) := by
      simp only [sub_eq_add_neg]; rw [YMFlow.Lib.Series.pdist_add_right]
    rw [← he] at hd
    have hd' : (pdist e.1 e'.1 : ℝ) ≤ dOrigin q.2 := by exact_mod_cast hd
    have hc := W.c_pos
    have h1 : 1 ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) * Real.exp (c / 2 * dOrigin q.2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    unfold hW
    have hN : 0 ≤ (1 + (dOrigin q.2 : ℝ)) ^ 4 * (cNorm (W.a q.2) q.2 4).toReal := by positivity
    calc (1 + (dOrigin q.2 : ℝ)) ^ 4 * (cNorm (W.a q.2) q.2 4).toReal
        ≤ (Real.exp (-(c / 2 * pdist e.1 e'.1)) * Real.exp (c / 2 * dOrigin q.2)) *
          ((1 + (dOrigin q.2 : ℝ)) ^ 4 * (cNorm (W.a q.2) q.2 4).toReal) := le_mul_of_one_le_left hN h1
      _ = _ := by ring
  · rw [if_neg h]
    exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> [exact hW_nonneg W _; exact le_rfl])

theorem wt_sum (W : LocalTerms N c Cj) (e e' : Link ℤ) :
    Summable (wt W e e') ∧ ∑' q, wt W e e' q ≤ MW W * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  obtain ⟨hs, hle⟩ := hQ_sum W e
  have hs' := hs.mul_left (Real.exp (-(c / 2 * pdist e.1 e'.1)))
  have hw : Summable (wt W e e') := Summable.of_nonneg_of_le (wt_nonneg W e e') (wt_le W e e') hs'
  refine ⟨hw, ?_⟩
  calc ∑' q, wt W e e' q ≤ ∑' q, Real.exp (-(c / 2 * pdist e.1 e'.1)) * hQ W e q :=
        hw.tsum_le_tsum (wt_le W e e') hs'
    _ = Real.exp (-(c / 2 * pdist e.1 e'.1)) * ∑' q, hQ W e q := tsum_mul_left
    _ ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) * MW W := by gcongr
    _ = _ := by ring

theorem fact_pow_le {n : ℕ} (hn : n ≤ 4) {x : ℝ} (hx : 0 ≤ x) : (n.factorial : ℝ) * x ^ n ≤ 24 * (1 + x) ^ 4 := by
  have h1 : (n.factorial : ℝ) ≤ 24 := by
    have : n.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hn
    exact_mod_cast this
  have h2 : x ^ n ≤ (1 + x) ^ 4 :=
    (pow_le_pow_left₀ hx (by linarith) n).trans (pow_le_pow_right₀ (by linarith) hn)
  exact mul_le_mul h1 h2 (by positivity) (by norm_num)

/-- `κ = ‖X'‖ + ‖Y'‖ + ‖X‖ (A + A|e₀| + B)`. -/
def kap (X X' Y' : Lie N) (A B : ℝ) (e : Link ℤ) : ℝ := ‖X'‖ + ‖Y'‖ + ‖X‖ * (A + A * |(e.1 0 : ℝ)| + B)

/-- The common bound of the term and its `t`-derivatives. -/
theorem term_le_CovOps (W : LocalTerms N c Cj) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (X : Lie N) (e : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) {n : ℕ} (hn : n ≤ 4) :
    (n.factorial : ℝ) * (cNorm (W.a q.2) q.2 4).toReal *
      (Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * ((dOrigin q.2 : ℝ) + |(e.1 0 : ℝ)|) + B))) ^ n ≤
      24 * (1 + Cb N * kap X X' Y' A B e) ^ 4 * ((1 + (dOrigin q.2 : ℝ)) ^ 4 *
        (cNorm (W.a q.2) q.2 4).toReal) := by
  have hCb : (0 : ℝ) ≤ Cb N := le_trans zero_le_one (one_le_Cb (N := N))
  set d : ℝ := (dOrigin q.2 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have he : 0 ≤ |(e.1 0 : ℝ)| := abs_nonneg _
  have hk : 0 ≤ kap X X' Y' A B e := by unfold kap; positivity
  have hD : ‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B) ≤ kap X X' Y' A B e * (1 + d) := by
    unfold kap
    have h1 : A * (d + |(e.1 0 : ℝ)|) + B ≤ (A + A * |(e.1 0 : ℝ)| + B) * (1 + d) := by
      nlinarith [mul_nonneg hA hd, mul_nonneg (mul_nonneg hA he) hd, mul_nonneg hB hd]
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg X), norm_nonneg X', norm_nonneg Y',
      mul_nonneg (norm_nonneg X') hd, mul_nonneg (norm_nonneg Y') hd]
  have hx : 0 ≤ Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B)) := by positivity
  have h1 := fact_pow_le hn hx
  have h2 : 1 + Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B)) ≤
      (1 + Cb N * kap X X' Y' A B e) * (1 + d) := by
    have := mul_le_mul_of_nonneg_left hD hCb
    nlinarith [mul_nonneg (mul_nonneg hCb hk) hd]
  have h3 : (1 + Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B))) ^ 4 ≤
      (1 + Cb N * kap X X' Y' A B e) ^ 4 * (1 + d) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 4
  have hN := ENNReal.toReal_nonneg (a := cNorm (W.a q.2) q.2 4)
  calc (n.factorial : ℝ) * (cNorm (W.a q.2) q.2 4).toReal *
        (Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B))) ^ n
      = ((n.factorial : ℝ) * (Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B))) ^ n) *
        (cNorm (W.a q.2) q.2 4).toReal := by ring
    _ ≤ (24 * (1 + Cb N * (‖X'‖ + ‖Y'‖ + ‖X‖ * (A * (d + |(e.1 0 : ℝ)|) + B))) ^ 4) *
        (cNorm (W.a q.2) q.2 4).toReal := by gcongr
    _ ≤ (24 * ((1 + Cb N * kap X X' Y' A B e) ^ 4 * (1 + d) ^ 4)) * (cNorm (W.a q.2) q.2 4).toReal := by
        gcongr
    _ = _ := by ring

theorem theta_le (θ : Link ℤ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hθ : ∀ l, |θ l| ≤ A * |(l.1 0 : ℝ)| + B)
    (e : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) (h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2) :
    ∀ l ∈ q.2, |θ (l.1 + q.1, l.2)| ≤ A * ((dOrigin q.2 : ℝ) + |(e.1 0 : ℝ)|) + B := by
  intro l hl
  refine (hθ _).trans ?_
  have hd := YMFlow.Lib.Taylor.pdist_le_dOrigin_CovOps hl h
  have h1 := YMFlow.Lib.LatticeSym.natAbs_le_pdist l.1 (e.1 - q.1) 0
  have h2 : |((l.1 0 : ℤ) : ℝ) - ((e.1 - q.1) 0 : ℤ)| ≤ (dOrigin q.2 : ℝ) := by
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h1.trans hd
  have h3 : ((l.1 + q.1, l.2) : Link ℤ).1 0 = (l.1 0 - (e.1 - q.1) 0) + e.1 0 := by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h4 : |(((l.1 + q.1, l.2) : Link ℤ).1 0 : ℝ)| ≤ (dOrigin q.2 : ℝ) + |(e.1 0 : ℝ)| := by
    rw [h3]; push_cast
    refine (abs_add_le _ _).trans ?_
    linarith
  linarith [mul_le_mul_of_nonneg_left h4 hA]

/-- The weight `K wt` bounding the terms. -/
def bnd_CovOps (W : LocalTerms N c Cj) (X X' Y' : Lie N) (A B : ℝ) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  24 * (1 + Cb N * kap X X' Y' A B e) ^ 4 * wt W e e' q

theorem bnd_sum (W : LocalTerms N c Cj) (X X' Y' : Lie N) (A B : ℝ) (e e' : Link ℤ) :
    Summable (YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e') ∧ ∑' q, YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q ≤
      24 * (1 + Cb N * kap X X' Y' A B e) ^ 4 * MW W * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  obtain ⟨hs, hle⟩ := wt_sum W e e'
  refine ⟨hs.mul_left _, ?_⟩
  unfold YMFlow.Lib.Taylor.bnd_CovOps
  rw [tsum_mul_left, mul_assoc _ (MW W)]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem abs_terms_le (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : ∀ l, |θ l| ≤ A * |(l.1 0 : ℝ)| + B) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) :
    |YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' X' Y' q| ≤ YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q ∧
      |hT1 W θ X e e' X' Y' q t| ≤ YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q ∧
      |hT2 W θ X e e' X' Y' q t| ≤ YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q := by
  by_cases h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2
  · have hb : YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q = 24 * (1 + Cb N * kap X X' Y' A B e) ^ 4 *
        ((1 + (dOrigin q.2 : ℝ)) ^ 4 * (cNorm (W.a q.2) q.2 4).toReal) := by
      unfold YMFlow.Lib.Taylor.bnd_CovOps wt; rw [if_pos h]
    rw [hb]
    have hΘ : 0 ≤ A * ((dOrigin q.2 : ℝ) + |(e.1 0 : ℝ)|) + B := by positivity
    have hθ' := theta_le θ hA hθ e q h.1
    refine ⟨?_, ?_, ?_⟩
    · have h0 : YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' X' Y' q =
          iteratedFDeriv ℝ 2 (hF W θ X t e e' X' Y' q) 0 (fun i => YMFlow.Lib.Taylor.E3_CovOps (![0, 1] i)) := by
        have := hterm_eq_hF W θ X t 0 e e' X' Y' q
        rw [add_zero, zero_smul] at this
        rw [this]; congr 1; funext i; fin_cases i <;> rfl
      rw [h0]
      exact (abs_iter_le _ _).trans ((norm_hF_le W θ X t e e' X' Y' q hΘ hθ' (n := 2) (by norm_num)).trans
        (YMFlow.Lib.Taylor.term_le_CovOps W hA hB X e X' Y' q (by norm_num)))
    · exact (abs_hT1_le W θ X e e' X' Y' q hΘ hθ' t).trans
        (YMFlow.Lib.Taylor.term_le_CovOps W hA hB X e X' Y' q (by norm_num))
    · exact (abs_hT2_le W θ X e e' X' Y' q hΘ hθ' t).trans
        (YMFlow.Lib.Taylor.term_le_CovOps W hA hB X e X' Y' q le_rfl)
  · have hb : YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q = 0 := by unfold YMFlow.Lib.Taylor.bnd_CovOps wt; rw [if_neg h, mul_zero]
    rw [hb]
    have h' : ((e.1 - q.1, e.2) : Link ℤ) ∉ q.2 ∨ ((e'.1 - q.1, e'.2) : Link ℤ) ∉ q.2 := by tauto
    obtain ⟨h1, h2⟩ := hT_zero W θ X e e' X' Y' q h' t
    rw [hterm_zero W _ e e' X' Y' q h', h1, h2]
    simp

/-- The Taylor coefficients. -/
def hessC (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N) : Fin 3 → ℝ :=
  ![∑' q, YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X 0) e e' X' Y' q, ∑' q, hT1 W θ X e e' X' Y' q 0,
    (∑' q, hT2 W θ X e e' X' Y' q 0) / 2]

theorem hess_TD (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : ∀ l, |θ l| ≤ A * |(l.1 0 : ℝ)| + B) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N) :
    TD (fun t => actionHess W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' X' Y') (hessC W θ X e e' X' Y') := by
  obtain ⟨hs, -⟩ := bnd_sum W X X' Y' A B e e'
  have hb := abs_terms_le W θ hA hB hθ X
  have hs0 : ∀ t, Summable fun q => YMFlow.Lib.Taylor.hterm_CovOps W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' X' Y' q := fun t =>
    hs.of_norm_bounded fun q => (hb t e e' X' Y' q).1
  have hs1 : Summable fun q => hT1 W θ X e e' X' Y' q 0 :=
    hs.of_norm_bounded fun q => (hb 0 e e' X' Y' q).2.1
  refine ⟨rfl, fun t => ∑' q, hT1 W θ X e e' X' Y' q t, Eventually.of_forall fun t => ?_, rfl, ?_⟩
  · exact hasDerivAt_tsum hs (fun q t => hasDerivAt_hterm W θ X e e' X' Y' q t)
      (fun q t => (hb t e e' X' Y' q).2.1) (hs0 0) t
  · have h := hasDerivAt_tsum hs (fun q t => hasDerivAt_hT1 W θ X e e' X' Y' q t)
      (fun q t => (hb t e e' X' Y' q).2.2) hs1 0
    refine h.congr_deriv ?_
    simp only [hessC, Matrix.cons_val]
    ring

theorem abs_hessC_le (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : ∀ l, |θ l| ≤ A * |(l.1 0 : ℝ)| + B) (X : Lie N) (e e' : Link ℤ) (X' Y' : Lie N) (n : Fin 3) :
    |hessC W θ X e e' X' Y' n| ≤
      24 * (1 + Cb N * kap X X' Y' A B e) ^ 4 * MW W * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  obtain ⟨hs, hle⟩ := bnd_sum W X X' Y' A B e e'
  have hb := abs_terms_le W θ hA hB hθ X
  have h0 : ∀ f : Pt ℤ × Finset (Link ℤ) → ℝ, (∀ q, |f q| ≤ YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q) →
      |∑' q, f q| ≤ ∑' q, YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q := fun f hf =>
    by rw [← Real.norm_eq_abs]; exact tsum_of_norm_bounded hs.hasSum fun q => by rw [Real.norm_eq_abs]; exact hf q
  have hS : 0 ≤ ∑' q, YMFlow.Lib.Taylor.bnd_CovOps W X X' Y' A B e e' q :=
    tsum_nonneg fun q => mul_nonneg (by positivity) (wt_nonneg W e e' q)
  fin_cases n
  · exact (h0 _ fun q => (hb 0 e e' X' Y' q).1).trans hle
  · exact (h0 _ fun q => (hb 0 e e' X' Y' q).2.1).trans hle
  · show |(∑' q, hT2 W θ X e e' X' Y' q 0) / 2| ≤ _
    rw [abs_div, abs_two]
    have := (h0 _ fun q => (hb 0 e e' X' Y' q).2.2).trans hle
    linarith [abs_nonneg (∑' q, hT2 W θ X e e' X' Y' q 0)]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The decay of the coefficients of `log U_*` at `V = 1` (x.critcoeff `BoundZ` at `V₀ = 1`). -/
def DecayHyp (b : ℕ) (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) : Prop :=
  ∀ k, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ l α, M2.CoeffBound (Gα Ustar l α) 0 ![M2.cellZ b l.1] k c₁ C₁

theorem natAbs_ediv_le (x : ℤ) (b : ℕ) : (x / (b : ℤ)).natAbs ≤ x.natAbs := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    rcases le_or_gt 0 x with hx | hx
    · have h1 : 0 / (b : ℤ) ≤ x / b := Int.ediv_le_ediv hb' hx
      have h2 := Int.ediv_le_self (b : ℤ) hx
      rw [Int.zero_ediv] at h1
      omega
    · have h1 : x / (b : ℤ) ≤ 0 / b := Int.ediv_le_ediv hb' hx.le
      have h2 : x ≤ x / (b : ℤ) := by
        rw [Int.le_ediv_iff_mul_le hb']
        nlinarith
      rw [Int.zero_ediv] at h1
      omega

theorem pdist_cellZ_le (b : ℕ) (x : Pt ℤ) : pdist (M2.cellZ b x) 0 ≤ pdist x 0 := by
  unfold pdist
  refine Finset.sup_mono_fun fun i _ => ?_
  simp only [CoordAbs.cabs, Pi.zero_apply, sub_zero, M2.cellZ]
  exact natAbs_ediv_le (x i) b

end YMFlow.Lib.Taylor
