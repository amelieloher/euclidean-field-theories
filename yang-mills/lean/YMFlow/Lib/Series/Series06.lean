module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.PSeries
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Series.Series06

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Symbol`
- `YMFlow.M2.Proofs.Covariant.Moyal`
- `YMFlow.M2.Proofs.Covariant.Smooth`
- `YMFlow.M2.Proofs.HeatGauss.PartP`
- `YMFlow.M2.Proofs.GraphsTorus.Inputs`
- `YMFlow.M2.Proofs.ScalingAll.FormPull`
- `YMFlow.M2.Proofs.GraphsTorus.Final`
- `YMFlow.M2.Proofs.Output.LapInt`
- `YMFlow.M2.Proofs.Covariant.InvDecay`
- `YMFlow.M2.Proofs.FormalZ.Fin2`
- `YMFlow.M2.Proofs.Covariant.InvTI`
- `YMFlow.M2.Proofs.PertConv.SymLA`
- `YMFlow.M2.Proofs.CritField.Inst.ZMain`
- `YMFlow.M2.Proofs.LaplaceRadius.ClassIn`
- `YMFlow.M2.Proofs.JetForm.Series`
- `YMFlow.M2.Proofs.Image.Series`
- `YMFlow.M2.Proofs.JetForm.Eval`
- `YMFlow.M2.Proofs.LaplaceAsymp.CumId`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series.ED

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem conv [Fintype ι'] {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : ED a)
    (hb : ED b) : ED (YMFlow.Lib.Misc.conv a b) := by
  obtain ⟨m, C, hm, hC, hb1⟩ := YMFlow.Lib.Misc.conv_bound ha hb
  refine ⟨m / 2, Fintype.card ι' * (C * sumS 0 (m / 2)), by positivity,
    by have := sumS_nonneg 0 (m / 2); positivity, fun z i k => ?_⟩
  rw [YMFlow.Lib.Misc.conv_apply ha hb]
  have hS : ∑' u : Pt ℤ, Real.exp (-(m / 2 * pdist u 0)) = sumS 0 (m / 2) := by
    unfold sumS; simp
  calc ‖∑ l, ∑' u, a u i l * b (z - u) l k‖ ≤ ∑ l : ι', ‖∑' u, a u i l * b (z - u) l k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _l : ι', C * Real.exp (-(m / 2 * pdist z 0)) * sumS 0 (m / 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        refine (norm_tsum_le_tsum_norm (YMFlow.Lib.Misc.conv_summable_norm ha hb z i l k)).trans ?_
        rw [← hS, ← tsum_mul_left]
        exact Summable.tsum_le_tsum (fun u => hb1 u z i l k) (YMFlow.Lib.Misc.conv_summable_norm ha hb z i l k)
          ((summable_exp_pt (a := m / 2) (by positivity)).mul_left _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end YMFlow.Lib.Series.ED

namespace YMFlow.Lib.Series.ED

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem cons {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : ED a) (hb : ED b)
    (c : ℂ) {G : Pt ℤ → Matrix ι ι'' ℂ} (hG : ED G) : ED fun z => c • YMFlow.Lib.Misc.conv a b z + G z :=
  ((ha.conv hb).smul c).add hG

theorem one {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : ED a) (hb : ED b)
    (c : ℂ) : ED fun z => c • YMFlow.Lib.Misc.conv a b z :=
  (ha.conv hb).smul c

end YMFlow.Lib.Series.ED

namespace YMFlow.Lib.Series

open YMFlow Complex
variable {ι ι' : Type}

theorem continuous_sym {a : Pt ℤ → Matrix ι ι' ℂ} (ha : ED a) (i : ι) (l : ι') :
    Continuous fun x => sym a x i l := by
  refine continuous_tsum (fun z => continuous_const.mul (YMFlow.Lib.Misc.continuous_wave z)) (ha.summable' i l)
    fun z x => ?_
  rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped Nat
open YMFlow YMFlow.M2
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem sumCompositions_eq_sumCompR (v j : ℕ) (g : (Fin v → ℕ) → ℝ) :
    sumCompositions v j g = sumCompR v j g := rfl

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem abs_le_of_decay {X Y : Type} {Γ : X → Y → ℝ} {C₀ : ℝ} {f : X → Y → ℝ} (hf : ∀ e e', f e e' ≤ 0)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (f e e')) (e : X) (e' : Y) : |Γ e e'| ≤ C₀ :=
  (hΓ e e').trans (mul_le_of_le_one_right (nonneg_of_decay hΓ e e') (Real.exp_le_one_iff.2 (hf e e')))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML
variable {N : ℕ}

theorem summable_pull {l : ℕ} {J : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (fs : Fin l → Link ℤ) : Summable fun es : Fin l → Link ℤ => (∏ s, J (es s) (fs s)) • F es :=
  Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (hA fs)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem nonneg_C₁ {p : BlockParams} {c₁ C₁ : ℝ} {Kq : Kern} (hI : Fluctuation.PartI p c₁ C₁ Kq) : 0 ≤ C₁ :=
  nonneg_of_decay hI.2.2.2.1 ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (0 : Dir))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem sum_fin_succ_rpow {q : ℕ} (β : ℝ) (w : Fin (q + 1) → ℝ) :
    ∑ h : Fin (q + 1), β ^ ((1 : ℝ) - (h : ℕ)) * w h =
      β * w 0 + ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), β ^ ((1 : ℝ) - h) * w h := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow Complex Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_entry (M : Matrix ι ι ℂ) (i j : ι) : M⁻¹ i j = (M.det)⁻¹ * M.adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2 MeasureTheory
variable {N : ℕ} {Fi Co : Type}
variable [DecidableEq Fi] [DecidableEq Co]
variable {pos : Fi ⊕ Co → Pt ℤ} {Γ : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

omit [DecidableEq Fi] [DecidableEq Co] in
theorem tsum_triple_le (G : Fi → Fi → ℝ≥0∞) {mG : ℝ≥0∞} (hGr : ∀ x, ∑' y, G x y ≤ mG)
    (B : Fi → LieIdx N → ℝ≥0∞) (YB : ℝ≥0∞) :
    ∑' t : Fi × Fi × LieIdx N, G t.1 t.2.1 * B t.1 t.2.2 * YB ≤ mG * (∑' q : Fi × LieIdx N, B q.1 q.2) * YB := by
  calc ∑' t : Fi × Fi × LieIdx N, G t.1 t.2.1 * B t.1 t.2.2 * YB
      = ∑' x, ∑' y, ∑' α, G x y * B x α * YB := by
        rw [ENNReal.tsum_prod']
        exact tsum_congr fun x => ENNReal.tsum_prod' (f := fun p : Fi × LieIdx N => G x p.1 * B x p.2 * YB)
    _ = ∑' x, (∑' y, G x y) * (∑' α, B x α) * YB := by
        refine tsum_congr fun x => ?_
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' x, mG * (∑' α, B x α) * YB :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul' (mul_le_mul' (hGr x) le_rfl) le_rfl
    _ = mG * (∑' q : Fi × LieIdx N, B q.1 q.2) * YB := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_prod']

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

/-- Pairing a decaying sequence with Fourier integrals (Fubini). -/
theorem tsum_pair {a : Pt ℤ → Matrix ι ι' ℂ} (ha : ED a) {F : (Dir → ℝ) → ℂ} (hF : Continuous F)
    (i : ι) (l : ι') :
    ∑' u, a u i l * ∫ k in kbox, F k * ewave k u = ∫ k in kbox, sym a k i l * F k := by
  have hint : ∀ u, Integrable (fun k => a u i l * (F k * ewave k u)) (volume.restrict kbox) := fun u =>
    (continuous_const.mul (hF.mul (YMFlow.Lib.Misc.continuous_wave u))).integrableOn_Icc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := fun _ : Dir => -Real.pi) (b := fun _ => Real.pi)).exists_bound_of_continuousOn
    hF.norm.continuousOn
  have hsum : Summable fun u => ∫ k in kbox, ‖a u i l * (F k * ewave k u)‖ := by
    refine Summable.of_nonneg_of_le (fun u => integral_nonneg fun k => norm_nonneg _) (fun u => ?_)
      ((ha.summable' i l).mul_right (M * (volume kbox).toReal))
    have hfin : volume kbox < ⊤ := by
      rw [kbox, Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
    have := norm_setIntegral_le_of_norm_le_const (f := fun k => ‖a u i l * (F k * ewave k u)‖) hfin
      (C := ‖a u i l‖ * M) fun k hk => by
        rw [norm_norm, norm_mul, norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one]
        exact mul_le_mul_of_nonneg_left (by simpa using hM k hk) (norm_nonneg _)
    rw [Real.norm_of_nonneg (integral_nonneg fun k => norm_nonneg _), measureReal_def] at this
    linarith
  have e : ∀ u, a u i l * ∫ k in kbox, F k * ewave k u = ∫ k in kbox, a u i l * (F k * ewave k u) :=
    fun u => (integral_const_mul _ _).symm
  simp_rw [e]
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [sym]
  rw [← tsum_mul_right]
  refine tsum_congr fun u => ?_
  ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι]

theorem continuous_inv_sym {a : Pt ℤ → Matrix ι ι ℂ} (ha : ED a) (hS : ∀ k, IsUnit (sym a k))
    (i j : ι) : Continuous fun k => (sym a k)⁻¹ i j := by
  have hc : Continuous (sym a) := continuous_pi fun i => continuous_pi fun j => continuous_sym ha i j
  simp only [inv_entry]
  exact (hc.matrix_det.inv₀ fun k => ((Matrix.isUnit_iff_isUnit_det _).1 (hS k)).ne_zero).mul
    ((continuous_apply j).comp ((continuous_apply i).comp hc.matrix_adjugate))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The terms `a_X(θ_x V) - a_X(θ_x U)` of the differences. -/
def dterm (a : YMFlow.Lib.OneStep.Fam N) (U V : Field ℤ (SU N)) (t : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  a t.2 (translate t.1 V) - a t.2 (translate t.1 U)

theorem summable_ind (W : LocalTerms N c Cj) (d : Link ℤ) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      if (d.1 - t.1, d.2) ∈ t.2 then 2 * (cNorm (W.a t.2) t.2 0).toReal else 0 := by
  let S := {t : Pt ℤ × Finset (Link ℤ) // (d.1 - t.1, d.2) ∈ t.2}
  let F : Pt ℤ × Finset (Link ℤ) → ℝ := fun t =>
    if (d.1 - t.1, d.2) ∈ t.2 then 2 * (cNorm (W.a t.2) t.2 0).toReal else 0
  have hF : ∀ t, t ∉ Set.range (Subtype.val : S → _) → F t = 0 := by
    intro t ht
    have : (d.1 - t.1, d.2) ∉ t.2 := fun h => ht ⟨⟨t, h⟩, rfl⟩
    simp only [F, if_neg this]
  rw [← Function.Injective.summable_iff (g := (Subtype.val : S → _)) Subtype.val_injective hF]
  let ι : S → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(d.1 - t.1.1, d.2), t.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ => 2 * (cNorm (W.a σ.1) σ.1 0).toReal
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X, G ⟨X, y⟩ =
        2 * ((X.card : ℝ) ^ 1 * (cNorm (W.a X) X 0).toReal) := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const]
      ring
    simp only [h]
    exact (YMFlow.Lib.Graphs.summable_card_pow_mul W 1 0).mul_left 2
  refine Summable.of_nonneg_of_le (f := G ∘ ι) (g := F ∘ Subtype.val) (fun t => ?_) (fun t => ?_)
    (Summable.comp_injective (f := G) (i := ι) hG hι)
  · simp only [Function.comp_apply, F, if_pos t.2]
    positivity
  · simp only [Function.comp_apply, F, if_pos t.2, G, ι, le_refl]

theorem finDiff_pull (σ : PointSym) {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    FinDiff ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V) := by
  refine (hUV.preimage (YMFlow.Lib.LatticeSym.lk_injective σ).injOn).subset fun e he => ?_
  simp only [Set.mem_setOf_eq, YMFlow.Lib.LatticeSym.pull_eq] at he ⊢
  intro h
  apply he
  rw [h]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : YMFlow.Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {D : YMFlow.Lib.Critical.JetC K h}
  {η CG cM r ρB : ℝ} {M Γ : (YMFlow.Lib.Critical.LZ K).Fr → (YMFlow.Lib.Critical.LZ K).Fr → ℝ}

theorem cast_summable {ι : Type} {f g : ι → ℝ} (hs : Summable fun i => f i * g i) :
    Summable fun i => (f i : ℂ) * (g i : ℂ) := by
  simpa using Complex.ofRealCLM.summable hs

theorem cast_tsum {ι : Type} {f g : ι → ℝ} {p : Prop} (d d' : Decidable p) :
    ∑' i, f i * g i = (@ite ℝ p d 1 0) ↔ ∑' i, (f i : ℂ) * (g i : ℂ) = @ite ℂ p d' 1 0 := by
  have h1 : ((@ite ℝ p d 1 0 : ℝ) : ℂ) = @ite ℂ p d' 1 0 := by
    by_cases hp : p <;> simp [hp]
  have h2 : ∑' i, (f i : ℂ) * (g i : ℂ) = ((∑' i, f i * g i : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun i => (Complex.ofReal_mul _ _).symm
  rw [h2, ← h1]
  exact Complex.ofReal_inj.symm

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal
variable {N : ℕ} {c : ℝ}

theorem tsum_weight_le {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (n : ℕ) :
    ∑' X, Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal ≤ max (Cj n) 0 := by
  have hs := YMFlow.Lib.OneStep.summable_cNorm_weight W n
  have h0 : ∀ X, 0 ≤ Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal := fun X => by
    positivity
  have h1 : ENNReal.ofReal (∑' X, Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal) ≤
      ENNReal.ofReal (Cj n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
    refine le_trans (le_of_eq (tsum_congr fun X => ?_)) (W.summable n)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (YMFlow.Lib.OneStep.cNorm_ne_top W X n)]
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h1) with h | h
  · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-- `Σ_X ‖a_X‖_{C³} |X| ≤ K₃ C_3`, uniformly in the family. -/
theorem exists_S3 (hc : 0 < c) : ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ (Cj : ℕ → ℝ) (W : LocalTerms N c Cj),
    ∑' X, (cNorm (W.a X) X 3).toReal * (X.card : ℝ) ≤ K₃ * max (Cj 3) 0 := by
  obtain ⟨K₁, hK₁, hb⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp hc 1
  refine ⟨K₁, hK₁.le, fun Cj W => ?_⟩
  have hs1 : Summable fun X : Finset (Link ℤ) => (cNorm (W.a X) X 3).toReal * (X.card : ℝ) := by
    simpa using YMFlow.Lib.Graphs.summable_card_weight W 1 3
  have hterm : ∀ X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * (X.card : ℝ) ≤
      K₁ * (Real.exp (c * dOrigin X) * (cNorm (W.a X) X 3).toReal) := by
    intro X
    have h1 : (X.card : ℝ) ≤ K₁ * Real.exp (c * dOrigin X) := by
      have := hb (dOrigin X)
      rw [pow_one] at this
      exact le_trans (by exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin X) this
    calc (cNorm (W.a X) X 3).toReal * (X.card : ℝ)
        ≤ (cNorm (W.a X) X 3).toReal * (K₁ * Real.exp (c * dOrigin X)) :=
          mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      _ = _ := by ring
  calc ∑' X, (cNorm (W.a X) X 3).toReal * (X.card : ℝ)
      ≤ ∑' X, K₁ * (Real.exp (c * dOrigin X) * (cNorm (W.a X) X 3).toReal) :=
        Summable.tsum_le_tsum hterm hs1 ((YMFlow.Lib.OneStep.summable_cNorm_weight W 3).mul_left K₁)
    _ = K₁ * ∑' X, Real.exp (c * dOrigin X) * (cNorm (W.a X) X 3).toReal := tsum_mul_left
    _ ≤ K₁ * max (Cj 3) 0 := mul_le_mul_of_nonneg_left (tsum_weight_le W 3) hK₁.le

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The terms of the differences are absolutely summable. -/
theorem summable_dterm (W : LocalTerms N c Cj) {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    Summable (dterm W.a U V) := by
  set D := hUV.toFinset
  refine Summable.of_norm_bounded (g := fun t => ∑ d ∈ D,
    if (d.1 - t.1, d.2) ∈ t.2 then 2 * (cNorm (W.a t.2) t.2 0).toReal else 0)
    (summable_sum fun d _ => summable_ind W d) fun t => ?_
  by_cases h : ∃ e ∈ t.2, translate t.1 V e ≠ translate t.1 U e
  · obtain ⟨e, he, hne⟩ := h
    have hd : ((e.1 + t.1, e.2) : Link ℤ) ∈ D := by
      rw [Set.Finite.mem_toFinset]
      exact fun h' => hne (h'.symm)
    have hle : ‖dterm W.a U V t‖ ≤ 2 * (cNorm (W.a t.2) t.2 0).toReal := by
      unfold dterm
      refine (norm_sub_le _ _).trans ?_
      linarith [YMFlow.Lib.OneStep.norm_le_cNorm W t.2 (translate t.1 V), YMFlow.Lib.OneStep.norm_le_cNorm W t.2 (translate t.1 U)]
    refine hle.trans (le_trans ?_ (Finset.single_le_sum (f := fun d =>
      if (d.1 - t.1, d.2) ∈ t.2 then 2 * (cNorm (W.a t.2) t.2 0).toReal else 0)
      (fun d _ => by split_ifs <;> positivity) hd))
    simp only [add_sub_cancel_right]
    rw [if_pos (by simpa using he)]
  · push Not at h
    have h0 : dterm W.a U V t = 0 := by
      unfold dterm
      rw [W.dep t.2 (translate t.1 V) (translate t.1 U) fun e he => h e he, sub_self]
    rw [h0, norm_zero]
    exact Finset.sum_nonneg fun d _ => by split_ifs <;> positivity

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem phiT_eq_zero (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N) (t : Pt ℤ × Finset (Link ℤ))
    (h : ∀ e ∈ B.support, e ∉ shiftLinks t.1 t.2) : phiT W.toLocalTerms B t = fun _ => 0 := by
  funext s
  unfold phiT
  rw [sub_eq_zero]
  apply YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1
  intro e he
  have hB : B e = 0 := by
    by_contra hne
    exact h e (Finsupp.mem_support_iff.2 hne) he
  simp [expField, hB, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_deriv_phi_le (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) :
    ‖fderiv ℝ (chart (fT W t) (shiftLinks t.1 t.2) (expMul (s₀ • atLink e Y) U)) 0
      (YMFlow.Lib.Series.BY_Image (atLink e Y) (shiftLinks t.1 t.2))‖ ≤
      ‖Y‖ * (if e ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 1).toReal else 0) := by
  set V := expMul (s₀ • atLink e Y) U
  have h1 : ‖fderiv ℝ (chart (fT W t) (shiftLinks t.1 t.2) V) 0‖ ≤ (cNorm (W.a t.2) t.2 1).toReal := by
    rw [← norm_iteratedFDeriv_one]
    have := YMFlow.Lib.Torus.norm_derivX_shift (W.a t.2) t.1 t.2 V 1
    unfold derivX at this
    unfold fT
    rw [this]
    exact YMFlow.Lib.Taylor.norm_derivX_le W t.2 _ le_rfl
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h2 := norm_BY_atLink_le e Y (shiftLinks t.1 t.2)
  have hc : 0 ≤ (cNorm (W.a t.2) t.2 1).toReal := ENNReal.toReal_nonneg
  split_ifs at h2 ⊢
  · calc _ ≤ (cNorm (W.a t.2) t.2 1).toReal * ‖Y‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) hc
      _ = _ := mul_comm _ _
  · have : ‖YMFlow.Lib.Series.BY_Image (atLink e Y) (shiftLinks t.1 t.2)‖ = 0 := le_antisymm h2 (norm_nonneg _)
    rw [this, mul_zero, mul_zero]

theorem norm_derivForm_term_le (W : LocalTerms N c Cj) (m : ℕ) (hm : 1 ≤ m)
    (es : Fin m → Link ℤ) (t : Pt ℤ × Finset (Link ℤ)) :
    ‖derivForm (fT W t) (shiftLinks t.1 t.2) m es‖ ≤
      if es ⟨0, hm⟩ ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 m).toReal else 0 := by
  split_ifs with h
  · refine (YMFlow.Lib.Torus.norm_derivForm_le _ _ _ _).trans ?_
    unfold fT
    rw [YMFlow.Lib.Torus.norm_derivX_shift]
    exact YMFlow.Lib.Taylor.norm_derivX_le W t.2 _ le_rfl
  · have h' : ¬ ∀ i, es i ∈ shiftLinks t.1 t.2 := fun h' => h (h' _)
    rw [derivForm, dif_neg h']
    exact (norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin m => Lie N) ℝ)).le

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat
variable {β : Type} [Fintype β] [DecidableEq β]

theorem compSum_sum {γ : Type} (s : Finset γ) (K k : ℕ) (g : γ → (β → ℕ) → ℝ) :
    ∑ x ∈ s, YMFlow.Lib.Torus.compSum β K k (g x) = YMFlow.Lib.Torus.compSum β K k (fun js => ∑ x ∈ s, g x js) := by
  unfold YMFlow.Lib.Torus.compSum
  rw [sum_comm]
  refine sum_congr rfl fun js _ => ?_
  split_ifs <;> simp

theorem compSum_mul (c : ℝ) (K k : ℕ) (g : (β → ℕ) → ℝ) :
    c * YMFlow.Lib.Torus.compSum β K k g = YMFlow.Lib.Torus.compSum β K k (fun js => c * g js) := by
  unfold YMFlow.Lib.Torus.compSum
  rw [mul_sum]
  refine sum_congr rfl fun js _ => ?_
  split_ifs <;> simp

theorem compSum_congr {K k : ℕ} {g g' : (β → ℕ) → ℝ}
    (h : ∀ js : β → ℕ, (∀ b, 1 ≤ js b) → ∑ b, js b = k → g js = g' js) :
    YMFlow.Lib.Torus.compSum β K k g = YMFlow.Lib.Torus.compSum β K k g' := by
  unfold YMFlow.Lib.Torus.compSum
  refine sum_congr rfl fun js _ => ?_
  split_ifs with h1
  · exact h js h1.1 h1.2
  · rfl

theorem compSum_eq_zero {K k : ℕ} {g : (β → ℕ) → ℝ}
    (h : ∀ js : β → ℕ, (∀ b, 1 ≤ js b) → ∑ b, js b = k → g js = 0) : YMFlow.Lib.Torus.compSum β K k g = 0 := by
  rw [compSum_congr (g' := fun _ => 0) h]
  unfold YMFlow.Lib.Torus.compSum
  simp

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat
variable {Ω : Type} (Ex : (Ω → ℝ) → ℝ) (Y : ℕ → Ω → ℝ)

/-- `Σ_{j_1+⋯+j_m = k'}, 1 ≤ j_i ≤ K` of `E[Y_{j_1}⋯Y_{j_m}]`. -/
def momC (K k' m : ℕ) : ℝ := YMFlow.Lib.Torus.compSum (Fin m) K k' (fun js => Ex fun ω => ∏ i, Y (js i) ω)

theorem momC_zero_of_lt {K k' m : ℕ} (h : k' < m) : momC Ex Y K k' m = 0 := by
  refine compSum_eq_zero fun js h1 h2 => ?_
  exfalso
  have : ∑ _i : Fin m, 1 ≤ ∑ i, js i := sum_le_sum fun i _ => h1 i
  simp at this
  omega

/-- The integrand of the exponential formula. -/
def GG {r : ℕ} (K : ℕ) (ks : Fin r → ℕ) (n : Fin r → ℕ) : ℝ := ∏ i, momC Ex Y K (ks i) (n i)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat
variable {β : Type} [Fintype β] [DecidableEq β]

theorem totSum_eq_compSum {K k : ℕ} {g : (β → ℕ) → ℝ}
    (h : ∀ js : β → ℕ, ∑ b, js b = k → (∃ b, js b = 0) → g js = 0) :
    YMFlow.Lib.Torus.totSum β K k g = YMFlow.Lib.Torus.compSum β K k g := by
  unfold YMFlow.Lib.Torus.totSum YMFlow.Lib.Torus.compSum
  refine sum_congr rfl fun js _ => ?_
  by_cases h1 : ∀ b, 1 ≤ js b
  · simp [h1]
  · push Not at h1
    obtain ⟨b, hb⟩ := h1
    by_cases h2 : ∑ b, js b = k
    · rw [if_pos h2, h js h2 ⟨b, by omega⟩, if_neg fun h3 => by have := h3.1 b; omega]
    · rw [if_neg h2, if_neg fun h3 => h2 h3.2]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat
variable {Ω : Type} (Ex : (Ω → ℝ) → ℝ) (Y : ℕ → Ω → ℝ)

theorem muC_eq (k K : ℕ) (hk : k ≤ K) :
    muC Ex Y k = ∑ t : Fin (K + 1), ((-1) ^ (t : ℕ) / ((t : ℕ) ! : ℝ)) * momC Ex Y K k t := by
  unfold muC
  rw [Fin.sum_univ_eq_sum_range (fun t => ((-1) ^ t / (t ! : ℝ)) * momC Ex Y K k t)]
  have hs := sum_subset (s₁ := range (k + 1)) (s₂ := range (K + 1))
    (f := fun t => ((-1) ^ t / (t ! : ℝ)) * momC Ex Y K k t)
    (fun t ht => by simp at ht ⊢; omega) fun t _ ht => by
      simp at ht
      rw [momC_zero_of_lt Ex Y (by omega), mul_zero]
  rw [← hs]
  refine sum_congr rfl fun t ht => ?_
  rw [YMFlow.Lib.Torus.sumCompositions_eq, momC, YMFlow.Lib.Torus.compSum_mono le_rfl hk]

/-- **The key product identity.** -/
theorem sum_expRHS {r k : ℕ} {ks : Fin r → ℕ} (hks : ∑ i, ks i = k) :
    ∑ v ∈ range (k + 1), (-1) ^ v * expRHS r k v (GG Ex Y k ks) = ∏ i, muC Ex Y (ks i) := by
  have hle : ∀ i, ks i ≤ k := YMFlow.Lib.Torus.le_of_sum_eq hks
  simp only [fun i => muC_eq Ex Y (ks i) k (hle i)]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  unfold expRHS
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have e : ∀ v ∈ range (k + 1), ((-1 : ℝ) ^ v * if ∑ i, (n i : ℕ) = v then
      GG Ex Y k ks (fun i => n i) / ∏ i, ((n i : ℕ)! : ℝ) else 0) =
      if ∑ i, (n i : ℕ) = v then (-1) ^ (∑ i, (n i : ℕ)) *
        (GG Ex Y k ks (fun i => n i) / ∏ i, ((n i : ℕ)! : ℝ)) else 0 := by
    intro v _
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [sum_congr rfl e, sum_ite_eq]
  split_ifs with h
  · unfold GG
    rw [← prod_pow_eq_pow_sum, ← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    ring
  · simp only [mem_range, not_lt] at h
    have : ∃ i, ks i < n i := by
      by_contra hc
      push Not at hc
      have := sum_le_sum fun i (_ : i ∈ univ) => hc i
      omega
    obtain ⟨i, hi⟩ := this
    exact (prod_eq_zero (mem_univ i) (by rw [momC_zero_of_lt Ex Y hi, mul_zero])).symm

theorem momC_zero_right {K k' : ℕ} (hk : 1 ≤ k') : momC Ex Y K k' 0 = 0 :=
  YMFlow.Lib.Torus.compSum_zero_of_isEmpty hk _

theorem expRHS_vanish {r K v : ℕ} {ks : Fin r → ℕ} (hks : ∀ i, 1 ≤ ks i) (hv : v < r) :
    expRHS r K v (GG Ex Y K ks) = 0 := by
  unfold expRHS
  refine sum_eq_zero fun n _ => ?_
  split_ifs with h
  · have : ∃ i, (n i : ℕ) = 0 := by
      by_contra hc
      push Not at hc
      have : ∑ _i : Fin r, 1 ≤ ∑ i, (n i : ℕ) := sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (hc i)
      simp at this
      omega
    obtain ⟨i, hi⟩ := this
    unfold GG
    rw [prod_eq_zero (mem_univ i) (by simp only [hi]; exact momC_zero_right Ex Y (hks i)), zero_div]
  · rfl

theorem momC_zero_left {K m : ℕ} (hm : 1 ≤ m) : momC Ex Y K 0 m = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact YMFlow.Lib.Torus.compSum_zero_of_nonempty _

/-- One `v`-term of the cumulant side. -/
theorem compSum_jointCum {v k : ℕ} (hv : 1 ≤ v) (hvk : v ≤ k) :
    YMFlow.Lib.Torus.compSum (Fin v) k k (fun js => jointCum Ex (fun i ω => Y (js i) ω)) =
      (v ! : ℝ) * ∑ r ∈ Icc 1 v, ((-1) ^ (r - 1) / (r : ℝ)) *
        YMFlow.Lib.Torus.compSum (Fin r) k k (fun ks => expRHS r k v (GG Ex Y k ks)) := by
  have e1 : ∀ js : Fin v → ℕ, jointCum Ex (fun i ω => Y (js i) ω) =
      ∑ r ∈ Icc 1 v, ((-1) ^ (r - 1) / (r : ℝ)) *
        ∑ f ∈ univ.filter (fun f : Fin v → Fin r => Function.Surjective f),
          ∏ i, (fun i (x : ↥(YMFlow.Lib.Torus.fibSet f i) → ℕ) => Ex fun ω => ∏ b, Y (x b) ω) i (YMFlow.Lib.Torus.restr f js i) := by
    intro js
    unfold jointCum
    rw [YMFlow.Lib.Torus.partition_sum_eq_surj hv (fun S => Ex fun ω => ∏ i ∈ S, Y (js i) ω)]
    refine sum_congr rfl fun r _ => ?_
    congr 1
    refine sum_congr rfl fun f _ => prod_congr rfl fun i _ => ?_
    simp only [YMFlow.Lib.Torus.restr]
    congr 1
    funext ω
    exact (prod_coe_sort (YMFlow.Lib.Torus.fibSet f i) fun l => Y (js l) ω).symm
  simp only [e1]
  rw [← compSum_sum, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [← compSum_mul, ← compSum_sum]
  simp only [mem_Icc] at hr
  -- each surjection
  have e2 : ∀ f ∈ univ.filter (fun f : Fin v → Fin r => Function.Surjective f),
      YMFlow.Lib.Torus.compSum (Fin v) k k (fun js => ∏ i,
        (fun i (x : ↥(YMFlow.Lib.Torus.fibSet f i) → ℕ) => Ex fun ω => ∏ b, Y (x b) ω) i (YMFlow.Lib.Torus.restr f js i)) =
      YMFlow.Lib.Torus.compSum (Fin r) k k (fun ks => GG Ex Y k ks (fib f)) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    refine (YMFlow.Lib.Torus.compSum_factor f k k le_rfl
      (fun i (x : ↥(YMFlow.Lib.Torus.fibSet f i) → ℕ) => Ex fun ω => ∏ b, Y (x b) ω)).trans ?_
    have e3 : ∀ (i : Fin r) (k' : ℕ), YMFlow.Lib.Torus.compSum ↥(YMFlow.Lib.Torus.fibSet f i) k k'
        (fun x => Ex fun ω => ∏ b, Y (x b) ω) = momC Ex Y k k' (fib f i) := by
      intro i k'
      rw [YMFlow.Lib.Torus.compSum_card, momC, Fintype.card_coe]
      rfl
    simp only [e3]
    refine totSum_eq_compSum fun ks _ ⟨i, hi⟩ => ?_
    refine prod_eq_zero (mem_univ i) ?_
    rw [hi]
    refine momC_zero_left Ex Y ?_
    obtain ⟨x, hx⟩ := hf i
    exact card_pos.2 ⟨x, by simp [hx]⟩
  rw [sum_congr rfl e2]
  -- the non-surjections contribute zero
  rw [sum_subset (filter_subset _ univ) fun f _ hf => ?_]
  · have e4 : ∀ ks : Fin r → ℕ, ∑ x : Fin v → Fin r, GG Ex Y k ks (fib x) =
        (v ! : ℝ) * expRHS r k v (GG Ex Y k ks) := fun ks => by
      simpa using exp_formula r (Fin v) k (by simp [hvk]) (GG Ex Y k ks)
    rw [compSum_sum]
    simp only [e4]
    rw [← compSum_mul]
    ring
  · simp only [mem_filter, mem_univ, true_and] at hf
    refine compSum_eq_zero fun ks hks _ => ?_
    unfold Function.Surjective at hf
    push Not at hf
    obtain ⟨i, hi⟩ := hf
    unfold GG
    refine prod_eq_zero (mem_univ i) ?_
    have : fib f i = 0 := by
      unfold fib
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun x _ => hi x
    rw [this]
    exact momC_zero_right Ex Y (hks i)

/-- **Moments to cumulants.** The coefficient of `s^k` of `-log(1 + Σ_k μ_k s^k)`
equals the cumulant sum of `torusCumSum`. -/
theorem cum_identity (k : ℕ) :
    ∑ v ∈ Icc 1 k, ((-1) ^ (v - 1) / (v ! : ℝ)) *
      sumCompositions v k (fun js => jointCum Ex (fun i ω => Y (js i) ω)) =
    ∑ r ∈ Icc 1 k, ((-1) ^ r / (r : ℝ)) * sumCompositions r k (fun ks => ∏ i, muC Ex Y (ks i)) := by
  set T : ℕ → ℕ → ℝ := fun v r => ((-1) ^ (r - 1) / (r : ℝ)) *
    YMFlow.Lib.Torus.compSum (Fin r) k k (fun ks => (-1) ^ v * expRHS r k v (GG Ex Y k ks)) with hT
  have hsign : ∀ v : ℕ, 1 ≤ v → ((-1 : ℝ) ^ (v - 1)) = -(-1) ^ v := by
    intro v hv
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have L1 : ∀ v ∈ Icc 1 k, ((-1) ^ (v - 1) / (v ! : ℝ)) *
      sumCompositions v k (fun js => jointCum Ex (fun i ω => Y (js i) ω)) =
      -∑ r ∈ Icc 1 v, T v r := by
    intro v hv
    simp only [mem_Icc] at hv
    rw [YMFlow.Lib.Torus.sumCompositions_eq, compSum_jointCum Ex Y hv.1 hv.2, hsign v hv.1]
    have hf : (v ! : ℝ) ≠ 0 := by positivity
    rw [show -(-1 : ℝ) ^ v / (v ! : ℝ) * ((v ! : ℝ) * ∑ r ∈ Icc 1 v, ((-1) ^ (r - 1) / (r : ℝ)) *
        YMFlow.Lib.Torus.compSum (Fin r) k k (fun ks => expRHS r k v (GG Ex Y k ks))) =
        -((-1 : ℝ) ^ v * ∑ r ∈ Icc 1 v, ((-1) ^ (r - 1) / (r : ℝ)) *
        YMFlow.Lib.Torus.compSum (Fin r) k k (fun ks => expRHS r k v (GG Ex Y k ks))) by field_simp]
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [hT]
    dsimp only
    rw [← compSum_mul]
    ring
  have L2 : ∀ v ∈ Icc 1 k, ∑ r ∈ Icc 1 v, T v r = ∑ r ∈ Icc 1 k, T v r := by
    intro v hv
    simp only [mem_Icc] at hv
    refine sum_subset (Icc_subset_Icc le_rfl hv.2) fun r hr hr' => ?_
    simp only [mem_Icc, not_and, not_le] at hr hr'
    rw [hT]
    dsimp only
    rw [compSum_eq_zero fun ks hks _ => by rw [expRHS_vanish Ex Y hks (hr' hr.1), mul_zero], mul_zero]
  have L3 : ∑ v ∈ Icc 1 k, ∑ r ∈ Icc 1 k, T v r = ∑ v ∈ range (k + 1), ∑ r ∈ Icc 1 k, T v r := by
    refine sum_subset (fun v hv => by simp at hv ⊢; omega) fun v hv hv' => ?_
    simp only [mem_range, mem_Icc, not_and, not_le] at hv hv'
    have hv0 : v = 0 := by
      by_contra h
      have := hv' (by omega)
      omega
    refine sum_eq_zero fun r hr => ?_
    simp only [mem_Icc] at hr
    rw [hT]
    dsimp only
    rw [compSum_eq_zero fun ks hks _ => by rw [expRHS_vanish Ex Y hks (by omega), mul_zero], mul_zero]
  rw [sum_congr rfl L1, sum_neg_distrib, sum_congr rfl L2, L3, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  simp only [mem_Icc] at hr
  rw [hT]
  dsimp only
  rw [← mul_sum, compSum_sum, YMFlow.Lib.Torus.sumCompositions_eq]
  rw [compSum_congr (g' := fun ks => ∏ i, muC Ex Y (ks i)) fun ks _ hks => sum_expRHS Ex Y hks]
  rw [hsign r hr.1]
  ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- For a link `e`, `Σ_{(x,X) : e ∈ X + x} ‖a_X‖_{C^k}` converges. -/
theorem summable_mem_cNorm (W : LocalTerms N c Cj) (e : Link ℤ) (k : ℕ) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      if e ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 k).toReal else 0 := by
  let S := {t : Pt ℤ × Finset (Link ℤ) // ((e.1 - t.1, e.2) : Link ℤ) ∈ t.2}
  let F : Pt ℤ × Finset (Link ℤ) → ℝ := fun t =>
    if e ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 k).toReal else 0
  have hF : ∀ t, t ∉ Set.range (Subtype.val : S → _) → F t = 0 := by
    intro t ht
    have : e ∉ shiftLinks t.1 t.2 := by
      intro h
      exact ht ⟨⟨t, (YMFlow.Lib.Torus.mem_shiftLinks t.1 t.2 e).1 h⟩, rfl⟩
    simp only [F, this, if_false]
  show Summable F
  rw [← Function.Injective.summable_iff (g := (Subtype.val : S → _)) Subtype.val_injective hF]
  let ι : S → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ => (cNorm (W.a σ.1) σ.1 k).toReal
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) ^ 1 * (cNorm (W.a X) X k).toReal := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const]
    simp only [h]
    exact YMFlow.Lib.Graphs.summable_card_pow_mul W 1 k
  refine Summable.of_nonneg_of_le (f := G ∘ ι) (g := F ∘ Subtype.val)
    (fun t => by simp only [Function.comp_apply, F]; split_ifs <;> positivity)
    (fun t => ?_) (Summable.comp_injective (f := G) (i := ι) hG hι)
  simp only [Function.comp_apply, F, G, ι]
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

theorem summable_bound (W : LocalTerms N c Cj) (B : Link ℤ →₀ Lie N) (k : ℕ) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      Mb B ^ k * (cNorm (W.a t.2) t.2 k).toReal * cnt B (shiftLinks t.1 t.2) := by
  have h : (fun t : Pt ℤ × Finset (Link ℤ) =>
      Mb B ^ k * (cNorm (W.a t.2) t.2 k).toReal * cnt B (shiftLinks t.1 t.2)) =
      fun t => ∑ e ∈ B.support, Mb B ^ k *
        (if e ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 k).toReal else 0) := by
    funext t
    rw [cnt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [h]
  exact summable_sum fun e _ => (summable_mem_cNorm W e k).mul_left _

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_derivForm (W : LocalTerms N c Cj) (m : ℕ) (hm : 1 ≤ m) (es : Fin m → Link ℤ) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) => derivForm (fT W t) (shiftLinks t.1 t.2) m es :=
  Summable.of_norm_bounded (E := ContinuousMultilinearMap ℝ (fun _ : Fin m => Lie N) ℝ)
    (f := fun t : Pt ℤ × Finset (Link ℤ) => derivForm (fT W t) (shiftLinks t.1 t.2) m es)
    (summable_mem_cNorm W (es ⟨0, hm⟩) m) (norm_derivForm_term_le W m hm es)

theorem coverForm_apply' (W : LocalTerms N c Cj) (m : ℕ) (hm : 1 ≤ m) (es : Fin m → Link ℤ)
    (v : Fin m → Lie N) :
    coverForm W.a m hm es v = ∑' t, derivForm (fT W t) (shiftLinks t.1 t.2) m es v :=
  ContinuousMultilinearMap.tsum_eval (summable_derivForm W m hm es) v

theorem tsum_derivX_eq_evalFin (W : LocalTerms N c Cj) (B : Link ℤ →₀ Lie N) (m : ℕ)
    (hm : 1 ≤ m) :
    ∑' t : Pt ℤ × Finset (Link ℤ), derivX (fT W t) (shiftLinks t.1 t.2) 1 m
        (fun _ => BY B (shiftLinks t.1 t.2)) = (coverForm W.a m hm).evalFin (fun _ => B) := by
  unfold Form.evalFin
  simp only [coverForm_apply' W m hm]
  rw [← Summable.tsum_finsetSum]
  · exact tsum_congr fun t => (sum_derivForm_eq _ _ B m).symm
  · intro es _
    refine Summable.of_norm_bounded
      ((summable_mem_cNorm W (es ⟨0, hm⟩) m).mul_right (∏ i, ‖B (es i)‖)) fun t => ?_
    refine ((derivForm (fT W t) (shiftLinks t.1 t.2) m es).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_derivForm_term_le W m hm es t)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem phiT_eq (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N) (t : Pt ℤ × Finset (Link ℤ))
    (s₀ σ : ℝ) :
    phiT W.toLocalTerms B t (s₀ + σ) = chart (fT W.toLocalTerms t) (shiftLinks t.1 t.2)
      (expField (s₀ • (B : Link ℤ → Lie N))) (σ • BY B (shiftLinks t.1 t.2)) := by
  have h1 : W.a t.2 (translate t.1 1) = 0 := W.flat t.2
  unfold phiT chart
  rw [h1, sub_zero]
  apply YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1
  intro e he
  have he' : e ∈ shiftLinks t.1 t.2 := he
  simp only [expMul, extendZero, he', dite_true, expField, Pi.smul_apply, BY]
  rw [YMFlow.Lib.Torus.expSU_add_smul]

theorem phiT_contDiffAt (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiT W.toLocalTerms B t) s₀ := by
  have hc := YMFlow.Lib.Torus.isCk_shift (W.smooth t.2) t.1 (expField (s₀ • (B : Link ℤ → Lie N)))
  have he : phiT W.toLocalTerms B t = fun x => chart (fT W.toLocalTerms t) (shiftLinks t.1 t.2)
      (expField (s₀ • (B : Link ℤ → Lie N))) ((x - s₀) • BY B (shiftLinks t.1 t.2)) := by
    funext x
    have := phiT_eq W B t s₀ (x - s₀)
    rwa [add_sub_cancel] at this
  rw [he]
  set G := chart (fT W.toLocalTerms t) (shiftLinks t.1 t.2) (expField (s₀ • (B : Link ℤ → Lie N)))
  set f : ℝ → (shiftLinks t.1 t.2 → Lie N) := fun x => (x - s₀) • BY B (shiftLinks t.1 t.2)
  have hc' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (f s₀) := by
    simp only [f, sub_self, zero_smul]
    exact hc
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s₀ := by fun_prop
  exact ContDiffAt.comp (g := G) (f := f) s₀ hc' hf

theorem phiT_contDiff (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiT W.toLocalTerms B t) :=
  contDiff_iff_contDiffAt.2 fun s₀ => phiT_contDiffAt W B t s₀

theorem iteratedDeriv_phiT (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) (k : ℕ) :
    iteratedDeriv k (phiT W.toLocalTerms B t) s₀ =
      derivX (fT W.toLocalTerms t) (shiftLinks t.1 t.2) (expField (s₀ • (B : Link ℤ → Lie N))) k
        (fun _ => BY B (shiftLinks t.1 t.2)) := by
  set G := chart (fT W.toLocalTerms t) (shiftLinks t.1 t.2) (expField (s₀ • (B : Link ℤ → Lie N)))
  set L : ℝ →L[ℝ] (shiftLinks t.1 t.2 → Lie N) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (BY B (shiftLinks t.1 t.2))
  have hc : ContDiffAt ℝ k G 0 :=
    (YMFlow.Lib.Torus.isCk_shift (W.smooth t.2) t.1 (expField (s₀ • (B : Link ℤ → Lie N)))).of_le
      (by exact_mod_cast le_top)
  have he : phiT W.toLocalTerms B t = fun x => (G ∘ L) (x + -s₀) := by
    funext x
    have := phiT_eq W B t s₀ (x + -s₀)
    rw [show s₀ + (x + -s₀) = x by ring] at this
    rw [this]
    rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, he, iteratedFDeriv_comp_add_right, add_neg_cancel,
    iteratedFDeriv_comp_clm hc L]
  simp [L, derivX, G]

end YMFlow.Lib.Series
