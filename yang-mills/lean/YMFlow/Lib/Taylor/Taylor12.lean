module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10

/-!
# YMFlow.Lib.Taylor.Taylor12

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Interpolation.Tree`
- `YMFlow.M1.Proofs.Normal.Form`
- `YMFlow.M1.Proofs.PerRule.Psi`
- `YMFlow.M1.Proofs.PerRule.Shift`
- `YMFlow.M1.Proofs.Sbar.Transport`
- `YMFlow.M1.Proofs.Taylor.Phi`
- `YMFlow.M1.Proofs.Interpolation.Phi`
- `YMFlow.M1.Proofs.Km.Legendre`
- `YMFlow.M1.Proofs.Lift.Grad`
- `YMFlow.M1.Proofs.Normal.Conv`
- `YMFlow.M1.Proofs.Taylor.Act1`
- `YMFlow.M1.Proofs.Taylor.PhiDeriv`
- `YMFlow.M2.Proofs.CritField.Gen.Smooth`
- `YMFlow.M1.Proofs.Data.Terms`
- `YMFlow.M1.Proofs.Interpolation.Grad`
- `YMFlow.M1.Proofs.PerRule.Beta`
- `YMFlow.M1.Proofs.SmoothEnergy.GradL2`
- `YMFlow.M1.Proofs.Interpolation.Link`
- `YMFlow.M1.Proofs.PerRule.Hat`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ε : ℝ} {b : ℕ} {L : ℕ+}

/-- The bounds of `InterpHyp` hold everywhere for `h = f(zeroTree ·, B)`. -/
theorem hyp_PB {K : Construction N ε} (F : Flow K) (m : ℕ)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hf : InterpHyp F m f) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    ContDiff ℝ 2 (fun A => f (zeroTree K.b A) B) ∧ ∃ (C : ℝ) (q : ℕ),
      PB (fun A => f (zeroTree K.b A) B) C q ∧ PB (fderiv ℝ (fun A => f (zeroTree K.b A) B)) C q ∧
      0 ≤ C ∧ PB2 (fun A => f (zeroTree K.b A) B) C q := by
  obtain ⟨hc, C, q, hb⟩ := hf B
  refine ⟨hc, C, q, ?_⟩
  have hP : ∀ w, ‖ztCLM N K.b (F.side m) w‖ ≤ ‖w‖ := fun w => by
    rw [ztCLM_apply]; exact norm_zeroTree_le w
  have hgP : ∀ w, (fun A => f (zeroTree K.b A) B) (ztCLM N K.b (F.side m) w) =
      (fun A => f (zeroTree K.b A) B) w := fun w => by
    simp only [ztCLM_apply]
    rw [YMFlow.Lib.Graphs.zeroTree_eq_self (fun _ he => YMFlow.Lib.Graphs.zeroTree_apply_of_tree w he)]
  have hPP : ∀ w, ztCLM N K.b (F.side m) (ztCLM N K.b (F.side m) w) =
      ztCLM N K.b (F.side m) w := fun w => by
    simp only [ztCLM_apply]
    exact YMFlow.Lib.Graphs.zeroTree_eq_self (fun _ he => YMFlow.Lib.Graphs.zeroTree_apply_of_tree w he)
  have hC : 0 ≤ C := by
    have := (hb 0 (fun e _ => rfl)).1
    simp at this
    exact (abs_nonneg _).trans this
  suffices H : ∀ w, ztCLM N K.b (F.side m) w = w →
      |(fun A => f (zeroTree K.b A) B) w| ≤ C * (1 + ‖w‖) ^ q ∧
      ‖fderiv ℝ (fun A => f (zeroTree K.b A) B) w‖ ≤ C * (1 + ‖w‖) ^ q ∧
      ‖iteratedFDeriv ℝ 2 (fun A => f (zeroTree K.b A) B) w‖ ≤ C * (1 + ‖w‖) ^ q by
    obtain ⟨h0, h1, h2⟩ := PB_of_proj _ (ztCLM N K.b (F.side m)) hP hc hgP H hPP
    exact ⟨h0, h1, hC, PB2_of_PB h2⟩
  intro w hw
  have hw' : ∀ e, inTreeT K.b e → w e = 0 := fun e he => by
    have := congrFun hw e
    rw [ztCLM_apply, YMFlow.Lib.Graphs.zeroTree_apply_of_tree w he] at this
    exact this.symm
  have h := hb w hw'
  have e1 : zeroTree K.b w = w := YMFlow.Lib.Graphs.zeroTree_eq_self hw'
  simp only [e1]
  exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- The value of a derivative form at links of the set. -/
theorem derivForm_apply_mem (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ)
    (es : Fin l → Link ℤ) (h : ∀ i, es i ∈ X) (Z : Fin l → Lie N) :
    derivForm G X l es Z = derivX G X 1 l (fun i => Pi.single ⟨es i, h i⟩ (Z i)) := by
  simp only [derivForm, dif_pos h]
  rfl

theorem derivForm_of_not_mem (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ)
    (es : Fin l → Link ℤ) (h : ¬ ∀ i, es i ∈ X) : derivForm G X l es = 0 := by
  simp only [derivForm, dif_neg h]

theorem iteratedFDeriv_comp_equiv_right {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : G ≃L[ℝ] E) (f : E → F) (x : G) (i : ℕ) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => (g : G →L[ℝ] E) := by
  simp only [← iteratedFDerivWithin_univ]
  have := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (g x)) i
  simpa using this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The product `exp(b + w) exp(-b)`. -/
def psiArg (N : ℕ) (p : Lie N × Lie N) : YMFlow.Lib.SUChart.Mat N :=
  NormedSpace.exp (YMFlow.Lib.SUChart.iota N (p.1 + p.2)) * NormedSpace.exp (YMFlow.Lib.SUChart.iota N (-p.1))

/-- `ψ(b, w) = log(exp(b + w) exp(-b))`. -/
def psi (N : ℕ) (p : Lie N × Lie N) : Lie N := YMFlow.Lib.SUChart.lg N (psiArg N p)

theorem contDiff_psiArg {n : WithTop ℕ∞} : ContDiff ℝ n (psiArg N) := by
  unfold psiArg
  refine ContDiff.mul (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ?_) (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ?_)
  · exact (YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_fst.add contDiff_snd)
  · exact (YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_fst.neg

theorem psiArg_zero_right (b : Lie N) : psiArg N (b, 0) = 1 := by
  unfold psiArg
  simp only [add_zero]
  rw [show YMFlow.Lib.SUChart.iota N (-b) = -YMFlow.Lib.SUChart.iota N b from map_neg _ _]
  exact YMFlow.Lib.SUChart.exp_mul_exp_neg _

theorem psi_zero_right (b : Lie N) : psi N (b, 0) = 0 := by
  unfold psi; rw [psiArg_zero_right, YMFlow.Lib.SUChart.lg_one]

theorem contDiffAt_psi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi N) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.lg N) (psiArg N 0) := by
    have : psiArg N (0 : Lie N × Lie N) = 1 := psiArg_zero_right (0 : Lie N)
    rw [this]; exact YMFlow.Lib.SUChart.contDiffAt_lg
  exact h1.comp (0 : Lie N × Lie N) contDiff_psiArg.contDiffAt

/-- For small `b`, `w`: `exp(ψ(b, w)) exp(b) = exp(b + w)`. -/
theorem exists_radius_psi : ∃ r : ℝ, 0 < r ∧ ∀ b w : Lie N, ‖b‖ < r → ‖w‖ < r →
    expSU (psi N (b, w)) * expSU b = expSU (b + w) := by
  have hcont : Continuous (psiArg N) := (contDiff_psiArg (n := 0)).continuous
  have h0 : psiArg N (0 : Lie N × Lie N) = 1 := psiArg_zero_right (0 : Lie N)
  have hev : ∀ᶠ p in nhds (0 : Lie N × Lie N), psiArg N p ∈ {M : YMFlow.Lib.SUChart.Mat N | ∀ h : M ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ, expSU (YMFlow.Lib.SUChart.lg N M) = ⟨M, h⟩} := by
    have := hcont.continuousAt (x := (0 : Lie N × Lie N))
    rw [ContinuousAt, h0] at this
    exact this.eventually YMFlow.Lib.SUChart.eventually_expSU_lg
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun b w hb hw => ?_⟩
  have hnorm : dist (b, w) (0 : Lie N × Lie N) < r := by
    rw [dist_zero_right, Prod.norm_def]; exact max_lt hb hw
  have hmem : psiArg N (b, w) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
    have : psiArg N (b, w) = ((expSU (b + w) * expSU (-b) : SU N) : YMFlow.Lib.SUChart.Mat N) := rfl
    rw [this]; exact (expSU (b + w) * expSU (-b)).2
  have h1 := hP hnorm hmem
  have h2 : expSU (psi N (b, w)) = expSU (b + w) * expSU (-b) := by
    rw [psi, h1]; rfl
  rw [h2, mul_assoc]
  have h3 : expSU (-b) * expSU b = 1 := by
    apply Subtype.ext
    exact YMFlow.Lib.SUChart.exp_neg_mul_exp _
  rw [h3, mul_one]

/-- Bounds of the derivatives of `w ↦ ψ(b, w)` at `0`, uniformly for small `b`. -/
theorem exists_jet_bound (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b in nhds (0 : Lie N),
    ContDiffAt ℝ k (fun w => psi N (b, w)) 0 ∧
      ‖iteratedFDeriv ℝ k (fun w => psi N (b, w)) 0‖ ≤ K := by
  have hψ : ContDiffAt ℝ (k : WithTop ℕ∞) (psi N) 0 :=
    contDiffAt_psi.of_le (by exact_mod_cast le_top)
  refine ⟨‖iteratedFDeriv ℝ k (psi N) 0‖ + 1, by positivity, ?_⟩
  have hev1 : ∀ᶠ z in nhds (0 : Lie N × Lie N), ContDiffAt ℝ (k : WithTop ℕ∞) (psi N) z :=
    hψ.eventually (by simp)
  have hev2 : ∀ᶠ z in nhds (0 : Lie N × Lie N), ‖iteratedFDeriv ℝ k (psi N) z‖ ≤
      ‖iteratedFDeriv ℝ k (psi N) 0‖ + 1 := by
    have := (hψ.continuousAt_iteratedFDeriv (k := k) le_rfl).norm
    exact this.eventually (Iic_mem_nhds (by linarith))
  have hb : Filter.Tendsto (fun b : Lie N => (b, (0 : Lie N))) (nhds 0) (nhds (0 : Lie N × Lie N)) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ (by simp)
  filter_upwards [hb.eventually (hev1.and hev2)] with b ⟨h1, h2⟩
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞) (fun w => psi N (b, w)) 0 :=
    h1.comp (0 : Lie N) (contDiff_const.prodMk contDiff_id).contDiffAt
  refine ⟨hc, ?_⟩
  set g : Lie N × Lie N → Lie N := fun z => psi N (z + (b, 0)) with hg
  have hgc : ContDiffAt ℝ (k : WithTop ℕ∞) g (ContinuousLinearMap.inr ℝ (Lie N) (Lie N) 0) := by
    have h1' : ContDiffAt ℝ (k : WithTop ℕ∞) (psi N)
        ((fun z : Lie N × Lie N => z + (b, 0)) (ContinuousLinearMap.inr ℝ (Lie N) (Lie N) 0)) := by
      simpa using h1
    exact ContDiffAt.comp (g := psi N) (f := fun z : Lie N × Lie N => z + (b, 0))
      (ContinuousLinearMap.inr ℝ (Lie N) (Lie N) 0) h1'
      (((contDiff_id.add contDiff_const : ContDiff ℝ (k : WithTop ℕ∞)
        (fun z : Lie N × Lie N => z + (b, 0)))).contDiffAt)
  have e : (fun w => psi N (b, w)) = g ∘ (ContinuousLinearMap.inr ℝ (Lie N) (Lie N)) := by
    funext w; simp [hg]
  rw [e, iteratedFDeriv_comp_clm_at (ContinuousLinearMap.inr ℝ (Lie N) (Lie N)) hgc le_rfl]
  have e2 : iteratedFDeriv ℝ k g (ContinuousLinearMap.inr ℝ (Lie N) (Lie N) 0) =
      iteratedFDeriv ℝ k (psi N) (b, 0) := by
    simp only [map_zero, hg]
    rw [iteratedFDeriv_comp_add_right]; simp
  rw [e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _l : Fin k, ‖ContinuousLinearMap.inr ℝ (Lie N) (Lie N)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ _ _)
  calc _ ≤ ‖iteratedFDeriv ℝ k (psi N) (b, 0)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; simpa using h2

theorem translate_expSeq (x : Pt ℤ) {l : ℕ} (As : Fin l → Field ℤ (Lie N)) (s : Fin l → ℝ)
    (V : Field ℤ (SU N)) :
    translate x (expSeq As s V) = expSeq (fun i => translate x (As i)) s (translate x V) := by
  funext e
  simp only [translate, YMFlow.Lib.SUChart.expSeq_apply]

theorem mixedDeriv_translate (G : Field ℤ (SU N) → ℝ) (x : Pt ℤ) {l : ℕ}
    (As : Fin l → Field ℤ (Lie N)) (V : Field ℤ (SU N)) :
    mixedDeriv (fun V => G (translate x V)) As V =
      mixedDeriv G (fun i => translate x (As i)) (translate x V) := by
  unfold mixedDeriv
  simp only [translate_expSeq]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {R S : Type} [DecidableEq R] [DecidableEq S]

/-- `e ↦ φ e` is a bijection from `X` onto its image when `φ` is injective on `X`. -/
def imgEquivT (φ : Link S → Link R) (X : Finset (Link S)) (hφ : Set.InjOn φ X) :
    X ≃ X.image φ :=
  Equiv.ofBijective (fun e => ⟨φ e.1, Finset.mem_image_of_mem _ e.2⟩)
    ⟨fun a b h => Subtype.ext (hφ a.2 b.2 (congrArg Subtype.val h)), fun f => by
      obtain ⟨f, hf⟩ := f
      rw [Finset.mem_image] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact ⟨⟨e, he⟩, rfl⟩⟩

/-- The linear isometry through which the chart of `V ↦ f (V ∘ φ)` is that of `f`. -/
def trL (φ : Link S → Link R) (X : Finset (Link S)) (hφ : Set.InjOn φ X) :
    (X.image φ → Lie N) ≃ₗᵢ[ℝ] (X → Lie N) :=
  YMFlow.Lib.SUChart.reindexLIE (imgEquivT φ X hφ) fun _ => LinearIsometryEquiv.refl ℝ _

omit [DecidableEq S] in
theorem trL_apply (φ : Link S → Link R) (X : Finset (Link S)) (hφ : Set.InjOn φ X)
    (a : X.image φ → Lie N) (e : X) :
    trL φ X hφ a e = a ⟨φ e.1, Finset.mem_image_of_mem _ e.2⟩ := rfl

theorem chart_transport (φ : Link S → Link R) {f : Field S (SU N) → ℝ} {X : Finset (Link S)}
    (hφ : Set.InjOn φ X) (hf : DependsOn f (X : Set (Link S))) (V : Field R (SU N)) :
    chart (fun W : Field R (SU N) => f (W ∘ φ)) (X.image φ) V =
      chart f X (V ∘ φ) ∘ trL φ X hφ := by
  funext a
  unfold chart
  simp only [Function.comp_apply]
  apply hf
  intro e he
  have he' : e ∈ X := he
  have hm : φ e ∈ X.image φ := Finset.mem_image_of_mem _ he'
  simp only [expMul, extendZero, he', dif_pos, hm, trL_apply, Function.comp_apply]

theorem derivX_transport_apply (φ : Link S → Link R) {f : Field S (SU N) → ℝ} {X : Finset (Link S)}
    (hφ : Set.InjOn φ X) (hf : DependsOn f (X : Set (Link S))) (V : Field R (SU N)) (i : ℕ)
    (At : Fin i → (X.image φ → Lie N)) :
    derivX (fun W : Field R (SU N) => f (W ∘ φ)) (X.image φ) V i At =
      derivX f X (V ∘ φ) i (fun l => trL φ X hφ (At l)) := by
  unfold derivX
  rw [chart_transport φ hφ hf V, iteratedFDeriv_comp_lie]
  simp

theorem derivX_transport_norm (φ : Link S → Link R) {f : Field S (SU N) → ℝ} {X : Finset (Link S)}
    (hφ : Set.InjOn φ X) (hf : DependsOn f (X : Set (Link S))) (V : Field R (SU N)) (i : ℕ) :
    ‖derivX (fun W : Field R (SU N) => f (W ∘ φ)) (X.image φ) V i‖ = ‖derivX f X (V ∘ φ) i‖ := by
  unfold derivX
  rw [chart_transport φ hφ hf V, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simp

theorem supDeriv_transport_le (φ : Link S → Link R) {f : Field S (SU N) → ℝ} {X : Finset (Link S)}
    (hφ : Set.InjOn φ X) (hf : DependsOn f (X : Set (Link S))) (i : ℕ) :
    supDeriv (fun W : Field R (SU N) => f (W ∘ φ)) (X.image φ) i ≤ supDeriv f X i := by
  unfold supDeriv
  refine iSup_le fun V => ?_
  have h2 : (‖derivX (fun W : Field R (SU N) => f (W ∘ φ)) (X.image φ) V i‖₊ : ℝ≥0∞) =
      ‖derivX f X (V ∘ φ) i‖₊ := by
    congr 1
    exact NNReal.eq (derivX_transport_norm φ hφ hf V i)
  rw [h2]
  exact le_iSup (fun U => (‖derivX f X U i‖₊ : ℝ≥0∞)) _

theorem isCk_transport (φ : Link S → Link R) {f : Field S (SU N) → ℝ} {X : Finset (Link S)}
    {k : WithTop ℕ∞} (hφ : Set.InjOn φ X) (hf : DependsOn f (X : Set (Link S)))
    (hk : IsCk k f X) : IsCk k (fun W : Field R (SU N) => f (W ∘ φ)) (X.image φ) := by
  intro V
  rw [chart_transport φ hφ hf V]
  have h := hk (V ∘ φ)
  have h0 : (trL φ X hφ) (0 : X.image φ → Lie N) = 0 := map_zero _
  refine ContDiffAt.comp (0 : X.image φ → Lie N) (g := chart f X (V ∘ φ)) ?_ ?_
  · rw [h0]; exact h
  · exact (trL φ X hφ).toContinuousLinearEquiv.contDiff.contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ}

theorem qhat_zero (K : Construction N ε) (i : Dir) : qhat K i 0 = fun s t => (1 : Matrix (Fin N) (Fin N) ℂ) s t := by
  have h : expMul (extendZero (XB K) (0 : Cc K)) (1 : Field ℤ (SU N)) = 1 := by
    funext e
    have : extendZero (XB K) (0 : Cc K) e = 0 := by
      by_cases hg : e ∈ XB K
      · rw [extendZero_mem _ hg]; rfl
      · simp [extendZero, hg]
    simp [expMul, this, YMFlow.Lib.SUChart.expSU_zero']
  unfold qhat chartSU
  rw [h, YMFlow.Lib.Misc.q_one]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {h : W → ℝ} {C : ℝ} {q : ℕ}

/-- `∫_0^1 E[Dh(X_θ)(w)] dθ`. -/
def Phi_Interpolation (μ : Measure (EuclideanSpace ℝ ι)) (h : W → ℝ) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A w : W) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ∫ x, fderiv ℝ h (XX A J T θ x) w ∂μ

/-- `∫_0^1 θ E[D²h(X_θ)(u)(w)] dθ`. -/
def D2int (μ : Measure (EuclideanSpace ℝ ι)) (h : W → ℝ) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A u w : W) : ℝ :=
  ∫ θ in (0 : ℝ)..1, θ * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x) u w ∂μ

theorem fderiv_apply_eq (hh : ContDiff ℝ 2 h) (w y : W) :
    fderiv ℝ (fun y => fderiv ℝ h y w) y =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ h) y) := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ h) y :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) _
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y hdd.hasFDerivAt).fderiv

theorem hasFDerivAt_Phi [FiniteDimensional ℝ W] (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : PB (fderiv ℝ h) C q) (h2 : PB2 h C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
    (A0 w : W) :
    ∃ D : W →L[ℝ] ℝ, HasFDerivAt (fun A' => YMFlow.Lib.Taylor.Phi_Interpolation μ h J T A' w) D A0 ∧
      ∀ u, D u = D2int μ h J T A0 u w := by
  have hC : 0 ≤ C := by
    have := h1 0
    simp at this
    exact (norm_nonneg _).trans this
  have hΨ : ContDiff ℝ 1 (fun y => fderiv ℝ h y w) :=
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hb : PB (fun y => fderiv ℝ h y w) (C * ‖w‖) q := (h1.apply w)
  have hb' : PB (fderiv ℝ (fun y => fderiv ℝ h y w)) (C * ‖w‖) q := fun y => by
    rw [fderiv_apply_eq hh w y]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have := h2 y u w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    calc _ ≤ C * ‖u‖ * ‖w‖ * (1 + ‖y‖) ^ q := this
      _ = C * ‖w‖ * (1 + ‖y‖) ^ q * ‖u‖ := by ring
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_gint_apply μ hΨ hb hb' J T A0
  refine ⟨D, hD, fun u => ?_⟩
  rw [hDu u]
  unfold D2int
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [fderiv_apply_eq hh w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- The interpolation formula in terms of `Phi` and `D2int`. -/
theorem interp_phi [DecidableEq ι] (hIbp : YMFlow.Facts.Gauss.IbpStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hh : ContDiff ℝ 2 h) (h0 : PB h C q) (h1 : PB (fderiv ℝ h) C q)
    (h2 : PB2 h C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    h A - ∫ x, h (J + T x) ∂(multivariateGaussian 0 S) =
      YMFlow.Lib.Taylor.Phi_Interpolation (multivariateGaussian 0 S) h J T A (A - J) - ∑ i, ∑ j, S i j *
        D2int (multivariateGaussian 0 S) h J T A (T (EuclideanSpace.single j 1))
          (T (EuclideanSpace.single i 1)) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  have hC : 0 ≤ C := by
    have := h1 0
    simp at this
    exact (norm_nonneg _).trans this
  have h2' := PB_of_PB2 hC h2
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  rw [interp_core hIbp hS hh h0 h1 h2' A J T]
  have hg1 : ContinuousOn (fun θ : ℝ => ∫ x, fderiv ℝ h (XX A J T θ x) (A - J) ∂μ) (Icc 0 1) :=
    continuousOn_gint μ (Ψ := fun w => fderiv ℝ h w (A - J)) (hcd.clm_apply continuous_const)
      (h1.apply (A - J)) A J T
  have hg2 : ∀ i j : ι, ContinuousOn (fun θ : ℝ => θ * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x)
      (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ) (Icc 0 1) :=
    fun i j => continuousOn_id.mul (continuousOn_second μ hh h2' A J T _ _)
  have e1 : ∀ θ : ℝ, θ * ∑ i, ∑ j, S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x)
      (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ =
      ∑ i, ∑ j, S i j * (θ * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x)
        (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ) := fun θ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine Eq.trans (intervalIntegral.integral_congr (g := fun θ : ℝ =>
    (∫ x, fderiv ℝ h (XX A J T θ x) (A - J) ∂μ) - ∑ i, ∑ j, S i j * (θ * ∫ x, fderiv ℝ (fderiv ℝ h)
      (XX A J T θ x) (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ))
    fun θ _ => by simp only []; rw [e1 θ]) ?_
  rw [intervalIntegral.integral_sub (hg1.intervalIntegrable_of_Icc zero_le_one)]
  · congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        rfl
      · exact fun j _ => (continuousOn_const.mul (hg2 i j)).intervalIntegrable_of_Icc zero_le_one
    · exact fun i _ => (continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (hg2 i j)).intervalIntegrable_of_Icc zero_le_one
  · exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul (hg2 i j)).intervalIntegrable_of_Icc zero_le_one

theorem Phi_finsetSum (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : PB (fderiv ℝ h) C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (A : W) {κ : Type}
    (s : Finset κ) (w : κ → W) :
    YMFlow.Lib.Taylor.Phi_Interpolation μ h J T A (∑ k ∈ s, w k) = ∑ k ∈ s, YMFlow.Lib.Taylor.Phi_Interpolation μ h J T A (w k) := by
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  unfold YMFlow.Lib.Taylor.Phi_Interpolation
  simp only [map_sum]
  have hint : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ k, Integrable (fun x => fderiv ℝ h (XX A J T θ x) (w k)) μ :=
    fun θ hθ k => integrable_PB μ (Ψ := fun y => fderiv ℝ h y (w k))
      (hcd.clm_apply continuous_const) (h1.apply (w k)) A J T hθ.1 hθ.2
  have hc : ∀ k, ContinuousOn (fun θ : ℝ => ∫ x, fderiv ℝ h (XX A J T θ x) (w k) ∂μ) (Icc 0 1) :=
    fun k => continuousOn_gint μ (Ψ := fun y => fderiv ℝ h y (w k))
      (hcd.clm_apply continuous_const) (h1.apply (w k)) A J T
  refine (intervalIntegral.integral_congr (g := fun θ : ℝ =>
    ∑ k ∈ s, ∫ x, fderiv ℝ h (XX A J T θ x) (w k) ∂μ) fun θ hθ => ?_).trans ?_
  · rw [uIcc_of_le zero_le_one] at hθ
    exact integral_finsetSum _ fun k _ => hint θ hθ k
  · exact intervalIntegral.integral_finsetSum
      (fun k _ => (hc k).intervalIntegrable_of_Icc zero_le_one)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem ewave_add_int (k : Dir → ℝ) (n x : Pt ℤ) : ewave (k + YMFlow.Lib.Misc.shv n) x = ewave k x := by
  have key : ∀ (A : ℝ) (N : ℤ), Complex.exp (((A + 2 * Real.pi * N : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((A : ℂ) * Complex.I) := fun A N => by
    have : ((A + 2 * Real.pi * N : ℝ) : ℂ) * Complex.I =
        (A : ℂ) * Complex.I + (N : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hk : kdot (k + YMFlow.Lib.Misc.shv n) x = kdot k x + 2 * Real.pi * ((∑ a, n a * x a : ℤ) : ℝ) := by
    unfold kdot YMFlow.Lib.Misc.shv
    push_cast
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold ewave
  rw [hk, key]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Matrix MeasureTheory

theorem volume_kbox_lt_top : volume kbox < ⊤ :=
  (isCompact_Icc (a := fun _ : Dir => -Real.pi) (b := fun _ => Real.pi)).measure_lt_top

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `‖D^i a_X(U)‖ ≤ ‖a_X‖_{C^j}` for `i ≤ j`. -/
theorem norm_derivX_le (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (U : Field ℤ (SU N))
    {i j : ℕ} (hij : i ≤ j) : ‖derivX (W.a X) X U i‖ ≤ (cNorm (W.a X) X j).toReal := by
  have h1 : (‖derivX (W.a X) X U i‖₊ : ℝ≥0∞) ≤ cNorm (W.a X) X j :=
    ((le_iSup (fun U => (‖derivX (W.a X) X U i‖₊ : ℝ≥0∞)) U : _ ≤ supDeriv (W.a X) X i)).trans
      (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv (W.a X) X i) i
        (Finset.mem_range.2 (by omega)))
  have h2 := ENNReal.toReal_mono (YMFlow.Lib.OneStep.cNorm_ne_top W X j) h1
  simpa using h2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ}

theorem what_eq (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (L : ℕ+) (s : ℝ)
    (A : Field (Torus L) (Lie N)) :
    torusSum a (expField (s • A)) =
      chart (torusSum a (L := L)) Finset.univ 1 (s • YMFlow.Lib.Misc.iotaU L A) := by
  unfold chart
  congr 1
  funext g
  have : extendZero (Finset.univ : Finset (Link (Torus L))) (s • YMFlow.Lib.Misc.iotaU L A) = s • A := by
    funext e
    simp [extendZero, YMFlow.Lib.Misc.iotaU]
  simp [expMul, expField, this]

/-- `ŵ_s(A) = W^Λ(exp(sA))`. -/
def what (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (L : ℕ+) (s : ℝ) :
    Field (Torus L) (Lie N) → ℝ := fun A => torusSum a (expField (s • A))

theorem iter_what (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (L : ℕ+) (s : ℝ) {n : ℕ}
    (hc : ContDiffAt ℝ n (chart (torusSum a (L := L)) Finset.univ 1) 0)
    (m : Fin n → Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ n (what a L s) 0 m =
      s ^ n * derivX (torusSum a (L := L)) Finset.univ 1 n (fun i => YMFlow.Lib.Misc.iotaU L (m i)) := by
  have h1 : what a L s = fun A => (1 : ℝ) * (chart (torusSum a (L := L)) Finset.univ 1 ∘ YMFlow.Lib.Misc.iotaU L) (s • A) := by
    funext A
    simp only [what, one_mul, Function.comp]
    rw [what_eq]
    rw [map_smul]
  have h2 : ContDiffAt ℝ n (chart (torusSum a (L := L)) Finset.univ 1 ∘ YMFlow.Lib.Misc.iotaU L) (s • 0) := by
    rw [smul_zero]
    exact ContDiffAt.comp (0 : Field (Torus L) (Lie N)) (by simpa using hc) (YMFlow.Lib.Misc.iotaU L).contDiff.contDiffAt
  rw [h1, iter_scale _ _ _ h2, one_mul]
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor (YMFlow.Lib.Misc.iotaU L) (by simpa using hc)]
  simp only [smul_zero, map_zero]
  rfl

theorem what_contDiffAt_zero (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (L : ℕ+) (s : ℝ)
    (hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (torusSum a (L := L)) Finset.univ) :
    ContDiffAt ℝ 2 (what a L s) 0 := by
  have hc : ContDiffAt ℝ 2 (chart (torusSum a (L := L)) Finset.univ 1) 0 :=
    (hck 1).of_le (WithTop.coe_le_coe.2 (by exact le_top))
  have h4 : what a L s = chart (torusSum a (L := L)) Finset.univ 1 ∘ (s • YMFlow.Lib.Misc.iotaU L) := by
    funext A; exact what_eq a L s A
  rw [h4]
  exact ContDiffAt.comp (0 : Field (Torus L) (Lie N)) (by simpa using hc) (s • YMFlow.Lib.Misc.iotaU L).contDiff.contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ}

/-- The entries of `exp b` as a function of `b`. -/
def expE (N : ℕ) (X : Lie N) : Fin N → Fin N → ℂ :=
  fun s t => (expSU X : Matrix (Fin N) (Fin N) ℂ) s t

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal Topology
open Filter
variable {E Y P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The inverse of a smooth family of invertible operators is smooth.** -/
theorem contDiffOn_inverse [CompleteSpace E] {A : P → E →L[ℝ] E} {s : Set P} {n : WithTop ℕ∞}
    (hA : ContDiffOn ℝ n A s) (hinv : ∀ y ∈ s, (A y).IsInvertible) :
    ContDiffOn ℝ n (fun y => (A y).inverse) s := fun y hy =>
  ((hinv y hy).contDiffAt_map_inverse).comp_contDiffWithinAt y (hA y hy)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- A function of `ℝ^k` which does not depend on the coordinate `i₀`, and is `C^k` at `0`, has the
mixed derivative `∂_1 ⋯ ∂_k = 0`. -/
theorem iteratedFDeriv_units_eq_zero {k : ℕ} (T : (Fin k → ℝ) → ℝ) (i₀ : Fin k)
    (hT : ∀ t, T (Function.update t i₀ 0) = T t) (hs : ContDiffAt ℝ k T 0) :
    iteratedFDeriv ℝ k T 0 (fun i => Pi.single i 1) = 0 := by
  classical
  let π : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = i₀ then 0 else ContinuousLinearMap.proj i
  have hπ : ∀ t, π t = Function.update t i₀ 0 := by
    intro t
    funext i
    by_cases h : i = i₀
    · subst h; simp [π]
    · simp [π, h]
  have hTπ : T ∘ π = T := funext fun t => by rw [Function.comp, hπ, hT]
  have h0 : π 0 = 0 := map_zero π
  have hs' : ContDiffAt ℝ k T (π 0) := by rwa [h0]
  have e := iteratedFDeriv_comp_clm_right_of_contDiffAt π hs' (x := 0) (i := k) le_rfl
  rw [hTπ, h0] at e
  rw [e]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply ContinuousMultilinearMap.map_coord_zero _ i₀
  rw [hπ]
  funext i
  by_cases h : i = i₀
  · subst h; simp
  · simp [h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval
variable {N : ℕ} {L : ℕ+}

/-- `atLink e` as a continuous linear map. -/
def alink (N : ℕ) (L : ℕ+) (e : Link (Torus L)) : Lie N →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e

theorem alink_apply (e : Link (Torus L)) (X : Lie N) : alink N L e X = atLink e X := rfl

/-- `φ ↦ Σ_a φ(atLink e X_a) X_a`. -/
def Lam (N : ℕ) (L : ℕ+) (e : Link (Torus L)) : (Field (Torus L) (Lie N) →L[ℝ] ℝ) →L[ℝ] Lie N :=
  ∑ a, (ContinuousLinearMap.apply ℝ ℝ (atLink e (lieBasis N a))).smulRight (lieBasis N a)

theorem Lam_apply (e : Link (Torus L)) (φ : Field (Torus L) (Lie N) →L[ℝ] ℝ) :
    Lam N L e φ = ∑ a, φ (atLink e (lieBasis N a)) • lieBasis N a := by
  simp [Lam]

/-- The norm of `Lam e` (a constant; the operator norm of `Lam e` is not used since the type
`(W →L ℝ) →L Lie N` has no `Norm` instance for the concrete `W`). -/
def kLam (N : ℕ) (L : ℕ+) (e : Link (Torus L)) : ℝ := ∑ a, ‖atLink e (lieBasis N a)‖

theorem norm_Lam_le (e : Link (Torus L)) (φ : Field (Torus L) (Lie N) →L[ℝ] ℝ) :
    ‖Lam N L e φ‖ ≤ kLam N L e * ‖φ‖ := by
  rw [Lam_apply, kLam, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, (lieBasis N).orthonormal.1 a, mul_one]
  calc ‖φ (atLink e (lieBasis N a))‖ ≤ ‖φ‖ * ‖atLink e (lieBasis N a)‖ := φ.le_opNorm _
    _ = ‖atLink e (lieBasis N a)‖ * ‖φ‖ := mul_comm _ _

theorem coordGrad_eq_Lam {g : Field (Torus L) (Lie N) → ℝ} {P : Field (Torus L) (Lie N)}
    (hd : DifferentiableAt ℝ g P) (e : Link (Torus L)) :
    coordGrad g P e = Lam N L e (fderiv ℝ g P) := by
  rw [Lam_apply]
  conv_lhs => rw [← (lieBasis N).sum_repr' (coordGrad g P e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [real_inner_comm, inner_coordGrad]
  have hA : HasFDerivAt (fun X : Lie N => P + atLink e X) (alink N L e) 0 := by
    have := (alink N L e).hasFDerivAt (x := (0 : Lie N))
    exact this.const_add P
  have hP : P + atLink e (0 : Lie N) = P := by simp [atLink]
  have hg : HasFDerivAt g (fderiv ℝ g P) (P + atLink e (0 : Lie N)) := by
    rw [hP]; exact hd.hasFDerivAt
  have h2 : fderiv ℝ (fun X : Lie N => g (P + atLink e X)) 0 = (fderiv ℝ g P).comp (alink N L e) :=
    (hg.comp (0 : Lie N) hA).fderiv
  rw [h2]
  rfl

theorem inner_coordGrad' {g : Field (Torus L) (Lie N) → ℝ} {P : Field (Torus L) (Lie N)}
    (hd : DifferentiableAt ℝ g P) (e : Link (Torus L)) (η : Lie N) :
    inner ℝ η (coordGrad g P e) = fderiv ℝ g P (atLink e η) := by
  rw [real_inner_comm, inner_coordGrad]
  have hA : HasFDerivAt (fun X : Lie N => P + atLink e X) (alink N L e) 0 := by
    have := (alink N L e).hasFDerivAt (x := (0 : Lie N))
    exact this.const_add P
  have hP : P + atLink e (0 : Lie N) = P := by simp [atLink]
  have hg : HasFDerivAt g (fderiv ℝ g P) (P + atLink e (0 : Lie N)) := by
    rw [hP]; exact hd.hasFDerivAt
  have h2 : fderiv ℝ (fun X : Lie N => g (P + atLink e X)) 0 = (fderiv ℝ g P).comp (alink N L e) :=
    (hg.comp (0 : Lie N) hA).fderiv
  rw [h2]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval
variable {N : ℕ} {L : ℕ+}
variable {ι : Type} [Fintype ι]

/-- `∫_0^1 E[∂_e g (X_θ)] dθ`, the interpolated gradient of `g`. -/
def Gh (μ : Measure (EuclideanSpace ℝ ι)) (g : Field (Torus L) (Lie N) → ℝ)
    (J : Field (Torus L) (Lie N)) (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N))
    (e : Link (Torus L)) (A : Field (Torus L) (Lie N)) : Lie N :=
  ∫ θ in (0 : ℝ)..1, ∫ x, coordGrad g (XX A J T θ x) e ∂μ

theorem inner_Gh (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    {g : Field (Torus L) (Lie N) → ℝ} {C : ℝ} {q : ℕ} (hh : ContDiff ℝ 2 g)
    (h1 : PB (fderiv ℝ g) C q) (J : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L))
    (A : Field (Torus L) (Lie N)) (η : Lie N) :
    inner ℝ η (Gh μ g J T e A) = YMFlow.Lib.Taylor.Phi_Interpolation μ g J T A (atLink e η) := by
  have hd : ∀ y, DifferentiableAt ℝ g y := fun y => (hh.differentiable (by norm_num)) y
  have hcd : Continuous (fderiv ℝ g) := hh.continuous_fderiv (by norm_num)
  have hΨ : (fun y => coordGrad g y e) = fun y => Lam N L e (fderiv ℝ g y) :=
    funext fun y => coordGrad_eq_Lam (hd y) e
  have hΨc : Continuous (fun y => coordGrad g y e) := by
    rw [hΨ]; exact (Lam N L e).continuous.comp hcd
  have hk : 0 ≤ kLam N L e := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hΨb : PB (fun y => coordGrad g y e) (kLam N L e * C) q := fun y => by
    show ‖coordGrad g y e‖ ≤ _
    rw [show coordGrad g y e = Lam N L e (fderiv ℝ g y) from congrFun hΨ y]
    calc ‖Lam N L e (fderiv ℝ g y)‖ ≤ kLam N L e * ‖fderiv ℝ g y‖ := norm_Lam_le e _
      _ ≤ kLam N L e * (C * (1 + ‖y‖) ^ q) := by gcongr; exact h1 y
      _ = kLam N L e * C * (1 + ‖y‖) ^ q := by ring
  have hc : ContinuousOn (fun θ : ℝ => ∫ x, coordGrad g (XX A J T θ x) e ∂μ) (Icc 0 1) :=
    continuousOn_gint μ (Ψ := fun y => coordGrad g y e) hΨc hΨb A J T
  unfold Gh YMFlow.Lib.Taylor.Phi_Interpolation
  have hcomm := (innerSL ℝ η).intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le zero_le_one] at hθ
  have hI := integrable_PB μ (Ψ := fun y => coordGrad g y e) hΨc hΨb A J T hθ.1 hθ.2
  rw [← integral_inner hI η]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact inner_coordGrad' (hd _) e η

theorem hasFDerivAt_Gh [FiniteDimensional ℝ (Field (Torus L) (Lie N))]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    {g : Field (Torus L) (Lie N) → ℝ} {C : ℝ} {q : ℕ} (hh : ContDiff ℝ 2 g)
    (h1 : PB (fderiv ℝ g) C q) (h2 : PB2 g C q) (J : Field (Torus L) (Lie N))
    (T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)) (e : Link (Torus L))
    (A0 : Field (Torus L) (Lie N)) :
    ∃ D : Field (Torus L) (Lie N) →L[ℝ] Lie N, HasFDerivAt (Gh μ g J T e) D A0 ∧
      ∀ u a, inner ℝ (lieBasis N a) (D u) = D2int μ g J T A0 u (atLink e (lieBasis N a)) := by
  choose Dp hDp hDpu using fun a : LieIdx N =>
    hasFDerivAt_Phi μ hh h1 h2 J T A0 (atLink e (lieBasis N a))
  refine ⟨∑ a, (Dp a).smulRight (lieBasis N a), ?_, fun u a => ?_⟩
  · have hfun : Gh μ g J T e = fun A' => ∑ a, YMFlow.Lib.Taylor.Phi_Interpolation μ g J T A' (atLink e (lieBasis N a)) •
        lieBasis N a := by
      funext A'
      conv_lhs => rw [← (lieBasis N).sum_repr' (Gh μ g J T e A')]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_Gh μ hh h1]
    rw [hfun]
    exact HasFDerivAt.fun_sum fun a _ => (hDp a).smul_const (lieBasis N a)
  · simp only [sum_apply, ContinuousLinearMap.smulRight_apply, inner_sum,
      inner_smul_right, OrthonormalBasis.inner_eq_ite]
    simp [hDpu]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- `β(s)_e = log(exp(s_jA_j(e))⋯exp(s_1A_1(e)))`, `e ∈ Y`. -/
def betaS (Y : Finset (Link R)) {l : ℕ} (As : Fin l → Field R (Lie N)) (s : Fin l → ℝ) : Y → Lie N :=
  fun e => YMFlow.Lib.SUChart.lg N (YMFlow.Lib.SUChart.PM (fun i => As i e.1) s)

omit [CommRing R] [DecidableEq R] in
theorem contDiffAt_betaS (Y : Finset (Link R)) {l : ℕ} (As : Fin l → Field R (Lie N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (betaS Y As) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.lg N)
      (YMFlow.Lib.SUChart.PM (fun i => As i e.1) (0 : Fin l → ℝ)) := by
    rw [YMFlow.Lib.SUChart.PM_zero]; exact YMFlow.Lib.SUChart.contDiffAt_lg
  exact h1.comp (0 : Fin l → ℝ) (contDiff_PM_param _).contDiffAt

omit [CommRing R] [DecidableEq R] in
theorem betaS_zero (Y : Finset (Link R)) {l : ℕ} (As : Fin l → Field R (Lie N)) :
    betaS Y As 0 = 0 := by
  funext e
  show YMFlow.Lib.SUChart.lg N (YMFlow.Lib.SUChart.PM (fun i => As i e.1) 0) = 0
  rw [YMFlow.Lib.SUChart.PM_zero, YMFlow.Lib.SUChart.lg_one]

omit [CommRing R] [DecidableEq R] in
theorem eventually_expSU_betaS (Y : Finset (Link R)) {l : ℕ} (As : Fin l → Field R (Lie N)) :
    ∀ᶠ s in nhds (0 : Fin l → ℝ), ∀ e : Y, expSU (betaS Y As s e) = YMFlow.Lib.SUChart.Psu (fun i => As i e.1) s := by
  refine Filter.eventually_all.2 fun e => ?_
  have hc : Filter.Tendsto (fun s : Fin l → ℝ => YMFlow.Lib.SUChart.PM (fun i => As i e.1) s) (nhds 0) (nhds 1) := by
    have := (contDiff_PM_param (n := 0) (fun i => As i e.1)).continuous.tendsto (0 : Fin l → ℝ)
    rwa [YMFlow.Lib.SUChart.PM_zero] at this
  filter_upwards [hc.eventually YMFlow.Lib.SUChart.eventually_expSU_lg] with s hs
  have hmem : YMFlow.Lib.SUChart.PM (fun i => As i e.1) s ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
    rw [← YMFlow.Lib.SUChart.coe_Psu]; exact (YMFlow.Lib.SUChart.Psu _ s).2
  apply Subtype.ext
  have := congrArg Subtype.val (hs hmem)
  rw [YMFlow.Lib.SUChart.coe_Psu] at *
  simpa [betaS, YMFlow.Lib.SUChart.coe_Psu] using this

omit [CommRing R] in
theorem eventually_eq_chart {Y : Finset (Link R)} {G : Field R (SU N) → ℝ}
    (hdep : DependsOn G (Y : Set (Link R))) {l : ℕ} (As : Fin l → Field R (Lie N))
    (U : Field R (SU N)) :
    ∀ᶠ s in nhds (0 : Fin l → ℝ), G (expSeq As s U) = chart G Y U (betaS Y As s) := by
  filter_upwards [eventually_expSU_betaS Y As] with s hs
  apply hdep
  intro e he
  have he' : e ∈ Y := he
  rw [YMFlow.Lib.SUChart.expSeq_apply]
  show _ = (expMul (extendZero Y (betaS Y As s)) U) e
  simp only [expMul, extendZero, dif_pos he']
  rw [hs ⟨e, he'⟩]

omit [CommRing R] in
theorem contDiffAt_expSeq {Y : Finset (Link R)} {G : Field R (SU N) → ℝ}
    (hdep : DependsOn G (Y : Set (Link R))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y) {l : ℕ}
    (As : Fin l → Field R (Lie N)) (U : Field R (SU N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => G (expSeq As s U)) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart G Y U) (betaS Y As 0) := by
    rw [betaS_zero]; exact hCk U
  exact (h1.comp (0 : Fin l → ℝ) (contDiffAt_betaS Y As)).congr_of_eventuallyEq
    (eventually_eq_chart hdep As U)

omit [CommRing R] in
theorem mixedDeriv_eq_comp {Y : Finset (Link R)} {G : Field R (SU N) → ℝ}
    (hdep : DependsOn G (Y : Set (Link R))) {l : ℕ} (As : Fin l → Field R (Lie N))
    (U : Field R (SU N)) :
    mixedDeriv G As U =
      iteratedFDeriv ℝ l (chart G Y U ∘ betaS Y As) 0 (fun i => Pi.single i 1) := by
  have h : (fun s => G (expSeq As s U)) =ᶠ[nhds (0 : Fin l → ℝ)] (chart G Y U ∘ betaS Y As) :=
    eventually_eq_chart hdep As U
  unfold mixedDeriv
  rw [(h.iteratedFDeriv ℝ l).eq_of_nhds]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory
open scoped ENNReal
open YMFlow

theorem card_link_SmoothEnergy (L : ℕ+) : (Fintype.card (Link (Torus L)) : ℝ) = 4 * ((L : ℕ) : ℝ) ^ 4 := by
  simp [Link, Pt, Fintype.card_prod, ZMod.card]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval
variable {N : ℕ} {ε : ℝ} {L : ℕ+}

theorem tree_add_atLink {b : ℕ} {A : Field (Torus L) (Lie N)} (hA : ∀ e, inTreeT b e → A e = 0)
    {e : Link (Torus L)} (he : ¬ inTreeT b e) (X : Lie N) :
    ∀ e'', inTreeT b e'' → (A + atLink e X) e'' = 0 := fun e'' h'' => by
  have hne : e'' ≠ e := fun h => he (h ▸ h'')
  simp [atLink, hne, hA e'' h'']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- `β̂(t)_e = log(exp(t_{e,l} X_l)⋯exp(t_{e,1} X_1))`. -/
def betaHat (Y : Finset (Link ℤ)) {l : ℕ} (Xs : Fin l → Lie N) (t : Y → (Fin l → ℝ)) : Y → Lie N :=
  fun e => YMFlow.Lib.SUChart.lg N (YMFlow.Lib.SUChart.PM Xs (t e))

/-- `ĝ(t) = G(exp(β̂(t)) V)`. -/
def ghat (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (V : Field ℤ (SU N)) {l : ℕ}
    (Xs : Fin l → Lie N) (t : Y → (Fin l → ℝ)) : ℝ :=
  chart G Y V (betaHat Y Xs t)

theorem contDiffAt_betaHat (Y : Finset (Link ℤ)) {l : ℕ} (Xs : Fin l → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (betaHat Y Xs) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.lg N)
      (YMFlow.Lib.SUChart.PM Xs ((0 : Y → (Fin l → ℝ)) e)) := by
    have : YMFlow.Lib.SUChart.PM Xs ((0 : Y → (Fin l → ℝ)) e) = 1 := YMFlow.Lib.SUChart.PM_zero Xs
    rw [this]; exact YMFlow.Lib.SUChart.contDiffAt_lg
  exact ContDiffAt.comp (g := fun t : Fin l → ℝ => YMFlow.Lib.SUChart.lg N (YMFlow.Lib.SUChart.PM Xs t))
    (f := fun t : Y → (Fin l → ℝ) => t e) (0 : Y → (Fin l → ℝ))
    (h1.comp (0 : Fin l → ℝ) (contDiff_PM_param Xs).contDiffAt)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Fin l → ℝ) e).contDiff.contDiffAt

theorem betaHat_zero (Y : Finset (Link ℤ)) {l : ℕ} (Xs : Fin l → Lie N) : betaHat Y Xs 0 = 0 := by
  funext e
  show YMFlow.Lib.SUChart.lg N (YMFlow.Lib.SUChart.PM Xs 0) = 0
  rw [YMFlow.Lib.SUChart.PM_zero, YMFlow.Lib.SUChart.lg_one]

theorem contDiffAt_ghat {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y) (V : Field ℤ (SU N)) {l : ℕ} (Xs : Fin l → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ghat G Y V Xs) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart G Y V) (betaHat Y Xs 0) := by
    rw [betaHat_zero]; exact hCk V
  exact h1.comp (0 : Y → (Fin l → ℝ)) (contDiffAt_betaHat Y Xs)

theorem eventually_ghat {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn G (Y : Set (Link ℤ))) (V : Field ℤ (SU N)) {l : ℕ} (Xs : Fin l → Lie N)
    (κ : (Fin l → ℝ) →L[ℝ] (Y → (Fin l → ℝ))) (Wf : (Fin l → ℝ) → Field ℤ (SU N))
    (hW : ∀ s (e : Link ℤ) (he : e ∈ Y), Wf s e = YMFlow.Lib.SUChart.Psu Xs (κ s ⟨e, he⟩) * V e) :
    ∀ᶠ s in nhds (0 : Fin l → ℝ), G (Wf s) = ghat G Y V Xs (κ s) := by
  have hall : ∀ᶠ s in nhds (0 : Fin l → ℝ), ∀ e : Y,
      expSU (YMFlow.Lib.SUChart.lg N (YMFlow.Lib.SUChart.PM Xs (κ s e))) = YMFlow.Lib.SUChart.Psu Xs (κ s e) := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Filter.Tendsto (fun s : Fin l → ℝ => YMFlow.Lib.SUChart.PM Xs (κ s e)) (nhds 0) (nhds 1) := by
      have := ((contDiff_PM_param (n := 0) Xs).continuous.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Fin l → ℝ) e).continuous.comp
          κ.continuous)).tendsto (0 : Fin l → ℝ)
      simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at this
      convert this using 2
      · rfl
      · simp [YMFlow.Lib.SUChart.PM_zero]
    filter_upwards [hc.eventually YMFlow.Lib.SUChart.eventually_expSU_lg] with s hs
    have hmem : YMFlow.Lib.SUChart.PM Xs (κ s e) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
      rw [← YMFlow.Lib.SUChart.coe_Psu]; exact (YMFlow.Lib.SUChart.Psu _ _).2
    apply Subtype.ext
    have := congrArg Subtype.val (hs hmem)
    simpa [YMFlow.Lib.SUChart.coe_Psu] using this
  filter_upwards [hall] with s hs
  apply hdep
  intro e he
  have he' : e ∈ Y := he
  rw [hW s e he']
  show _ = (expMul (extendZero Y (betaHat Y Xs (κ s))) V) e
  simp only [expMul, extendZero, dif_pos he', betaHat]
  rw [hs ⟨e, he'⟩]

end YMFlow.Lib.Taylor
