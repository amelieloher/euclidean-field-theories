module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Gaussian.Gaussian06

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Vertices.Torus`
- `YMFlow.M2.Proofs.ThirdGauge.GaussF`
- `YMFlow.M2.Proofs.PertConv.Props`
- `YMFlow.M2.Proofs.LaplaceAsymp.GaussId`
- `YMFlow.M2.Proofs.GaugeDiff.Term`
- `YMFlow.M2.Proofs.GaugeDiff.Cover`
- `YMFlow.M2.Proofs.Localisation.Gauss`
- `YMFlow.M2.Proofs.PertConv.Comp`
- `YMFlow.M2.Proofs.GaugeDiff.Curve`
- `YMFlow.M2.Proofs.GaugeDiff.Eval`
- `YMFlow.M2.Proofs.GaugeDiff.Obs`
- `YMFlow.M2.Proofs.ThirdStep.Dom`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}
variable {ε : ℝ}

theorem partDeg (K : Construction N ε) : M2.Vertices.PartDeg K := fun _ _ _ =>
  ⟨heatSeedDeg_heatSeed _ _ _ _, fun _ _ => heatSeedDeg_heatSeed _ _ _ _⟩

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

/-- The law of the coordinate `⟨t_a, Z_f⟩` is `N(0, Γ(f,a;f,a))`. -/
theorem map_coord (hZ : IsCentredGaussianField P Z Γ) (f : Link ℤ) (a : LieIdx N) :
    P.map (fun ω => inner ℝ (lieBasis N a) (Z ω f)) = gaussianReal 0 (Γ (f, a) (f, a)).toNNReal := by
  obtain ⟨hPSD, hmap⟩ := hZ.2 1 ![f]
  have hev := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1 × LieIdx N))) hPSD (i := ((0 : Fin 1), a))
  have hmeas := measurable_coordVec hZ.1 ![f]
  have := hev.map_eq
  rw [← hmap, Measure.map_map (by fun_prop) hmeas] at this
  rw [show (fun ω => inner ℝ (lieBasis N a) (Z ω f)) =
    (fun x : EuclideanSpace ℝ (Fin 1 × LieIdx N) => x ((0 : Fin 1), a)) ∘
      fun ω => coordVec (Z ω) ![f] from rfl, this]
  simp [covMatGen]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}

theorem evalFin_sub {l : ℕ} (F G : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) :
    (F - G).evalFin A = F.evalFin A - G.evalFin A := by
  unfold Form.evalFin
  rw [← Finset.sum_sub_distrib]
  rfl

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory Finset Matrix
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem jmapT_tree (K : Construction N ε) (Lc Lf : ℕ+) (Kk : Kern) {e : Link (Torus Lf)}
    (he : inTreeT K.b e) (f : Link (Torus Lc)) : jmapT K.params Lc Lf Kk e f = 0 := by
  have he' : inTreeT K.params.b e := he
  unfold jmapT gammaT
  exact sum_eq_zero fun e' _ => by rw [dif_neg fun h => h.1 he', zero_mul]

theorem torusJB_tree (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+} (Lf : ℕ+)
    (B : Field (Torus Lc) (Lie N)) {e : Link (Torus Lf)} (he : inTreeT K.b e) :
    torusJB K W0 Lf B e = 0 := by
  unfold torusJB
  exact sum_eq_zero fun f _ => by rw [jmapT_tree K Lc Lf _ he, zero_smul]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

/-- The Taylor polynomial has the `n`-jet of `g` at `0`. -/
theorem jet_taylorPoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {n : ℕ} (hg : ContDiffAt ℝ n g 0) {k : ℕ} (hk : k ≤ n) :
    iteratedFDeriv ℝ k (taylorPoly g n) 0 = iteratedFDeriv ℝ k g 0 := by
  unfold taylorPoly
  rw [iteratedFDeriv_fun_sum_apply fun l _ => ((contDiff_diag _).const_smul _).contDiffAt]
  rw [Finset.sum_eq_single k]
  · rw [iteratedFDeriv_const_smul_apply' (contDiff_diag _).contDiffAt]
    ext v
    rw [smul_apply, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
    have hs : ∀ σ : Equiv.Perm (Fin k), iteratedFDeriv ℝ k g 0 (fun i => v (σ i)) =
        iteratedFDeriv ℝ k g 0 v := fun σ =>
      YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm k g 0 (hg.of_le (by exact_mod_cast hk)) σ v
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul]
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp
  · intro l _ hl
    rw [iteratedFDeriv_const_smul_apply' (contDiff_diag _).contDiffAt,
      iteratedFDeriv_diag_of_ne _ (Ne.symm hl), smul_zero]
  · intro hk'
    exact absurd (Finset.mem_range.2 (by omega)) hk'

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem derivForm_symm {G : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart G Y 1) 0) {l : ℕ} (σ : Equiv.Perm (Fin l))
    (es : Fin l → Link ℤ) (X : Fin l → Lie N) :
    derivForm G Y l (es ∘ σ) (X ∘ σ) = derivForm G Y l es X := by
  by_cases h : ∀ i, es i ∈ Y
  · have h' : ∀ i, (es ∘ σ) i ∈ Y := fun i => h (σ i)
    simp only [derivForm, dif_pos h, dif_pos h', ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm l (chart G Y 1) 0 (hG.of_le (WithTop.coe_le_coe.2 le_top)) σ
      (fun i => ContinuousLinearMap.single ℝ (fun _ : Y => Lie N) ⟨es i, h i⟩ (X i))
  · have h' : ¬ ∀ i, es (σ i) ∈ Y := fun h2 => h fun i => by simpa using h2 (σ.symm i)
    simp only [derivForm, Function.comp_apply, dif_neg h, dif_neg h']
    rfl

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem mem_box {e f : Link ℤ} {d : ℕ} (h : ldist e f ≤ d) : f ∈ box e d := by
  simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
  intro k
  have := (YMFlow.Lib.LatticeSym.pdist_le_iff e.1 f.1 d).1 h k
  omega

theorem κN_pos (N : ℕ) : 0 < YMFlow.Lib.Misc.nn N := by unfold YMFlow.Lib.Misc.nn; positivity

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem term_dep (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) :
    DependsOn (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2 : Set (Link ℤ)) := by
  intro U U' h
  apply W.dep t.2
  intro e he
  exact h (YMFlow.Lib.Misc.tl t.1 e) (Finset.mem_coe.2 ((YMFlow.Lib.Misc.mem_shiftLinks t.1 t.2 e).2 he))

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem tsum_pi_prod_real {β : Type} (l : ℕ) : ∀ (f : Fin l → β → ℝ),
    (∀ s, Summable fun g => ‖f s g‖) →
      (Summable fun gs : Fin l → β => ‖∏ s, f s (gs s)‖) ∧
        ∑' gs : Fin l → β, ∏ s, f s (gs s) = ∏ s, ∑' g, f s g := by
  induction l with
  | zero =>
    intro f _
    haveI : Finite (Fin 0 → β) := Finite.of_subsingleton
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → β) fun gs h => absurd (Subsingleton.elim gs _) h]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
  | succ l ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun s => f s.succ) (fun s => hf s.succ)
    let e := Fin.consEquiv fun _ : Fin (l + 1) => β
    have hfun : ∀ z : β × (Fin l → β), ∏ s, f s (e z s) = f 0 z.1 * ∏ s, f s.succ (z.2 s) := by
      intro z
      rw [Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    have hs : Summable fun z : β × (Fin l → β) => ‖f 0 z.1 * ∏ s, f s.succ (z.2 s)‖ :=
      YMFlow.Lib.Series.summable_mul_prod l (f 0) (fun s => f s.succ) (hf 0) h1
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      exact hs.congr fun z => by simp only [Function.comp_apply, hfun]
    · rw [← e.tsum_eq, Fin.prod_univ_succ, ← h2, YMFlow.Lib.Series.tsum_mul_prod l (f 0) (fun s => f s.succ) (hf 0) h1]
      exact tsum_congr fun z => hfun z

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem gV_mat (u a v : Lie N) (z : ℝ) : ((YMFlow.Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ) =
    exp (z • u.mat) * exp (z • a.mat) * exp (z • (-v).mat) := by
  rw [YMFlow.Lib.Taylor.gV, ← YMFlow.Lib.SUChart.expSU_neg, ← smul_neg]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_gV_mat (u a v : Lie N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun z : ℝ => ((YMFlow.Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
  simp only [gV_mat]
  have h : ∀ X : Matrix (Fin N) (Fin N) ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ => exp (z • X)) := fun X => YMFlow.Lib.SUChart.contDiff_exp_mat_Lowest.comp (contDiff_id.smul contDiff_const)
  exact ((h _).mul (h _)).mul (h _)

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_gV_mat (u a v : Lie N) :
    HasDerivAt (fun z : ℝ => ((YMFlow.Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ))
      (u.mat + a.mat - v.mat) 0 := by
  simp only [gV_mat]
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) u.mat (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a.mat (0 : ℝ)
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-v).mat (0 : ℝ)
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  have : (-v).mat = -v.mat := rfl
  simp [sub_eq_add_neg, this]

/-- `|exp(zu) exp(za) exp(zv)⁻¹| < c₁` for small `z`. -/
theorem eventually_absSU_lt {c₁ : ℝ} (h : SUUsed N c₁) (u a v : Lie N) :
    ∀ᶠ z in 𝓝 (0 : ℝ), absSU (YMFlow.Lib.Taylor.gV u a v z) < c₁ := by
  obtain ⟨hc, hmul, hinv, hexp⟩ := h
  set K := ‖u‖ + ‖a‖ + ‖v‖
  have hb : ∀ z : ℝ, absSU (YMFlow.Lib.Taylor.gV u a v z) ≤ |z| * K := by
    intro z
    have h1 := hmul (expSU (z • u) * expSU (z • a)) (expSU (z • v))⁻¹
    have h2 := hmul (expSU (z • u)) (expSU (z • a))
    rw [hinv] at h1
    have h3 := hexp (z • u)
    have h4 := hexp (z • a)
    have h5 := hexp (z • v)
    rw [norm_smul, Real.norm_eq_abs] at h3 h4 h5
    unfold YMFlow.Lib.Taylor.gV
    nlinarith
  have hT : Tendsto (fun z : ℝ => |z| * K) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun z : ℝ => |z| * K) (𝓝 0) (𝓝 (|(0 : ℝ)| * K)) :=
      (continuous_abs.tendsto 0).mul_const K
    rwa [abs_zero, zero_mul] at h
  filter_upwards [hT.eventually (gt_mem_nhds hc.1)] with z hz
  exact (hb z).trans_lt hz

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

theorem gaugeLie_eq_zero_of_not_mem {A : Link ℤ →₀ Lie N} {φ : Pt ℤ →₀ Lie N} {e : Link ℤ}
    (he : e ∉ gaugeSupp A φ) (z : ℝ) : gaugeLie (z • ⇑A) (z • ⇑φ) e = 0 := by
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_not_mem_gaugeSupp he
  rw [YMFlow.Lib.Taylor.gaugeLie_smul_apply, h1, h2, h3]
  simp [YMFlow.Lib.Taylor.gV, YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.SUChart.logSU_one]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- **The curve.** For `u, a, v ∈ 𝔰𝔲(N)`, `β(z) = log(exp(zu) exp(za) exp(zv)⁻¹)` is `C^∞` at `0`, has
derivative `u + a - v` there, and `exp β(z)` is the product for small `z`. -/
theorem curve_facts {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) (u a v : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => logSU (YMFlow.Lib.Taylor.gV u a v z)) 0 ∧
    HasDerivAt (fun z => logSU (YMFlow.Lib.Taylor.gV u a v z)) (u + a - v) 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℝ), expSU (logSU (YMFlow.Lib.Taylor.gV u a v z)) = YMFlow.Lib.Taylor.gV u a v z := by
  have hev := eventually_absSU_lt h u a v
  obtain ⟨hc, -, -, -⟩ := h
  obtain ⟨logMat, hL1, -, hL3⟩ := hc.2.2.2.2
  obtain ⟨π, hπ⟩ := YMFlow.Lib.Misc.exists_proj_Lowest N
  have h1abs : absSU (1 : SU N) < c₁ := by
    have : absSU (1 : SU N) = 0 := by
      unfold absSU rho
      have : (N : ℝ) ≠ 0 := by positivity
      simp [this]
    rw [this]
    exact hc.1
  have hL1' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat 1 := by
    have := (hL3 1 h1abs).2.2
    simpa using this
  have heq : (fun z => π (logMat ((YMFlow.Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ))) =ᶠ[𝓝 0]
      fun z => logSU (YMFlow.Lib.Taylor.gV u a v z) := by
    filter_upwards [hev] with z hz
    rw [(hL3 _ hz).2.1]
    exact hπ _
  have hg0 : ((YMFlow.Lib.Taylor.gV u a v 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [YMFlow.Lib.Taylor.gV_zero]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
    refine π.contDiff.contDiffAt.comp (0 : ℝ) (ContDiffAt.comp (0 : ℝ) ?_
      (contDiff_gV_mat u a v).contDiffAt)
    rw [hg0]
    exact hL1'
  · refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
    have hΛ : HasFDerivAt logMat (fderiv ℝ logMat 1)
        ((YMFlow.Lib.Taylor.gV u a v 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
      rw [hg0]
      exact (hL1'.differentiableAt (by simp)).hasFDerivAt
    have h2 := hΛ.comp_hasDerivAt (0 : ℝ) (hasDerivAt_gV_mat u a v)
    have h3 := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    refine h3.congr_deriv ?_
    rw [YMFlow.Lib.Taylor.fderiv_log_one hL1' hL1]
    exact hπ (u + a - v)
  · filter_upwards [hev] with z hz
    exact (hc.2.2.1 _ hz).2.1

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

/-- The facts about the curve `z ↦ (zA)^{zφ}` at one link. -/
theorem gaugeCurve_facts {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) (A : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) (e : Link ℤ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ => gaugeLie (z • ⇑A) (z • ⇑φ) e) 0 ∧
    HasDerivAt (fun z : ℝ => gaugeLie (z • ⇑A) (z • ⇑φ) e) (A e - grad (⇑φ) e) 0 ∧
    gaugeLie ((0 : ℝ) • ⇑A) ((0 : ℝ) • ⇑φ) e = 0 := by
  obtain ⟨h1, h2, -⟩ := curve_facts h hN (φ e.1) (A e) (φ e.tgt)
  refine ⟨h1, h2.congr_deriv ?_, ?_⟩
  · simp only [grad]
    abel
  · rw [YMFlow.Lib.Taylor.gaugeLie_smul_apply]
    exact YMFlow.Lib.Taylor.logSU_gV_zero _ _ _

/-- **The identity (08:38)**: `G((A - ∇φ)^n) = G(A^n)` for `G = F_n - F'_n`. -/
theorem obs_identity {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) {n : ℕ} (hn : 1 ≤ n)
    {F F' : (l : ℕ) → Form N l} (hF : GaugeInvUpTo n F) (hF' : GaugeInvUpTo n F')
    (heq : ∀ l, 1 ≤ l → l < n → F l = F' l) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) :
    (F n - F' n).evalOn (gaugeSupp A φ) (fun e => A e - grad (⇑φ) e) =
      (F n - F' n).evalOn (gaugeSupp A φ) ⇑A := by
  set S := gaugeSupp A φ
  set β : ℝ → Field ℤ (Lie N) := fun z => gaugeLie (z • ⇑A) (z • ⇑φ)
  have hβ := gaugeCurve_facts h hN A φ
  have hβc : ∀ e, ContDiffAt ℝ n (fun z => β z e) 0 := fun e => (hβ e).1.of_le (WithTop.coe_le_coe.2 le_top)
  have hAc : ∀ e, ContDiffAt ℝ n (fun z : ℝ => (z • ⇑A) e) 0 := fun e =>
    (contDiff_id.smul contDiff_const).contDiffAt
  set f : ((l : ℕ) → Form N l) → ℝ → ℝ := fun H z => ∑ l ∈ Finset.Icc 1 n,
    (l.factorial : ℝ)⁻¹ * ((H l).evalOn S (β z) - (H l).evalOn S (z • ⇑A)) with hfdef
  have hfc : ∀ H, ContDiffAt ℝ n (f H) 0 := fun H => by
    refine ContDiffAt.sum fun l _ => contDiffAt_const.mul (ContDiffAt.sub ?_ ?_)
    · exact contDiffAt_evalOn _ S _ fun e _ => hβc e
    · exact contDiffAt_evalOn _ S _ fun e _ => hAc e
  have hz : ∀ H, GaugeInvUpTo n H → iteratedDeriv n (f H) 0 = 0 := fun H hH => by
    have h1 := hH.2.2 A φ n le_rfl
    unfold taylorCoeff at h1
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    exact (div_eq_zero_iff.1 h1).resolve_right hfac
  set G := F n - F' n
  have hdiff : f F - f F' = fun z => (n.factorial : ℝ)⁻¹ *
      (G.evalOn S (β z) - G.evalOn S (z • ⇑A)) := by
    funext z
    simp only [Pi.sub_apply, hfdef, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single n]
    · rw [evalOn_sub, evalOn_sub]
      ring
    · intro l hl hln
      rw [Finset.mem_Icc] at hl
      rw [heq l hl.1 (lt_of_le_of_ne hl.2 hln)]
      ring
    · intro hn'
      exact absurd (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) hn'
  have h0 : iteratedDeriv n (f F - f F') 0 = 0 := by
    rw [iteratedDeriv_sub (hfc F) (hfc F'), hz F hF, hz F' hF', sub_zero]
  rw [hdiff, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (contDiffAt_evalOn _ S _ fun e _ => hβc e)
      (contDiffAt_evalOn _ S _ fun e _ => hAc e)] at h0
  rw [iteratedDeriv_evalOn hn G S β _ hβc (fun e => (hβ e).2.1) (fun e => (hβ e).2.2),
    iteratedDeriv_evalOn hn G S (fun z => z • ⇑A) (⇑A) hAc
      (fun e => by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (A e)) (fun e => by simp)] at h0
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h2 := (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hfac)
  rw [← mul_sub] at h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hfac)

/-- **PartObs** (08:36-40). -/
theorem partObs {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) : _root_.YMFlow.M2.GaugeDiff.PartObs N := by
  classical
  intro n hn F F' hF hF' heq As i φ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set G := F (k + 1) - F' (k + 1)
  have hG : G.IsSymm := by
    intro σ es X
    have h1 := hF.2.1 (k + 1) hn le_rfl σ es X
    have h2 := hF'.2.1 (k + 1) hn le_rfl σ es X
    simp [G, h1, h2]
  set T : Finset (Link ℤ) := (Finset.univ.biUnion fun j => (As j).support) ∪ (gradFin φ).support
  have hT : ∀ j, (Function.update As i (gradFin φ) j).support ⊆ T := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact Finset.subset_union_right
    · rw [Function.update_of_ne hj]
      exact (Finset.subset_biUnion_of_mem (fun j => (As j).support) (Finset.mem_univ j)).trans
        Finset.subset_union_left
  rw [evalFin_eq_evalML G T _ hT]
  set M := evalML G T
  set w : T → Lie N := fun e => gradFin φ e
  set u : Fin (k + 1) → T → Lie N := fun j e => Function.update As i (gradFin φ) j e
  have hu : u i = w := by
    funext e
    simp [u, w]
  -- the diagonal of `M` is invariant under the translations by `w`
  have hinv : ∀ (x : T → Lie N) (t : ℝ), M (fun _ => x + t • w) = M (fun _ => x) := by
    intro x t
    set Ax := finOf T (extendZero T x)
    set ψ : Pt ℤ →₀ Lie N := (-t) • φ
    have hO := obs_identity h hN hn hF hF' heq Ax ψ
    have hAx : ∀ e, e ∉ T → Ax e = 0 := fun e he => by
      simp [Ax, finOf_apply, he]
    have hgw : ∀ e, grad (⇑ψ) e = (-t) • gradFin φ e := fun e => by
      simp only [grad, ψ, Finsupp.smul_apply, gradFin_apply, smul_sub]
    have hgT : ∀ e, e ∉ T → gradFin φ e = 0 := fun e he =>
      Finsupp.notMem_support_iff.1 fun h' => he (Finset.mem_union_right _ h')
    have hS : ∀ e, e ∉ gaugeSupp Ax ψ → Ax e - grad (⇑ψ) e = 0 := fun e he => by
      obtain ⟨h1, h2, h3⟩ := eq_zero_of_not_mem_gaugeSupp he
      simp [grad, h1, h2, h3]
    rw [evalOn_congr_set G _ hS (fun e he => by rw [hAx e he, hgw, hgT e he]; simp),
      evalOn_congr_set G (⇑Ax) (fun e he => (eq_zero_of_not_mem_gaugeSupp he).1) hAx,
      evalOn_eq_evalML, evalOn_eq_evalML] at hO
    convert hO using 2
    · funext _ e
      simp [Ax, finOf_apply, extendZero, hgw, w, sub_eq_add_neg]
    · funext _ e
      simp [Ax, finOf_apply, extendZero]
  have hM : ∀ (σ : Equiv.Perm (Fin (k + 1))) (v : Fin (k + 1) → T → Lie N), M (v ∘ σ) = M v :=
    fun σ v => evalML_perm hG T σ v
  rw [← hM (Equiv.swap i (Fin.last k)) u]
  refine multilinear_eq_zero_of_invariant M hM w hinv _ ?_
  simp [hu]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The derivative of order `u` at `0` of the series (e.invariant), as a sum over the coefficients. -/
theorem iteratedDeriv_invSeries {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) (n u : ℕ)
    (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (H : (l : ℕ) → Form N l) :
    iteratedDeriv u (invSeries n H A φ) 0 = ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => gaugeSupp A φ),
        (iteratedDeriv u (fun (z : ℝ) => H l es (fun i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i))) 0 -
          iteratedDeriv u (fun (z : ℝ) => H l es (fun i => (z • ⇑A) (es i))) 0) := by
  have hβ := gaugeCurve_facts h hN A φ
  have hv1 : ∀ (l : ℕ) (es : Fin l → Link ℤ),
      ContDiffAt ℝ u (fun (z : ℝ) i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i)) 0 := fun l es =>
    contDiffAt_pi.2 fun i => (hβ (es i)).1.of_le (WithTop.coe_le_coe.2 le_top)
  have hv2 : ∀ (l : ℕ) (es : Fin l → Link ℤ), ContDiffAt ℝ u (fun (z : ℝ) i => (z • ⇑A) (es i)) 0 :=
    fun l es => contDiffAt_pi.2 fun i => (contDiff_id.smul contDiff_const).contDiffAt
  have e : invSeries n H A φ = fun z => ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => gaugeSupp A φ),
        (H l es (fun i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i)) - H l es (fun i => (z • ⇑A) (es i))) := by
    funext z
    unfold invSeries Form.evalOn
    simp only [Finset.sum_sub_distrib]
  have hc1 : ∀ (l : ℕ) (es : Fin l → Link ℤ),
      ContDiffAt ℝ u (fun (z : ℝ) => H l es (fun i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i))) 0 :=
    fun l es => (H l es).contDiff.contDiffAt.comp 0 (hv1 l es)
  have hc2 : ∀ (l : ℕ) (es : Fin l → Link ℤ),
      ContDiffAt ℝ u (fun (z : ℝ) => H l es (fun i => (z • ⇑A) (es i))) 0 :=
    fun l es => (H l es).contDiff.contDiffAt.comp 0 (hv2 l es)
  rw [e, iteratedDeriv_fun_sum fun l _ => contDiffAt_const.mul
    (ContDiffAt.sum fun es _ => (hc1 l es).sub (hc2 l es))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum fun es _ => (hc1 l es).sub (hc2 l es)]
  congr 1
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [iteratedDeriv_fun_sub (hc1 l es) (hc2 l es)]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

/-- The value of `derivForm` on finitely supported fields is `D^l f(0)` on their restrictions to `X`. -/
theorem evalFin_derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {l : ℕ}
    (A : Fin l → (Link ℤ →₀ Lie N)) :
    (derivForm G X l).evalFin A = derivX G X 1 l (fun i (e : X) => A i e) := by
  classical
  set H : (Fin l → Link ℤ) → ℝ := fun es => derivForm G X l es (fun i => A i (es i)) with hH
  have hsum : (derivForm G X l).evalFin A = ∑ es ∈ Fintype.piFinset (fun i => (A i).support), H es :=
    rfl
  set I : Finset (Fin l → Link ℤ) := Fintype.piFinset (fun i => (A i).support ∩ X) with hI
  have h1 : ∑ es ∈ Fintype.piFinset (fun i => (A i).support), H es = ∑ es ∈ I, H es := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro es hes
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter] at hes ⊢
      exact fun i => (hes i).1
    · intro es hes hnot
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter, not_forall] at hes hnot
      obtain ⟨i, hi⟩ := hnot
      have hiX : es i ∉ X := fun hX => hi ⟨hes i, hX⟩
      have : ¬ ∀ j, es j ∈ X := fun hall => hiX (hall i)
      simp [hH, (YMFlow.Lib.Taylor.derivForm_of_not_mem G X _ es this)]
  have h2 : ∑ es ∈ Fintype.piFinset (fun _ : Fin l => X), H es = ∑ es ∈ I, H es := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro es hes
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter] at hes ⊢
      exact fun i => (hes i).2
    · intro es hes hnot
      simp only [hI, Fintype.mem_piFinset, Finset.mem_inter, not_forall] at hes hnot
      obtain ⟨i, hi⟩ := hnot
      have hiA : A i (es i) = 0 := by
        by_contra hne
        exact hi ⟨Finsupp.mem_support_iff.2 hne, hes i⟩
      simp only [hH]
      exact (derivForm G X l es).map_coord_zero i hiA
  have h4 : derivX G X 1 l (fun i (e : X) => A i e) = ∑ r : Fin l → X, H (fun i => (r i : Link ℤ)) := by
    have hv : (fun i (e : X) => A i e) = fun i => ∑ e : X, Pi.single e (A i e) := by
      funext i; exact (Finset.univ_sum_single _).symm
    rw [hv, ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hH]
    rw [(YMFlow.Lib.Taylor.derivForm_apply_mem G X _ (fun i => (r i : Link ℤ)) (fun i => (r i).2))]
  rw [hsum, h1, ← h2, sum_piFinset_eq X H, h4]

/-- `(derivForm f Y l).evalOn S B = D^l(chart f Y 1)(0)` at the restriction of `B` to `Y ∩ S`. -/
theorem evalOn_derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ)
    (S : Finset (Link ℤ)) (B : Field ℤ (Lie N)) :
    (derivForm G X l).evalOn S B =
      iteratedFDeriv ℝ l (chart G X 1) 0 (fun _ (e : X) => if (e : Link ℤ) ∈ S then B e else 0) := by
  rw [evalOn_eq_evalFin, evalFin_derivForm]
  congr 1

/-- **One term.** A smooth gauge invariant function `f` of the links of `Y`: the series of
(e.invariant) of its derivative forms has vanishing derivatives of order `≤ n` at `0`. -/
theorem term_invSeries {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) (f : Field ℤ (SU N) → ℝ)
    (Y : Finset (Link ℤ)) (hdep : DependsOn f (Y : Set (Link ℤ))) (hgi : GaugeInv f)
    (hsm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart f Y 1) 0) (n : ℕ) (A : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) {u : ℕ} (hu : u ≤ n) :
    iteratedDeriv u (invSeries n (fun l => derivForm f Y l) A φ) 0 = 0 := by
  classical
  set S := gaugeSupp A φ
  set g := chart f Y 1
  set β : ℝ → Field ℤ (Lie N) := fun z => gaugeLie (z • ⇑A) (z • ⇑φ)
  have hβ := gaugeCurve_facts h hN A φ
  set γ₁ : ℝ → (Y → Lie N) := fun z e => β z e
  set γ₂ : ℝ → (Y → Lie N) := fun z e => z • A e
  have hgn : ContDiffAt ℝ n g 0 := hsm.of_le (WithTop.coe_le_coe.2 le_top)
  have hγ₁ : ContDiffAt ℝ n γ₁ 0 :=
    contDiffAt_pi.2 fun e => (hβ e).1.of_le (WithTop.coe_le_coe.2 le_top)
  have hγ₂ : ContDiffAt ℝ n γ₂ 0 :=
    contDiffAt_pi.2 fun e => (contDiff_id.smul contDiff_const).contDiffAt
  have hγ₁0 : γ₁ 0 = 0 := funext fun e => (hβ e).2.2
  have hγ₂0 : γ₂ 0 = 0 := funext fun e => zero_smul ℝ _
  -- the series is `T_n g ∘ γ₁ - T_n g ∘ γ₂`
  have hser : invSeries n (fun l => derivForm f Y l) A φ =
      fun z => taylorPoly g n (γ₁ z) - taylorPoly g n (γ₂ z) := by
    funext z
    rw [taylorPoly_sub]
    unfold invSeries
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [evalOn_derivForm, evalOn_derivForm]
    congr 3
    · funext _ e
      by_cases he : (e : Link ℤ) ∈ S
      · rw [if_pos he]
      · rw [if_neg he]
        exact (gaugeLie_eq_zero_of_not_mem he z).symm
    · funext _ e
      by_cases he : (e : Link ℤ) ∈ S
      · rw [if_pos he]
        rfl
      · rw [if_neg he]
        show 0 = z • A e
        rw [(eq_zero_of_not_mem_gaugeSupp he).1, smul_zero]
  -- gauge invariance: `g ∘ γ₁ = g ∘ γ₂` near `0`
  have hgauge : (g ∘ γ₁) =ᶠ[nhds 0] (g ∘ γ₂) := by
    have hev : ∀ᶠ z in nhds (0 : ℝ), ∀ e ∈ Y, expSU (β z e) = YMFlow.Lib.Taylor.gV (φ e.1) (A e) (φ e.tgt) z := by
      rw [Filter.eventually_all_finset]
      intro e _
      exact (curve_facts h hN (φ e.1) (A e) (φ e.tgt)).2.2
    filter_upwards [hev] with z hz
    set gz : Gauge ℤ N := fun x => expSU (z • φ x)
    set U₂ : Field ℤ (SU N) := fun e => expSU (z • A e)
    have h1 : g (γ₁ z) = f (gaugeAct gz U₂) := by
      refine hdep _ _ fun e he => ?_
      simp only [expMul, extendZero, dif_pos (Finset.mem_coe.1 he), Pi.one_apply, mul_one, γ₁]
      rw [hz e he]
      rfl
    have h2 : g (γ₂ z) = f U₂ := by
      refine hdep _ _ fun e he => ?_
      simp only [expMul, extendZero, dif_pos (Finset.mem_coe.1 he), Pi.one_apply, mul_one, γ₂, U₂]
    show g (γ₁ z) = g (γ₂ z)
    rw [h1, h2]
    exact hgi gz U₂
  have hc1 : ContDiffAt ℝ u (fun z => taylorPoly g n (γ₁ z)) 0 :=
    (contDiff_taylorPoly g n).contDiffAt.comp 0 (hγ₁.of_le (by exact_mod_cast hu))
  have hc2 : ContDiffAt ℝ u (fun z => taylorPoly g n (γ₂ z)) 0 :=
    (contDiff_taylorPoly g n).contDiffAt.comp 0 (hγ₂.of_le (by exact_mod_cast hu))
  rw [hser, iteratedDeriv_fun_sub hc1 hc2]
  have hjet : ∀ (γ : ℝ → (Y → Lie N)), ContDiffAt ℝ n γ 0 → γ 0 = 0 →
      iteratedDeriv u (fun z => taylorPoly g n (γ z)) 0 = iteratedDeriv u (g ∘ γ) 0 := by
    intro γ hγ hγ0
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    have hT : ContDiffAt ℝ n (taylorPoly g n) (γ 0) := (contDiff_taylorPoly g n).contDiffAt
    have hg' : ContDiffAt ℝ n g (γ 0) := by rw [hγ0]; exact hgn
    have := iteratedFDeriv_comp_congr_jet hT hg' hγ (fun k hk => by
      rw [hγ0]; exact jet_taylorPoly hgn hk) hu
    exact congrArg (fun T => T (fun _ => (1 : ℝ))) this
  rw [hjet γ₁ hγ₁ hγ₁0, hjet γ₂ hγ₂ hγ₂0, hgauge.iteratedDeriv_eq, sub_self]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {β : ℝ} (R : WeaklyLocal N β) {c C : ℝ}

/-- The inner sum over the terms: `Σ_t gaussDerivTerm(t, e') = Π_s J(e'_s, E_s) gaussDeriv Γ idK (JB) e'`. -/
theorem tsum_gaussDerivTerm_eq (J : Kern) (B : Field ℤ (Lie N)) (E : Fin 3 → Link ℤ)
    (Xs : Fin 3 → Lie N) (e' : Fin 3 → Link ℤ) :
    ∑' t, gaussDerivTerm R Γ J B E Xs t e' =
      (∏ s, J (e' s) (E s)) * R.gaussDeriv Γ Kern.idK (J.act B) e' Xs := by
  unfold WeaklyLocal.gaussDeriv
  rw [YMFlow.Lib.Taylor.tsum_pairs_eq e' _ fun p hp => by simp [YMFlow.Lib.Taylor.gaussDerivTerm_idK, hp], ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  simp only [YMFlow.Lib.Taylor.gaussDerivTerm_idK, if_true]
  rfl

/-- The series of `pullC J (gaussDeriv Γ idK (JB))` converges. -/
theorem summable_pullC_gauss {J : Kern} {B : Field ℤ (Lie N)} {E : Fin 3 → Link ℤ}
    {Xs : Fin 3 → Lie N} (hs : GaussDerivSummable R Γ J B E Xs) :
    Summable fun e' : Fin 3 → Link ℤ =>
      (∏ s, J (e' s) (E s)) * R.gaussDeriv Γ Kern.idK (J.act B) e' Xs := by
  have h := (summable_swap R hs).prod
  simp only [tsum_gaussDerivTerm_eq] at h
  exact h

/-- `gaussDeriv Γ J B = J^*(gaussDeriv Γ idK (JB))` where the double sum converges absolutely. -/
theorem gaussDeriv_eq_pullC {J : Kern} {B : Field ℤ (Lie N)} {E : Fin 3 → Link ℤ} {Xs : Fin 3 → Lie N}
    (hs : GaussDerivSummable R Γ J B E Xs) :
    R.gaussDeriv Γ J B E Xs =
      YMFlow.Lib.OneStep.pullC J (fun es Xs' => R.gaussDeriv Γ Kern.idK (J.act B) es Xs') E Xs := by
  have h1 : ∑' p : (Pt ℤ × Finset (Link ℤ)) × (Fin 3 → Link ℤ), gaussDerivTerm R Γ J B E Xs p.1 p.2 =
      ∑' q : (Fin 3 → Link ℤ) × (Pt ℤ × Finset (Link ℤ)), gaussDerivTerm R Γ J B E Xs q.2 q.1 :=
    ((Equiv.prodComm _ _).tsum_eq (fun p : (Pt ℤ × Finset (Link ℤ)) × (Fin 3 → Link ℤ) =>
      gaussDerivTerm R Γ J B E Xs p.1 p.2)).symm
  unfold YMFlow.Lib.OneStep.pullC
  rw [WeaklyLocal.gaussDeriv, h1, (summable_swap R hs).tsum_prod]
  exact tsum_congr fun e' => tsum_gaussDerivTerm_eq R J B E Xs e'

/-- `Σ_t |E[D𝔯_t(A + Z)(e')[X]]| ≤ Π|X_i| Cβ^C` ((e.decay) with `R = 0`). -/
theorem tsum_enorm_gaussExpOn_le (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (hdec : HasDecayOf R.a β c C) (A : Field ℤ (Lie N)) (e' : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    ∑' t, ‖gaussExpOn Γ (shiftLinks t.1 t.2) (fun Z' => dirDeriv (R.term t) (A + Z') e' Xs)‖ₑ ≤
      (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C) := by
  have hm : ∀ t, Measurable fun ω => dirDeriv (R.term t) (A + Z ω) e' Xs := fun t =>
    (YMFlow.Lib.Taylor.measurable_dirDeriv_term R (by norm_num) t e' Xs).comp ((YMFlow.Lib.Haar.measurable_add_field A).comp hZ.1)
  calc ∑' t, ‖gaussExpOn Γ (shiftLinks t.1 t.2) (fun Z' => dirDeriv (R.term t) (A + Z') e' Xs)‖ₑ
      ≤ ∑' t, ∫⁻ ω, ‖dirDeriv (R.term t) (A + Z ω) e' Xs‖ₑ ∂P := ENNReal.tsum_le_tsum fun t => by
        rw [YMFlow.Lib.Taylor.gaussExpOn_term_eq R hZ (by norm_num) t A e' Xs]
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ω, ∑' t, ‖dirDeriv (R.term t) (A + Z ω) e' Xs‖ₑ ∂P :=
        (lintegral_tsum fun t => (hm t).enorm.aemeasurable).symm
    _ ≤ ∫⁻ _, (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C) ∂P :=
        lintegral_mono fun ω => YMFlow.Lib.Taylor.tsum_enorm_dirDeriv_le R hdec (j' := 2) (by norm_num) _ e' Xs
    _ = _ := by simp

/-- The double sum of `gaussDeriv` with a kernel `J` whose columns are summable converges absolutely. -/
theorem gaussDerivSummable_of (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (hdec : HasDecayOf R.a β c C) {J : Kern} {SC : ℝ≥0∞} (hSC : SC ≠ ⊤)
    (hcol : ∀ e, ∑' f, ENNReal.ofReal |J f e| ≤ SC) (B : Field ℤ (Lie N)) (E : Fin 3 → Link ℤ)
    (Xs : Fin 3 → Lie N) : GaussDerivSummable R Γ J B E Xs := by
  set K0 := (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C)
  have hK0 : K0 ≠ ∞ := ENNReal.mul_ne_top (YMFlow.Lib.Taylor.prod_enorm_ne_top Xs) ENNReal.ofReal_ne_top
  unfold GaussDerivSummable
  refine Summable.of_enorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK0 (ENNReal.pow_ne_top (n := 3) hSC)) ?_)
  have hterm : ∀ (t : Pt ℤ × Finset (Link ℤ)) (e' : Fin 3 → Link ℤ),
      ‖|gaussDerivTerm R Γ J B E Xs t e'|‖ₑ = ENNReal.ofReal (∏ i, |J (e' i) (E i)|) *
        ‖gaussExpOn Γ (shiftLinks t.1 t.2) (fun Z' => dirDeriv (R.term t) (J.act B + Z') e' Xs)‖ₑ := by
    intro t e'
    rw [Real.enorm_eq_ofReal_abs, abs_abs, ← Real.enorm_eq_ofReal_abs]
    unfold gaussDerivTerm
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Finset.abs_prod]
  calc ∑' p : (Pt ℤ × Finset (Link ℤ)) × (Fin 3 → Link ℤ), ‖|gaussDerivTerm R Γ J B E Xs p.1 p.2|‖ₑ
      = ∑' (e' : Fin 3 → Link ℤ) (t : Pt ℤ × Finset (Link ℤ)), ENNReal.ofReal (∏ i, |J (e' i) (E i)|) *
        ‖gaussExpOn Γ (shiftLinks t.1 t.2) (fun Z' => dirDeriv (R.term t) (J.act B + Z') e' Xs)‖ₑ := by
        rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
        exact tsum_congr fun e' => tsum_congr fun t => hterm t e'
    _ ≤ ∑' e' : Fin 3 → Link ℤ, ENNReal.ofReal (∏ i, |J (e' i) (E i)|) * K0 :=
        ENNReal.tsum_le_tsum fun e' => by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (tsum_enorm_gaussExpOn_le R hZ hdec _ e' Xs) _
    _ = K0 * ∏ i : Fin 3, ∑' f, ENNReal.ofReal |J f (E i)| := by
        rw [ENNReal.tsum_mul_right, mul_comm, ← YMFlow.Lib.Series.tsum_pi_prod 3 (fun i f => ENNReal.ofReal |J f (E i)|)]
        congr 1
        exact tsum_congr fun e' => ENNReal.ofReal_prod_of_nonneg fun i _ => abs_nonneg _
    _ ≤ K0 * SC ^ 3 := by
        refine mul_le_mul_right ?_ _
        calc ∏ i : Fin 3, ∑' f, ENNReal.ofReal |J f (E i)| ≤ ∏ _i : Fin 3, SC :=
              Finset.prod_le_prod' fun i _ => hcol (E i)
          _ = SC ^ 3 := by simp

/-- `‖E[D³𝓡(A + Z)]‖_{f,D} ≤ E[‖D³𝓡(A + Z)‖_{f,D}]`. -/
theorem coefRowNorm_gauss_le (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (hdec : HasDecayOf R.a β c C) (A : Field ℤ (Lie N)) (f : Link ℤ) (D : ℝ) :
    YMFlow.M2.coefRowNorm (l' := 2) (fun es Xs => R.gaussDeriv Γ Kern.idK A es Xs) f D ≤
      ∫⁻ ω, YMFlow.M2.wlRowNorm R 2 (A + Z ω) f D ∂P := by
  have hmeas : ∀ (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N),
      Measurable fun ω => R.deriv (A + Z ω) es (bas as) := fun es as =>
    (Measurable.tsum fun t => YMFlow.Lib.Taylor.measurable_dirDeriv_term R (by norm_num) t es (bas as)).comp
      ((YMFlow.Lib.Haar.measurable_add_field A).comp hZ.1)
  have hcdm : ∀ es : Fin 3 → Link ℤ,
      Measurable fun ω => coordDerivMax (fun Xs => R.deriv (A + Z ω) es Xs) := fun es => by
    simp only [coordDerivMax_eq]
    exact Measurable.iSup fun as => (hmeas es as).enorm
  have hle : ∀ es : Fin 2 → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f es : Fin 3 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => R.gaussDeriv Γ Kern.idK A (Fin.cons f es : Fin 3 → Link ℤ) Xs) ≤
      ∫⁻ ω, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f es : Fin 3 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => R.deriv (A + Z ω) (Fin.cons f es : Fin 3 → Link ℤ) Xs) ∂P := by
    intro es
    rw [lintegral_const_mul _ (hcdm _)]
    refine mul_le_mul_right ?_ _
    rw [coordDerivMax_eq]
    refine iSup_le fun as => ?_
    rw [(YMFlow.Lib.Taylor.gaussDeriv_eq_integral R hZ hdec (j' := 2) (by norm_num) A _ _).1]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
    exact le_coordDerivMax (fun Xs => R.deriv (A + Z ω) _ Xs) as
  unfold YMFlow.M2.wlRowNorm YMFlow.M2.coefRowNorm
  refine (ENNReal.tsum_le_tsum hle).trans_eq ?_
  exact (lintegral_tsum fun es => (measurable_const.mul (hcdm _)).aemeasurable).symm

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The reindexing of the chart variables of `X + x` by `X`. -/
noncomputable def shiftL (x : Pt ℤ) (X : Finset (Link ℤ)) :
    (shiftLinks x X → Lie N) ≃L[ℝ] (X → Lie N) :=
  (LinearEquiv.funCongrLeft ℝ (Lie N) (YMFlow.Lib.Torus.shiftEquiv_Normal x X)).toContinuousLinearEquiv

/-- The chart of `a ∘ θ_x` on the links `X + x` is the chart of `a` on `X`, reindexed. -/
theorem chart_shift {a : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hdep : DependsOn a (X : Set (Link ℤ))) (x : Pt ℤ) :
    chart (fun U => a (translate x U)) (shiftLinks x X) 1 = chart a X 1 ∘ shiftL x X := by
  funext b
  simp only [chart, Function.comp_apply]
  refine hdep _ _ fun e he => ?_
  have he' : YMFlow.Lib.Misc.tl x e ∈ shiftLinks x X := (YMFlow.Lib.Misc.mem_shiftLinks x X e).2 he
  show expSU (extendZero (shiftLinks x X) b (YMFlow.Lib.Misc.tl x e)) * 1 = expSU (extendZero X (shiftL x X b) e) * 1
  unfold extendZero
  rw [dif_pos he', dif_pos (Finset.mem_coe.1 he)]
  rfl

theorem term_smooth (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (chart (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 1) 0 := by
  rw [chart_shift (W.dep t.2) t.1]
  have h' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (W.a t.2) t.2 1) (shiftL t.1 t.2 0) := by
    rw [map_zero]
    exact W.smooth t.2 1
  exact h'.comp 0 (shiftL t.1 t.2).contDiff.contDiffAt

/-- The sum over `t` converges absolutely (M1 `Normal/Cover.lean`, `summable_norm_sm`). -/
theorem summable_norm_trm (W : LocalTerms N c Cj) (l : ℕ) (hl : 0 < l) (es : Fin l → Link ℤ) :
    Summable fun t => ‖trm W l es t‖ :=
  YMFlow.Lib.OneStep.summable_norm_sm W l hl es

theorem summable_trm (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    Summable (trm W l es) :=
  Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (f := trm W l es)
    (summable_norm_trm W l hl es)

theorem coverForm_symm (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    (coverForm W.a l hl).IsSymm := by
  intro σ es X
  show (∑' t, trm W l (es ∘ σ) t) (X ∘ σ) = (∑' t, trm W l es t) X
  rw [YMFlow.Lib.LatticeSym.tsum_cml_apply (summable_trm W l hl _), YMFlow.Lib.LatticeSym.tsum_cml_apply (summable_trm W l hl _)]
  exact tsum_congr fun t => derivForm_symm (term_smooth W t) σ es X

end YMFlow.Lib.Gaussian
