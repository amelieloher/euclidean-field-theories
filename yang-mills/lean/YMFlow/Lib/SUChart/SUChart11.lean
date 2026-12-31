module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.SUChart.SUChart11

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.KForm.Term`
- `YMFlow.M2.Proofs.LaplaceRadius.WHess`
- `YMFlow.M2.Proofs.Orbit.Log`
- `YMFlow.M1.Proofs.PerRule.Chart`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

variable {N : ℕ}

theorem derivForm_adSU (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (V : SU N) (Y : Finset (Link ℤ))
    {l : ℕ} (es : Fin l → Link ℤ) (x : Fin l → Lie N) :
    derivForm G Y l es (fun i => adSU V (x i)) = derivForm G Y l es x := by
  rw [YMFlow.Lib.Taylor.derivForm_apply, YMFlow.Lib.Taylor.derivForm_apply]
  split_ifs with h
  · rw [← derivX_adPi G hG V Y l (fun i => Pi.single (⟨es i, h i⟩ : Y) (x i))]
    congr 1
    funext i
    rw [adPi_single]
  · rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A derivative form of degree one of a gauge invariant function vanishes (Schur, (4)). -/
theorem derivForm_one_zero (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (Y : Finset (Link ℤ))
    (es : Fin 1 → Link ℤ) : derivForm G Y 1 es = 0 := by
  set T := derivForm G Y 1 es
  have key : ∀ X : Lie N, T (fun _ => X) = 0 := by
    intro X
    let f : Lie N →ₗ[ℝ] ℝ := (continuousMultilinearCurryFin1 ℝ (Lie N) ℝ T).toLinearMap
    have hf : ∀ X, f X = T (fun _ => X) := fun X => by
      simp only [f, ContinuousLinearMap.coe_coe, continuousMultilinearCurryFin1_apply]
      congr 1
    have h0 := (YMFlow.Lib.Misc.commutant N).2.2.2 f (fun V X => by
      rw [hf, hf]; exact derivForm_adSU G hG V Y es (fun _ => X))
    rw [← hf, h0]; rfl
  ext x
  have : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
  rw [this, key]; rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- **The log lemma.** For `P` into `SU(N)`, `C^∞` in the matrix entries at `p`, with `P p = 1`:
`logSU ∘ P` is `C^∞` at `p`, `exp ∘ logSU ∘ P = P` near `p`, and `logSU ∘ P = π ∘ logMat ∘ P` near `p`
for a continuous linear left inverse `π` of `Lie.mat` and a `C^∞` map `logMat` with `fderiv logMat 1 = id`. -/
theorem log_core {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → SU N} {p : E}
    (hP : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) p)
    (h1 : P p = 1) :
    ∃ (π : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Lie N) (Λ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ Y : Lie N, π Y.mat = Y) ∧ ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 1 ∧
      (∀ y, fderiv ℝ Λ 1 y = y) ∧
      (fun z => π (Λ ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ))) =ᶠ[𝓝 p] (fun z => logSU (P z)) ∧
      ∀ᶠ z in 𝓝 p, expSU (logSU (P z)) = P z := by
  have hev : ∀ᶠ z in 𝓝 p, absSU (P z) < c₁ := by
    have hca := continuousAt_absSU hP.continuousAt
    have h0 : absSU (P p) < c₁ := by rw [h1, YMFlow.Lib.SUChart.absSU_one' hN]; exact hc.1
    exact hca.eventually (gt_mem_nhds h0)
  obtain ⟨logMat, hL1, -, hL3⟩ := hc.2.2.2.2
  obtain ⟨π, hπ⟩ := YMFlow.Lib.Misc.exists_proj_Lowest N
  have h1abs : absSU (1 : SU N) < c₁ := by rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hc.1
  have hL1' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat 1 := by
    have := (hL3 1 h1abs).2.2
    simpa using this
  refine ⟨π, logMat, hπ, hL1', YMFlow.Lib.Taylor.fderiv_log_one hL1' hL1, ?_, ?_⟩
  · filter_upwards [hev] with z hz
    rw [(hL3 _ hz).2.1]
    exact hπ _
  · filter_upwards [hev] with z hz
    exact (hc.2.2.1 _ hz).2.1

theorem log_smooth {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → SU N} {p : E}
    (hP : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) p)
    (h1 : P p = 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => logSU (P z)) p ∧
      ∀ᶠ z in 𝓝 p, expSU (logSU (P z)) = P z := by
  obtain ⟨π, Λ, -, hΛ, -, heq, hexp⟩ := log_core hc hN hP h1
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ heq.symm, hexp⟩
  have hg0 : ((P p : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [h1]; rfl
  refine π.contDiff.contDiffAt.comp p (ContDiffAt.comp p ?_ hP)
  rw [hg0]
  exact hΛ

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- `Ψ_b h = (ψ(b_e, h_e))_e`. -/
def Psib (Y : Finset (Link R)) (b : Y → Lie N) : (Y → Lie N) → (Y → Lie N) :=
  fun h e => YMFlow.Lib.Taylor.psi N (b e, h e)

omit [CommRing R] in
theorem chart_eq {r : ℝ} (hr : ∀ b w : Lie N, ‖b‖ < r → ‖w‖ < r →
      expSU (YMFlow.Lib.Taylor.psi N (b, w)) * expSU b = expSU (b + w))
    {Y : Finset (Link R)} {f : Field R (SU N) → ℝ} (hdep : DependsOn f (Y : Set (Link R)))
    (V : Field R (SU N)) (b h : Y → Lie N) (hb : ∀ e, ‖b e‖ < r) (hh : ∀ e, ‖h e‖ < r) :
    chart f Y V (b + h) = chart f Y (expMul (extendZero Y b) V) (Psib Y b h) := by
  unfold chart
  apply hdep
  intro e he
  have he' : e ∈ Y := he
  simp only [expMul, extendZero, dif_pos he']
  have := hr _ _ (hb ⟨e, he'⟩) (hh ⟨e, he'⟩)
  rw [← mul_assoc]
  exact congrArg (· * V e) this.symm

omit [CommRing R] [DecidableEq R] in
/-- The derivatives of `Ψ_b` at `0`. -/
theorem norm_iteratedFDeriv_psib_le {Y : Finset (Link R)} (b : Y → Lie N) (n : ℕ)
    (K : ℕ → ℝ) (hK : ∀ k ≤ n, ∀ e : Y, ContDiffAt ℝ k (fun w => YMFlow.Lib.Taylor.psi N (b e, w)) 0 ∧
      ‖iteratedFDeriv ℝ k (fun w => YMFlow.Lib.Taylor.psi N (b e, w)) 0‖ ≤ K k) (D : ℝ) (hD : 0 ≤ D)
    (hKD : ∀ k, 1 ≤ k → k ≤ n → K k ≤ D ^ k) :
    ContDiffAt ℝ n (Psib Y b) 0 ∧
      ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (Psib Y b) 0‖ ≤ D ^ i := by
  have hc : ∀ e : Y, ContDiffAt ℝ n (fun h : Y → Lie N => YMFlow.Lib.Taylor.psi N (b e, h e)) 0 := fun e =>
    ContDiffAt.comp (g := fun w => YMFlow.Lib.Taylor.psi N (b e, w)) (f := fun h : Y → Lie N => h e)
      (0 : Y → Lie N) (hK n le_rfl e).1
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) e).contDiff.contDiffAt
  refine ⟨contDiffAt_pi.2 hc, fun i hi1 hin => ?_⟩
  refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_pi_le_Mixed (n := (n : WithTop ℕ∞)) (by exact_mod_cast hin)
    (fun e => hc e) (by positivity) fun e => ?_
  have hk := hK i hin e
  have hcl : ContDiffAt ℝ (i : ℕ) (fun w => YMFlow.Lib.Taylor.psi N (b e, w))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) e) 0) := by
    simpa using hk.1
  have := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) e) hcl (i := i) le_rfl
  have e1 : (fun s : Y → Lie N => Psib Y b s e) =
      (fun w => YMFlow.Lib.Taylor.psi N (b e, w)) ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) e) :=
    rfl
  change ‖iteratedFDeriv ℝ i ((fun w => YMFlow.Lib.Taylor.psi N (b e, w)) ∘
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) e)) 0‖ ≤ D ^ i
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _l : Fin i, ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) e)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
      (fun _ _ => norm_proj_le_one e)
  calc _ ≤ ‖iteratedFDeriv ℝ i (fun w => YMFlow.Lib.Taylor.psi N (b e, w)) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hk.2.trans (hKD i hi1 hin)

omit [CommRing R] [DecidableEq R] in
theorem psib_zero (Y : Finset (Link R)) (b : Y → Lie N) : Psib Y b 0 = 0 := by
  funext e; exact YMFlow.Lib.Taylor.psi_zero_right _

/-- **The uniform bound near the origin.** -/
theorem exists_chart_bound (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : Type) [CommRing R] [DecidableEq R] (Y : Finset (Link R)) (f : Field R (SU N) → ℝ),
      DependsOn f (Y : Set (Link R)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y →
      ∀ (V : Field R (SU N)) (M : ℝ), (∀ (V' : Field R (SU N)) (m : ℕ), m ≤ n →
        ‖derivX f Y V' m‖ ≤ M) →
      ∀ b : Y → Lie N, ‖b‖ < r → ContDiffAt ℝ n (chart f Y V) b ∧
        ∀ k ≤ n, ‖iteratedFDeriv ℝ k (chart f Y V) b‖ ≤ C * M := by
  obtain ⟨r0, hr0, hrad⟩ := YMFlow.Lib.Taylor.exists_radius_psi (N := N)
  choose K hK0 hKev using fun k => YMFlow.Lib.Taylor.exists_jet_bound (N := N) k
  have hall : ∀ᶠ b in nhds (0 : Lie N), ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℝ k (fun w => YMFlow.Lib.Taylor.psi N (b, w)) 0 ∧
        ‖iteratedFDeriv ℝ k (fun w => YMFlow.Lib.Taylor.psi N (b, w)) 0‖ ≤ K k :=
    (Filter.eventually_all_finset _).2 fun k _ => hKev k
  obtain ⟨r1, hr1, hr1'⟩ := Metric.eventually_nhds_iff.1 hall
  set D : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), K k with hDdef
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ k ∈ Finset.range (n + 1), K k := Finset.sum_nonneg fun k _ => hK0 k
    linarith
  have hKD : ∀ k, 1 ≤ k → k ≤ n → K k ≤ D ^ k := by
    intro k hk1 hkn
    have h1 : K k ≤ ∑ k ∈ Finset.range (n + 1), K k :=
      Finset.single_le_sum (f := K) (fun k _ => hK0 k) (Finset.mem_range.2 (by omega))
    have h2 : D ≤ D ^ k := by simpa using pow_le_pow_right₀ hD1 hk1
    linarith
  refine ⟨min r0 r1, lt_min hr0 hr1, n.factorial * D ^ n, by positivity, ?_⟩
  intro R _ _ Y f hdep hCk V M hM b hb
  have hbe : ∀ e : Y, ‖b e‖ < min r0 r1 := fun e => (norm_le_pi_norm b e).trans_lt hb
  have hb0 : 0 ≤ M := le_trans (norm_nonneg (derivX f Y V 0)) (hM V 0 (Nat.zero_le _))
  set V' : Field R (SU N) := expMul (extendZero Y b) V with hV'
  have hjets : ∀ k ≤ n, ∀ e : Y, ContDiffAt ℝ k (fun w => YMFlow.Lib.Taylor.psi N (b e, w)) 0 ∧
      ‖iteratedFDeriv ℝ k (fun w => YMFlow.Lib.Taylor.psi N (b e, w)) 0‖ ≤ K k := fun k hk e =>
    hr1' (by rw [dist_zero_right]; exact (hbe e).trans_le' le_rfl |>.trans_le (min_le_right _ _))
      k (Finset.mem_range.2 (by omega))
  obtain ⟨hΨc, hΨD⟩ := norm_iteratedFDeriv_psib_le b n K hjets D (by linarith) hKD
  -- the chart near `b`
  have hev : (fun h : Y → Lie N => chart f Y V (b + h)) =ᶠ[nhds 0] chart f Y V' ∘ Psib Y b := by
    have hlt : ∀ᶠ h in nhds (0 : Y → Lie N), ‖h‖ < min r0 r1 := by
      have : Metric.ball (0 : Y → Lie N) (min r0 r1) ∈ nhds (0 : Y → Lie N) :=
        Metric.ball_mem_nhds _ (lt_min hr0 hr1)
      filter_upwards [this] with h hh
      simpa using hh
    filter_upwards [hlt] with h hh
    exact chart_eq (fun b w hb hw => hrad b w (hb.trans_le' le_rfl |>.trans_le' le_rfl) hw)
      hdep V b h (fun e => (hbe e).trans_le (min_le_left _ _))
      (fun e => ((norm_le_pi_norm h e).trans_lt hh).trans_le (min_le_left _ _))
  have hgc : ∀ k ≤ n, ContDiffAt ℝ k (chart f Y V') (Psib Y b 0) := fun k hk => by
    rw [psib_zero]
    exact (hCk V').of_le (by exact_mod_cast le_top)
  have hcomp : ContDiffAt ℝ n (chart f Y V' ∘ Psib Y b) 0 := (hgc n le_rfl).comp 0 hΨc
  have hshift : chart f Y V = (fun h : Y → Lie N => chart f Y V (b + h)) ∘ (fun x => x - b) := by
    funext x; simp
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hshift]
    have h1 : ContDiffAt ℝ n (fun h : Y → Lie N => chart f Y V (b + h)) ((fun x => x - b) b) := by
      simp only [sub_self]; exact hcomp.congr_of_eventuallyEq hev
    exact ContDiffAt.comp (g := fun h : Y → Lie N => chart f Y V (b + h)) (f := fun x => x - b) b h1
      ((contDiff_id.sub contDiff_const : ContDiff ℝ (n : WithTop ℕ∞) (fun x : Y → Lie N => x - b)).contDiffAt)
  · have e1 : iteratedFDeriv ℝ k (chart f Y V) b =
        iteratedFDeriv ℝ k (fun h : Y → Lie N => chart f Y V (b + h)) 0 := by
      rw [iteratedFDeriv_comp_add_left]; simp
    rw [e1, (hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hb' := YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed (n := k) (hgc k hk)
      (hΨc.of_le (by exact_mod_cast hk)) (C := M) (D := D)
      (fun i hi => by
        rw [psib_zero]
        exact (le_of_eq rfl : _ ≤ _).trans (hM V' i (hi.trans hk)))
      (fun i h1 h2 => hΨD i h1 (h2.trans hk))
    refine hb'.trans ?_
    have hfk : (k.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
    have hDk : D ^ k ≤ D ^ n := pow_le_pow_right₀ hD1 hk
    calc (k.factorial : ℝ) * M * D ^ k ≤ n.factorial * M * D ^ n := by
          gcongr
      _ = _ := by ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
open YMFlow

/-- The sum of `e^{-a|e-e'|}` over the links `e'`: summable, with sum `4 Σ_x e^{-a|x|}`. -/
theorem link_exp_sum (a : ℝ) (ha : 0 < a) (e : Link ℤ) :
    Summable (fun e' : Link ℤ => Real.exp (-a * ldist e e')) ∧
      ∑' e' : Link ℤ, Real.exp (-a * ldist e e') = 4 * expSum a := by
  have hx : ∀ i : Dir, HasSum (fun x : Pt ℤ => Real.exp (-a * ldist e (x, i))) (expSum a) := by
    intro i
    have h := (YMFlow.Lib.Series.summable_decay a ha).hasSum
    have h2 := (Equiv.subLeft e.1).hasSum_iff.2 h
    refine h2.congr_fun fun x => ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply, YMFlow.Lib.LatticeSym.pdist_sub_zero, ldist]
  have hs : Summable (fun e' : Link ℤ => Real.exp (-a * ldist e e')) :=
    YMFlow.Lib.Torus.summable_link_of_fiber _ (fun _ => (Real.exp_pos _).le) fun i => (hx i).summable
  refine ⟨hs, ?_⟩
  rw [YMFlow.Lib.Taylor.tsum_link _ hs]
  simp only [fun i => (hx i).tsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

end YMFlow.Lib.SUChart
