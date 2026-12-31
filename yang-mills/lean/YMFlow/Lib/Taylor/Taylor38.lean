module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Torus.Torus10
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Torus.Torus12

/-!
# YMFlow.Lib.Taylor.Taylor38

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.CutTaylor`
- `YMFlow.M2.Proofs.Orbit.Term`
- `YMFlow.M2.Proofs.BypartsP.TermW`
- `YMFlow.M2.Proofs.BypartsP.TaylorY`
- `YMFlow.M2.Proofs.BypartsP.TaylorY2`
- `YMFlow.M2.Proofs.BypartsP.PBound`
- `YMFlow.M2.Proofs.BypartsP.PhiMeas`
- `YMFlow.M2.Proofs.TorusMoment.SbarW`
- `YMFlow.M2.Proofs.CriticalField.Sums`
- `YMFlow.M2.Proofs.CriticalField.Lim`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The Taylor coefficients of the gradient equation along the cutoff curve.** -/
theorem cut_taylor {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (A : Linf N) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → A f = 0) (e : Link ℤ) (he : ¬ inTree K.b e)
    (Y : Lie N) (n : ℕ) :
    ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
        (fun k => rB q.2 q.1 (jetI Ustar (fun f => A f) k)) n +
      ∑ f ∈ Fbox e (K.R₀ * K.b), polyJ (Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (fun f => A f) k))) n
      = 0 := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η₁, hη₁, hη₁A⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN hC.r'_pos
  obtain ⟨δ, Cw, hδ, hCw, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 1 (n + 1)
  obtain ⟨δ', C', hδ', -, hJ⟩ := jet_bound (N := N) 1
  set γ : ℝ → Linf N := fun t => Lg (t • A) with hγdef
  have hline : Continuous fun t : ℝ => t • A := continuous_id.smul continuous_const
  have hγc : ∀ t, ‖t • A‖ < r' → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ t := fun t ht =>
    (hC.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))).comp t
      (contDiff_id.smul contDiff_const).contDiffAt
  have hγ0 : γ 0 = 0 := by simp only [hγdef, zero_smul]; exact Lg_zero hC
  have hc0 : ‖(0 : ℝ) • A‖ < r' := by rw [zero_smul, norm_zero]; exact hC.r'_pos
  -- the interval
  have hA0 : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by simpa using hline.tendsto 0
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • A‖ < min r' η₁ :=
    (tendsto_norm_zero.comp hA0).eventually (gt_mem_nhds (lt_min hC.r'_pos hη₁))
  have hγt : Tendsto γ (𝓝 0) (𝓝 0) := by
    have := (hγc 0 hc0).continuousAt.tendsto
    rwa [hγ0] at this
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t‖ < min δ δ' :=
    (tendsto_norm_zero.comp hγt).eventually (gt_mem_nhds (lt_min hδ hδ'))
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ f ∈ Fbox e (K.R₀ * K.b), DifferentiableAt ℝ (Rρ K f.2 (A f))
      (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) := by
    rw [eventually_all_finset]
    intro f _
    have hcur : Tendsto (fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) :
        ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)))) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t)) (𝓝 0) (𝓝 0) := by
        have := ((piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1)).continuous.tendsto 0).comp hγt
        rwa [map_zero] at this
      have h2 := (tendsto_id (x := 𝓝 (0 : ℝ))).prodMk_nhds (tendsto_const_nhds (x := (0 : YMFlow.Lib.Taylor.XB K → Lie N)) |>.prodMk_nhds h1)
      exact h2
    exact (hcur.eventually ((contDiffAt_Rρ K f.2 (A f) 1).eventually (by simp))).mono
      fun t ht => ht.differentiableAt one_ne_zero
  obtain ⟨T, hT, hTall⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  have hTt : ∀ t : ℝ, |t| < T → ‖t • A‖ < min r' η₁ ∧ ‖γ t‖ < min δ δ' ∧ ∀ f ∈ Fbox e (K.R₀ * K.b),
      DifferentiableAt ℝ (Rρ K f.2 (A f)) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) :=
    fun t ht => hTall (by rw [Real.dist_eq, sub_zero]; exact ht)
  have hγT : ∀ t : ℝ, |t| < T → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ t := fun t ht =>
    hγc t ((hTt t ht).1.trans_le (min_le_left _ _))
  -- the bound of the derivatives of `γ` on `[-T/2, T/2]`
  have hT2 : 0 < T / 2 := half_pos hT
  have hIcc : ∀ t ∈ Icc (-(T / 2)) (T / 2), |t| < T := fun t ht => by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨M, hM1, hγM⟩ := YMFlow.Lib.Taylor.curve_iteratedFDeriv_bound hT hγT n
  -- the W-terms
  have hφc : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t : ℝ), |t| < T → ∀ j ≤ n + 1,
      ContDiffAt ℝ j (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) (piL q.2 q.1 (γ t)) ∧
      ‖iteratedFDeriv ℝ j (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) (piL q.2 q.1 (γ t))‖ ≤
        Cw * ‖Y‖ * wq W0.toLocalTerms (1 + (n + 1)) (4 * (1 + (n + 1))) e q := by
    intro q t ht j hj
    have hn : ‖piL q.2 q.1 (γ t)‖ < δ :=
      (norm_piL_apply_le _ _ _).trans_lt (((hTt t ht).2.1).trans_le (min_le_left _ _))
    obtain ⟨h1, h2⟩ := hW W0.toLocalTerms q.2 1 ![(rv q.2 q.1 e Y, 0)] _ hn j hj
    refine ⟨h1, h2.trans ?_⟩
    rw [prod_norm_rv]
    exact rv_weight_le W0.toLocalTerms q e Y _ _ hCw
  have hPc : ∀ (S : Finset (Link ℤ)) (p : Pt ℤ) (t : ℝ), |t| < T → ∀ j : ℕ,
      ContDiffAt ℝ j (fun s => piL S p (γ s)) t := fun S p t ht j =>
    (piL S p).contDiff.contDiffAt.comp t ((hγT t ht).of_le (by exact_mod_cast le_top))
  have hbd : ∀ i ≤ n, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ t ∈ Ioo (-(T / 2)) (T / 2),
      |iteratedDeriv i (fun s => phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (piL q.2 q.1 (γ s))) t| ≤
        (fun i q => (i.factorial : ℝ) * (Cw * ‖Y‖ * wq W0.toLocalTerms (1 + (n + 1)) (4 * (1 + (n + 1))) e q) *
          M ^ i) i q := by
    intro i hi q t ht
    have htT : |t| < T := hIcc t (Ioo_subset_Icc_self ht)
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hg := (hφc q t htT i (by omega)).1
    have h := norm_iteratedFDeriv_comp_le_at (f := fun s => piL q.2 q.1 (γ s)) (x := t) hg (hPc q.2 q.1 t htT i) (fun j hj => (hφc q t htT j (by omega)).2)
      (D := M) (fun j h1 hj => by
        calc ‖iteratedFDeriv ℝ j (fun s => piL q.2 q.1 (γ s)) t‖
            ≤ ‖piL (N := N) q.2 q.1‖ * ‖iteratedFDeriv ℝ j γ t‖ :=
              (piL q.2 q.1).norm_iteratedFDeriv_comp_left (hγT t htT) (by exact_mod_cast le_top)
          _ ≤ 1 * M ^ j := mul_le_mul (norm_piL_le _ _) (hγM t ht j h1 (by omega)) (norm_nonneg _) zero_le_one
          _ = M ^ j := one_mul _)
    exact h
  have hcontF : ∀ q : Pt ℤ × Finset (Link ℤ), ContDiffOn ℝ n
      (fun s => phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (piL q.2 q.1 (γ s))) (Ioo (-(T / 2)) (T / 2)) := by
    intro q t ht
    have htT : |t| < T := hIcc t (Ioo_subset_Icc_self ht)
    exact ((hφc q t htT n (by omega)).1.comp t (hPc q.2 q.1 t htT n)).contDiffWithinAt
  have hsumm : ∀ i ≤ n, Summable ((fun i q => (i.factorial : ℝ) *
      (Cw * ‖Y‖ * wq W0.toLocalTerms (1 + (n + 1)) (4 * (1 + (n + 1))) e q) * M ^ i) i) :=
    fun i _ => (((summable_wq W0.toLocalTerms _ _ e).mul_left (Cw * ‖Y‖)).mul_left _).mul_right _
  have hTq := taylorCoeff_tsum (neg_lt_zero.2 hT2) hT2 hcontF _ hsumm hbd
  -- the equation
  have hev : (fun t => ∑' q : Pt ℤ × Finset (Link ℤ),
      phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (piL q.2 q.1 (γ t))) =ᶠ[𝓝 0]
      fun t => -∑ f ∈ Fbox e (K.R₀ * K.b), Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
        (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hT) hT] with t ht
    obtain ⟨h1, h2, h3⟩ := hTt t (abs_lt.2 ⟨ht.1, ht.2⟩)
    have hJ1 : ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
        IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ' →
          ContDiffAt ℝ 1 (Gc f S U₀) (0, a₀) := fun S f h1 h2 U₀ a₀ h => by
      simpa using (hJ S f h1 h2 U₀ a₀ h).1
    exact eq_neg_of_add_eq_zero_left (cut_grad hC hη₁A hJ1 A e he Y t h1 (h2.trans_le (min_le_right _ _)) h3)
  -- the jets
  have hjet : ∀ k, (fun f => (taylorCoeffV k γ) f) = jetI Ustar (fun f => A f) k := fun k =>
    funext fun l => jet_cut Ustar Lg hC.smooth hC.eq hC.r'_pos hC.slice A S hS k l
  have hγk : ∀ k : ℕ, ContDiffAt ℝ k γ 0 := fun k => (hγc 0 hc0).of_le (by exact_mod_cast le_top)
  have hT0 : |(0 : ℝ)| < T := by rw [abs_zero]; exact hT
  have hWq : ∀ q : Pt ℤ × Finset (Link ℤ), taylorCoeff n
      (fun s => phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (piL q.2 q.1 (γ s))) =
      polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) (fun k => rB q.2 q.1 (jetI Ustar (fun f => A f) k)) n := by
    intro q
    have h1 : ContDiffAt ℝ (n + 1) (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) (piL q.2 q.1 (γ 0)) := by
      exact_mod_cast (hφc q 0 hT0 (n + 1) le_rfl).1
    have h2 : ContDiffAt ℝ (n + 1) (fun s => piL q.2 q.1 (γ s)) 0 := by exact_mod_cast hPc q.2 q.1 0 hT0 (n + 1)
    rw [polyJ_comp h1 h2]
    congr 1
    funext k
    rw [← taylorCoeffV_clm _ (hγk k), piL_apply, hjet]
  have hRf : ∀ f ∈ Fbox e (K.R₀ * K.b), taylorCoeff n (fun t => Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) =
      polyJ (Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (fun f => A f) k))) n := by
    intro f _
    have h0 : ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) = 0 := by rw [hγ0, map_zero]; rfl
    have h1 : ContDiffAt ℝ (n + 1) (Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) := by
      rw [h0]; exact_mod_cast contDiffAt_Ψρ K f.2 (A f) _ (n + 1)
    have h2 : ContDiffAt ℝ (n + 1) (fun t => (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) 0 :=
      contDiffAt_id.prodMk (by exact_mod_cast hPc (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 hT0 (n + 1))
    rw [polyJ_comp h1 h2]
    congr 1
    funext k
    rw [taylorCoeffV_prod (γ₁ := fun t : ℝ => t) (γ₂ := fun t => piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))
      contDiffAt_id (hPc (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 hT0 k), taylorCoeffV_id, ← taylorCoeffV_clm _ (hγk k),
      piL_apply, hjet]
  have hGc : ∀ f ∈ Fbox e (K.R₀ * K.b), ContDiffAt ℝ n (fun t => Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) 0 := by
    intro f _
    have h0 : ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) = 0 := by rw [hγ0, map_zero]; rfl
    have h1 : ContDiffAt ℝ n (Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) := by
      rw [h0]; exact contDiffAt_Ψρ K f.2 (A f) _ n
    exact h1.comp (0 : ℝ) (contDiffAt_id.prodMk (hPc (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 hT0 n))
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Torus.taylorCoeff_fun_neg, (YMFlow.Lib.Torus.taylorCoeff_fun_sum _ (f := _) hGc)] at hTq
  rw [← tsum_congr hWq, ← hTq, ← Finset.sum_congr rfl hRf, neg_add_cancel]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {β : ℝ}

theorem termSU_dep (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) {W W' : Field ℤ (SU N)}
    (h : ∀ f ∈ shiftLinks q.1 q.2, W f = W' f) : termSU R q W = termSU R q W' := by
  unfold termSU
  apply R.dep q.2
  intro e he
  exact h (YMFlow.Lib.Misc.tl q.1 e) ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) (Finset.mem_coe.1 he)))

theorem term_dep (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) {A A' : Field ℤ (Lie N)}
    (h : ∀ f ∈ shiftLinks q.1 q.2, A f = A' f) : R.term q A = R.term q A' := by
  rw [YMFlow.Lib.Taylor.term_eq_Orbit, YMFlow.Lib.Taylor.term_eq_Orbit]
  refine termSU_dep R q fun f hf => ?_
  simp only [expField, Pi.smul_apply, h f hf]

/-- The map `h ↦ (log(exp(c(A + h)) exp(cA)⁻¹))_{e ∈ X}` at the links `e + x`. -/
noncomputable def Mt (q : Pt ℤ × Finset (Link ℤ)) (T : Finset (Link ℤ))
    (hT : shiftLinks q.1 q.2 ⊆ T) (c : ℝ) (A : Field ℤ (Lie N)) (h : T → Lie N) : q.2 → Lie N :=
  fun e => ell c (A (YMFlow.Lib.Misc.tl q.1 e)) (h ⟨YMFlow.Lib.Misc.tl q.1 e, hT ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) e.2))⟩)

theorem Gt_smooth0 {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
    (q : Pt ℤ × Finset (Link ℤ)) {T : Finset (Link ℤ)} (hT : shiftLinks q.1 q.2 ⊆ T)
    (A : Field ℤ (Lie N)) : ContDiffAt ℝ 3 (Gt R q T A) 0 := by
  set c := β ^ (-(1 : ℝ) / 2)
  set U₀ := translate q.1 (expField (c • A))
  set M := Mt q T hT c A
  have hM0 : M 0 = 0 := by
    funext e
    exact ell_zero c _
  have hMs : ContDiffAt ℝ 3 M 0 := by
    refine contDiffAt_pi.2 fun e => ?_
    have h1 := (ell_facts hc hN c (A (YMFlow.Lib.Misc.tl q.1 e))).1
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun h : T → Lie N => ell c (A (YMFlow.Lib.Misc.tl q.1 e)) (h ⟨YMFlow.Lib.Misc.tl q.1 e, hT ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) e.2))⟩)) 0 :=
      ContDiffAt.comp (g := ell c (A (YMFlow.Lib.Misc.tl q.1 e)))
        (f := fun h : T → Lie N => h ⟨YMFlow.Lib.Misc.tl q.1 e, hT ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) e.2))⟩) (0 : T → Lie N) h1
        (contDiff_apply ℝ (Lie N) _).contDiffAt
    exact h2.of_le (WithTop.coe_le_coe.2 le_top)
  have hch : ContDiffAt ℝ 3 (chart (R.a q.2) q.2 U₀) (M 0) := by
    rw [hM0]
    exact R.smooth q.2 U₀
  have heq : (fun h => chart (R.a q.2) q.2 U₀ (M h)) =ᶠ[𝓝 0] Gt R q T A := by
    have hall : ∀ᶠ h in 𝓝 (0 : T → Lie N), ∀ e : q.2,
        expSU (M h e) * expSU (c • A (YMFlow.Lib.Misc.tl q.1 e)) =
          expSU (c • (A (YMFlow.Lib.Misc.tl q.1 e) + h ⟨YMFlow.Lib.Misc.tl q.1 e, hT ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) e.2))⟩)) := by
      refine Filter.eventually_all.2 fun e => ?_
      have ht : Tendsto (fun h : T → Lie N => h ⟨YMFlow.Lib.Misc.tl q.1 e, hT ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) e.2))⟩) (𝓝 0) (𝓝 0) :=
        (continuous_apply _).tendsto' _ _ rfl
      exact ht.eventually (ell_facts hc hN c (A (YMFlow.Lib.Misc.tl q.1 e))).2
    filter_upwards [hall] with h hh
    unfold Gt chart
    rw [YMFlow.Lib.Taylor.term_eq_Orbit]
    unfold termSU
    refine R.dep q.2 _ _ fun e he => ?_
    have he' : e ∈ q.2 := Finset.mem_coe.1 he
    show expSU (extendZero q.2 (M h) e) * expSU ((c • A) (YMFlow.Lib.Misc.tl q.1 e)) =
      expSU ((c • (A + extendZero T h)) (YMFlow.Lib.Misc.tl q.1 e))
    rw [extendZero_of_mem _ he', Pi.smul_apply, hh ⟨e, he'⟩, Pi.smul_apply, Pi.add_apply,
      extendZero_of_mem _ (hT ((YMFlow.Lib.Torus.shiftLinkMap_mem (x := q.1) he')))]
  exact (hch.comp (0 : T → Lie N) hMs).congr_of_eventuallyEq heq.symm

/-- **The chart of a term is `C^3`.** -/
theorem Gt_contDiff {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
    (q : Pt ℤ × Finset (Link ℤ)) {T : Finset (Link ℤ)} (hT : shiftLinks q.1 q.2 ⊆ T)
    (A : Field ℤ (Lie N)) : ContDiff ℝ 3 (Gt R q T A) := by
  refine contDiff_iff_contDiffAt.2 fun h₀ => ?_
  have h1 := Gt_smooth0 hc hN R q hT (A + extendZero T h₀)
  have h2 : ContDiffAt ℝ 3 (fun h : T → Lie N => h - h₀) h₀ :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have h1' : ContDiffAt ℝ 3 (Gt R q T (A + extendZero T h₀)) (h₀ - h₀) := by
    rw [sub_self]
    exact h1
  have h3 := h1'.comp (f := fun h : T → Lie N => h - h₀) h₀ h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
  simp only [Gt, Function.comp_apply]
  rw [add_assoc, ← extendZero_add, add_sub_cancel]

/-- **The derivatives of a term are those of its chart.** -/
theorem dirDeriv_eq_Orbit {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
    (q : Pt ℤ × Finset (Link ℤ)) {T : Finset (Link ℤ)} (hT : shiftLinks q.1 q.2 ⊆ T)
    (A : Field ℤ (Lie N)) {j : ℕ} (hj : j ≤ 3) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv (R.term q) A es Xs =
      iteratedFDeriv ℝ j (Gt R q T A) 0 (fun i => YMFlow.Lib.Misc.rT T (atLink (es i) (Xs i))) := by
  set v : Fin j → (T → Lie N) := fun i => YMFlow.Lib.Misc.rT T (atLink (es i) (Xs i))
  have hfun : (fun t : Fin j → ℝ => R.term q (A + ∑ i, t i • atLink (es i) (Xs i))) =
      Gt R q T A ∘ YMFlow.Lib.Taylor.lineL_Orbit v := by
    funext t
    simp only [Function.comp_apply, Gt]
    refine term_dep R q fun f hf => ?_
    rw [Pi.add_apply, Pi.add_apply, extendZero_of_mem _ (hT hf), lineL_apply]
    simp [v, YMFlow.Lib.Misc.rT, Finset.sum_apply]
  unfold dirDeriv
  rw [hfun, (YMFlow.Lib.Taylor.lineL_Orbit v).iteratedFDeriv_comp_right (Gt_contDiff hc hN R q hT A) 0
    (by exact_mod_cast hj)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, lineL_single]

theorem dirDeriv_one_eq {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
    (q : Pt ℤ × Finset (Link ℤ)) {T : Finset (Link ℤ)} (hT : shiftLinks q.1 q.2 ⊆ T)
    (A : Field ℤ (Lie N)) (e : Link ℤ) (X : Lie N) :
    dirDeriv (R.term q) A ![e] ![X] = fderiv ℝ (Gt R q T A) 0 (YMFlow.Lib.Misc.rT T (atLink e X)) := by
  rw [YMFlow.Lib.Taylor.dirDeriv_eq_Orbit hc hN R q hT A (by norm_num), iteratedFDeriv_one_apply]
  rfl

theorem dirDeriv_two_eq {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
    (q : Pt ℤ × Finset (Link ℤ)) {T : Finset (Link ℤ)} (hT : shiftLinks q.1 q.2 ⊆ T)
    (A : Field ℤ (Lie N)) (e e' : Link ℤ) (X Y : Lie N) :
    dirDeriv (R.term q) A ![e, e'] ![X, Y] =
      fderiv ℝ (fderiv ℝ (Gt R q T A)) 0 (YMFlow.Lib.Misc.rT T (atLink e X)) (YMFlow.Lib.Misc.rT T (atLink e' Y)) := by
  rw [YMFlow.Lib.Taylor.dirDeriv_eq_Orbit hc hN R q hT A (by norm_num), iteratedFDeriv_two_apply]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat ENNReal
open Set Metric
variable {N : ℕ}

theorem tau_eq_iff {Lf : ℕ+} (x : Pt (Torus Lf)) (e : Link ℤ) (e' : Link (Torus Lf)) :
    YMFlow.Lib.SUChart.tau Lf x e = e' → x = e'.1 - proj Lf e.1 := by
  intro h
  have h1 : proj Lf (e.1 + liftPt x) = e'.1 := congrArg Prod.fst h
  rw [YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Torus.proj_liftPt] at h1
  rw [← h1]
  abel

theorem sum_lamW_le {Lf : ℕ+} (e' : Link (Torus Lf)) (X : Finset (Link ℤ)) :
    ∑ x, lamW e' x X ≤ X.card := by
  classical
  have h1 : ∑ x, lamW e' x X =
      ((Finset.univ.filter fun x : Pt (Torus Lf) => ∃ e ∈ X, YMFlow.Lib.SUChart.tau Lf x e = e').card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h1]
  have hsub : (Finset.univ.filter fun x : Pt (Torus Lf) => ∃ e ∈ X, YMFlow.Lib.SUChart.tau Lf x e = e') ⊆
      X.image fun e => e'.1 - proj Lf e.1 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨e, he, hte⟩ := hx
    exact Finset.mem_image.2 ⟨e, he, (tau_eq_iff x e e' hte).symm⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **The local terms on the torus are good**, with constants uniform in the torus. -/
theorem good_W (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ (c : ℝ) (Cj : ℕ → ℝ), 0 < c → ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ (W : LocalTerms N c Cj) (Lf Lc : ℕ+) (e' : Link (Torus Lf)),
      Good (fun Q : EF N Lf Lc => W.onTorus (expField Q.1)) r n (iotaE Lc e') Λ := by
  obtain ⟨r, hr, C, hC, hchart⟩ := YMFlow.Lib.SUChart.exists_chart_bound (N := N) n
  refine ⟨r, hr, fun c Cj hc => ?_⟩
  obtain ⟨K, hK, hKb⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp hc 1
  refine ⟨C * (K * (ENNReal.ofReal (Cj n)).toReal), by positivity, fun W Lf Lc e' => ?_⟩
  have e : (fun Q : EF N Lf Lc => W.onTorus (expField Q.1)) =
      fun Q => ∑ x, ∑' X, chart (W.a X) X 1 (piW x X Q) := funext fun Q => onTorus_eq W Q
  rw [e]
  set M : Finset (Link ℤ) → ℝ := fun X => C * (cNorm (W.a X) X n).toReal with hM
  have hMs : Summable M := (YMFlow.Lib.OneStep.summable_cNorm W n).mul_left C
  have hloc : LocBound (fun X : Finset (Link ℤ) => chart (W.a X) X 1) r n M := by
    intro X v hv
    exact hchart ℤ X (W.a X) (W.dep X) (W.smooth X) 1 (cNorm (W.a X) X n).toReal
      (fun V' m hm => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.Torus.cNorm_ne_top W n X) V' hm) v hv
  have hx : ∀ x ∈ (Finset.univ : Finset (Pt (Torus Lf))),
      Good (fun Q : EF N Lf Lc => ∑' X, chart (W.a X) X 1 (piW x X Q)) r n (iotaE Lc e')
        (∑' X, M X * lamW e' x X) := by
    intro x _
    refine good_comp (π := fun X => piW x X) (fun X => norm_piW_le x X) hloc hMs (iotaE Lc e')
      (fun X Z => norm_piW_iota_le e' x X Z) ?_
    exact Summable.of_nonneg_of_le
      (fun X => mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) (lamW_nonneg e' x X))
      (fun X => mul_le_of_le_one_right (mul_nonneg hC ENNReal.toReal_nonneg) (lamW_le_one e' x X))
      hMs
  refine (Good.sum Finset.univ hx).mono ?_
  have hsx : ∀ x ∈ (Finset.univ : Finset (Pt (Torus Lf))), Summable fun X => M X * lamW e' x X :=
    fun x _ => Summable.of_nonneg_of_le
      (fun X => mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) (lamW_nonneg e' x X))
      (fun X => mul_le_of_le_one_right (mul_nonneg hC ENNReal.toReal_nonneg) (lamW_le_one e' x X))
      hMs
  rw [← Summable.tsum_finsetSum hsx]
  have hcs := YMFlow.Lib.Graphs.summable_card_weight W 1 n
  simp only [pow_one] at hcs
  have hle : ∀ X : Finset (Link ℤ), ∑ x, M X * lamW e' x X ≤ C * ((cNorm (W.a X) X n).toReal * X.card) := by
    intro X
    rw [← Finset.mul_sum, hM]
    simp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_lamW_le e' X)
      ENNReal.toReal_nonneg) hC
  have hsum : Summable fun X : Finset (Link ℤ) => ∑ x, M X * lamW e' x X :=
    summable_sum fun x hx => hsx x hx
  refine (Summable.tsum_le_tsum hle hsum (hcs.mul_left C)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_card_le W n hK.le hKb) hC

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **The functions are good**, with constants uniform in the torus. -/
theorem good_all (K : Construction N ε) (H : HaarChart N) (hc : 0 < c) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (W0 : LocalAction N c Cj) (Lf Lc : ℕ+), (Lf : ℕ) = K.b * Lc →
      ∀ e' : Link (Torus Lf),
      Good (FPhi K W0 (Lf := Lf) (Lc := Lc)) r n (iotaE Lc e') Λ ∧
      Good (FW W0 (Lf := Lf) (Lc := Lc)) r n (iotaE Lc e') Λ ∧
      Good (FJ K.b H (Lf := Lf) (Lc := Lc)) r n (iotaE Lc e') Λ := by
  obtain ⟨r₁, hr₁, hW⟩ := good_W (N := N) n
  obtain ⟨Λ₁, hΛ₁, hW'⟩ := hW c Cj hc
  obtain ⟨r₂, hr₂, Λ₂, hΛ₂, hR⟩ := good_rho K n
  obtain ⟨r₃, hr₃, Λ₃, hΛ₃, hJ⟩ := good_J K.b H n (N := N)
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨r, hr, Λ₁ + Λ₂ + Λ₃, by positivity, fun W0 Lf Lc h e' => ?_⟩
  have hres : ∀ {F : EF N Lf Lc → ℝ} {r' Λ' : ℝ}, r ≤ r' → Good F r' n (iotaE Lc e') Λ' →
      Good F r n (iotaE Lc e') Λ' := fun hle hg =>
    ⟨fun y hy => hg.smooth y (lt_of_lt_of_le hy hle),
      fun y hy => hg.slot y (lt_of_lt_of_le hy hle)⟩
  have h1 := hres (min_le_left _ _) (hW' W0.toLocalTerms Lf Lc e')
  have h2 := hres ((min_le_right _ _).trans (min_le_left _ _)) (hR Lf Lc h e')
  have h3 := hres ((min_le_right _ _).trans (min_le_right _ _)) (hJ Lf Lc e')
  refine ⟨?_, ?_, ?_⟩
  · rw [FPhi_eq]
    exact (h1.add h2).mono (by linarith)
  · exact h1.mono (by linarith)
  · exact h3.mono (by linarith)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- **`Y_j(·, B)` is a polynomial.** -/
theorem contDiff_Yj (K : Construction N ε) (H : HaarChart N) (hc : 0 < c)
    (W : Fin (q + 1) → LocalAction N c Cj) {Lf Lc : ℕ+} (hb : (Lf : ℕ) = K.b * Lc) (j : ℕ)
    (B : Field (Torus Lc) (Lie N)) : ContDiff ℝ ⊤ (fun A : Field (Torus Lf) (Lie N) => torusYj K W H j A B) := by
  obtain ⟨r, hr, Λ, -, hg⟩ := good_all (Cj := Cj) K H hc (j + 2)
  have e' : Link (Torus Lf) := ((0 : Pt (Torus Lf)), (0 : Dir))
  have hsm : ∀ {F : EF N Lf Lc → ℝ}, Good F r (j + 2) (iotaE Lc e') Λ → ∀ m : ℕ, m ≤ j + 2 →
      ContDiffAt ℝ m F 0 :=
    fun g m hm => (g.smooth 0 (by simpa using hr)).of_le (by exact_mod_cast hm)
  have hpair : ContDiff ℝ ⊤ (fun A : Field (Torus Lf) (Lie N) => ((A, B) : EF N Lf Lc)) :=
    contDiff_id.prodMk contDiff_const
  have e : (fun A : Field (Torus Lf) (Lie N) => torusYj K W H j A B) = fun A =>
      taylorCoeff (j + 2) (fun σ => FPhi K (W 0) (σ • ((A, B) : EF N Lf Lc))) +
        ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
          taylorCoeff (j + 2 - 2 * h) (fun σ => FW (W h) (σ • ((A, B) : EF N Lf Lc))) -
        taylorCoeff j (fun σ => FJ K.b H (σ • ((A, B) : EF N Lf Lc))) := funext fun A => yj_eq K W H j A B
  rw [e]
  refine (((contDiff_tc (hsm (hg (W 0) Lf Lc hb e').1 _ le_rfl)).comp hpair).add
    (ContDiff.sum fun h _ => (contDiff_tc (hsm (hg (W h) Lf Lc hb e').2.1 _ (by omega))).comp hpair)).sub
    ((contDiff_tc (hsm (hg (W 0) Lf Lc hb e').2.2 _ (by omega))).comp hpair)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat ENNReal
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- **The a priori bound of `∂_{e'}Y_j`.** -/
theorem ly_bound (K : Construction N ε) (H : HaarChart N) (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Fin (q + 1) → LocalAction N c Cj) (Lf Lc : ℕ+),
      (Lf : ℕ) = K.b * Lc → ∀ (e' : Link (Torus Lf)) (A : Field (Torus Lf) (Lie N))
      (B : Field (Torus Lc) (Lie N)) (j : ℕ), j ≤ n → ∀ L : Lie N →L[ℝ] ℝ,
      HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B) L 0 →
      ∀ Z, |L Z| ≤ C * (1 + ‖((A, B) : EF N Lf Lc)‖) ^ (n + 2) * ‖Z‖ := by
  obtain ⟨r, hr, Λ, hΛ, hg⟩ := good_all (Cj := Cj) K H hc (n + 3)
  refine ⟨Λ * (q + 3), by positivity, fun W Lf Lc hb e' A B j hj L hL Z => ?_⟩
  set P : EF N Lf Lc := (A, B) with hPd
  set ι := iotaE (N := N) Lc e' with hιd
  have hPX : ∀ X, ((A + atLink e' X, B) : EF N Lf Lc) = P + ι X := fun X => by
    simp [hPd, hιd, iotaE_apply, atLink]
  have gΦ := (hg (W 0) Lf Lc hb e').1
  have gW : ∀ h, Good (FW (W h) (Lf := Lf) (Lc := Lc)) r (n + 3) ι Λ := fun h => (hg (W h) Lf Lc hb e').2.1
  have gJ := (hg (W 0) Lf Lc hb e').2.2
  have hsm : ∀ {F : EF N Lf Lc → ℝ}, Good F r (n + 3) ι Λ → ∀ m : ℕ, m ≤ n + 3 → ContDiffAt ℝ m F 0 :=
    fun g m hm => (g.smooth 0 (by simpa using hr)).of_le (by exact_mod_cast hm)
  set I := Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2) with hI
  have e2 : (fun X => torusYj K W H j (A + atLink e' X) B) = fun X =>
      taylorCoeff (j + 2) (fun σ => FPhi K (W 0) (σ • (P + ι X))) +
        ∑ h ∈ I, taylorCoeff (j + 2 - 2 * h) (fun σ => FW (W h) (σ • (P + ι X))) -
        taylorCoeff j (fun σ => FJ K.b H (σ • (P + ι X))) := by
    funext X; rw [yj_eq, hPX]
  have hD : HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B)
      (Ltc (FPhi K (W 0)) P ι (j + 2) + ∑ h ∈ I, Ltc (FW (W h)) P ι (j + 2 - 2 * h) -
        Ltc (FJ K.b H) P ι j) 0 := by
    rw [e2]
    exact ((hasFDerivAt_tc _ (hsm gΦ (j + 2) (by omega)) P ι).fun_add (HasFDerivAt.fun_sum (u := I)
      fun h _ => hasFDerivAt_tc _ (hsm (gW h) (j + 2 - 2 * h) (by omega)) P ι)).fun_sub
      (hasFDerivAt_tc _ (hsm gJ j (by omega)) P ι)
  rw [hL.unique hD]
  simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply]
  set T := Λ * (1 + ‖P‖) ^ (n + 2) * ‖Z‖ with hT
  have hP1 : 1 ≤ 1 + ‖P‖ := by linarith [norm_nonneg P]
  have hle : ∀ k, k ≤ n + 2 → Λ * (1 + ‖P‖) ^ k * ‖Z‖ ≤ T := fun k hk => by
    rw [hT]; gcongr
  have b1 := (abs_Ltc_le gΦ hr hΛ (j + 2) (by omega) P Z).trans (hle _ (by omega))
  have b2 : ∀ h ∈ I, |Ltc (FW (W h)) P ι (j + 2 - 2 * h) Z| ≤ T := fun h _ =>
    (abs_Ltc_le (gW h) hr hΛ _ (by omega) P Z).trans (hle _ (by omega))
  have b3 := (abs_Ltc_le gJ hr hΛ j (by omega) P Z).trans (hle _ (by omega))
  have hT0 : 0 ≤ T := by positivity
  have hIc : (I.card : ℝ) ≤ q + 1 := by
    have := Finset.card_le_univ I
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc |Ltc (FPhi K (W 0)) P ι (j + 2) Z + ∑ h ∈ I, Ltc (FW (W h)) P ι (j + 2 - 2 * h) Z -
        Ltc (FJ K.b H) P ι j Z|
      ≤ |Ltc (FPhi K (W 0)) P ι (j + 2) Z| + ∑ h ∈ I, |Ltc (FW (W h)) P ι (j + 2 - 2 * h) Z| +
        |Ltc (FJ K.b H) P ι j Z| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
    _ ≤ T + ∑ h ∈ I, T + T := by gcongr with h hh; exact b2 h hh
    _ = (2 + I.card) * T := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (q + 3) * T := mul_le_mul_of_nonneg_right (by linarith) hT0
    _ = Λ * (q + 3) * (1 + ‖P‖) ^ (n + 2) * ‖Z‖ := by rw [hT]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem contDiff_Yj_pair (K : Construction N ε) (H : HaarChart N) (hc : 0 < c)
    (W : Fin (q + 1) → LocalAction N c Cj) {Lf Lc : ℕ+} (hb : (Lf : ℕ) = K.b * Lc) (j : ℕ) :
    ContDiff ℝ ⊤ (fun P : EF N Lf Lc => torusYj K W H j P.1 P.2) := by
  obtain ⟨r, hr, Λ, -, hg⟩ := good_all (Cj := Cj) K H hc (j + 2)
  have e' : Link (Torus Lf) := ((0 : Pt (Torus Lf)), (0 : Dir))
  have hsm : ∀ {F : EF N Lf Lc → ℝ}, Good F r (j + 2) (iotaE Lc e') Λ → ∀ m : ℕ, m ≤ j + 2 →
      ContDiffAt ℝ m F 0 :=
    fun g m hm => (g.smooth 0 (by simpa using hr)).of_le (by exact_mod_cast hm)
  have e : (fun P : EF N Lf Lc => torusYj K W H j P.1 P.2) = fun P =>
      taylorCoeff (j + 2) (fun σ => FPhi K (W 0) (σ • P)) +
        ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
          taylorCoeff (j + 2 - 2 * h) (fun σ => FW (W h) (σ • P)) -
        taylorCoeff j (fun σ => FJ K.b H (σ • P)) := funext fun P => yj_eq K W H j P.1 P.2
  rw [e]
  exact ((contDiff_tc (hsm (hg (W 0) Lf Lc hb e').1 _ le_rfl)).add
    (ContDiff.sum fun h _ => contDiff_tc (hsm (hg (W h) Lf Lc hb e').2.1 _ (by omega)))).sub
    (contDiff_tc (hsm (hg (W 0) Lf Lc hb e').2.2 _ (by omega)))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_wterm (W : LocalTerms N c Cj) (β : ℝ) (e e' : Link ℤ) (X X' : Lie N) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      |dirDeriv (fun A => β * W.a t.2 (translate t.1 (expField A))) 0 ![e, e'] ![X, X']| := by
  have hs := YMFlow.Lib.OneStep.coverForm_summable W ![e, e']
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_)
    ((hs.mul_right (‖X‖ * ‖X'‖)).mul_left |β|)
  rw [dirDeriv_wterm, abs_mul, ← Real.norm_eq_abs (derivForm _ _ _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine ((derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e']).le_opNorm
    ![X, X']).trans (le_of_eq ?_)
  simp [Fin.prod_univ_two]

theorem tsum_wterm (W : LocalTerms N c Cj) (β : ℝ) (e e' : Link ℤ) (X X' : Lie N) :
    ∑' t : Pt ℤ × Finset (Link ℤ),
      dirDeriv (fun A => β * W.a t.2 (translate t.1 (expField A))) 0 ![e, e'] ![X, X'] =
      β * W.kernel e e' * inner ℝ X X' := by
  simp only [dirDeriv_wterm]
  rw [tsum_mul_left, ← YMFlow.Lib.OneStep.coverForm_apply one_le_two (YMFlow.Lib.OneStep.coverForm_summable W ![e, e']),
    YMFlow.Lib.Resolvent.coverForm_scalar W (YMFlow.Lib.OneStep.coverForm_eq_hessian' W) (YMFlow.Lib.OneStep.coverForm_summable W), mul_assoc]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem Y0_eq_Y0K (hD : DerivNorm.Stmt N) (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lf Lc : ℕ+} (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) :
    torusYj K W H 0 A B = Y0K K.params Lc Lf (W 0).kernel A B := by
  rw [YMFlow.Lib.Torus.torusYj_zero hD K W H A B hA]
  unfold stepEnergyT Y0K
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, YMFlow.Lib.Torus.energy_K K _ A hA,
    YMFlow.Lib.Torus.energy_T K A B hA]

/-- **`∂_{e'}Y_0 = P_{e'}`** at fields vanishing on the tree, `e'` free. -/
theorem LY0_eq (hD : DerivNorm.Stmt N) (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lf Lc : ℕ+} (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) {e' : Link (Torus Lf)} (he' : ¬ inTreeT K.b e')
    {L : Lie N →L[ℝ] ℝ} (hL : HasFDerivAt (fun X => torusYj K W H 0 (A + atLink e' X) B) L 0) (Z : Lie N) :
    L Z = inner ℝ (Pfield K.params Lc Lf (W 0).kernel A B e') Z := by
  have hA' : ∀ X : Lie N, ∀ e, inTreeT K.b e → (A + atLink e' X) e = 0 := by
    intro X e he
    have hne : e ≠ e' := fun h => he' (h ▸ he)
    simp [hA e he, atLink, hne]
  have h1 : HasDerivAt (fun t : ℝ => torusYj K W H 0 (A + atLink e' (t • Z)) B) (L Z) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • Z) Z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Z
    have hL' : HasFDerivAt (fun X => torusYj K W H 0 (A + atLink e' X) B) L ((0 : ℝ) • Z) := by
      rwa [zero_smul]
    exact hL'.comp_hasDerivAt (0 : ℝ) hlin
  have h2 := hasDerivAt_Y0K K.params Lc Lf (W 0).kernel A B e' Z
  have e : (fun t : ℝ => torusYj K W H 0 (A + atLink e' (t • Z)) B) =
      fun t : ℝ => Y0K K.params Lc Lf (W 0).kernel (A + t • atLink e' Z) B := by
    funext t
    rw [Y0_eq_Y0K hD K W H _ B (hA' (t • Z))]
    congr 2
    simp [atLink, Pi.single_smul]
  rw [e] at h1
  exact h1.unique h2

theorem fderiv_FPhi_zero (K : Construction N ε) (W0 : LocalAction N c Cj) {Lf Lc : ℕ+}
    (hb : (Lf : ℕ) = K.b * Lc) :
    fderiv ℝ (FPhi K W0 (Lf := Lf) (Lc := Lc)) 0 = 0 := by
  have h1 : HasFDerivAt (FW W0 (Lf := Lf) (Lc := Lc)) (0 : EF N Lf Lc →L[ℝ] ℝ) 0 := by
    have h := (YMFlow.Lib.OneStep.psi_hasFDerivAt_zero W0.toLocalTerms Lf).comp (0 : EF N Lf Lc)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : EF N Lf Lc)))
    simp only [Function.comp_def, ContinuousLinearMap.zero_comp] at h
    exact h
  have h2 : HasFDerivAt (fun Q : EF N Lf Lc => rhoSum K Q) (0 : EF N Lf Lc →L[ℝ] ℝ) 0 := by
    have hd : DifferentiableAt ℝ (fun Q : EF N Lf Lc => rhoSum K Q) 0 := by
      obtain ⟨r, hr, Λ, -, hg⟩ := good_rho K 1
      exact ((hg Lf Lc hb ((0 : Pt (Torus Lf)), (0 : Dir))).smooth 0 (by simpa using hr)).differentiableAt
        (by norm_num)
    have := hd.hasFDerivAt
    rwa [fderiv_rhoSum_zero] at this
  rw [FPhi_eq]
  exact (h1.add h2).fderiv.trans (by simp)

/-- **The Taylor estimate of the gradient of `Y^s`.** -/
theorem taylor_Ys (K : Construction N ε) (H : HaarChart N) (hc : 0 < c) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Fin (q + 1) → LocalAction N c Cj) (Lf Lc : ℕ+),
      (Lf : ℕ) = K.b * Lc → ∀ (e' : Link (Torus Lf)) (A : Field (Torus Lf) (Lie N))
      (B : Field (Torus Lc) (Lie N)) (s : ℝ), 0 < s → s ≤ 1 → s * ‖((A, B) : EF N Lf Lc)‖ < r →
      ∃ D : Lie N →L[ℝ] ℝ, HasFDerivAt (fun X => torusYs K W H s (A + atLink e' X) B) D 0 ∧
      ∃ LY : ℕ → (Lie N →L[ℝ] ℝ),
        (∀ j ≤ n, HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B) (LY j) 0) ∧
        ∀ Z, |D Z - ∑ j ∈ Finset.range (n + 1), s ^ j * LY j Z| ≤
          C * s ^ (n + 1) * (1 + ‖((A, B) : EF N Lf Lc)‖) ^ (n + 2) * ‖Z‖ := by
  obtain ⟨r, hr, Λ, hΛ, hg⟩ := good_all (Cj := Cj) K H hc (n + 3)
  refine ⟨r, hr, Λ * (q + 3), by positivity, fun W Lf Lc hb e' A B s hs0 hs1 hsP => ?_⟩
  set P : EF N Lf Lc := (A, B) with hPd
  set ι := iotaE (N := N) Lc e' with hιd
  have hPX : ∀ X, ((A + atLink e' X, B) : EF N Lf Lc) = P + ι X := fun X => by
    simp [hPd, hιd, iotaE_apply, atLink]
  have gΦ := (hg (W 0) Lf Lc hb e').1
  have gW : ∀ h, Good (FW (W h) (Lf := Lf) (Lc := Lc)) r (n + 3) ι Λ := fun h => (hg (W h) Lf Lc hb e').2.1
  have gJ := (hg (W 0) Lf Lc hb e').2.2
  have hsP' : ‖s • P‖ < r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]; exact hsP
  have hd : ∀ {F : EF N Lf Lc → ℝ}, Good F r (n + 3) ι Λ → DifferentiableAt ℝ F (s • P) :=
    fun g => (g.smooth _ hsP').differentiableAt (by norm_num)
  have hsm : ∀ {F : EF N Lf Lc → ℝ}, Good F r (n + 3) ι Λ → ∀ m : ℕ, m ≤ n + 3 → ContDiffAt ℝ m F 0 :=
    fun g m hm => (g.smooth 0 (by simpa using hr)).of_le (by exact_mod_cast hm)
  set I := Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)) with hI
  refine ⟨s⁻¹ ^ 2 • (s • (fderiv ℝ (FPhi K (W 0)) (s • P)).comp ι) +
      ∑ h ∈ I, s ^ (2 * (h : ℕ) - 2) • (s • (fderiv ℝ (FW (W h)) (s • P)).comp ι) -
      s • (fderiv ℝ (FJ K.b H) (s • P)).comp ι, ?_, ?_⟩
  · have e1 : (fun X => torusYs K W H s (A + atLink e' X) B) = fun X =>
        s⁻¹ ^ 2 * FPhi K (W 0) (s • (P + ι X)) +
          ∑ h ∈ I, s ^ (2 * (h : ℕ) - 2) * FW (W h) (s • (P + ι X)) - FJ K.b H (s • (P + ι X)) := by
      funext X; rw [ys_eq, hPX]
    rw [e1]
    exact (((hasFDerivAt_scaled (hd gΦ) ι).const_mul _).add (HasFDerivAt.fun_sum fun h _ =>
      (hasFDerivAt_scaled (hd (gW h)) ι).const_mul _)).sub (hasFDerivAt_scaled (hd gJ) ι)
  refine ⟨fun j => Ltc (FPhi K (W 0)) P ι (j + 2) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
        Ltc (FW (W h)) P ι (j + 2 - 2 * h) - Ltc (FJ K.b H) P ι j, fun j hj => ?_, fun Z => ?_⟩
  · have e2 : (fun X => torusYj K W H j (A + atLink e' X) B) = fun X =>
        taylorCoeff (j + 2) (fun σ => FPhi K (W 0) (σ • (P + ι X))) +
          ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
            taylorCoeff (j + 2 - 2 * h) (fun σ => FW (W h) (σ • (P + ι X))) -
          taylorCoeff j (fun σ => FJ K.b H (σ • (P + ι X))) := by
      funext X; rw [yj_eq, hPX]
    rw [e2]
    exact ((hasFDerivAt_tc _ (hsm gΦ (j + 2) (by omega)) P ι).add (HasFDerivAt.fun_sum fun h _ =>
      hasFDerivAt_tc _ (hsm (gW h) _ (by omega)) P ι)).sub
      (hasFDerivAt_tc _ (hsm gJ j (by omega)) P ι)
  · have hP0 : 0 ≤ ‖P‖ := norm_nonneg _
    have b1 := bound_Phi gΦ hΛ n (by omega) (fun Z => by rw [fderiv_FPhi_zero K (W 0) hb]; rfl) P Z hs0 hsP
    have bW := fun h : Fin (q + 1) => bound_W (gW h) hΛ (2 * (h : ℕ) - 2) n (by omega) P Z hs0.le hs1 hsP
    have bJ := bound_W gJ hΛ 0 n (by omega) P Z hs0.le hs1 hsP
    simp only [pow_zero, one_mul, Nat.zero_le, if_true, Nat.sub_zero] at bJ
    set aΦ := s⁻¹ ^ 2 * (s * fderiv ℝ (FPhi K (W 0)) (s • P) (ι Z))
    set cΦ := ∑ j ∈ Finset.range (n + 1), s ^ j * Ltc (FPhi K (W 0)) P ι (j + 2) Z
    set aW := fun h : Fin (q + 1) => s ^ (2 * (h : ℕ) - 2) * (s * fderiv ℝ (FW (W h)) (s • P) (ι Z))
    set cW := fun h : Fin (q + 1) => ∑ j ∈ Finset.range (n + 1), s ^ j *
      (if 2 * (h : ℕ) - 2 ≤ j then Ltc (FW (W h)) P ι (j - (2 * (h : ℕ) - 2)) Z else 0)
    set aJ := s * fderiv ℝ (FJ K.b H) (s • P) (ι Z)
    set cJ := ∑ j ∈ Finset.range (n + 1), s ^ j * Ltc (FJ K.b H) P ι j Z
    have key : (s⁻¹ ^ 2 • (s • (fderiv ℝ (FPhi K (W 0)) (s • P)).comp ι) +
        ∑ h ∈ I, s ^ (2 * (h : ℕ) - 2) • (s • (fderiv ℝ (FW (W h)) (s • P)).comp ι) -
        s • (fderiv ℝ (FJ K.b H) (s • P)).comp ι) Z -
        ∑ j ∈ Finset.range (n + 1), s ^ j * (Ltc (FPhi K (W 0)) P ι (j + 2) +
          ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
            Ltc (FW (W h)) P ι (j + 2 - 2 * h) - Ltc (FJ K.b H) P ι j) Z =
        (aΦ - cΦ) + ∑ h ∈ I, (aW h - cW h) - (aJ - cJ) := by
      have hsum := sum_W_reindex (q := q) (fun h k => Ltc (FW (W h)) P ι k Z) s n
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        sum_apply, smul_eq_mul] at hsum ⊢
      rw [Finset.sum_sub_distrib]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Finset.mul_sum] at hsum
      rw [hsum]
      simp only [aΦ, cΦ, aW, cW, aJ, cJ]
      ring
    rw [key]
    set T := s ^ (n + 1) * Λ * (1 + ‖P‖) ^ (n + 2) * ‖Z‖ with hT
    have hT0 : 0 ≤ T := by positivity
    have h1 : |aΦ - cΦ| ≤ T := by
      refine b1.trans (le_of_eq_of_le rfl ?_)
      rw [hT]
      have := pow_le_one_add_pow hP0 (le_refl (n + 2))
      calc s ^ (n + 1) * (Λ * ‖P‖ ^ (n + 2) * ‖Z‖) ≤ s ^ (n + 1) * (Λ * (1 + ‖P‖) ^ (n + 2) * ‖Z‖) := by
            gcongr
        _ = _ := by ring
    have h2 : ∀ h, |aW h - cW h| ≤ T := by
      intro h
      refine (bW h).trans ?_
      rw [hT]
      have := pow_le_one_add_pow hP0 (show n - (2 * (h : ℕ) - 2) ≤ n + 2 by omega)
      calc s ^ (n + 1) * (Λ * ‖P‖ ^ (n - (2 * (h : ℕ) - 2)) * ‖Z‖)
          ≤ s ^ (n + 1) * (Λ * (1 + ‖P‖) ^ (n + 2) * ‖Z‖) := by gcongr
        _ = _ := by ring
    have h3 : |aJ - cJ| ≤ T := by
      refine bJ.trans ?_
      rw [hT]
      have := pow_le_one_add_pow hP0 (show n ≤ n + 2 by omega)
      calc s ^ (n + 1) * (Λ * ‖P‖ ^ n * ‖Z‖) ≤ s ^ (n + 1) * (Λ * (1 + ‖P‖) ^ (n + 2) * ‖Z‖) := by
            gcongr
        _ = _ := by ring
    have hI : (I.card : ℝ) ≤ q + 1 := by
      have := Finset.card_le_univ I
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    calc |(aΦ - cΦ) + ∑ h ∈ I, (aW h - cW h) - (aJ - cJ)|
        ≤ |aΦ - cΦ + ∑ h ∈ I, (aW h - cW h)| + |aJ - cJ| := abs_sub _ _
      _ ≤ |aΦ - cΦ| + |∑ h ∈ I, (aW h - cW h)| + |aJ - cJ| := by gcongr; exact abs_add_le _ _
      _ ≤ |aΦ - cΦ| + ∑ h ∈ I, |aW h - cW h| + |aJ - cJ| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ T + ∑ h ∈ I, T + T := by
          gcongr with h hh
          exact h2 h
      _ = (2 + I.card) * T := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (q + 3) * T := mul_le_mul_of_nonneg_right (by linarith) hT0
      _ = _ := by rw [hT]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- **Sums over tuples with decay from an anchor** and polynomial weights, uniformly in the anchor. -/
theorem tuple_poly_bound {c : ℝ} (hc : 0 < c) (k q : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pt ℤ,
    Summable (fun fs : Fin k → Link ℤ => Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
      ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q) ∧
    ∑' fs : Fin k → Link ℤ, Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
      ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q ≤ M * (1 + (pdist x 0 : ℝ)) ^ (q * k) := by
  obtain ⟨K, hK0, hK⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 2) (by positivity) (q * k)
  set a : ℝ := c / (2 * (k + 1)) with ha_def
  have ha : 0 < a := by positivity
  set S : ℝ := ∑' l : Link ℤ, Real.exp (-(a * (pdist l.1 0 : ℝ)))
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K * S ^ k, by positivity, fun x => ?_⟩
  set g : Link ℤ → ℝ := fun l => Real.exp (-(a * (pdist l.1 x : ℝ)))
  have hg0 : ∀ l, 0 ≤ g l := fun l => (Real.exp_pos _).le
  have hg := YMFlow.Lib.Critical.summable_exp_link ha x
  have hdom : ∀ fs : Fin k → Link ℤ, Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
      ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q ≤ (1 + (pdist x 0 : ℝ)) ^ (q * k) * (K * ∏ i, g (fs i)) := by
    intro fs
    set D : ℝ := (YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1) : ℝ)
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hxi : ∀ i, (pdist x (fs i).1 : ℝ) ≤ D := fun i => by
      have := YMFlow.Lib.Series.pdist_le_ptDiam_append ![x] (fun i => (fs i).1) 0 i
      simp only [Matrix.cons_val_zero] at this
      simp only [D]; exact_mod_cast this
    have hfi : ∀ i, (pdist (fs i).1 0 : ℝ) ≤ D + pdist x 0 := fun i => by
      have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (fs i).1 x 0
      rw [YMFlow.Lib.LatticeSym.pdist_comm' (fs i).1 x] at h2
      have : (pdist (fs i).1 0 : ℝ) ≤ (pdist x (fs i).1 : ℝ) + (pdist x 0 : ℝ) := by exact_mod_cast h2
      linarith [hxi i]
    have hx0 : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
    have hprod : ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q ≤ ((1 + (pdist x 0 : ℝ)) * (1 + D)) ^ (q * k) := by
      calc ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q ≤ ∏ _i : Fin k, ((1 + (pdist x 0 : ℝ)) * (1 + D)) ^ q :=
            Finset.prod_le_prod (fun i _ => by positivity) fun i _ => pow_le_pow_left₀ (by positivity)
              (by nlinarith [hfi i]) q
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hexp : Real.exp (-(c * D)) * (1 + D) ^ (q * k) ≤ K * Real.exp (-(c / 2 * D)) := by
      have := hK D hD0
      calc Real.exp (-(c * D)) * (1 + D) ^ (q * k) ≤ Real.exp (-(c * D)) * (K * Real.exp (c / 2 * D)) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = K * Real.exp (-(c / 2 * D)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hexp2 : Real.exp (-(c / 2 * D)) ≤ ∏ i, g (fs i) := by
      simp only [g]
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      calc ∑ i, a * (pdist (fs i).1 x : ℝ) ≤ ∑ _i : Fin k, a * D :=
            Finset.sum_le_sum fun i _ => by
              rw [YMFlow.Lib.LatticeSym.pdist_comm']; exact mul_le_mul_of_nonneg_left (hxi i) ha.le
        _ = k * a * D := by simp; ring
        _ ≤ c / 2 * D := by
            refine mul_le_mul_of_nonneg_right ?_ hD0
            rw [ha_def]
            have hk : (0 : ℝ) < k + 1 := by positivity
            rw [show (k : ℝ) * (c / (2 * (k + 1))) = c / 2 * (k / (k + 1)) by field_simp]
            have : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one hk]; linarith
            nlinarith
    calc Real.exp (-(c * D)) * ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q
        ≤ Real.exp (-(c * D)) * ((1 + (pdist x 0 : ℝ)) ^ (q * k) * (1 + D) ^ (q * k)) := by
          rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = (1 + (pdist x 0 : ℝ)) ^ (q * k) * (Real.exp (-(c * D)) * (1 + D) ^ (q * k)) := by ring
      _ ≤ (1 + (pdist x 0 : ℝ)) ^ (q * k) * (K * ∏ i, g (fs i)) :=
          mul_le_mul_of_nonneg_left (hexp.trans (mul_le_mul_of_nonneg_left hexp2 hK0)) (by positivity)
  have hsg := YMFlow.Lib.Series.summable_pi_prod_TaylorRules g hg hg0 k
  have hsb : Summable fun fs : Fin k → Link ℤ => (1 + (pdist x 0 : ℝ)) ^ (q * k) * (K * ∏ i, g (fs i)) :=
    (hsg.mul_left K).mul_left _
  have hs : Summable (fun fs : Fin k → Link ℤ => Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
      ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q) :=
    Summable.of_nonneg_of_le (fun fs => mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ => by positivity)) hdom hsb
  refine ⟨hs, (hs.tsum_le_tsum hdom hsb).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_mul_left, tsum_pi_prod g hg hg0 k]
  simp only [g, YMFlow.Lib.Critical.tsum_exp_link_shift]
  ring

/-- **The insertion of the cutoff converges to the insertion.** -/
theorem tendsto_insert_cut {G : Field ℤ (Lie N) → ℝ} {x : Pt ℤ} {n : ℕ} {c C : ℝ} (hc : 0 < c)
    (hG : YMFlow.M2.CoeffBound G 0 ![x] n c C) {B : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ}
    (hB : ∀ f, ‖B f‖ ≤ CA * (1 + (pdist f.1 0 : ℝ)) ^ q) :
    Tendsto (fun R : ℕ => YMFlow.M2.taylorInsert G (cutF R B) n) atTop (𝓝 (YMFlow.M2.taylorInsert G B n)) := by
  obtain ⟨M, -, hM⟩ := tuple_poly_bound hc n q
  have hB' : ∀ R f, ‖cutF R B f‖ ≤ CA * (1 + (pdist f.1 0 : ℝ)) ^ q :=
    fun R f => (norm_cutF_le R B f).trans (hB f)
  unfold YMFlow.M2.taylorInsert
  refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence (((hM x).1).mul_left (|C| * CA ^ n))
    (fun fs => ?_) (Eventually.of_forall fun R fs => ?_))
  · refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ R : ℕ in atTop, ∀ i, cutF R B (fs i) = B (fs i) := by
      rw [eventually_all]; exact fun i => cutF_eventually B (fs i)
    filter_upwards [this] with R hR
    simp only [hR]
  · rw [Real.norm_eq_abs]
    exact term_le hG (hB' R) fs

/-- **The insertion is bounded polynomially in the anchor**, for every field bounded by `CA(1+|f|)^q`. -/
theorem abs_insert_le {c : ℝ} (hc : 0 < c) (n q : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ {G : Field ℤ (Lie N) → ℝ} {x : Pt ℤ} {C : ℝ}, YMFlow.M2.CoeffBound G 0 ![x] n c C →
    ∀ {B : Field ℤ (Lie N)} {CA : ℝ}, 0 ≤ CA → (∀ f, ‖B f‖ ≤ CA * (1 + (pdist f.1 0 : ℝ)) ^ q) →
      |YMFlow.M2.taylorInsert G B n| ≤ |C| * CA ^ n * M * (1 + (pdist x 0 : ℝ)) ^ (q * n) := by
  obtain ⟨M, hM0, hM⟩ := tuple_poly_bound hc n q
  refine ⟨M, hM0, fun {G x C} hG {B CA} hCA hB => ?_⟩
  unfold YMFlow.M2.taylorInsert
  have hfact : 0 ≤ (n.factorial : ℝ)⁻¹ ∧ (n.factorial : ℝ)⁻¹ ≤ 1 := ⟨by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)⟩
  have hs := ((hM x).1).mul_left (|C| * CA ^ n)
  have hle : ∀ fs : Fin n → Link ℤ, ‖dirDeriv G 0 fs fun i => B (fs i)‖ ≤ |C| * CA ^ n *
      (Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
        ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q) := fun fs => by
    rw [Real.norm_eq_abs]; exact term_le hG hB fs
  rw [abs_mul, abs_of_nonneg hfact.1]
  calc (n.factorial : ℝ)⁻¹ * |∑' fs : Fin n → Link ℤ, dirDeriv G 0 fs fun i => B (fs i)|
      ≤ 1 * |∑' fs : Fin n → Link ℤ, dirDeriv G 0 fs fun i => B (fs i)| :=
        mul_le_mul_of_nonneg_right hfact.2 (abs_nonneg _)
    _ ≤ ∑' fs : Fin n → Link ℤ, |C| * CA ^ n * (Real.exp (-(c * YMFlow.M2.ptDiam (Fin.append ![x] fun i => (fs i).1))) *
          ∏ i, (1 + (pdist (fs i).1 0 : ℝ)) ^ q) := by
        rw [one_mul, ← Real.norm_eq_abs]
        exact tsum_of_norm_bounded hs.hasSum hle
    _ ≤ |C| * CA ^ n * (M * (1 + (pdist x 0 : ℝ)) ^ (q * n)) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hM x).2 (by positivity)
    _ = _ := by ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem jetI_tendsto {b : ℕ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} (hD : DecayHyp b Ustar)
    {B : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hB : ∀ f, ‖B f‖ ≤ CA * (1 + (pdist f.1 0 : ℝ)) ^ q) (k : ℕ)
    (l : Link ℤ) : Tendsto (fun R : ℕ => jetI Ustar (cutF R B) k l) atTop (𝓝 (jetI Ustar B k l)) := by
  obtain ⟨c₁, C₁, hc₁, hb⟩ := hD k
  unfold jetI
  exact tendsto_finsetSum _ fun α _ => (tendsto_insert_cut hc₁ (hb l α) hB).smul_const _

theorem norm_jetI_le {b : ℕ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} (hD : DecayHyp b Ustar) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {B : Field ℤ (Lie N)} {CA : ℝ}, 0 ≤ CA →
      (∀ f, ‖B f‖ ≤ CA * (1 + (pdist f.1 0 : ℝ)) ^ 1) →
      ∀ l, ‖jetI Ustar B k l‖ ≤ CA ^ k * M * (1 + (pdist l.1 0 : ℝ)) ^ k := by
  obtain ⟨c₁, C₁, hc₁, hb⟩ := hD k
  obtain ⟨M, hM0, hM⟩ := abs_insert_le (N := N) hc₁ k 1
  refine ⟨Fintype.card (LieIdx N) * (|C₁| * M), by positivity, fun {B CA} hCA hB l => ?_⟩
  have hcell : (1 + (pdist (M2.cellZ b l.1) 0 : ℝ)) ^ (1 * k) ≤ (1 + (pdist l.1 0 : ℝ)) ^ k := by
    rw [one_mul]
    have : (pdist (M2.cellZ b l.1) 0 : ℝ) ≤ pdist l.1 0 := by exact_mod_cast pdist_cellZ_le b l.1
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  unfold jetI
  calc ‖∑ α, M2.taylorInsert (Gα Ustar l α) B k • lieBasis N α‖
      ≤ ∑ α, ‖M2.taylorInsert (Gα Ustar l α) B k • lieBasis N α‖ := norm_sum_le _ _
    _ ≤ ∑ _α : LieIdx N, |C₁| * CA ^ k * M * (1 + (pdist l.1 0 : ℝ)) ^ k := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul, (lieBasis N).orthonormal.1 α, mul_one, Real.norm_eq_abs]
        refine (hM (hb l α) hCA hB).trans ?_
        exact mul_le_mul_of_nonneg_left hcell (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end YMFlow.Lib.Taylor
