module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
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
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus08

/-!
# YMFlow.Lib.Taylor.Taylor35

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Rho`
- `YMFlow.M2.Proofs.CriticalField.CutEq`
- `YMFlow.M2.Proofs.CriticalField.Brk`
- `YMFlow.M2.Proofs.CriticalField.Stat`
- `YMFlow.M2.Proofs.CriticalField.Exact`
- `YMFlow.M2.Proofs.CriticalField.Lin`
- `YMFlow.M2.Proofs.CriticalField.One`
- `YMFlow.M2.Proofs.CriticalField.Hyp`
- `YMFlow.M2.Proofs.LaplaceRadius.QHess`
- `YMFlow.M2.Proofs.LaplaceAsymp.Hess0`
- `YMFlow.M2.Proofs.FormalTorus.SB.Seed`
- `YMFlow.M2.Proofs.TorusMoment.Hess`
- `YMFlow.M2.Proofs.BypartsP.TaylorY2`
- `YMFlow.M2.Proofs.CriticalField.CutTaylor2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The gradient equation** at a stationary field. -/
theorem grad_eq (K : Construction N ε) (W0 : LocalAction N c Cj) (V U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (hst : HasDerivAt (fun s : ℝ => PhiDiffZ K W0 V U (expMul (s • atLink e Y) U)) 0 0)
    (hdiff : ∀ f ∈ Fbox e (K.R₀ * K.b),
      DifferentiableAt ℝ (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) U)) 0) :
    ∑' q : Pt ℤ × Finset (Link ℤ), gterm (W0.a q.2) q.2 q.1 U e Y +
      ∑ f ∈ Fbox e (K.R₀ * K.b), gterm (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) U e Y = 0 := by
  have hW := hasDerivAt_diff W0.toLocalTerms U e Y
  have hsum : (fun s : ℝ => ∑' f, rhoT K V U e Y f s) =
      fun s => ∑ f ∈ Fbox e (K.R₀ * K.b), rhoT K V U e Y f s :=
    funext fun s => tsum_eq_sum fun f hf => rhoT_eq_zero K V U e Y f hf s
  have hR : HasDerivAt (fun s : ℝ => ∑' f, rhoT K V U e Y f s)
      (∑ f ∈ Fbox e (K.R₀ * K.b), gterm (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) U e Y) 0 := by
    rw [hsum]
    exact HasDerivAt.fun_sum (u := Fbox e (K.R₀ * K.b)) (A := fun f s => rhoT K V U e Y f s)
      fun f hf => gterm_hasDerivAt_of (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (dep_gρ K (V f) f.2) (coarseZ K.b f.1) U e Y
        (hdiff f hf)
  have h := hW.add hR
  exact (hst.unique h).symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The gradient equation along the cutoff curve**, at a time `t` with `tA` small and `a(t)` small. -/
theorem cut_grad {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    {η₁ : ℝ} (hη₁ : ∀ Z : Lie N, ‖Z‖ < η₁ → absSU (expSU Z) < r')
    {δ' : ℝ} (hJ : ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ' →
        ContDiffAt ℝ 1 (Gc f S U₀) (0, a₀))
    (A : Linf N) (e : Link ℤ) (he : ¬ inTree K.b e) (Y : Lie N) (t : ℝ)
    (ht1 : ‖t • A‖ < min r' η₁) (ht2 : ‖Lg (t • A)‖ < δ')
    (ht3 : ∀ f ∈ Fbox e (K.R₀ * K.b), DifferentiableAt ℝ (Rρ K f.2 (A f))
      (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (Lg (t • A))))) :
    ∑' q : Pt ℤ × Finset (Link ℤ),
        phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (piL q.2 q.1 (Lg (t • A))) +
      ∑ f ∈ Fbox e (K.R₀ * K.b), Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
        (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (Lg (t • A))) = 0 := by
  set V : Field ℤ (SU N) := expField fun f => (t • A) f with hVdef
  have hVf : ∀ f, V f = expSU (t • A f) := fun f => rfl
  have hV : ∀ f, absSU (V f) ≤ r' := by
    intro f
    refine (hη₁ _ ?_).le
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (t • A) f).trans_lt (ht1.trans_le (min_le_right _ _))
  have hball : t • A ∈ Metric.ball (0 : Linf N) r' := by
    rw [mem_ball_zero_iff]; exact ht1.trans_le (min_le_left _ _)
  set a : Field ℤ (Lie N) := fun l => Lg (t • A) l with ha
  have hU : Ustar V = expMul a 1 := by
    funext l
    simp only [expMul, Pi.one_apply, mul_one, ha]
    rw [hC.eq _ hball l]
    exact (hC.explog _ (hC.small V hV l)).symm
  have hcrit := hC.crit V hV
  have hpi : ∀ (S : Finset (Link ℤ)) (p : Pt ℤ), piL S p (Lg (t • A)) = rB S p a := fun S p => rfl
  have hDρ : ∀ f ∈ Fbox e (K.R₀ * K.b), DifferentiableAt ℝ (Rρ K f.2 (A f))
      (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a)) := fun f hf => by
    rw [← hpi]; exact ht3 f hf
  have hdiff : ∀ f ∈ Fbox e (K.R₀ * K.b),
      DifferentiableAt ℝ (chart (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) (Ustar V))) 0 := by
    intro f hf
    rw [hU, chart_translate _ _ (dep_gρ K _ f.2)]
    have h1 : (fun w => Gc (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1)
        (w, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a)) =
        Rρ K f.2 (A f) ∘ fun w => (t, (w, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a)) := by
      funext w; rw [hVf]; rfl
    rw [h1]
    have hc : DifferentiableAt ℝ (fun w : YMFlow.Lib.Taylor.XB K → Lie N => (t, (w, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) a))) 0 := by
      fun_prop
    exact (hDρ f hf).comp (0 : YMFlow.Lib.Taylor.XB K → Lie N) hc
  have hg := grad_eq K W0 V (Ustar V) e Y (hcrit.2.2 e he Y) hdiff
  have hW : ∀ q : Pt ℤ × Finset (Link ℤ), gterm (W0.a q.2) q.2 q.1 (Ustar V) e Y =
      phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (piL q.2 q.1 (Lg (t • A))) := by
    intro q
    have hn : ‖rB q.2 q.1 a‖ < δ' := by
      rw [← hpi]; exact (norm_piL_apply_le q.2 q.1 _).trans_lt ht2
    have hD := (hJ q.2 (W0.a q.2) (W0.dep q.2) (W0.smooth q.2) (translate q.1 1) _ hn).differentiableAt
      one_ne_zero
    rw [hU, gterm_eq_phiT _ _ (W0.dep q.2) q.1 a 1 e Y hD, hpi]
    rfl
  have hR : ∀ f ∈ Fbox e (K.R₀ * K.b), gterm (gρ K (V f) f.2) (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (Ustar V) e Y =
      Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (Lg (t • A))) := by
    intro f hf
    rw [hU, hVf, gterm_rho_eq K f.2 (A f) t (coarseZ K.b f.1) a e Y (hDρ f hf), hpi]
  rw [tsum_congr hW, Finset.sum_congr rfl hR] at hg
  exact hg

/-- **The second-derivative equation** at the flat field, from the linearized equation. -/
theorem hess_eq_zero {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (A : Link ℤ → Lie N) (e : Link ℤ) (he : ¬ inTree K.b e) (Y : Lie N) {d : Field ℤ (Lie N)} {M : ℝ} {n : ℕ}
    (hM0 : 0 ≤ M) (hd : ∀ l : Link ℤ, ‖d l‖ ≤ M * (1 + (pdist l.1 0 : ℝ)) ^ n)
    (hlin : ∑' q : Pt ℤ × Finset (Link ℤ), fderiv ℝ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0
        (rB q.2 q.1 d) +
      ∑ f ∈ Fbox e (K.R₀ * K.b), fderiv ℝ (Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)) 0
        ((0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) d) = 0) :
    ∑' q : Pt ℤ × Finset (Link ℤ), iteratedFDeriv ℝ 2 (chart (W0.a q.2) q.2 1) 0 ![rv q.2 q.1 e Y, rB q.2 q.1 d] +
      ∑ f ∈ Fbox e (K.R₀ * K.b), iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
        ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) d] = 0 := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) 2
  obtain ⟨δ, C, hδ, -, hJ⟩ := jet_bound (N := N) 2
  set Z := K2 L Y (d e) with hZ
  have hW : ∀ q : Pt ℤ × Finset (Link ℤ),
      fderiv ℝ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0 (rB q.2 q.1 d) =
        iteratedFDeriv ℝ 2 (chart (W0.a q.2) q.2 1) 0 ![rv q.2 q.1 e Y, rB q.2 q.1 d] +
          gterm (W0.a q.2) q.2 q.1 1 e Z := by
    intro q
    have hG : ContDiffAt ℝ 2 (Gc (W0.a q.2) q.2 1) 0 :=
      (hJ q.2 (W0.a q.2) (W0.dep q.2) (W0.smooth q.2) 1 0 (by rw [norm_zero]; exact hδ)).1
    have hf : ContDiffAt ℝ 2 (chart (W0.a q.2) q.2 1) 0 :=
      (W0.smooth q.2 1).of_le (WithTop.coe_le_coe.2 le_top)
    rw [fderiv_phiT _ _ _ hG, gc_bch hL hLc q.2 (W0.a q.2) (W0.dep q.2) 1 hf, K2_rv]
    rfl
  have hR : ∀ f ∈ Fbox e (K.R₀ * K.b),
      fderiv ℝ (Ψρ K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)) 0 ((0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) d) =
        iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
          ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) d] +
          gterm (gρ K ((1 : Field ℤ (SU N)) f) f.2) (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 1 e Z := by
    intro f _
    rw [fderiv_Ψρ, gc_bch hL hLc (YMFlow.Lib.Taylor.XB K) (gρ K 1 f.2) (dep_gρ K 1 f.2) 1 (contDiffAt_chart_gρ K f.2 2), K2_rv]
    rfl
  have hst : HasDerivAt (fun s : ℝ => PhiDiffZ K W0 1 1 (expMul (s • atLink e Z) 1)) 0 0 := by
    have h := (hC.crit 1 fun f => by rw [Pi.one_apply, YMFlow.Lib.SUChart.absSU_one' hN]; exact hC.r'_pos.le).2.2 e he Z
    rwa [hC.one] at h
  have hg := grad_eq K W0 1 1 e Z hst fun f _ =>
    (contDiffAt_chart_gρ K f.2 1).differentiableAt one_ne_zero
  have hsB : Summable fun q : Pt ℤ × Finset (Link ℤ) => gterm (W0.a q.2) q.2 q.1 1 e Z :=
    Summable.of_norm_bounded ((summable_wq W0.toLocalTerms 1 0 e).mul_right ‖Z‖) fun q => by
      rw [Real.norm_eq_abs]; exact abs_gterm_W W0.toLocalTerms 1 e Z q
  have hsF := summable_lin_W W0.toLocalTerms e Y hM0 hd
  have hsD : Summable fun q : Pt ℤ × Finset (Link ℤ) =>
      iteratedFDeriv ℝ 2 (chart (W0.a q.2) q.2 1) 0 ![rv q.2 q.1 e Y, rB q.2 q.1 d] :=
    (hsF.sub hsB).congr fun q => by rw [hW q]; ring
  rw [tsum_congr hW, Finset.sum_congr rfl hR, hsD.tsum_add hsB, Finset.sum_add_distrib] at hlin
  linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem W_part (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (b : ℕ) (e : Link ℤ) (Y : Lie N)
    (h : HasDerivAt (fun s : ℝ => W.diff (magField X (t / (b : ℝ) ^ 2))
      (expMul (s • atLink e Y) (magField X (t / (b : ℝ) ^ 2)))) 0 0) :
    HasDerivAt (fun s : ℝ => W.diff (magTilde b X t) (expMul (s • atLink e Y) (magTilde b X t))) 0 0 := by
  have hg : gT b X (t / (b : ℝ) ^ 2) e.1 e.1 = 1 := mul_inv_cancel _
  have : (fun s : ℝ => W.diff (magTilde b X t) (expMul (s • atLink e Y) (magTilde b X t))) =
      fun s : ℝ => W.diff (magField X (t / (b : ℝ) ^ 2))
        (expMul (s • atLink e Y) (magField X (t / (b : ℝ) ^ 2))) := by
    funext s
    rw [magTilde_gT b X t e.1, YMFlow.Lib.Torus.expMul_gauge _ _ _ _ _ hg, YMFlow.Lib.Torus.diff_gauge]
  rw [this]; exact h

/-- **`Ũ^{(t)}` is a critical point of `Φ(·,U^{(t)})`** (l.criticalfield (iii), 11:186, 11:244), for every local
action, with one `t₀` for all `X`. -/
theorem stationary (K : Construction N ε) (hI : M2.Image.Stmt N ε K) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ t : ℝ, |t| ≤ t₀ →
      ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj),
        IsStationaryZ K W (magField X t) (magTilde K.b X t) := by
  obtain ⟨t₁, ht₁, hI⟩ := hI
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η, hη, hηA⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN K.δ₀_pos
  refine ⟨min t₁ (η / 2), lt_min ht₁ (by positivity), fun X hX t ht c Cj W => ?_⟩
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hb2 : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
    nlinarith
  have hsle : |t / (K.b : ℝ) ^ 2| ≤ |t| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (K.b : ℝ) ^ 2)]
    exact div_le_self (abs_nonneg t) hb2
  have ht1 : |t| ≤ t₁ := ht.trans (min_le_left _ _)
  have ht2 : |t| ≤ η / 2 := ht.trans (min_le_right _ _)
  have hsmall : absSU (expSU ((t / (K.b : ℝ) ^ 2) • X)) ≤ K.δ₀ := by
    refine (hηA _ ?_).le
    rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
    linarith
  refine ⟨fun e he => magTilde_tree K.b hb X t e he, fun e _ Y => ?_⟩
  have hW := W_part W X t K.b e Y ((hI X hX (t / (K.b : ℝ) ^ 2) (hsle.trans ht1)).2 c Cj W e Y)
  have hR := rho_part K X t hsmall (hI X hX t ht1).1 e Y
  have h := hW.add hR
  rw [add_zero] at h
  exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The W-part of the gradient vanishes along `Ũ^{(t)}` (l.image (ii), `W_part`). -/
theorem exact_grad (K : Construction N ε) (hI : M2.Image.Stmt N ε K) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ t : ℝ, |t| < t₁ →
      ∀ (W : LocalAction N c Cj) (e : Link ℤ) (Y : Lie N),
        ∑' q : Pt ℤ × Finset (Link ℤ), gterm (W.a q.2) q.2 q.1 (magTilde K.b X t) e Y = 0 := by
  obtain ⟨t₀, ht₀, hI⟩ := hI
  refine ⟨t₀, ht₀, fun X hX t ht W e Y => ?_⟩
  have hb2 : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
    nlinarith
  have hsle : |t / (K.b : ℝ) ^ 2| ≤ |t| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (K.b : ℝ) ^ 2)]
    exact div_le_self (abs_nonneg t) hb2
  have h := W_part W X t K.b e Y ((hI X hX (t / (K.b : ℝ) ^ 2) (hsle.trans ht.le)).2 c Cj W e Y)
  exact (hasDerivAt_diff W.toLocalTerms (magTilde K.b X t) e Y).unique h

/-- **The exact equation** for the W-part: `Σ_q [tⁿ] φ_q(t rB_q Ã) = 0`. -/
theorem exact_W (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (W : LocalAction N c Cj) (e : Link ℤ) (Y : Lie N) (n : ℕ) :
    ∑' q : Pt ℤ × Finset (Link ℤ), taylorCoeff n (fun t =>
      phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (t • rB q.2 q.1 (aT K.b X))) = 0 := by
  obtain ⟨t₁, ht₁, hg⟩ := exact_grad (c := c) (Cj := Cj) K hI
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  obtain ⟨δ, C, hδ, hC, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 1 n
  obtain ⟨δ', C', hδ', -, hJ⟩ := jet_bound (N := N) 1
  -- the terms near every `t₀`
  have key : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ),
      (fun t => gterm (W.a q.2) q.2 q.1 (magTilde K.b X t) e Y) =ᶠ[𝓝 t₀]
        fun t => phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) ![(rv q.2 q.1 e Y, 0)]
          ((t - t₀) • rB q.2 q.1 (aT K.b X)) := by
    intro q t₀
    have hcn : Continuous fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (aT K.b X)‖ := by fun_prop
    have hc : Tendsto (fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (aT K.b X)‖) (𝓝 t₀) (𝓝 0) := by
      simpa using hcn.tendsto t₀
    filter_upwards [hc.eventually (gt_mem_nhds hδ')] with t ht
    have hD := (hJ q.2 (W.a q.2) (W.dep q.2) (W.smooth q.2) (translate q.1 (magTilde K.b X t₀))
      (rB q.2 q.1 ((t - t₀) • aT K.b X)) (by rw [rB_smul]; exact ht)).1.differentiableAt one_ne_zero
    rw [magTilde_shift K.b X t t₀, gterm_eq_phiT _ _ (W.dep q.2) _ _ _ _ _ hD, rB_smul]
  have hcd : ∀ (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ),
      ContDiffAt ℝ n (phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) ![(rv q.2 q.1 e Y, 0)]) 0 :=
    fun q t₀ => (hW W.toLocalTerms q.2 _ _ 0 (by rw [norm_zero]; exact hδ) n le_rfl).1
  -- the bounds
  have hpe : (0 : ℝ) ≤ (pdist e.1 0 : ℝ) := Nat.cast_nonneg _
  have hu : ∀ i ≤ n, Summable (fun q => C * ‖Y‖ * (3 * (pdist e.1 0 : ℝ) + 3) ^ i *
      wq W.toLocalTerms (1 + n) (4 * (1 + n) + i) e q) := fun i _ =>
    (summable_wq W.toLocalTerms (1 + n) (4 * (1 + n) + i) e).mul_left _
  have hbd : ∀ i ≤ n, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ t₀ : ℝ,
      |iteratedDeriv i (fun t => gterm (W.a q.2) q.2 q.1 (magTilde K.b X t) e Y) t₀| ≤
        C * ‖Y‖ * (3 * (pdist e.1 0 : ℝ) + 3) ^ i * wq W.toLocalTerms (1 + n) (4 * (1 + n) + i) e q := by
    intro i hi q t₀
    rw [(key q t₀).iteratedDeriv_eq i]
    refine (abs_iteratedDeriv_line_le (hcd q t₀) _ t₀ hi).trans ?_
    have h2 := (hW W.toLocalTerms q.2 (translate q.1 (magTilde K.b X t₀)) ![(rv q.2 q.1 e Y, 0)] 0
      (by rw [norm_zero]; exact hδ) i hi).2
    have hβ : ∏ j : Fin 1, ‖(![(rv q.2 q.1 e Y, 0)] : Fin 1 → (q.2 → Lie N) × (q.2 → Lie N)) j‖ =
        ‖rv q.2 q.1 e Y‖ := by
      simp [Prod.norm_def]
    rw [hβ] at h2
    have hd0 : (0 : ℝ) ≤ (dOrigin q.2 : ℝ) := Nat.cast_nonneg _
    have hcn : 0 ≤ (cNorm (W.a q.2) q.2 (1 + n)).toReal := ENNReal.toReal_nonneg
    by_cases he : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
    · have hw := norm_rB_aT_le K.b hb X hX q.2 q.1 e he
      have hrv := norm_rv_le q.2 q.1 e Y
      have hwq : wq W.toLocalTerms (1 + n) (4 * (1 + n) + i) e q =
          (1 + (dOrigin q.2 : ℝ)) ^ (4 * (1 + n) + i) * (cNorm (W.a q.2) q.2 (1 + n)).toReal := if_pos he
      have hD := h2.trans (mul_le_mul_of_nonneg_left hrv (by positivity))
      have hwi := pow_le_pow_left₀ (norm_nonneg _) hw i
      rw [hwq]
      have hA : 0 ≤ C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (1 + n)) * (cNorm (W.a q.2) q.2 (1 + n)).toReal) * ‖Y‖ := by
        positivity
      have hM := mul_le_mul hD hwi (pow_nonneg (norm_nonneg _) i) hA
      refine hM.trans (le_of_eq ?_)
      rw [mul_pow, pow_add]; ring
    · have h0 : rv q.2 q.1 e Y = 0 := rv_eq_zero q.2 q.1 e Y he
      have hn0 : ‖rv q.2 q.1 e Y‖ = 0 := by rw [h0, norm_zero]
      rw [hn0, mul_zero] at h2
      have h3 := le_antisymm h2 (norm_nonneg _)
      rw [h3, zero_mul]
      exact mul_nonneg (by positivity) (wq_nonneg _ _ _ _ _)
  have hcont : ∀ q : Pt ℤ × Finset (Link ℤ),
      ContDiffOn ℝ n (fun t => gterm (W.a q.2) q.2 q.1 (magTilde K.b X t) e Y) (Ioo (-t₁) t₁) :=
    fun q t₀ _ => ((contDiffAt_line (hcd q t₀) _ t₀).congr_of_eventuallyEq (key q t₀)).contDiffWithinAt
  have hT := taylorCoeff_tsum (neg_lt_zero.2 ht₁) ht₁ hcont _ hu fun i hi q t₀ _ => hbd i hi q t₀
  have h0 : (fun t => ∑' q : Pt ℤ × Finset (Link ℤ), gterm (W.a q.2) q.2 q.1 (magTilde K.b X t) e Y) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 ht₁) ht₁] with t ht
    exact hg X hX t (abs_lt.2 ⟨ht.1, ht.2⟩) W e Y
  rw [YMFlow.Lib.Misc.taylorCoeff_congr h0, taylorCoeff_zero_fun] at hT
  rw [hT]
  refine tsum_congr fun q => YMFlow.Lib.Misc.taylorCoeff_congr ?_ n
  have h1 : (fun t : ℝ => phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (t • rB q.2 q.1 (aT K.b X))) =
      fun t => phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X 0)) ![(rv q.2 q.1 e Y, 0)]
        ((t - 0) • rB q.2 q.1 (aT K.b X)) := by
    funext t; simp only [sub_zero, magTilde_zero]; rfl
  rw [h1]
  exact (key q 0).symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The exact equations as jet polynomials of `𝔟`.** -/
theorem exact_polyJ (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (e : Link ℤ) (Y : Lie N) {n : ℕ} (hn : 1 ≤ n) :
    ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
        (fun k => rB q.2 q.1 (bJ K.b X k)) n +
      ∑ f ∈ Fbox e (K.R₀ * K.b), polyJ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k))) n = 0 := by
  have hW : ∀ q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
      (fun k => rB q.2 q.1 (bJ K.b X k)) n = taylorCoeff n (fun t =>
        phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)] (t • rB q.2 q.1 (aT K.b X))) := by
    intro q
    rw [polyJ_line hn]
    congr 1
    funext k
    exact rB_bJ _ _ _ _ k
  have hR : ∀ f ∈ Fbox e (K.R₀ * K.b), polyJ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
      (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k))) n = 0 := by
    intro f _
    have e1 : (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k))) =
        fun k => if k = 1 then ((1 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)) else 0 := by
      funext k; unfold bJ; split_ifs <;> rfl
    rw [e1, ← polyJ_line hn]
    have e2 : (fun t : ℝ => Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
        (t • ((1 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)))) =
        fun t => Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
          (t, t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)) := by
      funext t; simp [Prod.smul_mk]
    rw [e2, YMFlow.Lib.Misc.taylorCoeff_congr (rho_exact K hI X hX e Y f) n, taylorCoeff_zero_fun]
  rw [tsum_congr hW, exact_W K hI X hX W0 e Y n, Finset.sum_eq_zero hR, add_zero]

/-- `Ã` vanishes on the tree (`Ũ^{(t)}` is one there, l.image). -/
theorem aT_tree (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (l : Link ℤ) (hl : inTree K.b l) : aT K.b X l = 0 := by
  obtain ⟨t₀, ht₀, hs⟩ := stationary K hI
  rw [← magTildeA1_eq]
  have hev : (fun t => logSU (magTilde K.b X t l)) =ᶠ[𝓝 0] fun _ => (0 : Lie N) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ht₀] with t ht
    have ht' : |t| ≤ t₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le
    rw [(hs X hX t ht' c Cj W0).1 l hl, YMFlow.Lib.SUChart.logSU_one]
  unfold magTildeA1
  rw [hev.deriv_eq, deriv_const]

theorem bJ_tree (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (k : ℕ) (l : Link ℤ) (hl : inTree K.b l) : bJ K.b X k l = 0 := by
  unfold bJ
  split_ifs
  · exact aT_tree K hI W0 X hX l hl
  · rfl

/-- The flat field is critical for `V = 1` (l.image at `t = 0`). -/
theorem crit_one (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) {r : ℝ}
    (hr : 0 ≤ r) (X : Lie N) (hX : ‖X‖ = 1) : IsCriticalZ K W0 r 1 1 := by
  obtain ⟨t₀, ht₀, hs⟩ := stationary K hI
  have h := hs X hX 0 (by rw [abs_zero]; exact ht₀.le) c Cj W0
  have hm : magField X 0 = (1 : Field ℤ (SU N)) := by
    funext f; rw [YMFlow.Lib.Misc.magField_th1, zero_mul, zero_smul, YMFlow.Lib.SUChart.expSU_zero']; rfl
  rw [hm, magTilde_zero] at h
  refine ⟨⟨fun _ _ => rfl, fun _ _ => ?_⟩, h⟩
  rw [Pi.one_apply, YMFlow.Lib.SUChart.absSU_one' (lt_of_lt_of_le (by norm_num) K.two_le_N)]; exact hr

/-- The data of the jet argument for a critical family. -/
theorem jet_hyps {K : Construction N ε} (hI : M2.Image.Stmt N ε K) {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : M2.CritField.Body K W0 r r') (hB : M2.CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r r' Ustar Cst Lst) :
    (∃ Lg : Linf N → Linf N, CutHyp K W0 r r' Ustar Lg) ∧ DecayHyp K.b Ustar ∧
    IsInvExpZ (fun p p' => (critHessZ K W0 1 1 p p' : ℂ)) (fun p p' => (Cst 1 p p' : ℂ)) ∧
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ p p' : FreeLinkZ K.b N, |critHessZ K W0 1 1 p p'| ≤
      C₁ * Real.exp (-(c₁ * pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b p'.1.1.1))) := by
  obtain ⟨cH, -, hV, hsl, -, hSm, -⟩ := hF
  have h1 : Ustar 1 = 1 := by
    obtain ⟨⟨U, -, hU⟩, -⟩ := hV 1 (abs_one_le K hr')
    rw [hU _ (hfam 1 (abs_one_le K hr')).1.1, hU _ (crit_one K hI W0 hr.le X hX)]
  have hcrit : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → IsCriticalZ K W0 r V (Ustar V) :=
    fun V hv => (hfam V hv).1.1
  obtain ⟨Lg, hLg, hLe⟩ := (hSm Ustar Cst fun V hv => (hfam V hv).1).1
  have hC : CutHyp K W0 r r' Ustar Lg :=
    { r'_pos := hr'
      crit := hcrit
      small := fun V hv => (hV V hv).2.1 _ (hcrit V hv)
      explog := hexp
      smooth := hLg
      eq := hLe
      slice := fun l α k => hsl Ustar hcrit 1 (abs_one_lt K hr') l α k
      one := h1 }
  refine ⟨⟨Lg, hC⟩, fun k => ?_, ?_, ?_⟩
  · obtain ⟨c₁, C₁, hc₁, hBZ, -⟩ := hB.2.1 k
    exact ⟨c₁, C₁, hc₁, fun l α => (hBZ Ustar Cst Lst hfam 1 (abs_one_lt K hr')).1 l α⟩
  · have h := (hfam 1 (abs_one_le K hr')).1.2.2
    rwa [h1] at h
  · obtain ⟨c₁, C₁, hc₁, hBZ, -⟩ := hB.2.1 0
    exact ⟨c₁, C₁, hc₁, hess_flat_decay h1
      (fun p p' => ((hBZ Ustar Cst Lst hfam 1 (abs_one_lt K hr')).2 p p').1) hc₁⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable (K : Construction N ε)

/-- `(T̄ c)_{(0, f.2)}` for the restriction `c = π_f D` is `Σ_e T̄(f, e) D_e`. -/
theorem Tbar_piQ {Lc Lf : ℕ+} (f : Link (Torus Lc)) (D : Field (Torus Lf) (Lie N)) :
    Tbar K.b K.r K.R₀ K.ψ (extendZero (XB K) (YMFlow.Lib.Torus.piQ K f D)) ((0 : Pt ℤ), f.2) =
      ∑ e, TbT K.params Lc Lf f e • D e := by
  rw [YMFlow.Lib.Misc.Tbar_local K f.2 _ (translate (coarseZ K.b (liftPt f.1)) (periodic Lf D))
    (fun g hg => by rw [extendZero_mem _ hg]; rfl)]
  rw [← TbarM_eq_Tbar, YMFlow.Lib.Misc.TbarM_translate]
  have h1 : periodic Lf D =
      fun g => ∑ e : Link (Torus Lf), (periodic Lf (Pi.single e (1 : ℝ)) g) • D e := by
    funext g
    simp [periodic, Pi.single_apply]
  rw [h1, YMFlow.Lib.Misc.TbarM_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [TbarM_smul]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} (K : Construction N ε)
variable {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (Lc : ℕ+)

/-- The linear map `(A, B) ↦ (π_f A, B_f)`. -/
def pairL (f : Link (Torus Lc)) :
    Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) →L[ℝ] Cc K × Lie N :=
  ((YMFlow.Lib.Torus.piQ K f).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj f).comp (ContinuousLinearMap.snd ℝ _ _))

theorem pairL_apply (f : Link (Torus Lc))
    (w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) :
    pairL K Lc f w = (YMFlow.Lib.Torus.piQ K f w.1, w.2 f) := rfl

/-- `F(A, B) = W_0^Λ(exp A) + Σ_f H_{f.2}(π_f A, B_f)`. -/
def Fphi (w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) : ℝ :=
  W0.onTorus (expField w.1) + ∑ f, YMFlow.Lib.Torus.Hq K f.2 (pairL K Lc f w)

theorem Fphi_zero : Fphi K W0 Lc 0 = 0 := by
  unfold Fphi
  simp only [Prod.fst_zero, expField_zero, onTorus_one, map_zero, zero_add]
  exact Finset.sum_eq_zero fun f _ => YMFlow.Lib.Torus.Hq_zero K f.2

theorem torusPhi_eq_Fphi (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    torusPhi K W0 (expField A) (expField B) = Fphi K W0 Lc (A, B) := by
  rw [YMFlow.Lib.Torus.torusPhi_eq, YMFlow.Lib.Torus.chiQ_eq]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable (K : Construction N ε)
variable {K}

/-- `D²χ_0(0)[D, D] = Σ_f |Σ_e T̄(f, e) D_e|²`. -/
theorem chiQ_hess_zero {r M : ℝ} (hH : YMFlow.Lib.Torus.HqBound K r M) (hr : 0 < r) {Lc : ℕ+}
    (D : Field (Torus (K.fineSide Lc)) (Lie N)) :
    iteratedFDeriv ℝ 2 (YMFlow.Lib.Torus.chiQ K (0 : Field (Torus Lc) (Lie N)))
        (0 : Field (Torus (K.fineSide Lc)) (Lie N)) ![D, D] =
      ∑ f, ‖∑ e, TbT K.params Lc (K.fineSide Lc) f e • D e‖ ^ 2 := by
  have h0 : ‖(0 : Field (Torus (K.fineSide Lc)) (Lie N))‖ < r := by simpa using hr
  have h0' : ‖(0 : Field (Torus Lc) (Lie N))‖ < r := by simpa using hr
  have hN : 0 < N := by have := K.two_le_N; omega
  rw [YMFlow.Lib.Torus.chiQ_d2 hH 0 h0' h0 D]
  refine Finset.sum_congr rfl fun f _ => ?_
  have e0 : (YMFlow.Lib.Torus.piQ K f (0 : Field (Torus (K.fineSide Lc)) (Lie N)),
      (0 : Field (Torus Lc) (Lie N)) f) = 0 := by simp
  rw [e0, Hq_hess_zero K hN, Tbar_piQ]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SB

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- M1 DerivNorm (proved in `DN`). -/
theorem derivNorm (N : ℕ) : DerivNorm.Stmt N := YMFlow.Lib.Torus.DerivNorm_proof N (YMFlow.Lib.Misc.commutant N)

end YMFlow.Lib.Taylor.SB

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} (K : Construction N ε)
variable {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (Lc : ℕ+)

theorem Fphi_contDiffAt (n : ℕ) : ContDiffAt ℝ n (Fphi K W0 Lc) 0 := by
  unfold Fphi
  refine ContDiffAt.add ?_ (ContDiffAt.sum fun f _ => ?_)
  · have h := YMFlow.Lib.OneStep.psi_contDiffAt_zero W0.toLocalTerms (K.fineSide Lc) (n := n)
    exact ContDiffAt.comp (g := fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
      W0.onTorus (expField A)) (f := Prod.fst) 0 (by simpa using h) contDiffAt_fst
  · have h := Hq_contDiffAt_n K f.2 n
    exact ContDiffAt.comp (g := YMFlow.Lib.Torus.Hq K f.2) (f := pairL K Lc f) 0 (by simpa using h)
      (pairL K Lc f).contDiff.contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem contDiffAt_psiS (d : AdmissibleData N c C Cj L α H) : ContDiffAt ℝ 2 (psiS d) 0 := by
  have : psiS d = fun A => α * d.W.onTorus (expField A) + psiE d A := rfl
  rw [this]
  exact (contDiffAt_const.mul (YMFlow.Lib.OneStep.psi_contDiffAt_zero d.W L)).add (contDiffAt_psiE d)

/-- `Hess H(1)(B,B) = D²Ψ(0)[B,B]`. -/
theorem vHess_eq_psiS (hN : 2 ≤ N) (hc : 0 < c) (d : AdmissibleData N c C Cj L α H)
    (B : Field (Torus L) (Lie N)) : vHess H 1 B = iteratedFDeriv ℝ 2 (psiS d) 0 ![B, B] := by
  obtain ⟨k, hk⟩ := eventually_H_eq hN hc d
  rw [vHess_one_eq, ← YMFlow.Lib.Taylor.iteratedDeriv_line_TorusMoment (contDiffAt_psiS d) B]
  have hline : (fun t : ℝ => H (expField (t • B))) =ᶠ[𝓝 0] fun t => psiS d (t • B) + k := by
    have hcont : Continuous fun t : ℝ => t • B := continuous_id.smul continuous_const
    have := hcont.continuousAt (x := 0) |>.tendsto
    rw [zero_smul] at this
    exact this.eventually hk
  have hc2 : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => psiS d (t • B)) 0 := by
    have h := contDiffAt_psiS d
    rw [show (0 : Field (Torus L) (Lie N)) = (0 : ℝ) • B by simp] at h
    exact h.comp (0 : ℝ) (contDiff_id.smul contDiff_const).contDiffAt
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (hline.iteratedFDeriv ℝ 2).eq_of_nhds, YMFlow.Lib.Taylor.iteratedFDeriv_add_const_at (by norm_num) hc2]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
open scoped Nat
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem yj_eq (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc Lf : ℕ+} (j : ℕ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    torusYj K W H j A B = taylorCoeff (j + 2) (fun σ => FPhi K (W 0) (σ • ((A, B) : EF N Lf Lc))) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
        taylorCoeff (j + 2 - 2 * h) (fun σ => FW (W h) (σ • ((A, B) : EF N Lf Lc))) -
      taylorCoeff j (fun σ => FJ K.b H (σ • ((A, B) : EF N Lf Lc))) := by
  unfold torusYj
  congr 1
  unfold FJ
  rw [YMFlow.Lib.Torus.taylorCoeff_fun_sum Finset.univ fun e _ => contDiffAt_FJ_ray K.b H ((A, B) : EF N Lf Lc) e j]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The derivatives of orders `1, …, n` of a curve that is smooth on `(-T, T)` are bounded by `M ^ j` on `(-T/2, T/2)`, for
some `M ≥ 1` (the common step of `cut_taylor` and `cut_taylor2`). -/
theorem curve_iteratedFDeriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hγT : ∀ t : ℝ, |t| < T → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ t) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Ioo (-(T / 2)) (T / 2), ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j γ t‖ ≤ M ^ j := by
  have hIcc : ∀ t ∈ Icc (-(T / 2)) (T / 2), |t| < T := fun t ht => by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun t => ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j γ t‖)
      (Icc (-(T / 2)) (T / 2)) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact tendsto_finsetSum _ fun j _ =>
      ((hγT t (hIcc t ht)).continuousAt_iteratedFDeriv (k := j) (by exact_mod_cast le_top)).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -(T / 2)) (b := T / 2)).exists_bound_of_continuousOn hcont
  set M : ℝ := 1 + max M₀ 0
  have hM1 : 1 ≤ M := by simp only [M]; linarith [le_max_right M₀ 0]
  have hγM : ∀ t ∈ Ioo (-(T / 2)) (T / 2), ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j γ t‖ ≤ M ^ j := by
    intro t ht j h1 hj
    have h := hM₀ t (Ioo_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    have h3 : ‖iteratedFDeriv ℝ j γ t‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j γ t‖ :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j γ t‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (by omega))
    calc ‖iteratedFDeriv ℝ j γ t‖ ≤ M := by simp only [M]; linarith [le_max_left M₀ 0]
      _ = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ j := pow_le_pow_right₀ hM1 h1
  exact ⟨M, hM1, hγM⟩

/-- **The Taylor coefficients of the second derivative along the cutoff curve.** -/
theorem cut_taylor2 {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (A : Linf N) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → A f = 0) (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) :
    taylorCoeff n (hessCurve K W0 Ustar A e e' Y Y') =
      ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y'))
          (fun k => rB q.2 q.1 (jetI Ustar (fun f => A f) k)) n +
        ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
          polyJ (Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
            (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (fun f => A f) k))) n := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η₁, hη₁, hη₁A⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN hC.r'_pos
  obtain ⟨δ, Cw, hδ, hCw, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 2 (n + 1)
  obtain ⟨δ', C', hδ', -, hJ⟩ := jet_bound (N := N) 2
  set F2 := Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b) with hF2
  set γ : ℝ → Linf N := fun t => Lg (t • A) with hγdef
  have hline : Continuous fun t : ℝ => t • A := continuous_id.smul continuous_const
  have hγc : ∀ t, ‖t • A‖ < r' → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ t := fun t ht =>
    (hC.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))).comp t
      (contDiff_id.smul contDiff_const).contDiffAt
  have hγ0 : γ 0 = 0 := by simp only [hγdef, zero_smul]; exact Lg_zero hC
  have hc0 : ‖(0 : ℝ) • A‖ < r' := by rw [zero_smul, norm_zero]; exact hC.r'_pos
  have hA0 : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by simpa using hline.tendsto 0
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • A‖ < min r' η₁ :=
    (tendsto_norm_zero.comp hA0).eventually (gt_mem_nhds (lt_min hC.r'_pos hη₁))
  have hγt : Tendsto γ (𝓝 0) (𝓝 0) := by
    have := (hγc 0 hc0).continuousAt.tendsto
    rwa [hγ0] at this
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t‖ < min δ δ' :=
    (tendsto_norm_zero.comp hγt).eventually (gt_mem_nhds (lt_min hδ hδ'))
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ f ∈ F2, ContDiffAt ℝ 2 (Rρ K f.2 (A f))
      (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) := by
    rw [eventually_all_finset]
    intro f _
    have hcur : Tendsto (fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) :
        ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)))) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t)) (𝓝 0) (𝓝 0) := by
        have := ((piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1)).continuous.tendsto 0).comp hγt
        rwa [map_zero] at this
      exact (tendsto_id (x := 𝓝 (0 : ℝ))).prodMk_nhds
        (tendsto_const_nhds (x := (0 : YMFlow.Lib.Taylor.XB K → Lie N)) |>.prodMk_nhds h1)
    exact hcur.eventually ((contDiffAt_Rρ K f.2 (A f) 2).eventually (by simp))
  obtain ⟨T, hT, hTall⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  have hTt : ∀ t : ℝ, |t| < T → ‖t • A‖ < min r' η₁ ∧ ‖γ t‖ < min δ δ' ∧ ∀ f ∈ F2,
      ContDiffAt ℝ 2 (Rρ K f.2 (A f)) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) :=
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
      ContDiffAt ℝ j (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) (piL q.2 q.1 (γ t)) ∧
      ‖iteratedFDeriv ℝ j (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) (piL q.2 q.1 (γ t))‖ ≤
        Cw * (‖Y‖ * ‖Y'‖) * wq W0.toLocalTerms (2 + (n + 1)) (4 * (2 + (n + 1))) e q := by
    intro q t ht j hj
    have hn : ‖piL q.2 q.1 (γ t)‖ < δ :=
      (norm_piL_apply_le _ _ _).trans_lt (((hTt t ht).2.1).trans_le (min_le_left _ _))
    obtain ⟨h1, h2⟩ := hW W0.toLocalTerms q.2 1 (β2 q.2 q.1 e e' Y Y') _ hn j hj
    exact ⟨h1, h2.trans (rv2_weight_le W0.toLocalTerms q e e' Y Y' _ _ hCw)⟩
  have hPc : ∀ (S : Finset (Link ℤ)) (p : Pt ℤ) (t : ℝ), |t| < T → ∀ j : ℕ,
      ContDiffAt ℝ j (fun s => piL S p (γ s)) t := fun S p t ht j =>
    (piL S p).contDiff.contDiffAt.comp t ((hγT t ht).of_le (by exact_mod_cast le_top))
  set u : ℕ → Pt ℤ × Finset (Link ℤ) → ℝ := fun i q => (i.factorial : ℝ) *
    (Cw * (‖Y‖ * ‖Y'‖) * wq W0.toLocalTerms (2 + (n + 1)) (4 * (2 + (n + 1))) e q) * M ^ i with hu
  have hbd : ∀ i ≤ n, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ t ∈ Ioo (-(T / 2)) (T / 2),
      ‖iteratedFDeriv ℝ i (fun s => phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (piL q.2 q.1 (γ s))) t‖ ≤
        u i q := by
    intro i hi q t ht
    have htT : |t| < T := hIcc t (Ioo_subset_Icc_self ht)
    have hg := (hφc q t htT i (by omega)).1
    exact norm_iteratedFDeriv_comp_le_at (f := fun s => piL q.2 q.1 (γ s)) (x := t) hg (hPc q.2 q.1 t htT i)
      (fun j hj => (hφc q t htT j (by omega)).2)
      (D := M) (fun j h1 hj => by
        calc ‖iteratedFDeriv ℝ j (fun s => piL q.2 q.1 (γ s)) t‖
            ≤ ‖piL (N := N) q.2 q.1‖ * ‖iteratedFDeriv ℝ j γ t‖ :=
              (piL q.2 q.1).norm_iteratedFDeriv_comp_left (hγT t htT) (by exact_mod_cast le_top)
          _ ≤ 1 * M ^ j := mul_le_mul (norm_piL_le _ _) (hγM t ht j h1 (by omega)) (norm_nonneg _) zero_le_one
          _ = M ^ j := one_mul _)
  have hbd' : ∀ i ≤ n, ∀ q : Pt ℤ × Finset (Link ℤ), ∀ t ∈ Ioo (-(T / 2)) (T / 2),
      |iteratedDeriv i (fun s => phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (piL q.2 q.1 (γ s))) t| ≤
        u i q := fun i hi q t ht => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hbd i hi q t ht
  have hcontF : ∀ q : Pt ℤ × Finset (Link ℤ), ContDiffOn ℝ n
      (fun s => phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (piL q.2 q.1 (γ s))) (Ioo (-(T / 2)) (T / 2)) := by
    intro q t ht
    have htT : |t| < T := hIcc t (Ioo_subset_Icc_self ht)
    exact ((hφc q t htT n (by omega)).1.comp t (hPc q.2 q.1 t htT n)).contDiffWithinAt
  have hsumm : ∀ i ≤ n, Summable (u i) :=
    fun i _ => (((summable_wq W0.toLocalTerms _ _ e).mul_left (Cw * (‖Y‖ * ‖Y'‖))).mul_left _).mul_right _
  have hTq := taylorCoeff_tsum (neg_lt_zero.2 hT2) hT2 hcontF _ hsumm hbd'
  have h0I : (0 : ℝ) ∈ Ioo (-(T / 2)) (T / 2) := ⟨neg_lt_zero.2 hT2, hT2⟩
  have hWc : ContDiffAt ℝ n (fun t => ∑' q : Pt ℤ × Finset (Link ℤ),
      phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (piL q.2 q.1 (γ t))) 0 :=
    ((YMFlow.Lib.Series.contDiffOn_tsum' isOpen_Ioo isPreconnected_Ioo ⟨0, h0I⟩ hcontF u hsumm hbd).1 0 h0I).contDiffAt
      (Ioo_mem_nhds (neg_lt_zero.2 hT2) hT2)
  -- the representation
  have hJ2 : ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ' →
        ContDiffAt ℝ 2 (Gc f S U₀) (0, a₀) := fun S f h1 h2 U₀ a₀ h => (hJ S f h1 h2 U₀ a₀ h).1
  have hev : hessCurve K W0 Ustar A e e' Y Y' =ᶠ[𝓝 0] fun t =>
      (∑' q : Pt ℤ × Finset (Link ℤ), phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (piL q.2 q.1 (γ t))) +
      ∑ f ∈ F2, Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y')
        (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hT) hT] with t ht
    obtain ⟨h1, h2, h3⟩ := hTt t (abs_lt.2 ⟨ht.1, ht.2⟩)
    set V : Field ℤ (SU N) := expField fun f => (t • A) f with hVdef
    have hVf : ∀ f, V f = expSU (t • A f) := fun f => rfl
    have hV : ∀ f, absSU (V f) ≤ r' := by
      intro f
      refine (hη₁A _ ?_).le
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (t • A) f).trans_lt (h1.trans_le (min_le_right _ _))
    have hball : t • A ∈ Metric.ball (0 : Linf N) r' := by
      rw [mem_ball_zero_iff]; exact h1.trans_le (min_le_left _ _)
    set a : Field ℤ (Lie N) := fun l => γ t l with ha
    have hU : Ustar V = expMul a 1 := by
      funext l
      simp only [expMul, Pi.one_apply, mul_one, ha, hγdef]
      rw [hC.eq _ hball l]
      exact (hC.explog _ (hC.small V hV l)).symm
    have hpi : ∀ (S : Finset (Link ℤ)) (p : Pt ℤ), piL S p (γ t) = rB S p a := fun S p => rfl
    have hra : ∀ q : Pt ℤ × Finset (Link ℤ), ‖rB q.2 q.1 a‖ < δ' := fun q => by
      rw [← hpi]; exact (norm_piL_apply_le _ _ _).trans_lt (h2.trans_le (min_le_right _ _))
    have h := rep2 K W0 V (Ustar V) t (fun f => A f) hVf a hU hJ2 hra e e' Y Y' (fun f hf => by
      rw [← hpi]; exact h3 f hf)
    unfold hessCurve
    rw [h]
    rfl
  -- the jets
  have hjet : ∀ k, (fun f => (taylorCoeffV k γ) f) = jetI Ustar (fun f => A f) k := fun k =>
    funext fun l => jet_cut Ustar Lg hC.smooth hC.eq hC.r'_pos hC.slice A S hS k l
  have hγk : ∀ k : ℕ, ContDiffAt ℝ k γ 0 := fun k => (hγc 0 hc0).of_le (by exact_mod_cast le_top)
  have hT0 : |(0 : ℝ)| < T := by rw [abs_zero]; exact hT
  have hWq : ∀ q : Pt ℤ × Finset (Link ℤ), taylorCoeff n
      (fun s => phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (piL q.2 q.1 (γ s))) =
      polyJ (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) (fun k => rB q.2 q.1 (jetI Ustar (fun f => A f) k)) n := by
    intro q
    have h1 : ContDiffAt ℝ (n + 1) (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) (piL q.2 q.1 (γ 0)) := by
      exact_mod_cast (hφc q 0 hT0 (n + 1) le_rfl).1
    have h2 : ContDiffAt ℝ (n + 1) (fun s => piL q.2 q.1 (γ s)) 0 := by exact_mod_cast hPc q.2 q.1 0 hT0 (n + 1)
    rw [polyJ_comp h1 h2]
    congr 1
    funext k
    rw [← taylorCoeffV_clm _ (hγk k), piL_apply, hjet]
  have h00 : ∀ f : Link ℤ, ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) = 0 := fun f => by
    rw [hγ0, map_zero]; rfl
  have hRf : ∀ f ∈ F2, taylorCoeff n (fun t => Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y') (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) =
      polyJ (Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (fun f => A f) k))) n := by
    intro f _
    have h1 : ContDiffAt ℝ (n + 1) (Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
        (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y')) ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) := by
      rw [h00]; exact_mod_cast contDiffAt_Ψρ2 K f.2 (A f) _ _ (n + 1)
    have h2 : ContDiffAt ℝ (n + 1) (fun t => (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) 0 :=
      contDiffAt_id.prodMk (by exact_mod_cast hPc (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 hT0 (n + 1))
    rw [polyJ_comp h1 h2]
    congr 1
    funext k
    rw [taylorCoeffV_prod (γ₁ := fun t : ℝ => t) (γ₂ := fun t => piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))
      contDiffAt_id (hPc (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 hT0 k), taylorCoeffV_id, ← taylorCoeffV_clm _ (hγk k),
      piL_apply, hjet]
  have hGc : ∀ f ∈ F2, ContDiffAt ℝ n (fun t => Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y') (t, piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ t))) 0 := by
    intro f _
    have h1 : ContDiffAt ℝ n (Ψρ2 K f.2 (A f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
        ((0 : ℝ), piL (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (γ 0)) := by
      rw [h00]; exact contDiffAt_Ψρ2 K f.2 (A f) _ _ n
    exact h1.comp (0 : ℝ) (contDiffAt_id.prodMk (hPc (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 hT0 n))
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Torus.taylorCoeff_fun_add hWc (ContDiffAt.sum fun f hf => hGc f hf),
    (YMFlow.Lib.Torus.taylorCoeff_fun_sum _ (f := _) hGc), hTq, tsum_congr hWq, Finset.sum_congr rfl hRf]

end YMFlow.Lib.Taylor
