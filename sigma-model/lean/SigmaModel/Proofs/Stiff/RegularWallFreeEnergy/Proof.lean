module

public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Comparison
public import SigmaModel.Proofs.Stiff.RegularFamily.Main
public import SigmaModel.Proofs.Stiff.WallDerivatives.Proof
import SigmaModel.Proofs.Stiff.RegularJets.Assembly
import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final
import SigmaModel.Proofs.Stiff.Inverse.Centre
import SigmaModel.Proofs.Stiff.Inverse.Weights

/-! # RegularWallFreeEnergy, P2:L2670–2677.
The conditional coupling controls the strength dependence and the response trees
control the diameter. The named inputs have the quantifiers of the fixed statements.
-/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Compact Stiff
open scoped ENNReal NNReal

private theorem regularInput_constant {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh C : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (h : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j) (hM : ∀ k ≤ 8, M k ≤ C) :
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => C) Ader j := by
  obtain ⟨hg, hφ, ht, hp, hq, hr, hb, hcc, hh⟩ := h
  refine ⟨hg, hφ, ht, hp, hq, ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩, hb, hcc, hh⟩
  intro m hm hm₈ I v hv q hq'
  obtain ⟨hle, hag⟩ := hr.2.2.2 m hm hm₈ I v hv q hq'
  exact ⟨hle.trans (mul_le_mul_of_nonneg_right (hM _ (max_le (by decide) hm₈))
    (Real.exp_nonneg _)), hag⟩

private theorem radii_mono {t : Tests} {τ₀ τ₁ σ₀ σ₁ : ℝ} (h : ConditionalRadii t τ₀ σ₀)
    (hτ : τ₀ ≤ τ₁) (hσ : σ₀ ≤ σ₁) : ConditionalRadii t τ₁ σ₁ :=
  ⟨h.1, h.2.1.trans hτ, h.2.2.1, h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hσ h.1.le),
    h.2.2.2.2⟩

private theorem regularJetBounds_mono {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {C r r' : ℝ} (hC : 0 ≤ C) (hr : r ≤ r')
    (hj : RegularJetBounds D V E C r') : RegularJetBounds D V E C r := by
  intro z m hm hm₈ I v hv i hi
  refine (hj z m hm hm₈ I v hv i hi).trans ?_
  have hs : siteWeight r' z (blockLabel g (I i)) ≤ siteWeight r z (blockLabel g (I i)) := by
    unfold siteWeight
    refine add_le_add le_rfl (Finset.sum_le_sum fun _ _ => ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)))
      (sq_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hC)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)))
    (Real.exp_nonneg _) (by unfold siteWeight; positivity)

private theorem wallJetBounds_mono {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {N : ℕ} {p : ℝ≥0}
    {C c r r' : ℝ} (hC : 0 ≤ C) (hr : r ≤ r') (hj : WallJetBounds D V E N p C c r') :
    WallJetBounds D V E N p C c r := by
  intro m hm hm₈ I v hv
  obtain ⟨hmem, hle⟩ := hj m hm hm₈ I v hv
  exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) _)) hC)⟩

private theorem centre_close {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {zstar : EuclidCoords g.X d}
    {Cc ac : ℝ} {Ader : ℕ → ℝ} {j : ℕ} (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hV : V ∈ chart (2*D.tests.τ))
    (huniq : ∀ z, D.W V E z ≤ D.W V E zstar → z = zstar)
    (hz : ∀ x, ‖euclidSite zstar x‖ < D.tests.τ/64)
    (hcc : ∃ Sstar, CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen
      D.tests.δ D.tests.σ Cc ac Ader j Sstar D.centres) :
    ∀ x, ‖euclidSite zstar x - D.centreCoord V E x‖ ≤ Real.sqrt (D.tests.kpen*D.tests.δ)/4 := by
  obtain ⟨Sstar, hS⟩ := hcc
  have hV₈ : V ∈ chart (8*D.tests.τ) := fun e => (hV e).trans (by linarith)
  have hV₄ : V ∈ chart (4*D.tests.τ) := fun e => (hV e).trans (by linarith)
  have hm := ConditionalInverse.centre_near_minimum hE hτ huniq
    (fun x => (hz x).le.trans (by linarith)) (hS.1 V hV₈)
    (fun x => (hS.2.2.2.2 V hV₄ x).1)
  exact fun x => (hm x).trans (by linarith [Real.sqrt_nonneg (D.tests.kpen*D.tests.δ)])

end SigmaModel.RegularWallFreeEnergy

namespace SigmaModel

open MeasureTheory Compact Stiff RegularWallFreeEnergy
open scoped ENNReal NNReal

/-- Uniform comparison of the regular and modified conditional free energies,
through order seven (P2:L2670–2677). -/
theorem RegularWallFreeEnergy.proof_of (hInverse : ConditionalInverse.Stmt) :
    RegularWallFreeEnergy.Stmt := by
  classical
  have hDeriv := RegularDerivatives.proof_of RegularPotentialJets.proof
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨ri, Ri, hri, _, hRi, hi⟩ := hInverse d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rf, hrf, hf⟩ := RegularFamily.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rd, hrd, hdv⟩ := hDeriv d hd φ hφ c B a vh hc hB ha hvh trunc
  let rw₀ := min ri (min a vh) / 16
  let r := min rd rw₀
  have hrw₀ : 0 < rw₀ := by dsimp [rw₀]; positivity
  have hr : 0 < r := lt_min hrd hrw₀
  refine ⟨responseRate rf ri Ri r / 2, by
    exact half_pos (responseRate_pos hrf hri hRi.le hr), fun csp hcsp => ?_⟩
  obtain ⟨Li, hLi, hi⟩ := hi csp hcsp
  obtain ⟨Lf, _, hf⟩ := hf csp hcsp
  obtain ⟨Ld, _, hdv⟩ := hdv csp hcsp
  obtain ⟨Lw, _, hw⟩ := ConditionalWallDerivatives.proof d hd trunc radial c B a csp vh
    hc hB ha hcsp hvh
  let L₀ := max Li (max Lf (max Ld Lw))
  refine ⟨L₀, hLi.trans (le_max_left _ _), ?_⟩
  intro L hL hLc M hM M' p Cc ac hM' hp hCc hac
  have hLpos : 0 < L := by have := hLi.trans (le_max_left Li (max Lf (max Ld Lw))); omega
  simp only [L₀, max_le_iff] at hL
  let M₀ := 1 + ∑ k ∈ Finset.range 9, M k
  have hM₀ : 0 < M₀ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hM k).le)
  have hMle (k : ℕ) (hk : k ≤ 8) : M k ≤ M₀ := by
    have h := Finset.single_le_sum (s := Finset.range 9) (fun i _ => (hM i).le)
      (Finset.mem_range.mpr (show k < 9 by omega))
    dsimp [M₀]
    linarith
  obtain ⟨τi, σi, CL, cL, hτi, hτi₁, hσi, hσi₁, hCL, hcL, hi⟩ :=
    hi L hL.1 hLc M₀ M' p Cc ac hM₀ hM' hp hCc hac
  obtain ⟨τf, σf, hτf, _, hσf, _, hf⟩ := hf L hL.2.1 hLc M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τd, σd, hτd, _, hσd, _, hdv⟩ := hdv L hL.2.2.1 hLc M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τw, σw, hτw, _, hσw, _, hw⟩ := hw L hL.2.2.2 hLc M M' p Cc ac hM' hp hCc hac
  let τ₀ := min τi (min τf (min τd τw))
  let σ₀ := min σi (min σf (min σd σw))
  refine ⟨τ₀, σ₀, by dsimp [τ₀]; positivity, (min_le_left _ _).trans_lt hτi₁,
    by dsimp [σ₀]; positivity, (min_le_left _ _).trans_lt hσi₁, ?_⟩
  intro tests ht htR pen wall j Ader Ch ch hCh hch
  have hri₀ := radii_mono htR (min_le_left τi _) (min_le_left σi _)
  have hrf₀ := radii_mono htR ((min_le_right τi _).trans (min_le_left τf _))
    ((min_le_right σi _).trans (min_le_left σf _))
  have hrd₀ := radii_mono htR ((min_le_right τi _).trans
    ((min_le_right τf _).trans (min_le_left τd _))) ((min_le_right σi _).trans
    ((min_le_right σf _).trans (min_le_left σd _)))
  have hrw₁ := radii_mono htR ((min_le_right τi _).trans
    ((min_le_right τf _).trans (min_le_right τd _))) ((min_le_right σi _).trans
    ((min_le_right σf _).trans (min_le_right σd _)))
  obtain ⟨bi, hbi, Ni, hNi, Cp, cp, hCp, hi⟩ :=
    hi tests ht hri₀ pen wall j Ader Ch ch 1 hCh hch one_pos
  obtain ⟨bf, _, Nf, _, hf⟩ := hf tests ht hrf₀ pen wall j Ader Ch ch hCh hch
  obtain ⟨A, hA, hdv⟩ := hdv tests ht hrd₀
  have hγi : 0 < ri/(L : ℝ)^2 := by positivity
  obtain ⟨Aw, cw, hAw, hcw, hw⟩ := hw tests ht hrw₁ pen wall j Ader Ch ch hCh hch
    (ri/(L : ℝ)^2) Ri ri CL cL hγi hRi hri hCL hcL 14 (by norm_num)
  obtain ⟨Q, hQ, hweight⟩ := weightMoments_of_tail (p := 14)
    (by norm_num) hr hcL hCL.le L
  let S := ((L : ℝ) + 1)^2 * DriftHighPrediction.latticeExpSum r
  have hS : 0 ≤ S := mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos hr).le
  obtain ⟨C, hC, hcompare⟩ := comparison_constant hrf hri hRi.le hr hA.le hAw.le hQ.le hS
    (hCp 28).1.le (hCp 28).2 hcw d L hLpos
  refine ⟨max bi bf, C, min (cp 28) cw / 4, hbi.trans (le_max_left _ _), hC,
    div_pos (lt_min (hCp 28).2 hcw) (by norm_num),
    max Ni Nf, hNi.trans (le_max_left _ _), ?_⟩
  intro g hg D hDφ hDt hDtr hDra hDpen hDwall hb hD V hV E hE N hN m hm hm₇ I v hv
  have hD' := regularInput_constant hD hMle
  have hbi' := (le_max_left bi bf).trans hb
  have hbf' := (le_max_right bi bf).trans hb
  have hNi' := (le_max_left Ni Nf).trans hN
  have hNf' := (le_max_right Ni Nf).trans hN
  have hI := hi g hg D hDφ hDt hDtr hDra hDwall hDpen hbi' hD' V hV
  obtain ⟨zs, hmin, hu, hz, hstates, hcouple⟩ := hI.2.2 E hE
  obtain ⟨_, hR₀, _, _, hprob₀, htail₀, _⟩ := hstates none (by simp)
  obtain ⟨hpot, hR₁, _, _, hprob₁, htail₁, _⟩ :=
    hstates (some N) (fun k hk => Option.some.inj hk ▸ hNi')
  obtain ⟨ν, hν, hcν, hdist⟩ := hcouple N hNi'
  have hF := hf g hg D hDφ hDt hDtr hDra hDpen hDwall hbf' hD V hV E hE
  obtain ⟨U₀, hU₀, hF₀⟩ := (hF none (by simp)).1
  obtain ⟨U₁, hU₁, hF₁⟩ := (hF (some N) (fun k hk => Option.some.inj hk ▸ hNf')).1
  let F : Families D V E N (rf/(L : ℝ)^2) :=
    { U := fun
        | none => U₀
        | some _ => U₁
      base_mem := fun
        | none => hU₀
        | some _ => hU₁
      regular := hF₀
      modified := hF₁ }
  have hτ := htR.1
  have hτ₁ : tests.τ ≤ 1 := hri₀.2.1.trans hτi₁.le
  have hτD : 0 < D.tests.τ := hDt ▸ hτ
  have hVD : V ∈ chart (2*D.tests.τ) := hDt.symm ▸ hV
  have hτb := hD.2.2.2.2.2.2.1
  have hz' (x : g.X) : ‖euclidSite zs x‖ ≤ tests.τ := by
    exact (hz x).2.le.trans (by linarith)
  have hw₀ := @hweight g d hD.1 hg _ hprob₀ zs tests.τ D.b hτ hτ₁
    (by simpa only [hDt] using hτb) hz' htail₀
  have hw₁ := @hweight g d hD.1 hg _ hprob₁ zs tests.τ D.b hτ hτ₁
    (by simpa only [hDt] using hτb) hz' htail₁
  have hclose := centre_close hE hτD hVD hu
    (fun x => by simpa only [hDt] using (hz x).2) hD.2.2.2.2.2.2.2.1
  have hwall : WallJetBounds D V E N 14 Aw cw rw₀ := by
    intro k hk hk₈ I v hv
    simpa only [rw₀, div_mul_eq_mul_div] using
      (hw g hg D hDt hDtr hDra hDpen hDwall hD V hV E hE N hpot hR₁ zs hmin
        (fun x => by simpa only [hDt] using hclose x) htail₁).2 k hk hk₈ I v hv
  have hreg : RegularJetBounds D V E A rd := by
    intro z k hk hk₈ I v hv i hi0
    cases k with
    | zero => omega
    | succ k =>
      have he : i = 0 := Fin.ext hi0
      subst i
      exact hdv j Ader Ch ch hCh hch g hg D hDφ hDt hDtr hD V hV E hE z k
        (by omega) I v hv
  have hmass (Y : g.Y) :
      ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S := by
    simpa only [S, ← hg, Nat.cast_add, Nat.cast_one] using
      ConditionalInverse.block_exp_sum hD.1 r hr Y
  exact hcompare g hD.1 hg D V E N hE (hbi.trans hbi') F hR₀ hR₁
    (regularJetBounds_mono hA.le (min_le_left _ _) hreg)
    (wallJetBounds_mono hAw.le (min_le_right _ _) hwall) hw₀ hw₁ hmass ν hν hcν
    (by simpa only [ENNReal.coe_ofNat] using (hdist 28 (by norm_num)).1) hm hm₇ I v hv

end SigmaModel
