module

public import SigmaModel.Proofs.Spin.Divergence.FixedBudget
public import SigmaModel.Proofs.Spin.Divergence.PatchBudget
public import SigmaModel.Proofs.Spin.Output.KernelBounds
public import SigmaModel.Proofs.Spin.Contraction.Potential

/-!
# Uniform auxiliary inverse setup

L3322–L3328 and L3349–L3356. The good-output chart admits a uniformly
summable covariance envelope and a small weighted Neumann envelope.
-/

public section

open Filter
open scoped Matrix Topology RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg SpinOutput LiftFlatScore SpinAuxPotential SpinSmoothing

noncomputable section

private theorem eventually_noise (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ σ : ℝ, 0 ≤ σ → σ ≤ 2*(1+Real.log b) →
      spinNoise b*σ^m ≤ ε := by
  obtain ⟨B,_,h⟩ := noise_small m hε
  filter_upwards [eventually_ge_atTop B] with b hb
  exact fun σ hs hlog => h b σ hb hs hlog

private theorem eventually_scale (c : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ σ ≥ 1+Real.log b/2, c ≤ σ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2*c)] with b hb σ hσ
  linarith

private theorem block_diameter (g : StepGrid) : ∃ d : ℝ, 1 ≤ d ∧
    ∀ k l : g.block, euclNorm (l.1-k.1) ≤ d := by
  classical
  let d := 1 + ∑ p : g.block × g.block, euclNorm (p.2.1-p.1.1)
  refine ⟨d,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _),
    fun k l => ?_⟩
  exact (Finset.single_le_sum (f := fun p : g.block × g.block => euclNorm (p.2.1-p.1.1))
    (fun _ _ => ObsTorus.euclNorm_nonneg _) (Finset.mem_univ (k,l))).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Uniform constants for the weighted chart inverse at a good output. -/
theorem uniform_auxiliary_budget (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (Fc : FormClass) (c₀ c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      (ordinaryGrid φ L).IsRegular Ag →
      ∀ (σpoly : ℕ → ℕ → ℝ) (A a K₁ D₀ : ℝ) (d : ℕ),
        0 < A → 1 ≤ a → 0 < K₁ → 0 < D₀ →
      ∃ α P₀ b₀ : ℝ, 0 < α ∧ 1 ≤ P₀ ∧ 1 < b₀ ∧
      ∀ (b σ : ℝ), b₀ ≤ b → 1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      let r := spinRadius a b
      let g := ordinaryGrid φ L
      ∀ (K : StepRules) (i : ℕ) (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (P : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsRegularStep g Ag Fc c₀ c C κ P ε ε' → CoefBound (K.poly i) σpoly A →
      ∀ (R : (spinActionPatch σ 0 → Amb n) → ℝ), ContDiff ℝ (⊤ : ENat) R →
        (∀ (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
         v.IsUnit → v.length ≤ 6 →
           spinNoise b^v.length*|rotWord v R (ambientConfig q)| ≤ D₀*spinNoise b^6*σ^d) →
      let D := spinLevelLaw L K i O κ b σ c₀ R a
      ∀ (V : Config ((spinAux L r).Grp 1) n),
        (∀ y, ‖(V y : Amb n) - SpinAuxiliary.pole V‖ ≤ spinNoise b*K₁*σ^12) →
      ∀ {G : Type} (label : (spinAux L r).Grp 0 ↪ G),
        ∃ B : WeightedAuxiliary (G := G) D g V α P₀ (1/2) (spinNoise b),
          B.chart.label = label := by
  obtain ⟨L₀,hL₀,hpot⟩ := SpinAuxPotentialBound.proof n hn φ hφ Ag Fc c₀ c C hc hC
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hg σpoly A a K₁ D₀ d hA ha hK₁ hD₀
  let g := ordinaryGrid φ L
  let K₀ := max K₁ D₀
  have hK₀ : 0 < K₀ := hK₁.trans_le (le_max_left _ _)
  obtain ⟨E,bE,k,hE,hbE,hjet⟩ := hpot L hL σpoly A hA a K₀ d ha hK₀
  obtain ⟨F,hF,hfar⟩ := far_potential_hessian n
  obtain ⟨Cpatch,hCpatch,hpatch⟩ := local_patch_score_budget n Fc A D₀ hA hD₀
  obtain ⟨N,hN,hcard⟩ := auxiliary_cardinality a ha L n
  obtain ⟨cP,BP,hcP,hBP,hcov⟩ := covariance_exponential_rows Ag Fc L
  obtain ⟨diam,hdiam,hblock⟩ := block_diameter g
  let cW := min cP (Fc.rate/4)
  have hcW : 0 < cW := lt_min hcP (by positivity [Fc.rate_pos])
  obtain ⟨α,Aw,hα,hAw,_,hweight⟩ := inverse_weight_exp hcW
  let P₀ := max 1 (Aw*BP)
  have hP₀ : 1 ≤ P₀ := le_max_left _ _
  let D₁ := 8+diam
  let Bker := (n:ℝ)*(2*max 0 Fc.upper)
  let B₀ := N*E*((1+α*D₁)^10*Real.exp (α*D₁))+Aw*Bker*F
  let C₀ := P₀*B₀ + N*E*(1+Real.pi/2)*Real.sqrt P₀
  have hBker : 0 ≤ Bker := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg zero_le_two (le_max_left _ _))
  have hD₁ : 0 < D₁ := by dsimp only [D₁]; linarith only [hdiam]
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hB₀ : 0 ≤ B₀ := add_nonneg (mul_nonneg (mul_nonneg hN₀ hE.le)
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hα.le hD₁.le)) _)
      (Real.exp_nonneg _))) (mul_nonneg (mul_nonneg hAw.le hBker) hF.le)
  have hC₀ : 0 ≤ C₀ := add_nonneg (mul_nonneg (zero_le_one.trans hP₀) hB₀)
    (mul_nonneg (mul_nonneg (mul_nonneg hN₀ hE.le)
      (add_nonneg zero_le_one (div_nonneg Real.pi_pos.le zero_le_two))) (Real.sqrt_nonneg _))
  have hev : ∀ᶠ b : ℝ in atTop, bE ≤ b ∧ 2 ≤ b ∧
      ∀ σ : ℝ, 1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
        3 ≤ σ ∧ 2/cW ≤ σ ∧ K₁*σ^12 ≤ σ^20 ∧
        2*spinNoise b*σ^20 ≤ 1/64 ∧ C₀*spinNoise b*σ^(k+80) ≤ 1 := by
    filter_upwards [eventually_ge_atTop bE,eventually_ge_atTop 2,
      eventually_scale 3,eventually_scale (2/cW),eventually_scale (max 1 K₁),
      eventually_noise 20 (show 0 < (1/128:ℝ) by norm_num),
      eventually_noise (k+80) (show 0 < (1+C₀)⁻¹ by positivity)] with
      b hb h2 h3 hlarge hsize hsmall hneum
    refine ⟨hb,h2,fun σ hs hu => ?_⟩
    have hσ : 1 ≤ σ := by linarith only [h3 σ hs]
    have hp : K₁ ≤ σ := (le_max_right _ _).trans (hsize σ hs)
    have hσpos : 0 ≤ σ := zero_le_one.trans hσ
    have h1 : K₁*σ^12 ≤ σ^20 := calc
      _ ≤ σ*σ^12 := mul_le_mul_of_nonneg_right hp (pow_nonneg hσpos _)
      _ = σ^13 := by ring
      _ ≤ _ := pow_le_pow_right₀ hσ (by decide)
    have h2' := hsmall σ hσpos hu
    have h3' := hneum σ hσpos hu
    refine ⟨h3 σ hs,hlarge σ hs,h1,by linarith only [h2'],?_⟩
    calc
      _ = C₀*(spinNoise b*σ^(k+80)) := by ring
      _ ≤ C₀*(1+C₀)⁻¹ := mul_le_mul_of_nonneg_left h3' hC₀
      _ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one (by linarith only [hC₀])).mpr (by linarith only)
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp hev
  refine ⟨α,P₀,max 2 b₀,hα,hP₀,one_lt_two.trans_le (le_max_left (2:ℝ) b₀),?_⟩
  intro b σ hb hs hu r g K i O κ P ε ε' hO hcoef R hR hRjet D V hV G label
  obtain ⟨hbE',hb2,Hbounds⟩ := hb₀ b ((le_max_right _ _).trans hb)
  obtain ⟨hσ,hlarge,hK₁size,hsmall,hneum⟩ := Hbounds σ hs hu
  have hbpos : 0 < b := by linarith only [hb2]
  have hb1 : 1 ≤ b := by linarith only [hb2]
  have hσ1 : 1 ≤ σ := by linarith only [hσ]
  have hγ := SpinPredictionBounds.noise_pos hbpos
  have hγ2 : spinNoise b ≤ 1/2 := by
    have hh : spinNoise b*σ^20 ≤ 1/128 := by linarith only [hsmall]
    have : spinNoise b ≤ spinNoise b*σ^20 :=
      le_mul_of_one_le_right hγ.le (one_le_pow₀ hσ1)
    linarith only [this,hh]
  have hclip : spinNoise b*(2*σ^20) < 1 := by linarith only [hsmall]
  let X := spinAux L r
  let T := X.per 0
  let U := X.per 1
  have hcoarse : T.IsCoarse g U := SpinContraction.auxiliary_coarse φ L r
  have hex : D.ops.IsExact T.step U.step D.c₀ := SpinContraction.folded_exact hc hO
  let e := SpinAuxiliary.pole V
  let w := fun i : X.Grp 1 × Fin n => D.coords V i.1 i.2
  obtain ⟨hpos,hclipV,hw⟩ := output_data_of_chord D V K₁ hK₁.le hγ
    (zero_lt_one.trans_le hσ1) hK₁size hclip hV
  change ‖w‖ ≤ K₁*σ^12 at hw
  have hVeq : D.outputAt e w = V := outputAt_eq D V rfl hγ
    (show 0 < σ from zero_lt_one.trans_le hσ1) hpos hclipV
  let Fpatch := ambientMainPatch (n := n) K i σ b κ + R
  have hFpatch : ContDiff ℝ (⊤ : ENat) Fpatch :=
    (hpatch K i σ b κ σpoly hσ1 hb1 hO.form hcoef R hR d hRjet).1
  let Uact := fun p : X.Grp 0 → Amb n => ∑ x : X.Grp 0, Fpatch
    (fun y : spinActionPatch σ 0 => p (x+T.proj y.1))
  have hUact : ContDiff ℝ (⊤ : ENat) Uact :=
    ContDiff.sum fun x _ => hFpatch.comp (contDiff_pi.mpr fun _ => by fun_prop)
  have hact (q : Config (X.Grp 0) n) : Uact (ambientConfig q) = D.action q :=
    (local_action_trace T K i σ b hσ κ hO.form R q).symm
  have hWred := reduced_potential_smooth D e g Ag (by omega : 2 ≤ n) hg hbpos
    (zero_lt_one.trans_le hσ1) hclip Uact hUact hact
  have hW := fixed_potential_smooth D e g Ag (by omega : 2 ≤ n) hg hbpos
    (zero_lt_one.trans_le hσ1) hclip Uact hUact hact
    (id : (X.Grp 0 × Fin n → ℝ) → _) (fun _ => V) contDiff_id contDiff_const (fun _ => rfl)
  have hRjet' (v : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n)
      (hv : v.IsUnit) (hl : v.length ≤ 6) :
      spinNoise b^v.length*|rotWord v R (ambientConfig q)| ≤ K₀*spinNoise b^6*σ^d :=
    (hRjet v q hv hl).trans (by
      gcongr
      exact le_max_right _ _)
  have hjet' (z : X.Grp 0 × Fin n → ℝ) :
      LiftFlatScore.JetAt 2 (D.reducedPotential g e) (z,w) (E*spinNoise b^2*σ^k) := by
    refine ⟨hWred.contDiffAt.of_le (by simp),fun m hm => ?_⟩
    exact hjet b σ hbE' hs hu O κ P ε ε' hO K i hcoef R hR hRjet' e w
      (hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (zero_le_one.trans hσ1) _))) z m (by omega)
  clear hpot hjet hpatch
  have Hjet := fixed_output_potential_bounds D g V hγ (show 0 < σ from zero_lt_one.trans_le hσ1)
    hpos hclipV
    (E*spinNoise b^2*σ^k) hjet'
  let M := foldKernel T.lift T.proj (convKer κ)
  have hQ : D.ops.avg = foldKernel U.lift T.proj g.avg := by
    change foldKernel U.lift T.proj O.avg = _
    rw [hO.step.2.2.1]
  have hH : D.ops.gram T.step D.c₀ = fun x y => M x y+kerMul (kerT D.ops.avg) D.ops.avg x y :=
    folded_gram T U hc hO hcoarse
  have hHfar (z : X.Grp 0 × Fin n → ℝ) (i j : X.Grp 0 × Fin n)
      (h : D₁*σ^6 < T.dist j.1 i.1) :
      |coordDeriv j (coordDeriv i (D.potential g V)) z| ≤
        F*σ^40*(|M i.1 j.1|+|M j.1 i.1|) := by
    rw [← hVeq]
    rw [Tools.dist_symm T j.1 i.1] at h
    have hR : 4*(⌈σ^6⌉₊ : ℝ) ≤ D₁*σ^6 := by
      have hh := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hσ1) 6)
      have hs := one_le_pow₀ hσ1 (n := 6)
      dsimp only [D₁]
      nlinarith only [hh,hs,mul_nonneg (show 0 ≤ diam by linarith only [hdiam])
        (pow_nonneg (by linarith only [hσ]) 6)]
    have hd : diam ≤ D₁*σ^6 := by
      dsimp only [D₁]
      nlinarith only [one_le_pow₀ hσ1 (n := 6),
        mul_nonneg (show 0 ≤ diam by linarith only [hdiam])
          (sub_nonneg.mpr (one_le_pow₀ hσ1 (n := 6)))]
    exact hfar D g Ag (by omega) hg hbpos hσ1 hsmall e w M hQ hH ⌈σ^6⌉₊ Fpatch
      (hFpatch.of_le (by simp)) (fun q => (hact q).symm) diam hblock z i j
      (hR.trans_lt h) (hd.trans_lt h)
  clear hfar
  have hrow (i : X.Grp 0 × Fin n) : ∑ j, spinInverseWeight α σ (T.dist i.1 j.1) *
      |spinCovCoords n D.ops.cov i j| ≤ P₀ := by
    have hcov' := hcov g hg rfl κ P hO.form hO.cov T U hcoarse
    have hr := lifted_weighted_row T n hcP hAw.le _ hcov' σ hσ1
      (fun σ d hs hd => (hweight σ d hs hd).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hd)) hAw.le)) i
    have he : D.ops.cov = foldKernel T.lift T.proj P := by
      change foldKernel T.lift T.proj O.cov = _
      rw [hO.step.1]
    rw [he]
    exact hr.trans (le_max_right _ _)
  have hker (j : X.Grp 0 × Fin n) :
      ∑ i : X.Grp 0 × Fin n, Real.exp (2*cW*T.dist j.1 i.1) *
        (|M i.1 j.1|+|M j.1 i.1|) ≤ Bker :=
    (coordinate_kernel_bound T M (Fc.rate/2) cW Fc.upper hcW.le
      (by
        have h1 : cW ≤ Fc.rate/4 := min_le_right cP (Fc.rate/4)
        linarith only [h1])
      (LocScore.foldedForm_weighted T hO.form) j).trans
        (by dsimp only [Bker]; gcongr; exact le_max_right _ _)
  have hdiag (i : X.Grp 0 × Fin n) : T.dist i.1 i.1 = 0 := by
    have h := ObsTorus.dist_le T (z := 0) (by simp : T.proj 0 = i.1-i.1)
    exact le_antisymm (by simpa [euclNorm] using h) (Tools.dist_nonneg _ _ _)
  have hB := inverse_budget (fun i j : X.Grp 0 × Fin n => T.dist i.1 j.1)
    (fun _ _ => Tools.dist_nonneg _ _ _) hdiag (fun _ _ _ => Tools.dist_triangle _ _ _ _)
    α cW σ b D₁ Aw Bker N E F P₀ k hα.le hcW hσ1 hbpos
    (by dsimp only [D₁]; linarith only [hdiam])
    hAw.le hBker (zero_le_one.trans hN) hE.le hF.le hP₀
    ((hcard b σ hb1 hσ1 (by linarith only [hs])).1) hlarge
    (by linarith only [hs])
    (fun _ _ => hweight σ _ hσ1 (Tools.dist_nonneg _ _ _))
    (fun i j => M i.1 j.1) hker (spinCovCoords n D.ops.cov) hrow
  have hbound : C₀*spinNoise b^2*σ^(k+80) ≤ spinNoise b := by
    calc
      _ = (C₀*spinNoise b*σ^(k+80))*spinNoise b := by ring
      _ ≤ 1*spinNoise b := mul_le_mul_of_nonneg_right hneum hγ.le
      _ = _ := one_mul _
  let chart : ChartTransfer (X.Grp 0) G n := ⟨label,e,spinNoise b,σ,hγ,
    by linarith only [hσ],by linarith only [hsmall]⟩
  refine ⟨fixed_weighted_auxiliary D g V chart rfl rfl rfl hex (hW.of_le (by simp))
    α P₀ (1/2) (spinNoise b) E F D₁ k M Hjet hHfar hrow
    ⟨fun i => (hB.1 i).trans (hbound.trans hγ2),hB.2.trans hbound⟩,rfl⟩

end

end SigmaModel.SpinDivergence
