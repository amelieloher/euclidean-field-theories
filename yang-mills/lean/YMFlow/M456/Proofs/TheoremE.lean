module

public import YMFlow.M456.Proofs.TheoremE.Consts
public import YMFlow.M456.Proofs.TheoremE.Level
public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics

/-!
# Theorem E (t.cubeenergy, 01:194-200; proof 13:436-460)

`c R⁻⁸ ≤ cgm^D_{m,R}/cgm_{*,m} - 1 ≤ C R⁻⁸` for `2 ≤ R ≤ ā_m^{θ'}`, `θ' = θ₀/(2ς+24)`. The mathematical proof is in
the paper.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {ε : ℝ}

/-- The floor: `β_m ≥ β_M/4` for `m ≤ M` (04:307-315). -/
theorem floor_le {K : Construction N ε} (Fl : Flow K) {m M : ℕ} (hmM : m ≤ M) (hM : Fl.Def M)
    (h1 : Fl.βs M ≤ 2 * hseq N K.b K.βstar Fl.n M) : Fl.βs M / 4 ≤ Fl.βs m := by
  have h3 : 3 ≤ Fl.βs M := YMFlow.Lib.Misc.three_le_beta hM
  rcases hmM.eq_or_lt with rfl | hlt
  · linarith
  · have h2 := (hM.2 m hlt).1
    have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
    have hk : 0 ≤ kappa N * Real.log K.b :=
      mul_nonneg (by unfold kappa; positivity) (Real.log_nonneg hb)
    have hc : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have h4 : hseq N K.b K.βstar Fl.n M ≤ hseq N K.b K.βstar Fl.n m := by
      unfold hseq
      nlinarith [mul_nonneg (sub_nonneg.2 hc) hk]
    linarith

/-- The centred multiple of `F`. -/
theorem centred_eq {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) (α : ℝ) :
    (fun U : Field (Torus L) (SU N) => α * (plaqRho U - ∫ V, plaqRho V ∂μ)) =
      fun U => α * plaqRho U - ∫ V, α * plaqRho V ∂μ := by
  funext U; rw [integral_const_mul, mul_sub]

/-- **Theorem E** (t.cubeenergy). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M456.CubeProblem.Stmt N ε K) → (_root_.YMFlow.M456.QuadTransfer.Stmt N ε K) →
    (_root_.YMFlow.M456.SeparatedTest.Stmt N ε K) → (_root_.YMFlow.M456.Sixth.Stmt N ε K) →
    (_root_.YMFlow.M2.Exit.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) →
    (_root_.YMFlow.M2.FVariance.Stmt N ε K) → (_root_.YMFlow.M2.Sigma.Stmt N ε K) →
    (_root_.YMFlow.M2.CovExp.Stmt N ε K) → (_root_.YMFlow.M2.LocalExp.Stmt N ε K) →
    (_root_.YMFlow.M2.CgmUpper.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    (_root_.YMFlow.M2.HSForm.Stmt N) → (_root_.YMFlow.Side.Stmt N ε K) →
    _root_.YMFlow.M456.TheoremE.Stmt N ε K := by
  intro N ε K hCP hQT hST hSx _ hTM hFV _ _ _ hCU hCo hHS hSide θ hθ Cx hCx
  obtain ⟨ς, hς, hQT⟩ := hQT
  obtain ⟨CQ, hCQ, hQT⟩ := hQT θ hθ Cx hCx
  obtain ⟨cT, CT, hcT, hCT, hST⟩ := hST θ hθ Cx hCx
  obtain ⟨C₆, hC₆, hSx⟩ := hSx.2 θ hθ Cx hCx
  obtain ⟨_, β₁, hFV⟩ := hFV.2 θ hθ Cx hCx
  obtain ⟨_, _, _, _, _, _, hTM, _⟩ := hTM
  obtain ⟨C₁, _, hTM⟩ := hTM 1
  set C₃ : ℝ := C₆ ^ 6 / 8 with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  set k₂ : ℝ := cT / 2 * ((2 : ℕ) : ℝ) ^ (-4 : ℤ) with hk₂
  have hk₂0 : 0 < k₂ := by positivity
  obtain ⟨cD, TD, hcD, hDir⟩ := exists_dir_bound K hCU hCo hHS hC₃0 (by positivity : 0 < k₂ ^ 2 / CT)
  have hκ : 0 < kappa N := YMFlow.Lib.Laplace.kappa_pos N K.two_le_N
  obtain ⟨TN, hTN1, hNum⟩ := exists_levelNum (ς := ς) hς hcT hCT hκ (K.βstar + kappa N * Real.log K.b) C₁
  set T : ℝ := max TN (max TD (max CQ CT)) with hT
  set Cu : ℝ := CQ * (1 + 2 * 2 ^ ς) with hCu
  have hCu0 : 0 < Cu := by positivity
  refine ⟨max β₁ (4 * T), fun βss hβss δ j βbar hEx => ⟨hEx.1, thE ς, cT ^ 2 / (4 * CT) / (1 + C₃), Cu / cD,
    thE_pos hς, by positivity, by positivity, fun β hβ M hM F hF => ?_⟩⟩
  obtain ⟨-, -, hsM, hfl, hdefs, -⟩ := hEx.2.2 β hβ M hM F hF
  have hT1 : 1 ≤ T := hTN1.trans (le_max_left _ _)
  have hβM : 4 * T ≤ F.βs M := ((le_max_right _ _).trans hβss).trans hfl
  have hdef : ∀ m, m ≤ M → F.Def m := fun m hm => hdefs m (by
    have h1 : (m : ℝ) ≤ M := by exact_mod_cast hm
    have h2 : 0 ≤ F.βs M / Cx := div_nonneg (by linarith) hCx.le
    linarith)
  have hfv := hFV βss ((le_max_left _ _).trans hβss) δ j βbar hEx β hβ M hM F hF
  refine ⟨hdef, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨_, h1, h2, -⟩ := hfv m hm
    exact ⟨h1, h2⟩
  obtain ⟨hm', hL, -, hP, hv, hstar, -⟩ := hfv m hm
  haveI := hP
  set α := F.βs m with hα
  have hfloor : T ≤ α := by have := floor_le F hm (hdef M le_rfl) hsM; linarith
  have hαN : TN ≤ α := (le_max_left _ _).trans hfloor
  have hαD : TD ≤ α := ((le_max_left _ _).trans (le_max_right _ _)).trans hfloor
  have hαQ : CQ ≤ α := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hfloor
  have hαT : CT ≤ α := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hfloor
  obtain ⟨-, hs1, hs2⟩ := hSide F m (hdef m hm)
  have hn := hNum α (F.abar m (hdef m hm)) ((F.side m : ℕ+) : ℕ) hαN (hTM F m (hdef m hm)).2
    (by rw [← sub_sub]; exact hs2.trans hs1)
  refine ⟨hn.three_le, hn.two_le, hn.lt_side, fun R hR hRA => ?_⟩
  -- the moments of `F`
  obtain ⟨_, hbd⟩ := hSx βss δ j βbar hEx β hβ M hM F hF m hm
  have h3 := third_moment F m (hdef m hm) hC₆ hbd
  have hφ : MemLp (fun U : Field (Torus (F.side m)) (SU N) => α * plaqRho U) 2 (F.law m (hdef m hm)) :=
    memLp_of_continuous (continuous_const.mul (continuous_plaqRho _)) _ 2
  obtain ⟨_, hst⟩ := hST βss δ j βbar hEx β hβ M hM F hF m hm
  have h2 : k₂ ^ 2 / CT ≤ ∫ U, (α * plaqRho U) ^ 2 ∂(F.law m (hdef m hm)) := by
    obtain ⟨ht1, ht2⟩ := hn.test 2 le_rfl (by exact_mod_cast hn.two_le)
    obtain ⟨w, s, -, Ft, hdep, hck, -, hvar, hcov⟩ := hst hαT 2 le_rfl ht1
    exact second_moment hφ (memLp_of_continuous (IsSmooth.continuous (smooth_of_dep hck hdep)) _ 2) hk₂0.le hCT
      hvar (ht2.trans hcov)
  -- the two bounds of the residual
  obtain ⟨hq1, hq2⟩ := hn.quad R hR hRA
  obtain ⟨ht1, ht2⟩ := hn.test R hR hRA
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR8 : (0 : ℝ) < (R : ℝ) ^ (-8 : ℤ) := by positivity
  obtain ⟨_, hqt⟩ := hQT βss δ j βbar hEx β hβ M hM F hF m hm
  obtain ⟨Φ, hΦd, hΦk, -, g, hg, hgle⟩ := hqt hαQ R hR hq1
  have hf2 : MemLp (fun U : Field (Torus (F.side m)) (SU N) =>
      α * (plaqRho U - ∫ V, plaqRho V ∂(F.law m (hdef m hm)))) 2 (F.law m (hdef m hm)) := by
    rw [centred_eq]; exact hφ.sub (memLp_const _)
  have hup : cubeResidual (F.law m (hdef m hm)) (internalLinks (centredCubeT R))
      (fun U => α * (plaqRho U - ∫ V, plaqRho V ∂(F.law m (hdef m hm)))) ≤
        ENNReal.ofReal (Cu * (R : ℝ) ^ (-8 : ℤ)) := by
    refine (resid_le hHS.2.2.2.2.2.1 (isSmooth_energyAt F m (hdef m hm)) (law_eq F m (hdef m hm)) hΦk hΦd hg
      hf2).trans (ENNReal.ofReal_le_ofReal (hgle.trans ?_))
    have := mul_le_mul_of_nonneg_left hq2 hCQ.le
    rw [hCu]
    linarith
  obtain ⟨w, s, hdis, Ft, hdep, hck, -, hvar, hcov⟩ := hst hαT R hR ht1
  have hk0 : 0 ≤ cT / 2 * (R : ℝ) ^ (-4 : ℤ) := by positivity
  have hlo : ENNReal.ofReal (cT ^ 2 / (4 * CT) * (R : ℝ) ^ (-8 : ℤ)) ≤
      cubeResidual (F.law m (hdef m hm)) (internalLinks (centredCubeT R))
        (fun U => α * (plaqRho U - ∫ V, plaqRho V ∂(F.law m (hdef m hm)))) := by
    have h := le_resid (S := internalLinks (centredCubeT R)) (fun e he he' => hdis e.1 he.1 he'.1) hck hdep hφ hk0
      hCT hvar (ht2.trans hcov)
    rw [centred_eq]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h
    have e : ((R : ℝ) ^ (-4 : ℤ)) ^ 2 = (R : ℝ) ^ (-8 : ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [mul_pow, e]; ring
  have hRs : 2 * R + 1 < ((F.side m : ℕ+) : ℕ) := by
    have h := hRA.trans_lt hn.lt_side
    have h' : (2 * R + 1 : ℝ) < (((F.side m : ℕ+) : ℕ) : ℝ) := by linarith
    exact_mod_cast h'
  obtain ⟨r1, r2, r3, r4, r5⟩ := ratio_bounds hCP F m (hdef m hm) hL hv hstar (var_le F m (hdef m hm) h3) hcD R hR
    hRs (fun hgr n hn0 hd => hDir F m (hdef m hm) hαD hL _ hgr h3 h2 n hn0 hd) (by positivity)
    hlo hup
  refine ⟨r1, r2, r3, le_trans (le_of_eq ?_) r4, r5.trans (le_of_eq ?_)⟩ <;> ring

end YMFlow.M456.Proofs.TheoremE
