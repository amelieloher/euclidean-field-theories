module

public import SigmaModel.Proofs.Mob.Reference.Estimate
public import SigmaModel.Proofs.Mob.Reference.TowerSide
public import SigmaModel.Proofs.Spin.Grouped.Proof
public import SigmaModel.Proofs.Cost.AngleTensor.PredictionData
public import SigmaModel.Proofs.Cost.AngleChord.Scales
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Statements.Spin.Setup

/-! MobReference, e.mob.ref (L5173–L5184). The error fields and grouped
estimate are used with the supplied degree-one prediction family. -/

public section

namespace SigmaModel

open MeasureTheory MobReferenceProof SpinMeanProof SpinPredictionBounds CostAngleChord
open scoped ENNReal NNReal

/-- The reference estimate on every admitted terminal square. -/
theorem MobReference.proof_of (fields : SpinErrorFields.Stmt) : MobReference.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lf, hLf, hf⟩ := fields n hn φ hφ F
  obtain ⟨Lg, hLg, hg⟩ := SpinGroupedErrors.proof n hn φ hφ F
  refine ⟨max Lf Lg, hLf.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  have hfL : Lf ≤ L := (le_max_left _ _).trans hL
  have hgL : Lg ≤ L := (le_max_right _ _).trans hL
  have hL2 : 2 ≤ L := by have := hLf.trans hfL; omega
  refine ⟨2, le_rfl, ?_⟩
  intro H hH p M hp hM p' M' hpp hMM A' A₀ Cscore Cmom K' d hA' hA₀ hCs hCm
  have hp' : 2 ≤ p' := by exact_mod_cast (hp.trans hpp)
  have hp1 : 1 ≤ p' := one_le_two.trans hp'
  have hν := degree_one_exponent hn
  have hMν : 1 + spinNu n 1 < M' := by linarith [hν.2]
  let Af := max A' Cmom
  obtain ⟨Cf, Pf, hCf, hPf, hf⟩ := hf L hfL hdy K σ A P D H M₀ Af hA 1 p' M'
    K' (by omega) hp1 hMν
  let Aa := max Af Cf
  obtain ⟨Cg, Pg, hCg, hPg, hg⟩ := hg L hgL hdy K σ A P D H M₀ Aa hA 1 p' M'
    K' (by omega) hp' hMν
  obtain ⟨G, hG, hgeo⟩ := square_geometric_sum hn hL2
  obtain ⟨T, hT, htail⟩ := SpinErrorSum.proof (stiffGamma n L) (1/2) (spinNu n 1) M'
    (gamma_pos hn hL2) (by norm_num) hν.1 (by linarith)
  let Pmin := max (max Pf Pg) 5
  refine ⟨Cg*(6*G+3*T), Pmin, by positivity, hPf.trans_le
    ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Pper hPper b₀ Bmom hb₀ hBmom
  obtain ⟨bf, hbf, hf⟩ := hf Pper ((le_max_left _ _).trans
    ((le_max_left _ _).trans hPper))
  obtain ⟨bg, hbg, hg⟩ := hg Pper ((le_max_right _ _).trans
    ((le_max_left _ _).trans hPper))
  obtain ⟨be, hbe, hext⟩ := LocPrefixExtension.proof n L hn hL2 (max 3 A)
    (le_max_left _ _) P D M₀ H hM₀.le hH 1 1 zero_lt_one zero_lt_one Pper (by
      have hh : (5 : ℝ) ≤ Pper := (le_max_right _ _).trans hPper
      linarith)
  let Bmin := Bmom + bf + bg + be + 2*M₀ + 4 + 2*A'
  have hmin : Bmom ≤ Bmin := by dsimp [Bmin]; linarith
  refine ⟨Bmin, hmin, ?_⟩
  intro β b B Y s setup R pred fam k hk hBk t w _ _ S W window X μ r hr a
  have hbig : 2*M₀+4 ≤ B k := by dsimp [Bmin] at hBk; linarith
  have hremain i (hi : i ≤ k) := (setup.strength i (hi.trans hk)).2
  have sk := MeanScales.ofRemaining hn hL2 hremain hM₀.le hbig
  have hBi i (hi : i ≤ k) : B k ≤ B i := sk.B_large hn hL2 hi
  have hBpos i (hi : i ≤ k) : 0 < B i := by linarith [hBi i hi, sk.terminal]
  have hB1 i (hi : i ≤ k) : 1 ≤ B i := sk.terminal.trans (hBi i hi)
  have hbpos i (hi : i ≤ k) : 0 ≤ b i := (sk.b_pos hi).le
  have sr := MeanScales.ofRemaining hn hL2 (fun i hi => hremain i (hi.trans hr)) hM₀.le
    (hbig.trans (hBi r hr))
  have hβ : B 0 = β := by
    have hh := (hremain 0 (Nat.zero_le _)).1
    rw [pow_zero] at hh
    exact isRemaining_unique hn hh (isRemaining_one hh.2.1)
  obtain ⟨j, hj⟩ := window.2.2.2.2.2
  have hBek : be ≤ B k := by dsimp [Bmin] at hBk; linarith
  obtain ⟨J, hJ, hlag, hlong⟩ := hext β setup.beta_ge B b
    (fun i hi => (setup.strength i hi).2) k j (S 0) (W 0) window.2.1 window.2.2.1 hBek hj
  have hkJ : k ≤ J := by have := hlag k le_rfl; omega
  have had : X.IsAdmitted K.grid s A k := by
    rw [setup.grid]
    apply rectChain_isAdmitted φ L t w k s A hk
    intro i hi
    have hh := hlong i (hi.trans hkJ)
    have hside := mul_le_mul_of_nonneg_right (le_max_right 3 A)
      (Nat.cast_nonneg (α := ℝ) (s.M i))
    refine ⟨hside.trans ?_, hside.trans ?_⟩
    · simpa only [S, towerSide_div t k i hi] using hh.2.2.2.1
    · simpa only [W, towerSide_div w k i hi] using hh.2.2.2.2
  have hmargin : LocMargin L s.N k (S 0) (W 0) (B k) Pper := ⟨j,hj⟩
  have hb0k : b₀ ≤ B k := hBmom.trans (hmin.trans hBk)
  obtain ⟨_, ht, hm⟩ := fam.2 k hk hb0k
  have hmom := hm S W had hmargin (hmin.trans hBk)
  have htf := ht.mono_budget (le_max_left _ _ : A' ≤ Af) hBpos (by omega) hB1
  have hmf := hmom.mono_budget (le_max_right _ _ : Cmom ≤ Af) (by omega) hbpos
    (fun i hi => (hBpos i hi).le)
  have hta := htf.mono_budget (le_max_left _ _ : Af ≤ Aa) hBpos (by omega) hB1
  have hsetup := SpinMeanSetup.ofRegular setup
  have hfields := hf s.N β b B Y κ C₀ hsetup 0 k (by omega) hk
    (by dsimp [Bmin] at hBk; linarith : bf ≤ B k) t w had hmargin pred htf hmf
  have hgroup := hg s.N β b B Y κ C₀ hsetup 0 k (by omega) hk
    (by dsimp [Bmin] at hBk; linarith : bg ≤ B k) t w had hmargin pred hta
  have hgroup' : GroupedReference pred X β k p' M' Cg := by
    intro m hm c
    have hf' x := (hfields m (by omega) x).mono_budget (le_max_right _ _ : Cf ≤ Aa)
      (hbpos (0+m) (by omega))
    have hh := (hgroup m (by omega) hf' c).1
    convert hh using 1
    funext q
    exact refDefect_at hm c q
  have hrlarge : 2*A' ≤ B r := by
    have hh := hBi r hr
    dsimp [Bmin] at hBk
    linarith
  have hgeo' := hgeo b B r k hr sr
  have htail' := htail B b 0 r (Nat.zero_le _) sr.terminal (fun i hi =>
    ⟨sr.lower i hi, by linarith [(sr.compare i hi).1]⟩)
  rw [Nat.Ico_zero_eq_range] at htail'
  have hbound := reference_estimate hn hL2 hr setup.grid had.compatible sr hβ hp1
    hA'.le hrlarge hCg.le hG.le hT.le hMM ht hgroup' hgeo' htail' a
  have hsteps i (hi : i < k) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [setup.grid]; exact hK.1, sk.b_pos hi.le⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β k X had.compatible hsteps).1
  refine (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans hbound.2
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hpp

end SigmaModel
