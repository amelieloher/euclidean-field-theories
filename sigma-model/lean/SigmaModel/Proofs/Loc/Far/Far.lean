module

public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Proofs.Loc.Far.ActionOscillation
public import SigmaModel.Proofs.Loc.Far.Bare
public import SigmaModel.Proofs.Loc.Far.CoverBridge
public import SigmaModel.Proofs.Loc.Far.CubeDecay
public import SigmaModel.Proofs.Loc.Far.ExponentRectangle
public import SigmaModel.Proofs.Loc.Far.Geometry
public import SigmaModel.Proofs.Loc.Far.Moment
public import SigmaModel.Proofs.Loc.Far.Rates
import SigmaModel.Proofs.Loc.Far.Scales
import SigmaModel.Proofs.Loc.History.Marginals
import SigmaModel.Proofs.Loc.PrefixExtension.Closed.LocDensityIdentity
import SigmaModel.Proofs.Loc.ActionDerivative.Action
import SigmaModel.Proofs.Loc.SiteSums.ExponentOscillation
import SigmaModel.Proofs.Loc.Sparse.Probability
import SigmaModel.Proofs.Loc.SiteSums.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! LocDerivativeFar (L2858–L2870, L2976–L2996, L3010–L3021).
Sparse connected sets control the common cover comparison. The finite differences use the
scale from L3017 and each rotation keeps its own time coordinate. -/

public section

namespace SigmaModel

open Classical MeasureTheory LocFar

private theorem farOnChain (tail : LocBondTail.Stmt) (cover : LocCoverDifference.Stmt) :
    ∃ D : ℕ, 1 ≤ D ∧ LocDerivativeFar.OnChain D := by
  obtain ⟨E, hE, osc⟩ := LocExponentOscillation.proof
  refine ⟨E + 13, by omega, ?_⟩
  intro n L _ hn hL K φ A CL σ hK P Dlog hP r p hr hp
  rcases hK with ⟨hreg, hg, _hsym, hgeom, hc₀, hcoef⟩
  let D := E + 13
  let P' : ℝ := (E : ℝ) + 11
  let Q := 4 + 2 * stiffGamma n L
  have hQ : 1 ≤ Q := by
    have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h : 0 ≤ stiffGamma n L := by
      unfold stiffGamma
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
    unfold Q
    linarith
  obtain ⟨Co, bo, hCo, hbo, ho⟩ := osc n L hn hL K φ CL σ hgeom hc₀ hcoef P Dlog hP
  obtain ⟨Cx, Cx', hCx, hCx', hx⟩ := exponentRectangle (n := n) K φ CL σ hgeom hc₀ hcoef
  obtain ⟨ε, hε, _, hfcover⟩ := filledCoverRectangle cover n hn
  obtain ⟨_, _, htail⟩ := LocBondTail.onChain tail n L hn hL φ A K CL σ hreg hg hgeom hc₀
    hcoef P Dlog hP
  obtain ⟨cT, bT, hcT, hbT, hT⟩ := htail (ε / 2) (by positivity)
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  obtain ⟨cs, Cs, bs, hcs, hCs, hbs, hS⟩ :=
    LocSparseProbability.proof n hn P' P cT (by unfold P'; linarith) hP hcT
  let Csite := Co + 2 * Q
  have hCsite : 0 < Csite := by unfold Csite; positivity
  obtain ⟨ck, Ck, bk, hck, hCk, hbk, hcover⟩ :=
    hfcover Csite E P' hCsite.le hE' (by unfold P'; linarith)
  obtain ⟨bd, hbd, hδ⟩ := LocSiteSums.oscillation_scales P Dlog (by linarith)
  obtain ⟨Br, hBr, hder⟩ := LocActionDerivative.proof n hn A Q hQ r (by omega)
  obtain ⟨Bn, hBn, hnext⟩ := LocActionDerivative.proof n hn A Q hQ (r+1) (by omega)
  let a := min ck Cx / ((r : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have ha_eq : ((r + 1 : ℕ) : ℝ) * a = min ck Cx := by
    rw [Nat.cast_add, Nat.cast_one, mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  let Cz := r * Bn + (2 : ℝ) ^ r * (Ck + Cx')
  have hCz : 0 < Cz := by unfold Cz; positivity
  obtain ⟨c, C, hc, hC, hmom⟩ :=
    exponentialMomentWithException hp hCz hBr hCs ha hcs r (max (r+1) 5)
  let b₀ := max (max 100 (Real.exp 4)) (max (max bo bd) (max (max bT bs)
    (max bk (max (4 / ε) (8 * r / (a * ε))))))
  have hb₀ : 1 < b₀ := (by norm_num : (1 : ℝ) < 100).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c, C, b₀, hc, hC, hb₀, ?_⟩
  intro s β b Y i t w _ _ hbzero hbstart htw hscale hin hb₀' hside X hav T μ U word l hlen hw
    hdist hl
  simp only [b₀, max_le_iff] at hb₀'
  rcases hb₀' with ⟨⟨hb100, hbexp⟩, ⟨⟨hbo', hbd'⟩, ⟨⟨hbT', hbs'⟩,
    hbk', hbfill, hbstep⟩⟩⟩
  have hb : 1 ≤ b i := (by norm_num : (1 : ℝ) ≤ 100).trans hb100
  have hbpos : 0 < b i := zero_lt_one.trans_le hb
  rcases hscale with ⟨hsL, hsP, hsD, hsH, hiN, hsr⟩
  have hsteps (k : ℕ) (hk : k < i) : (K.grid k).IsRegular A ∧ 0 < b k :=
    ⟨by rw [hg]; exact hreg, zero_lt_one.trans_le (hbstart k hk)⟩
  have hcompatible : X.IsCompatible K.grid i := by
    rw [hg]
    exact rectChain_isCompatible φ L t w i (fun k hk => (htw k hk).1)
      (fun k hk => (htw k hk).2)
  have hrat := (strengthRatio hn hL hsL hsH hiN hin).2
  have hbAll (k : ℕ) (hk : k ≤ i) : 1 ≤ b k := by
    rcases hk.lt_or_eq with hk | rfl
    · exact hbstart k hk
    · exact hb
  have hregAll (k : ℕ) (hk : k < i) : (K.grid k).IsRegular A ∧ b k ≤ Q * b (k + 1) :=
    ⟨(hsteps k hk).1, hrat k hk⟩
  have ⟨hmeas, hglobal⟩ := hder K.grid X b β i hcompatible hbzero hbAll hregAll i le_rfl
    word hlen hw
  have hbr : ∀ q, |locWordDeriv word U q| ≤ Br * (b i) ^ r := fun q => (hglobal q).2
  have hnxt (w' : LocWord (X.Grp i) n) (hh : w'.length = word.length + 1) (hw' : w'.IsUnit)
      (q : Config (X.Grp i) n) :
      |locWordDeriv w' U q| ≤ Bn * (b i) ^ (r + 1) :=
    ((hnext K.grid X b β i hcompatible hbzero hbAll hregAll i le_rfl w'
      (hh.trans (congrArg (· + 1) hlen)) hw').2 q).2
  obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hd⟩ := hdist
  obtain ⟨j, rfl⟩ := List.get_of_mem h₁
  obtain ⟨k, rfl⟩ := List.get_of_mem h₂
  let x := (word.get j).1
  let y := (word.get k).1
  have hBpow : b i ≤ b i ^ (D + 1) := by
    simpa using pow_le_pow_right₀ hb (show 1 ≤ D + 1 by omega)
  have hl₁ : 1 < l := by
    exact_mod_cast (show (1 : ℝ) < l by linarith [hBpow.trans hl])
  have hxy : x ≠ y := by
    intro e
    have he : l ≤ T.graphDist x y := hd
    rw [e, ObsLoads.graphDist_self] at he
    omega
  rcases eq_or_ne i 0 with rfl | hi
  · have hz : ∀ q, locWordDeriv word U q = 0 := fun q =>
      bareWordDerivative hn X K.grid b β word hw j k (hl₁.trans_le hd)
        (by positivity) hnxt q
    simp [funext hz]
  · let _ : DecidableEq (X.Grp i) := Classical.decEq _
    have hip : 0 < i := Nat.pos_of_ne_zero hi
    have hav' := hav.resolve_left hi
    let bi := b i
    let u := s.u i
    let M := s.M i
    let R := (l : ℝ) / bi ^ (D - 1)
    obtain ⟨hside', hl', hR, hM, hMlog, hMb, hMR, hu, hub, hui, hu2, hω, ht3, hw3,
      hfillm, hfillt⟩ :=
      farGeometry s (E := E) hb100 hbexp hε hbfill (by rwa [hsP]) hsr hside hl
    have hbiR : bi ≤ R := (show bi ≤ bi ^ 2 by
      simpa using pow_le_pow_right₀ hb (show 1 ≤ 2 by decide)).trans hR
    have hR₀ : 0 ≤ R := hbpos.le.trans hbiR
    have ⟨_, _, _, hδ₀, hδM⟩ := hδ s i bi hsP hsD hsr hbd'
    have hδ' : s.δ i ≤ 4 := by
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀
        (show (1 : ℝ) ≤ M by exact_mod_cast hM) (n := 2)) hδ₀
      exact (by simpa only [one_mul] using h : s.δ i ≤ _).trans hδM
    have hLong : T.Long (min (t i : ℝ) (w i)) :=
      Periods.long_square _ _ _ (min_le_left _ _) (min_le_right _ _)
    obtain ⟨F, V, hF, hV, _, hDensity⟩ := LocDensityIdentity.proof n hn K s A β b Y i X
      hcompatible hsteps hav' i le_rfl hip _ hLong
    let W := fun q => locExponent T K i bi u F false 0 q q
    let Z := periodPartition (X.per 0).proj n β
    let V₀ : ℝ := (Y i).vol * Fintype.card (X.Grp i)
    have hZ : 0 < Z := LocDerivative.partition_pos X (by omega) β
    have hCov : ∀ q, T.coverSum V u q = Real.exp (Real.log Z - V₀ - U q - W q) :=
      coverExponential U W (T.coverSum V u) Z V₀ hZ (fun q => (hDensity q).2)
    have hOsc : LocSiteOscillation Csite E bi U W := by
      intro o q q' hq
      refine ⟨?_, ?_⟩
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        have hh := actionOscillation hn X K.grid b β A i'
          (fun k hk => hsteps k (Nat.lt_succ_iff.mpr hk)) o q q' hq
        refine hh.trans ((mul_le_mul_of_nonneg_left (hrat i' (Nat.lt_succ_self _))
          (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCo.le) hbpos.le
      · rw [Real.rpow_natCast]
        have hCQ : 0 ≤ 2 * Q := mul_nonneg (by norm_num) (zero_le_one.trans hQ)
        have hEpow : 0 ≤ bi ^ E := pow_nonneg hbpos.le _
        exact (ho s i bi hsL hsP hsD hsH hiN hsr hbo' T F hF o q q' hq).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCQ) hEpow)
    have hprob := (LocHistoryMarginals.proof n hn K.grid A b β i X hcompatible hsteps).2
      ⟨i, Nat.lt_succ_self _⟩
    have : IsProbabilityMeasure μ := hprob.2.2.1
    have ht : ∀ I : Finset (EdgeOf (X.Grp i)),
        μ {q | ∀ e ∈ I, ε * u / 2 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-cT * I.card * Real.log bi ^ (2 * P))) := by
      intro I
      have h := (hT s β b Y i t w hbzero (fun k hk => (hsteps k hk).2) htw
        ⟨hsL, hsP, hsD, hsH, hiN, hsr⟩ hbT' hside.1 hside.2.1 hav I).2
      simpa only [bi, u, div_mul_eq_mul_div] using h
    let bad : Set (Config (X.Grp i) n) := {q | ¬ locSparseAt T (locMarks T q ε u) bi P' l x}
    have hbad : MeasurableSet bad := measurableSparseFailure T bi P' ε u l x
    have hsparse : μ bad ≤ ENNReal.ofReal (Cs * Real.exp (-(cs * R))) := by
      have h := hS bi u ε hbs' hu hε (t i) (w i) l hside.1 hside.2.1 hside' hl' μ ht x
      have he : bi ^ (P' + 1) = bi ^ (D - 1) := by
        rw [show P' + 1 = ((D - 1 : ℕ) : ℝ) by
          rw [show D - 1 = E + 12 by unfold D; omega]
          unfold P'
          push_cast
          ring, Real.rpow_natCast]
      rw [he] at h
      rw [show -(cs * R) = -cs * (l : ℝ) / bi ^ (D - 1) by unfold R; ring]
      exact h
    have hRect (base : Config (X.Grp i) n) (hgood : base ∉ bad)
        (q : Config (X.Grp i) n) (v z : Sph n)
        (hq : LocRegionNear base q ε u)
        (hxq : LocRegionNear base (Function.update q x v) ε u)
        (hyq : LocRegionNear base (Function.update q y z) ε u)
        (hxyq : LocRegionNear base (Function.update (Function.update q x v) y z) ε u) :
        |rectangle U q x y v z| ≤ (Ck + Cx') * bi ^ 5 * Real.exp (-((r+1 : ℕ) * a * R)) := by
      have hsp : locSparseAt T (locMarks T base ε u) bi P' l x := by
        simpa [bad] using hgood
      have hcover' := hcover bi u (s.ω i) (t i) (w i) M l hbk' hu hub hM hMlog ht3 hw3
        hside' hl' hfillm hfillt hω V hV U W hOsc ⟨Real.log Z - V₀, hCov⟩ base x y hsp hxy
        hd q v z hq hxq hyq hxyq
      have hX' := hx T i M bi u (s.δ i) hb hu2 hM hMb hδ' F hF q x y v z hxy
      have hm : 0 < (M : ℝ) ^ 2 := by positivity
      have hrM : R ≤ (l : ℝ) / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm hMR
      have hrb : R ≤ (T.graphDist x y : ℝ) / bi :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbpos (by
          simpa using pow_le_pow_right₀ hb (show 1 ≤ D - 1 by omega))).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hd) hbpos.le)
      have h₁ := exponentialRate hck.le hR₀ hm (ha_eq.trans_le (min_le_left _ _)) hrM
      have h₂ := exponentialRate hCx.le hR₀ hbpos (ha_eq.trans_le (min_le_right _ _)) hrb
      refine (actionRectangle U W (T.coverSum V u) (Real.log Z - V₀) hCov q x y v z).trans ?_
      exact (add_le_add hcover' hX').trans (sumExponentials hCk.le hCx'.le hb h₁ h₂)
    obtain ⟨Uₐ, hUₐ, hUe⟩ := actionExtension hn X K.grid b β A i hsteps
    have hsmall := timeStepSmall ha hε hb hui hR r hbstep
    have hgood (q : Config (X.Grp i) n) (hq : q ∉ bad) :
        |locWordDeriv word U q| ≤ Cz * bi ^ max (r+1) 5 * Real.exp (-(a * R)) := by
      exact cubeDecay word hw hlen q j k hxy U Uₐ hUₐ hUe hBn.le (by positivity) hb hsmall
        hnxt (hRect q hq)
    have hfinal := hmom hb hbiR hmeas hbad hsparse hbr hgood
    refine hfinal.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hC.le))
    have h : (l : ℝ) / bi ^ D ≤ R :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hbpos _)
        (pow_le_pow_right₀ hb (by omega))
    have hc' := neg_le_neg (mul_le_mul_of_nonneg_left h hc.le)
    rw [show -c * (l : ℝ) / bi ^ D = -(c * ((l : ℝ) / bi ^ D)) by ring]
    exact hc'

/-- The far estimate with precisely the named open inputs. -/
theorem LocDerivativeFar.proof_of (tail : LocBondTail.Stmt)
    (cover : LocCoverDifference.Stmt) : LocDerivativeFar.Stmt := by
  obtain ⟨D, hD, hFar⟩ := farOnChain tail cover
  refine ⟨D, hD, ?_⟩
  intro n L _ hn hL K φ A C σ hK P Dlog hP r p hr hp
  obtain ⟨c, C', b₀, hc, hC', hb₀, hx⟩ := hFar n L hn hL K φ A C σ hK P Dlog hP r p hr hp
  refine ⟨c, C', b₀, hc, hC', hb₀, ?_⟩
  intro s β b Y i t w _ _ hbzero hbstart hs hin hb hside
  exact hx s β b Y i (towerSide L t i) (towerSide L w i) hbzero hbstart
    (fun k hk => ⟨towerSide_eq_mul L t hk, towerSide_eq_mul L w hk⟩) hs hin hb
    (by simpa [towerSide] using hside)

end SigmaModel






