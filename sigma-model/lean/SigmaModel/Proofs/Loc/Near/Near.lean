module

public import SigmaModel.Statements.Loc.Derivatives
import SigmaModel.Proofs.Loc.Near.BareEstimate
import SigmaModel.Proofs.Loc.Near.GoodDifference
import SigmaModel.Proofs.Loc.Near.Pointwise
import SigmaModel.Proofs.Loc.Near.NearBounds
import SigmaModel.Proofs.Loc.ActionDerivative.Action
import SigmaModel.Proofs.Loc.Bonds.Moment
import SigmaModel.Proofs.Loc.Bonds.Tail
import SigmaModel.Proofs.Loc.Chessboard.Chessboard
import SigmaModel.Proofs.Loc.Difference.CoverDifference
import SigmaModel.Proofs.Loc.Far.Scales
import SigmaModel.Proofs.Loc.Far.ShiftedJet
import SigmaModel.Proofs.Loc.History.Marginals
import SigmaModel.Proofs.Loc.Reflection.Observation
import SigmaModel.Proofs.Loc.RegionFilling.Closed.LocRegionFilling
import SigmaModel.Proofs.Loc.Rough.Moment
import SigmaModel.Proofs.Loc.SiteSums.ExponentOscillation
import SigmaModel.Proofs.Loc.Sparse.Probability
import Mathlib.Tactic.Linarith

/-! The local ordered derivative estimate `LocDerivativeNear` (L2858–L2864, L2873–L3008). -/

public section

open Filter MeasureTheory

namespace SigmaModel

open LocNear

private theorem action_orders (n : ℕ) (hn : 3 ≤ n) (A : ℕ → ℝ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → StepGrid) (X : TorusChain) (b : ℕ → ℝ) (β : ℝ) (J : ℕ),
      X.IsCompatible g J → b 0 = β → (∀ i ≤ J, 1 ≤ b i) →
      (∀ i < J, (g i).IsRegular A ∧ b i ≤ Q * b (i + 1)) →
      ∀ (w : LocWord (X.Grp J) n), 1 ≤ w.length → w.length ≤ 8 → w.IsUnit →
      ∀ q, |locWordDeriv w (X.locAction g b β J) q| ≤ C * b J ^ 8 := by
  classical
  let I : Finset ℕ := Finset.Icc 1 8
  choose C hC hjet using fun k : ↥I =>
    LocActionDerivative.proof n hn A Q hQ k.1 (Finset.mem_Icc.mp k.2).1
  let C₀ := 1 + ∑ k : ↥I, C k
  have hSum : 0 ≤ ∑ k : ↥I, C k := Finset.sum_nonneg fun k _ => (hC k).le
  have hC₀ : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one hSum
  refine ⟨C₀, hC₀, ?_⟩
  intro g X b β J hcompat hβ hb hg w h₁ h₈ hw q
  let k : ↥I := ⟨w.length, Finset.mem_Icc.mpr ⟨h₁, h₈⟩⟩
  have hle : C k ≤ C₀ := by
    have h := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset ↥I)) => (hC a).le)
      (Finset.mem_univ k)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  exact ((hjet k g X b β J hcompat hβ hb hg J le_rfl w rfl hw).2 q).2.trans
    (mul_le_mul hle (pow_le_pow_right₀ (hb J le_rfl) h₈)
      (pow_nonneg (zero_le_one.trans (hb J le_rfl)) _)
      hC₀.le)

private theorem decay_compare {a c b sig : ℝ} {k : ℕ} (ha : 0 ≤ a) (hs : 0 ≤ sig)
    (hlog : sig ≤ 2 * Real.log b) (hc : c ≤ a / (2 : ℝ) ^ k) :
    Real.exp (-a * Real.log b ^ k) ≤ Real.exp (-c * sig ^ k) :=
  (sigma_decay ha hs hlog).trans <|
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (by positivity))

theorem LocDerivativeNear.proof : LocDerivativeNear.Stmt := by
  classical
  have hTail : LocBondTail.Stmt :=
    LocBondTail.proof_of
      (LocBondMoment.proof_of LocRoughMoment.proof LocObservationReflection.proof
        LocChessboardLaw.proof LocHistoryMarginals.proof)
      LocHistoryMarginals.proof
  obtain ⟨D, hD, hDiff⟩ := good_difference hTail LocSparseProbability.proof
    LocRegionFilling.proof LocCoverDifference.proof LocExponentOscillation.proof
    LocHistoryMarginals.proof
  refine ⟨D, hD, ?_⟩
  intro n L _ hn hL K φ A C_L σ hK P Dlog hP
  obtain ⟨ε, c₁, hε, hε₁, hc₁, hDiff⟩ := hDiff n L hn hL K φ A C_L σ hK P Dlog hP
  obtain ⟨c₀, hc₀, hBare⟩ := bare_estimate hTail n L hn hL K φ A C_L σ hK P Dlog hP
  obtain ⟨hGrid, hgrid, _, hv, hcgeom, hPoly⟩ := hK
  let Q := 4 + 2 * stiffGamma n L
  have hQ : 1 ≤ Q := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hh : 0 ≤ stiffGamma n L := by
      unfold stiffGamma
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
    dsimp [Q]
    linarith
  obtain ⟨Cₐ, hCₐ, hAction⟩ := action_orders n hn A Q hQ
  obtain ⟨Cₓ, c₂, b₂, hCₓ, hc₂, _, hExp⟩ :=
    near_exponent_bounds n K hv hcgeom σ hPoly P Dlog ε hP hε hε₁
  let c := min c₀ (min (c₁ / (2 : ℝ) ^ 12)
    (min ((1 / 2 : ℝ) / (2 : ℝ) ^ 9) (c₂ / (2 : ℝ) ^ 9)))
  have hc : 0 < c := lt_min hc₀ (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hcₐ : c ≤ c₀ := min_le_left _ _
  have hcᵦ : c ≤ c₁ / (2 : ℝ) ^ 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hcₓ : c ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ 9 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcᵣ : c ≤ c₂ / (2 : ℝ) ^ 9 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, 3, hc, by norm_num, fun Ksites _ => ?_⟩
  obtain ⟨b₀, hb₀, hBare⟩ := hBare Ksites
  obtain ⟨b₁, _, hDiff⟩ := hDiff Ksites
  obtain ⟨b₃, hb₃⟩ := eventually_atTop.mp ((near_cutoff_scales hε hP).and
    ((rotation_step_small hε).and (cube_error_absorbed (add_pos hCₐ hCₓ) 8)))
  let bmin := max (max b₀ b₁) (max (max b₂ b₃) (max 4 (Real.exp (1 + Real.log 4))))
  refine ⟨3, bmin, by norm_num, hb₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro s β b B Y i t w _ _ hβ hprev hscale hAll hb _ hB hside X T μ U z sig hav S hS
  have hb₀' : b₀ ≤ b i := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb₁' : b₁ ≤ b i := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb₃' : max (max b₂ b₃) (max 4 (Real.exp (1 + Real.log 4))) ≤ b i :=
    (le_max_right _ _).trans hb
  have hb₂' : b₂ ≤ b i := (le_max_left _ _).trans ((le_max_left _ _).trans hb₃')
  have hb₄ : 4 ≤ b i := (le_max_left _ _).trans ((le_max_right _ _).trans hb₃')
  have hbe : Real.exp (1 + Real.log 4) ≤ b i :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hb₃')
  have hbpos : 1 ≤ b i := (by norm_num : (1 : ℝ) ≤ 4).trans hb₄
  have hB₁ : 1 ≤ B i := by linarith [hscale.2.2.2.2.2.2, hB.1]
  have hsig : 0 ≤ sig := by change 0 ≤ 1 + Real.log (B i); linarith [Real.log_nonneg hB₁]
  have hlog : sig ≤ 2 * z :=
    sigma_le_two_log hscale.2.2.2.2.2 hB hbe (zero_lt_one.trans_le hB₁)
  by_cases hi : i = 0
  · subst i
    obtain ⟨good, hg, hμ, hgood⟩ :=
      hBare s β b Y (B 0) t w hβ hscale hb₀' hB hside.1 hside.2.1 S hS
    refine ⟨0, fun h => by omega, good, hg, hμ.trans ?_, fun q hq => ⟨(hgood q hq).1, ?_⟩⟩
    · apply ENNReal.ofReal_le_ofReal
      have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcₐ)
        (pow_nonneg hsig 12))
      linarith [Real.exp_pos (-c * sig ^ 12)]
    · intro word hl _ _ _ _
      change |locWordDeriv word (fun p => U p + (-periodEnergy T.proj β p)) q| ≤ _
      have h₀ : locWordDeriv word (fun p => U p - periodEnergy T.proj β p) q = 0 :=
        (hgood q hq).2 word hl
      have hEq : (fun p => U p + (-periodEnergy T.proj β p)) =
          (fun p => U p - periodEnergy T.proj β p) :=
        funext fun p => (sub_eq_add_neg (U p) (periodEnergy T.proj β p)).symm
      rw [hEq, h₀, abs_zero]
      positivity
  have hi' : 0 < i := Nat.pos_of_ne_zero hi
  have hav' := hav.resolve_left hi
  obtain ⟨F, V, hF, hV, hAg, hdens, good, hg, hμ, hgood⟩ :=
    hDiff s β b Y i t w hi' hβ hprev hscale hAll hb₁' hside hav' S hS
  refine ⟨F, fun _ => ⟨V, hF, hV, hAg, hdens⟩, good, hg, hμ.trans ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (decay_compare hc₁.le hsig hlog hcᵦ) (by norm_num))
  have hcompat : X.IsCompatible K.grid i := by
    rw [hgrid]
    exact rectChain_isCompatible φ L _ _ i (fun _ hk => towerSide_eq_mul L t hk)
      (fun _ hk => towerSide_eq_mul L w hk)
  have hreg (k : ℕ) (_hk : k < i) : (K.grid k).IsRegular A := by rw [hgrid]; exact hGrid
  have hSteps (k : ℕ) (hk : k < i) : (K.grid k).IsRegular A ∧ 0 < b k :=
    ⟨hreg k hk, zero_lt_one.trans_le (hprev k hk)⟩
  have hbAll (k : ℕ) (hk : k ≤ i) : 1 ≤ b k := by
    rcases lt_or_eq_of_le hk with h | rfl
    · exact hprev k h
    · exact hbpos
  have hRatio := (LocFar.strengthRatio hn hL hscale.1 hscale.2.2.2.1
    hscale.2.2.2.2.1 hAll).2
  have hU := LocFar.actionExtension hn X K.grid b β A i hSteps
  obtain ⟨hcut, hstep, hcube⟩ := hb₃ _ ((le_max_right _ _).trans ((le_max_left _ _).trans hb₃'))
  let u := s.u i
  obtain ⟨_, _, huinv, hu₁, hu, _, hchord⟩ := hcut s i hscale.2.1 hscale.2.2.2.2.2
  let t₀ := Real.exp (-z ^ 10)
  have ht₀ : 14 * t₀ ≤ ε * u / 8 := hstep.trans (by gcongr)
  intro q hq
  obtain ⟨hshort, hval⟩ := hgood q hq
  refine ⟨hshort, fun word hl hl7 hunit hS' restore => ?_⟩
  let E₀ := locExponent T K i (b i) u F false 0 q
  let E₁ := locExponent T K i (b i) u F true (z ^ 14) q
  have hInc := incident_short T S q hshort (hchord.trans (by nlinarith : ε * u / 2 ≤ u))
  have hE (r : Bool) (p : Config (X.Grp i) n) (hp : LocRegionNear q p ε u) :
      ∃ f : (X.Grp i → Amb n) → ℝ, ∃ a : ℝ, ContDiffAt ℝ 8 f (Bg.ambientConfig p) ∧
        ∀ v, (∀ x ∉ S, v x = p x) →
          (if r then E₁ v else E₀ v) = f (Bg.ambientConfig v) + a := by
    have hmotion (x) : ‖(p x : Amb n) - q x‖ ≤ u := (hp x).trans (by nlinarith)
    cases r
    · exact local_exponent_ambient T K hv i (b i) u 0 false σ (hPoly i) (s.M i) (s.δ i)
        F hF hbpos hu hu₁ q p S hInc (short_under_motion T hu q p hmotion)
    · exact local_exponent_ambient T K hv i (b i) u (z ^ 14) true σ (hPoly i) (s.M i) (s.δ i)
        F hF hbpos hu hu₁ q p S hInc (short_under_motion T hu q p hmotion)
  have hEbound := hExp s i (b i) hscale.2.1 hscale.2.2.1 hscale.2.2.2.2.2 hb₂' T F S q
  have hqq : LocRegionNear q q ε u := fun x => by simp [show 0 ≤ ε * u / 8 by positivity]
  have hder (p) (hp : LocRegionNear q p ε u) (v : LocWord (X.Grp i) n)
      (hv' : v.length = word.length + 1) (hvU : v.IsUnit) (hvS : ∀ a ∈ v, a.1 ∈ S) :
      |locWordDeriv v U p| + |locWordDeriv v E₀ p| ≤ (Cₐ + Cₓ) * b i ^ 8 := by
    have hv₁ : 1 ≤ v.length := by omega
    have hv₈ : v.length ≤ 8 := by omega
    have hA := hAction K.grid X b β i hcompat hβ hbAll
      (fun k hk => ⟨hreg k hk, hRatio k hk⟩) v hv₁ hv₈ hvU p
    have hh := (hEbound p hF hshort hp v hv₁ hv₈ hvU hvS).1
    rw [add_mul]
    exact add_le_add hA hh
  have hrest := (hEbound q hF hshort hqq word hl (hl7.trans (by decide)) hunit hS').2
  have hres := residual_word U E₀ E₁ q S ε u t₀ ((Cₐ + Cₓ) * b i ^ 8)
    (Real.exp (-(b i))) (2 * Real.exp (-(1 / 2 : ℝ) * z ^ 9))
    (Real.exp (-c₂ * z ^ 9)) (Real.exp_pos _) (by positivity) ht₀
    word hl hl7 hunit hS' hU hE hder hval hqq
    (by simpa only [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast] using
      hcube word.length hl7)
    hrest (Real.exp_pos _).le restore
  have hEq (p : Config (X.Grp i) n) :
      locExponent T K i (b i) u F restore (z ^ 14) q p = (if restore then E₁ p else E₀ p) := by
    cases restore
    · exact locExponent_false_rad T K i (b i) u F (z ^ 14) q p
    · rfl
  have hf : locExponent T K i (b i) u F restore (z ^ 14) q =
      fun p => if restore then E₁ p else E₀ p := funext hEq
  simp only [ite_eq_right hi]
  rw [hf]
  refine hres.trans ?_
  have h₁ := decay_compare (by norm_num : (0 : ℝ) ≤ 1 / 2) hsig hlog hcₓ
  have h₂ := decay_compare hc₂.le hsig hlog hcᵣ
  linarith

end SigmaModel
