module

public import SigmaModel.Statements.Stiff.Locality
import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Bulk
import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Inputs
import SigmaModel.Proofs.Stiff.Interpolation.Closed.ConditionalInterpolation
import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final
import SigmaModel.Proofs.Stiff.SpinLiftJets.Proof
import SigmaModel.Proofs.Stiff.SpinLiftDifference.Proof
import SigmaModel.Proofs.Stiff.Taylor.Proof

/-! # ModifiedPairMoments, P2:L2684–2693. -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel

open ModifiedPairMoments

private theorem budget_le {X Y C b : ℝ}
    (hX : X ≤ Y) (hY : 0 ≤ Y) (hb : 1 ≤ b) :
    X + C*b ≤ (Y+C)*b := by
  rw [add_mul]
  exact add_le_add (hX.trans (le_mul_of_one_le_right hY hb)) le_rfl

/-- The modified interpolation has mixed derivative moments with a polynomial budget. -/
theorem ModifiedPairMoments.proof_of (hRD : RegularPotentialDifference.Stmt)
    (hPen : PenaltyPairMoments.Stmt) :
    ModifiedPairMoments.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rs, hrs, hS⟩ := RegularPotentialJets.proof d hd c B a hc hB ha trunc
  obtain ⟨rd, hrd, hD⟩ := hRD d hd c B a hc hB ha trunc
  obtain ⟨rj, hrj, Lj, hLj, hJ⟩ := SpinLiftJets.proof d hd c B a hc hB ha trunc vh hvh
  obtain ⟨rk, hrk, Lk, hLk, hK⟩ := SpinLiftDifference.proof d hd c B a hc hB ha trunc vh hvh
  obtain ⟨rp, hrp, hP⟩ := hPen d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨_, _, _, _, hI⟩ := ConditionalInterpolation.proof d hd φ hφ c B a vh hc hB ha hvh
    trunc radial
  obtain ⟨_, _, hT⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  let r := min rs (min rd (min rj (min rk rp)))
  have hr : 0 < r := lt_min hrs (lt_min hrd (lt_min hrj (lt_min hrk hrp)))
  have hrS : r ≤ rs := min_le_left _ _
  have hrD : r ≤ rd := (min_le_right _ _).trans (min_le_left _ _)
  have hrJ : r ≤ rj := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : r ≤ rk := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hrP : r ≤ rp := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, hr, fun csp hcsp => ?_⟩
  obtain ⟨Ls, hLs, hS⟩ := hS csp hcsp
  obtain ⟨Ld, _, hD⟩ := hD csp hcsp
  obtain ⟨Lp, _, hP⟩ := hP csp hcsp
  obtain ⟨Li, _, hI⟩ := hI csp hcsp
  obtain ⟨Lt, _, hT⟩ := hT csp hcsp
  refine ⟨max Ls (max Ld (max Lj (max Lk (max Lp (max Li Lt))))), le_max_of_le_left hLs, ?_⟩
  intro L hL h8 M hM p₁ hp₁ M' p Cc ac hM' hp hCc hac
  simp only [max_le_iff] at hL
  obtain ⟨hls,hld,hlj,hlk,hlp,hli,hlt⟩ := hL
  have hp₁' : 1 ≤ p₁ := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp₁
  let MC := constantBudget M
  have hMC := budget_pos hM
  obtain ⟨Cs, τs, hCs, hτs, hτs', hs⟩ := hS L hls h8 M hM
  obtain ⟨Cd, τd, hCd, hτd, _, hdif⟩ := hD L hld h8 M hM
  obtain ⟨Cj, τj, hCj, hτj, _, hj⟩ := hJ L hlj
  obtain ⟨Ck, τk, hCk, hτk, _, hk⟩ := hK L hlk
  obtain ⟨τp, σp, hτp, _, hσp, hσp', hpen⟩ :=
    hP L hlp h8 M hM p₁ hp₁ M' p Cc ac hM' hp hCc hac
  obtain ⟨τi, σi, hτi, hσi, _, hi⟩ :=
    hI L hli h8 MC M' p Cc ac hMC hM' hp hCc hac
  obtain ⟨_, τt, _, hτt, _, hTaylor⟩ := hT L hlt h8 MC M' hMC hM'
  obtain ⟨S, hS, hMass⟩ := uniform_weight_mass hr L
  let τ₀ := min τs (min τd (min τj (min τk (min τp (min τi (min τt (centreCap Cc ac)))))))
  have hτ₀ : 0 < τ₀ := by
    simp only [τ₀, lt_min_iff]
    exact ⟨hτs,hτd,hτj,hτk,hτp,hτi,hτt,centreCap_pos hCc hac⟩
  have hτ₀' : τ₀ < 1 := (min_le_left _ _).trans_lt hτs'
  refine ⟨τ₀, min σp σi, hτ₀, hτ₀', lt_min hσp hσi,
    (min_le_left _ _).trans_lt hσp', ?_⟩
  intro tests hv hrad penCut wallCut j Ader Ch ch hCh hch
  have hτ := hrad.1
  have hτ' := hrad.2.1.trans hτ₀'.le
  have hsmall := hrad.2.1
  simp only [τ₀, le_min_iff] at hsmall
  obtain ⟨hτs,hτd,hτj,hτk,hτp,hτi,hτt,hτcap⟩ := hsmall
  have hσ := hrad.2.2.2.1
  have hrp' : ConditionalRadii tests τp σp :=
    ⟨hτ, hτp, hrad.2.2.1, hσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le),
      hrad.2.2.2.2⟩
  have hri : ConditionalRadii tests τi σi :=
    ⟨hτ, hτi, hrad.2.2.1, hσ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le),
      hrad.2.2.2.2⟩
  obtain ⟨bp, Cpen, P, hbp, hCpen, hpen⟩ := hpen tests hv hrp' penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨bi, _, _, hbi, _, _, Cp, hCp, hi⟩ := hi tests hv hri penCut wallCut j Ader Ch ch hCh hch
  let A := (tests.τ^8)⁻¹
  let H := 1 + (Cp (2*p₁))^2*S
  let Xs := Cs*A
  let Ys := Cd*(1+M')*A
  let Xh := Cj*Ch*A
  let Yh := Ck*(Ch+Ch)*A
  let C := (Xs+Ys+Xh+Yh)*H+Cpen
  have hH : 0 < H := by dsimp [H]; positivity
  have hC : 0 < C := by dsimp [C, Xs, Ys, Xh, Yh, A]; positivity
  refine ⟨max bp bi, C, P, hbp.trans (le_max_left _ _), hC, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDpen hDwall hb hIn V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hmatch
    t ht ht' N
  subst tests
  have hbp' := (le_max_left bp bi).trans hb
  have hbi' := (le_max_right bp bi).trans hb
  have hb1 := hbp.trans hbp'
  have hb0 : 0 < D.b := zero_lt_one.trans_le hb1
  have hIn' := constant_input hIn hM
  have hInput := hIn
  obtain ⟨hl, hdφ, _, hprec, hquad, hreg, hbτ, _, hhist⟩ := hInput
  have hTaylor' := hTaylor g hg hl D hdφ hDtr hτ hτt hbτ hprec hquad p hIn'.2.2.2.2.2.1
  have hGeom V hV E hE := And.intro (hTaylor' V hV E hE).1 (hTaylor' V hV E hE).2.1
  obtain ⟨H₀⟩ := make_endpoint hIn hCc hac hb0 hτ (hτs.trans_lt hτs') hτcap hGeom hV₀ hE₀
  obtain ⟨H₁⟩ := make_endpoint hIn hCc hac hb0 hτ (hτs.trans_lt hτs') hτcap hGeom hV₁ hE₁
  let μ := euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ (some N) t)
  obtain ⟨_, _, hμ, _, hmom⟩ := hi g hg D hDφ rfl hDtr hDr hDpen hDwall hbi' hIn'
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ t ht ht' (some N)
  let _ : IsProbabilityMeasure μ := hμ
  have hp₂ : 2 ≤ 2*p₁ := le_mul_of_one_le_right (by norm_num) hp₁'
  have hw := weight_moment hp₁' (μ := μ)
    (fun x => ⟨(hmom (2*p₁) hp₂ x).1, (hmom (2*p₁) hp₂ x).2.1⟩)
    (hMass g hg hl)
  have hrs' := hs g hg hl D hdφ hDtr hτ hτs hbτ hprec hquad M' p hM' hreg
  have hrd' := hdif g hg hl D hdφ hDtr hτ hτd hbτ hprec hquad M' p hM' hreg
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hmatch
  have hReg : PairJetBounds V₀ V₁ (regularPair D V₀ V₁ E₀ E₁) t μ p₁ (Xs*H) (Ys*H) r := by
    apply affine_bounds H₀ H₁ _ _ H₀.regular_smooth H₁.regular_smooth ht ht' hr.le
      (by dsimp [Xs,A]; positivity) (by dsimp [Ys,A]; positivity) hw
    · intro z m hm hm₈ I v hunit i
      exact ⟨normalize_envelope hτ hτ' hm₈ hrS hrs.le hCs.le (by positivity) le_rfl
        (hrs' V₀ hV₀ E₀ hE₀ z m hm hm₈ I v hunit i),
        normalize_envelope hτ hτ' hm₈ hrS hrs.le hCs.le (by positivity) le_rfl
        (hrs' V₁ hV₁ E₁ hE₁ z m hm hm₈ I v hunit i)⟩
    · intro z m hm hm₇ I v hunit i
      exact normalize_envelope hτ hτ' (by omega) hrD hrd.le (by positivity)
        (add_nonneg (by positivity) (change_nonneg V₀ V₁ _)) le_rfl
        (hrd' z m hm hm₇ I v hunit i)
  let F := fun r => Real.log (D.Z r)
  have hf := history_control hhist hb0.le hCh.le hch.le
  have hj' := hj g hg hl D hdφ hDtr hτ hτj hprec F Ch Ch hCh.le hf
  have hk' := hk g hg hl D hdφ hDtr hτ hτk hprec F Ch Ch hCh.le hCh.le hf
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hmatch
  have hHist : PairJetBounds V₀ V₁ (historyPair D V₀ V₁ E₀ E₁) t μ p₁ (Xh*H) (Yh*H) r := by
    apply affine_bounds H₀ H₁ _ _ H₀.history_smooth H₁.history_smooth ht ht' hr.le
      (by dsimp [Xh,A]; positivity) (by dsimp [Yh,A]; positivity) hw
    · intro z m hm hm₈ I v hunit i
      exact ⟨normalize_history_envelope hτ hτ' hm₈ hrJ hrj.le (by positivity) (by positivity)
        (hj' V₀ hV₀ E₀ hE₀ z m hm hm₈ I v hunit),
        normalize_history_envelope hτ hτ' hm₈ hrJ hrj.le (by positivity) (by positivity)
        (hj' V₁ hV₁ E₁ hE₁ z m hm hm₈ I v hunit)⟩
    · intro z m hm hm₇ I v hunit i
      exact normalize_history_envelope hτ hτ' (by omega) hrK hrk.le (by positivity)
        (add_nonneg (by positivity) (change_nonneg V₀ V₁ _)) (hk' z m hm hm₇ I v hunit i)
  have hPenalty := hpen g hg D hDφ rfl hDtr hDr hDpen hDwall hbp' hIn V₀ hV₀ V₁ hV₁
    E₀ E₁ hE₀ hE₁ hmatch t ht ht' N
  have hCb : 0 ≤ Cpen*D.b^P := by positivity
  have hPenalty' := pair_bounds_mono hPenalty hrP hrp.le hCb hCb le_rfl le_rfl
  have hAll := combine H₀ H₁ hv ht ht' N hp₁' hb1 hReg hHist hPenalty'
  have hX : 0 ≤ Xs*H + Xh*H := by dsimp [Xs,Xh,A]; positivity
  have hY : 0 ≤ Ys*H + Yh*H := by dsimp [Ys,Yh,A]; positivity
  have he : (Xs+Ys+Xh+Yh)*H = (Xs*H+Xh*H)+(Ys*H+Yh*H) := by ring
  have hsB : Xs*H + Xh*H + Cpen*D.b^P ≤ C*D.b^P := by
    dsimp only [C]
    rw [he]
    exact budget_le (le_add_of_nonneg_right hY) (add_nonneg hX hY) (one_le_pow₀ hb1)
  have hdB : Ys*H + Yh*H + Cpen*D.b^P ≤ C*D.b^P := by
    dsimp only [C]
    rw [he]
    exact budget_le (le_add_of_nonneg_left hX) (add_nonneg hX hY) (one_le_pow₀ hb1)
  exact pair_bounds_mono hAll le_rfl hr.le (add_nonneg hX hCb) (add_nonneg hY hCb) hsB hdB

end SigmaModel
