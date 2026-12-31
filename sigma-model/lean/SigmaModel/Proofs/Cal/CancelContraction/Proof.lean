module

public import SigmaModel.Proofs.Cal.CancelContraction.OneStep
public import SigmaModel.Proofs.Cal.CancelContraction.Ready
import SigmaModel.Statements.Cal.Assembly

/-!
# CalCancelContraction, P2:L4930–4961
The normalized residual lift gives the single-child estimates, and the three
modes of the recursion preserve them by convex averaging.
-/

public section

namespace SigmaModel

open Cal Compact Stiff Bg CalCancelContraction

private theorem contraction_at_rules (r : Rules) (hr : r.Valid) (ready : ReadyRules r) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B : ℝ), 0 < B → ∀ χ : PassProfile 1 2,
    ∃ K : ℝ, 0 < K ∧ ∀ Dpatch Dlag : ℝ, 0 < Dpatch → 0 < Dlag →
    ∃ C P b₀ : ℝ, 0 < C ∧ 0 < P ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let m := ⌈Dpatch*logScale b⌉₊
    let ε := b^(-(1/4 : ℝ))
    b₀ ≤ b → i₁.val-i₀.val ≤ ⌈Dlag*logScale b+logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    ∀ S : SmoothTests s l,
      S.Geometry i₀ i₁ m → S.Recursive D r χ mode child i₀ i₁ m ε F →
      S.Regular hs mode i₀ i₁ m ε B →
    ∀ i : Fin s.J, i₀ < i.castSucc → i.succ ≤ i₁ →
    ∀ y : s.LevelSite true i.succ,
    let A := if mode = none then {child i y} else (s.grid hs true i).block y
    ∀ a c₀ : ℝ, 0 ≤ a → 0 ≤ c₀ →
      (∀ x ∈ A, S.derivativeLe hs i.castSucc x m ε a ∧ |S.coeff i.castSucc x| ≤ c₀) →
      S.derivativeLe hs i.succ y m ε (a/2+K*c₀) ∧
      ∀ x ∈ A, |S.coeff i.succ y-S.coeff i.castSucc x| ≤
        C*(1+m)^P*b^(-(1/2 : ℝ))*(a+c₀) := by
  obtain ⟨d, H₀, η, A, K, hn, hH₀, hη, hA, hK, hAL, hstep⟩ := ready
  have hn' : 2 ≤ d+1 := by have := hr.1; omega
  have ht : 0 < r.t.τ := hr.2.2.2.2.1.2.2.2.2.1
  have ha : 0 < r.a := hr.2.2.2.2.2.2.2.2.2.2.1
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let κ := r.a*Real.exp (-r.C₁)/(2*r.CL^2*((r.n : ℝ)-2))
  have hκ : 0 < κ := by
    have hnR : (3 : ℝ) ≤ r.n := by exact_mod_cast hr.1
    have hn₂ : 0 < (r.n : ℝ)-2 := by linarith
    dsimp [κ]
    positivity
  refine ⟨H₀, hH₀, fun l B hB χ => ?_⟩
  obtain ⟨CR, hCR, hR⟩ := common_rotation_derivative (d+1) l
  obtain ⟨CH, hCH, hharm⟩ := SpinContraction.harmonic_bounds (d+1) l hn'
  obtain ⟨Q, hQ, hclip⟩ := clippedRemainder_derivative χ
  let J := 1+12*CR*A+40*(1+192*Q)*K+8*K
  let C := (8*(1+192*Q)+4*CH)*K
  refine ⟨CH*(A+2)+1, by positivity, fun Dp Dlag hDp hDlag => ?_⟩
  obtain ⟨bs, hbs, hscale⟩ := CalCancelAnalytic.numbers Dp Dlag r.CL κ hDp hDlag hCL hκ
  obtain ⟨bp, hbp, hpatch⟩ := small_patch_budgets Dp η r.t.τ J (CH*C)
    hDp hη ht (by dsimp [J]; positivity) (by dsimp [C]; positivity)
  refine ⟨C, 5, max bs bp, by dsimp [C]; positivity, by norm_num,
    hbs.trans (le_max_left _ _), ?_⟩
  intro s hs D hH E hE i₀ i₁ hi b m ε hb hlag mode child F hF
    S hgeo hrec hreg i h₀ h₁ y X a c₀ ha₀ hc₀ hx
  have hchain := hE.1
  have hdim : s.n = d+1 := hchain.1.trans hn
  have hb₁ : 1 ≤ b := hbs.trans ((le_max_left _ _).trans hb)
  obtain ⟨_, hsmall, hmκ, hshort⟩ := hscale b ((le_max_left _ _).trans hb)
  obtain ⟨hεη, hετ, hbudget, heBudget⟩ := hpatch b ((le_max_right _ _).trans hb)
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb₁) _
  have hi' : i.castSucc ≤ i₁ := (show i.castSucc ≤ i.succ from Nat.le_succ _).trans h₁
  have hlag' : (↑(i.castSucc.val-i₀.val : ℕ) : ℝ) ≤ b/(2*r.CL) :=
    hshort _ ((Nat.sub_le_sub_right hi' _).trans hlag)
  have hside : 4*m < s.sideAt true i.castSucc := by
    apply CalCancelAnalytic.patch_lt_side r D ha hCL hchain i₀ i.castSucc m hlag'
    rw [hchain.1]
    exact hmκ
  have hbcomp : b/(2*r.CL^2) ≤ D.b i.val :=
    (CalCancelAnalytic.strength_lower r D hCL hchain.2.2.2.2.2.2.2.2.2.1
      i₀ i.castSucc hlag').1
  cases s with
  | mk n L H β D₀ R mesh =>
    dsimp only at hdim
    subst n
    obtain ⟨W, hWt, hWb, hres, hw⟩ := hstep D hchain hH i
    have hidx : L = r.L := hchain.2.1
    have hg := (hchain.2.2.2.2.2.2.2.2.1 true i).1
    have hbW : b/(2*r.CL^2) ≤ W.b := hWb.symm ▸ hbcomp
    have hk : A / ((Schedule.mk (d+1) L H β D₀ R mesh).grid hs true i).L ≤ 1/4 := by
      change A / (L : ℝ) ≤ 1/4
      exact hidx.symm ▸ hAL
    have hf x (h : x ∈ X) :=
      fineTest hreg h₀ hi' hε (hx x h).1
        (hclip h₀ hi' hreg hε ha₀ hsmall hside (hx x h).1)
    have hscale : StepBudget (d+1) l m L b W.tests.τ η A K CR CH Q :=
      ⟨hb₁, hK, hA, hCR, hCH, hQ, hk, hεη, hWt.symm ▸ hετ, hsmall, hbudget,
        by simpa only [C, mul_assoc] using heBudget, hharm, hR⟩
    have hL : 10 ≤ L := hidx.symm ▸ hr.2.1
    have hc := one_step hs i χ hgeo hrec hreg h₀ h₁ hF.1 hr.2.2.2.1 hg hL y
      hw hres hscale hbW ha₀ hc₀ hf (fun x h => (hx x h).2)
    refine ⟨hc.1, fun x hx => (hc.2 x hx).trans_eq ?_⟩
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The rank-independent derivative contraction and the aligned coefficient drift. -/
theorem CalCancelContraction.proof : CalCancelContraction.Stmt :=
  Cal.forLargeRules_mono contraction_at_rules ready_rules

end SigmaModel

