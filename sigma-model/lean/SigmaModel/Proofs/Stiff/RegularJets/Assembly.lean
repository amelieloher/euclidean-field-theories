module

public import SigmaModel.Statements.Stiff.ScaledParts
public import SigmaModel.Statements.Stiff.RegularAssembly

/-!
# RegularScaledTaylor and RegularDerivatives from the mixed jets of the regular potential
P2:L2643–2646, L2708–2716. Only the choice of the constants.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped NNReal

namespace SigmaModel

/-- The loss from the cutoff is at most a power of the radius. -/
theorem cutLoss_le {g : Grid} {d m : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : m ≤ 8)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) : cutLoss τ z I ≤ (τ^8)⁻¹ := by
  have h1 : τ^8 ≤ τ^m := pow_le_pow_of_le_one hτ.le hτ1 hm
  unfold cutLoss
  split_ifs
  · exact inv_anti₀ (by positivity) h1
  · exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hτ.le hτ1)

/-- The crude form used in Step 3, with a constant after the tests. -/
theorem RegularDerivatives.proof_of (hJ : RegularPotentialJets.Stmt) : RegularDerivatives.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha _ trunc
  obtain ⟨rate, hr, hJ⟩ := hJ d hd c B a hc hB ha trunc
  refine ⟨rate, hr, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, hJ⟩ := hJ csp hcsp
  refine ⟨L₀, hL₀, fun L hL h8 M hM M' p Cc ac hM' _ _ _ => ?_⟩
  obtain ⟨C, τ₀, hC, hτ₀, hτ₀1, hJ⟩ := hJ L hL h8 M hM
  refine ⟨τ₀, 1/200, hτ₀, hτ₀1, by norm_num, by norm_num, fun tests _ hrad => ?_⟩
  have hτ : 0 < tests.τ := hrad.1
  refine ⟨C * (tests.τ^8)⁻¹, by positivity, ?_⟩
  intro j Ader Ch ch _ _ g hg D _ hDt hDtr hin V hV E hE z m hm I v hv
  obtain ⟨h1, h2, _, h4, h5, h6, h7, _, _⟩ := hin
  subst hDt
  have h := hJ g hg h1 D h2 hDtr hτ hrad.2.1 h7 h4 h5 M' p hM' h6 V hV E hE z (m+1) (by omega)
    (by omega) I v hv 0
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cutLoss_le hτ (hrad.2.1.trans hτ₀1.le) (by omega) z I) hC.le) ?_
  have : 0 ≤ ∑ x, Real.exp (-rate * siteDist (blockLabel g (I 0)) (g.index x)) *
      ‖euclidSite z x‖^2 := Finset.sum_nonneg fun x _ => by positivity
  unfold siteWeight
  linarith

/-- The hypotheses of `GaussianFreeEnergy` for the scaled potential, from the four parts. -/
theorem regularScaledTaylor_of (hP : PolePolynomials.Stmt) (hS : PoleStiffness.Stmt)
    (hM : ScaledLaw.Stmt) (hR : ScaledRemainder.Stmt) : RegularScaledTaylor.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  obtain ⟨L₁, hL₁, hP⟩ := hP d hd c B a hc hB ha trunc csp hcsp
  obtain ⟨L₂, -, hM⟩ := hM d hd φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  obtain ⟨L₃, -, hR⟩ := hR d hd φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  refine ⟨max L₁ (max L₂ L₃), by omega, fun L hL h8 M hMp M' p hM' hp p₁ hp₁ => ?_⟩
  obtain ⟨Λ₁, τ₁, hΛ₁, hτ₁, hτ₁1, hP⟩ := hP L (by omega) h8 M hMp
  obtain ⟨Λ₂, hΛ₂, hS⟩ := hS d c B a hc hB ha L (by omega)
  obtain ⟨Λ₃, hΛ₃, hM⟩ := hM L (by omega) h8 p₁ hp₁
  obtain ⟨Λ₄, hΛ₄, hR⟩ := hR L (by omega) h8 M hMp M' p hM' hp p₁ hp₁
  refine ⟨Λ₁+Λ₂+Λ₃+Λ₄, by positivity, fun Cc ac hCc hac => ?_⟩
  obtain ⟨τ₃, σ₃, hτ₃, -, hσ₃, hσ₃1, hM⟩ := hM M hMp M' p hM' hp Cc ac hCc hac
  obtain ⟨τ₄, σ₄, hτ₄, -, hσ₄, -, hR⟩ := hR Cc ac hCc hac
  refine ⟨min τ₁ (min τ₃ τ₄), min σ₃ σ₄, lt_min hτ₁ (lt_min hτ₃ hτ₄),
    (min_le_left _ _).trans_lt hτ₁1, lt_min hσ₃ hσ₄, (min_le_left _ _).trans_lt hσ₃1,
    fun tests ht hrad j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₃, hb₃, hM⟩ := hM tests ht (hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
    (min_le_left _ _)) j Ader Ch ch hCh hch
  obtain ⟨b₄, -, hR⟩ := hR tests ht (hrad.mono ((min_le_right _ _).trans (min_le_right _ _))
    (min_le_right _ _)) j Ader Ch ch hCh hch
  refine ⟨max b₃ b₄, hb₃.trans (le_max_left _ _), ?_⟩
  intro g hg D hDφ hDt hDtr hDr hb hin
  obtain ⟨⟨U, γ, hU, h0⟩, hmom⟩ := hM g hg D hDφ hDt hDtr hDr ((le_max_left _ _).trans hb) hin
  replace hR := hR g hg D hDφ hDt hDtr hDr ((le_max_right _ _).trans hb) hin
  obtain ⟨h1, h2, _, h4, h5, h6, h7, _, _⟩ := hin
  subst hDt
  obtain ⟨hpos, hinv, hrow⟩ := hS g hg h1 D h4
  obtain ⟨-, P₂, P₄, hdeg₂, hdeg₄, heval, hsum⟩ := hP g hg h1 D h2 hDtr hrad.1
    (hrad.2.1.trans (min_le_left _ _)) h7 h4 h5 M' p hM' h6
  have hb0 : 0 ≤ D.b := by linarith [(le_max_left b₃ b₄).trans hb]
  refine ⟨hpos, hinv, fun i => (hrow i).trans (by linarith), U, γ, P₂, P₄, hU, h0, hdeg₂, hdeg₄,
    heval, fun i => ⟨(hmom i).1, (hmom i).2.trans (by linarith)⟩, fun J C hJC => ?_⟩
  obtain ⟨hr1, hr2⟩ := hR P₂ P₄ heval J C hJC
  exact ⟨(hsum J C hJC).1.trans (by linarith), (hsum J C hJC).2.trans (by linarith), hr1,
    hr2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end SigmaModel
