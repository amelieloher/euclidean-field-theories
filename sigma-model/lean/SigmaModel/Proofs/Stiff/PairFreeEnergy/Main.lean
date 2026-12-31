module

public import SigmaModel.Proofs.Stiff.PairFreeEnergy.Response
public import SigmaModel.Proofs.Stiff.FrameTransport.Main
public import SigmaModel.Statements.Stiff.RegularAssembly

/-!
# `PairFreeEnergy`, P2:L2692–2694
The free energies at two coarse fields, from the four parts `PairFamily`, `RegularPairMoments`,
`ModifiedPairMoments` and `EuclidMarkedResponse`, which are hypotheses, and
`ConditionalFrameTransport`. The second frame is the short transport of the first. The bound at
coordinate directions is the integral over the interpolation of the marked response; general
directions follow from the multilinearity of the jets.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.PairFreeEnergy

/-- The predictions of an admissible field are unit vectors. -/
private theorem norm_pred {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (h : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j) (hτ : 0 < D.tests.τ)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ)) (x : g.X) : ‖D.pred V x‖ = 1 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨S, hS⟩, -⟩ := h
  have hV8 : V ∈ chart (8 * D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  obtain ⟨T, hT, -⟩ := hS.1 V hV8
  change ‖g.T D.φ D.incoming.K V x‖ = 1
  rw [← hT x]
  simp

/-- A smaller rate in the moment bounds. -/
private theorem jetBounds_mono_rate {g : Grid} {d : ℕ} {V₀ V₁ : Config g.Y (d+1)}
    {F : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ} {t : ℝ}
    {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0} {X Y r r' : ℝ}
    (h : PairJetBounds V₀ V₁ F t μ p X Y r) (hr : r' ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    PairJetBounds V₀ V₁ F t μ p X Y r' := by
  intro J C hJC ls
  obtain ⟨h₁, h₂⟩ := h J C hJC
  refine ⟨fun h8 => ⟨(h₁ h8).1, fun Y₁ hY₁ Y₂ hY₂ => ?_⟩,
    fun h7 => ⟨(h₂ h7).1, fun Y₁ hY₁ Y₂ hY₂ Y₃ hY₃ => ?_⟩⟩
  · refine ((h₁ h8).2 Y₁ hY₁ Y₂ hY₂).trans (mul_le_mul_of_nonneg_left ?_ hX)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))
  · refine ((h₂ h7).2 Y₁ hY₁ Y₂ hY₂ Y₃ hY₃).trans (mul_le_mul_of_nonneg_left ?_ hY)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hr)
      (add_nonneg (Nat.cast_nonneg _) (changedDist_nonneg _ _ _)))

/-- The polynomial in the moment bound of the modified law is a power of the strength. -/
private theorem modified_power {A C b : ℝ} (P : ℕ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hb : 1 ≤ b) :
    A * (1 + C * b^P)^15 * (C * b^P) ≤ A * (1 + C)^15 * C * b^(16 * P) := by
  have hbP : 1 ≤ b^P := one_le_pow₀ hb
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have h : 1 + C * b^P ≤ (1 + C) * b^P := by
    rw [add_mul, one_mul]
    exact add_le_add hbP le_rfl
  calc A * (1 + C * b^P)^15 * (C * b^P)
      ≤ A * ((1 + C) * b^P)^15 * (C * b^P) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA)
          (mul_nonneg hC (pow_nonneg hb0 _))
        exact pow_le_pow_left₀ (by positivity) h 15
    _ = A * (1 + C)^15 * C * b^(16 * P) := by
        rw [mul_comm 16 P, pow_mul]
        ring

end SigmaModel.PairFreeEnergy

namespace SigmaModel

open PairFreeEnergy in
/-- The free energies at two fields after the integral over the interpolation, from the parts. -/
theorem PairFreeEnergy.proof_of (h₁ : PairFamily.Stmt) (h₂ : RegularPairMoments.Stmt)
    (h₃ : ModifiedPairMoments.Stmt) (h₄ : EuclidMarkedResponse.Stmt) : PairFreeEnergy.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cstar, Cstar, hcstar, hCstar, h₁⟩ := h₁ d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨r₂, hr₂, h₂⟩ := h₂ d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨r₃, hr₃, h₃⟩ := h₃ d hd φ hφ c B a vh hc hB ha hvh trunc radial
  set η := min r₂ r₃ with hηdef
  have hη : 0 < η := lt_min hr₂ hr₃
  refine ⟨responseRate cstar Cstar η, responseRate_pos hcstar hCstar hη, fun csp hcsp => ?_⟩
  obtain ⟨L₁, hL₁, h₁⟩ := h₁ csp hcsp
  obtain ⟨L₂, -, h₂⟩ := h₂ csp hcsp
  obtain ⟨L₃, -, h₃⟩ := h₃ csp hcsp
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), fun L hL h8 M hM => ?_⟩
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLL₂ : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLL₃ : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  replace h₁ := h₁ L hLL₁ h8 M hM
  replace h₃ := h₃ L hLL₃ h8 M hM 16 (by norm_num)
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ L hLL₂ h8 M hM 16 (by norm_num)
  obtain ⟨A, hA, hint⟩ := interpolation_bound h₄ (d := d) (L := L) hcstar hCstar hη (by omega)
  set N₇ : ℝ := ((d + 1 : ℕ) : ℝ)^7 with hN₇
  have hN1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hN0 : 0 < N₇ := pow_pos (zero_lt_one.trans_le hN1) _
  refine ⟨N₇ * (A * (1 + K₂)^15 * K₂), by positivity, fun M' p Cc ac hM' hp hCc hac => ?_⟩
  obtain ⟨τ₁, σ₁, hτ₁, hτ₁1, hσ₁, hσ₁1, h₁⟩ := h₁ M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₂, σ₂, hτ₂, -, hσ₂, -, h₂⟩ := h₂ M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₃, σ₃, hτ₃, -, hσ₃, -, h₃⟩ := h₃ M' p Cc ac hM' hp hCc hac
  refine ⟨min τ₁ (min τ₂ τ₃), min σ₁ (min σ₂ σ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃),
    (min_le_left _ _).trans_lt hτ₁1, lt_min hσ₁ (lt_min hσ₂ hσ₃),
    (min_le_left _ _).trans_lt hσ₁1,
    fun tests ht hrad penCut wallCut j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₁, hb₁, h₁⟩ := h₁ tests ht (hrad.mono (min_le_left _ _) (min_le_left _ _))
    penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨b₂, -, h₂⟩ := h₂ tests ht
    (hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))) penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨b₃, C₃, P, -, hC₃, h₃⟩ := h₃ tests ht
    (hrad.mono ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) penCut wallCut j Ader Ch ch hCh hch
  refine ⟨max b₁ (max b₂ b₃), N₇ * (A * (1 + C₃)^15 * C₃), 16 * P,
    hb₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDp hDw hb hin V₀ hV₀ V₁ hV₁
  obtain ⟨hb1, hb'⟩ := max_le_iff.1 hb
  obtain ⟨hb2, hb3⟩ := max_le_iff.1 hb'
  have hbone : 1 ≤ D.b := hb₁.trans hb1
  have hbpos : 0 < D.b := by linarith
  have hτ0 : 0 < D.tests.τ := by rw [hDt]; exact hrad.1
  have hu₀ : ∀ x, ‖D.pred V₀ x‖ = 1 := norm_pred hin hτ0 (by rw [hDt]; exact hV₀)
  have hu₁ : ∀ x, ‖D.pred V₁ x‖ = 1 := norm_pred hin hτ0 (by rw [hDt]; exact hV₁)
  -- matched frames
  have hframes := ConditionalFrameTransport.proof d g.X (D.pred V₀) hu₀
  obtain ⟨E₀, hE₀⟩ := hframes.1
  obtain ⟨E₁, hE₁, hmatch⟩ := hframes.2 E₀ hE₀ (D.pred V₁)
    {x | -1 < inner ℝ (D.pred V₀ x) (D.pred V₁ x)} hu₁ (fun x hx => hx)
  have hM₀ : D.MatchedFrames V₀ V₁ E₀ E₁ := fun x hx u => hmatch x hx u
  have hfam := h₁ g hg D hDφ hDt hDtr hDr hDp hDw hb1 hin V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁
  refine ⟨E₀, E₁, hE₀, hE₁, (hfam none).2.2.1, (hfam none).2.2.2.1, ?_⟩
  intro m hm1 hm7 I v hv i
  set q := changedDist V₀ V₁ (I i) with hq
  have hNm : ((d + 1 : ℕ) : ℝ)^m ≤ N₇ := pow_le_pow_right₀ hN1 hm7
  -- the comparison for one family, from its moments
  have compare : ∀ (N : Option ℕ) (X Y : ℝ), 0 ≤ X → 0 ≤ Y →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → PairJetBounds V₀ V₁ (D.pairFamily V₀ V₁ E₀ E₁ N) t
        (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ N t)) 16 X Y η) →
      |jet (D.logIntegral V₁ E₁ N) V₁ I v - jet (D.logIntegral V₀ E₀ N) V₀ I v| ≤
        N₇ * (A * (1 + X)^15 * Y) * Real.exp (-responseRate cstar Cstar η * q) := by
    intro N X Y hX hY hmom
    obtain ⟨⟨U, hU, hf⟩, hpts, -, -, hends⟩ := hfam N
    have hbasis : ∀ σ : Fin m → Fin (d+1),
        |jet (D.logIntegral V₁ E₁ N) V₁ I (fun k => EuclideanSpace.single (σ k) 1) -
          jet (D.logIntegral V₀ E₀ N) V₀ I (fun k => EuclideanSpace.single (σ k) 1)| ≤
          A * (1 + X)^15 * Y * Real.exp (-responseRate cstar Cstar η * q) := by
      intro σ
      have h := hint g hin.1 hg D.b X Y V₀ V₁ U _ hbpos hX hY hf hU
        (fun t ht => (hpts t ht).2)
        (fun t ht => by rw [(hpts t ht).1]; exact hmom t ht.1 ht.2)
        m hm1 hm7 (fun k => (I k, σ k)) i
      obtain ⟨h0, h1⟩ := hends m (fun k => (I k, σ k))
      dsimp only at h h0 h1
      rwa [h0, h1] at h
    refine (abs_jet_sub_le_of_basis _ _ V₀ V₁ I v hv hbasis).trans ?_
    refine (mul_le_mul_of_nonneg_right hNm ?_).trans_eq (by ring)
    exact mul_nonneg (mul_nonneg (mul_nonneg hA.le (pow_nonneg (by linarith) _)) hY)
      (Real.exp_nonneg _)
  refine ⟨?_, fun N => ?_⟩
  · have h := compare none K₂ (K₂ * (1 + M')) hK₂.le (by positivity) fun t ht0 ht1 =>
      jetBounds_mono_rate
        (h₂ g hg D hDφ hDt hDtr hDr hDp hDw hb2 hin V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hM₀ t ht0 ht1)
        (min_le_left _ _) hK₂.le (by positivity)
    exact h.trans_eq (by ring)
  · have hCb : 0 ≤ C₃ * D.b^P := mul_nonneg hC₃.le (pow_nonneg hbpos.le _)
    have h := compare (some N) (C₃ * D.b^P) (C₃ * D.b^P) hCb hCb fun t ht0 ht1 =>
      jetBounds_mono_rate
        (h₃ g hg D hDφ hDt hDtr hDr hDp hDw hb3 hin V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hM₀ t ht0 ht1 N)
        (min_le_right _ _) hCb hCb
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    refine (mul_le_mul_of_nonneg_left (modified_power P hA.le hC₃.le hbone) hN0.le).trans_eq ?_
    ring

end SigmaModel
