module

public import SigmaModel.Statements.Stiff.RegularParts
public import SigmaModel.Statements.Stiff.GaussianParts
public import SigmaModel.Statements.Stiff.RegularBounds

/-!
# p.grad.regular: assembly from its parts
P2:L2664–2668, L2695–2706. The bounds M₄,…,M₈ are chosen in increasing order, then M' and the
exponent for order eight, then the radii, then the strength.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace SigmaModel

theorem ConditionalRadii.mono {t : Tests} {τ₀ σ₀ τ₁ σ₁ : ℝ} (h : ConditionalRadii t τ₀ σ₀)
    (hτ : τ₀ ≤ τ₁) (hσ : σ₀ ≤ σ₁) : ConditionalRadii t τ₁ σ₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2.trans hτ, h3, h4.trans (mul_le_mul_of_nonneg_right hσ h1.le), h5, h6⟩

/-- Common radii for finitely many orders. -/
theorem common_radii (Q : ℕ → Tests → Prop) (n : ℕ)
    (h : ∀ m, 4 ≤ m → m < 4 + n → ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧
      ∀ t : Tests, t.Valid → ConditionalRadii t τ₀ σ₀ → Q m t) :
    ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ ∀ t : Tests, t.Valid → ConditionalRadii t τ₀ σ₀ →
      ∀ m, 4 ≤ m → m < 4 + n → Q m t := by
  induction n with
  | zero => exact ⟨1, 1, one_pos, one_pos, fun _ _ _ m h4 hm => absurd hm (by omega)⟩
  | succ n ih =>
    obtain ⟨τ₁, σ₁, h1, h2, h3⟩ := ih fun m h4 hm => h m h4 (by omega)
    obtain ⟨τ₂, σ₂, k1, k2, k3⟩ := h (4 + n) (by omega) (by omega)
    refine ⟨min τ₁ τ₂, min σ₁ σ₂, lt_min h1 k1, lt_min h2 k2, fun t ht hr m h4 hm => ?_⟩
    rcases (by omega : m < 4 + n ∨ m = 4 + n) with hlt | rfl
    · exact h3 t ht (hr.mono (min_le_left _ _) (min_le_left _ _)) m h4 hlt
    · exact k3 t ht (hr.mono (min_le_right _ _) (min_le_right _ _))

/-- A common threshold for finitely many orders. -/
theorem common_strength (Q : ℕ → ℝ → Prop) (hQ : ∀ m b b', b ≤ b' → Q m b → Q m b') (n : ℕ)
    (h : ∀ m, 4 ≤ m → m < 4 + n → ∃ b₀ : ℝ, Q m b₀) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ m, 4 ≤ m → m < 4 + n → Q m b₀ := by
  induction n with
  | zero => exact ⟨1, le_rfl, fun m h4 hm => absurd hm (by omega)⟩
  | succ n ih =>
    obtain ⟨b₁, h1, h2⟩ := ih fun m h4 hm => h m h4 (by omega)
    obtain ⟨b₂, k2⟩ := h (4 + n) (by omega) (by omega)
    refine ⟨max b₁ b₂, h1.trans (le_max_left _ _), fun m h4 hm => ?_⟩
    rcases (by omega : m < 4 + n ∨ m = 4 + n) with hlt | rfl
    · exact hQ _ _ _ (le_max_left _ _) (h2 m h4 hlt)
    · exact hQ _ _ _ (le_max_right _ _) k2

/-- The choice of the size bounds in increasing order. P2:L2664–2668. -/
theorem increasing_bounds (Q : ℕ → (ℕ → ℝ) → ℝ → Prop)
    (h : ∀ m, 4 ≤ m → m ≤ 8 → ∀ lower : ℕ → ℝ, (∀ k, 4 ≤ k → k < m → 0 < lower k) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ → ℝ, (∀ k, 0 < M k) →
        (∀ k, 4 ≤ k → k < m → M k = lower k) → Q m M C) :
    ∃ M : ℕ → ℝ, (∀ k, 0 < M k) ∧
      ∀ m, 4 ≤ m → m ≤ 8 → ∃ C : ℝ, 0 < C ∧ 8 * C < M m ∧ Q m M C := by
  suffices H : ∀ n, n ≤ 5 → ∃ M : ℕ → ℝ, (∀ k, 0 < M k) ∧
      ∀ m, 4 ≤ m → m < 4 + n → ∃ C : ℝ, 0 < C ∧ 8 * C < M m ∧
        ∀ N : ℕ → ℝ, (∀ k, 0 < N k) → (∀ k, 4 ≤ k → k < m → N k = M k) → Q m N C by
    obtain ⟨M, hM, hC⟩ := H 5 le_rfl
    refine ⟨M, hM, fun m h4 h8 => ?_⟩
    obtain ⟨C, h1, h2, h3⟩ := hC m h4 (by omega)
    exact ⟨C, h1, h2, h3 M hM fun _ _ _ => rfl⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ => 1, fun _ => one_pos, fun m h4 hm => absurd hm (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨M, hM, hC⟩ := ih (by omega)
    obtain ⟨C, h1, h2⟩ := h (4 + n) (by omega) (by omega) M fun k _ _ => hM k
    refine ⟨Function.update M (4 + n) (8 * C + 1), fun k => ?_, fun m h4 hm => ?_⟩
    · by_cases hk : k = 4 + n
      · subst hk; rw [Function.update_self]; positivity
      · rw [Function.update_of_ne hk]; exact hM k
    · rcases (by omega : m < 4 + n ∨ m = 4 + n) with hlt | rfl
      · obtain ⟨C', k1, k2, k3⟩ := hC m h4 hlt
        refine ⟨C', k1, by rwa [Function.update_of_ne (by omega)], fun N hN hNM => ?_⟩
        exact k3 N hN fun k hk hkm => by
          rw [hNM k hk hkm, Function.update_of_ne (by omega)]
      · refine ⟨C, h1, by rw [Function.update_self]; linarith, fun N hN hNM => ?_⟩
        exact h2 N hN fun k hk hkm => by rw [hNM k hk hkm, Function.update_of_ne (by omega)]

private theorem exists_agreement (C : ℝ) (hC : 0 < C) :
    ∃ M' : ℝ, 0 < M' ∧ C * Real.sqrt (1 + M') ≤ M' := by
  refine ⟨C ^ 2 + 2 * C + 1, by positivity, ?_⟩
  have h1 : Real.sqrt (1 + (C ^ 2 + 2 * C + 1)) ≤ C + 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc _ ≤ C * (C + 2) := by gcongr
    _ ≤ _ := by nlinarith

private theorem exp_rate_le {r s l : ℝ} (h : 4 * s < r) (hs : 0 < s) (hl : 0 ≤ l) :
    Real.exp (-r * l) ≤ Real.exp (-s * l) ∧ Real.exp (-r * l / 2) ≤ Real.exp (-s * l) := by
  constructor <;> refine Real.exp_le_exp.mpr ?_ <;> nlinarith

private theorem top_order_le {C b θ : ℝ} {p₀ : ℕ} (hb1 : 1 ≤ b) (hθ : 1/2 ≤ θ)
    (hb : C * 2 ^ ((p₀ : ℝ) + 1) ≤ b) : C * b ^ p₀ ≤ (θ * b) ^ ((p₀ : ℝ) + 1) := by
  have hb0 : 0 < b := by linarith
  have e2 : (b / 2) ^ ((p₀ : ℝ) + 1) ≤ (θ * b) ^ ((p₀ : ℝ) + 1) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    nlinarith
  refine le_trans ?_ e2
  rw [Real.div_rpow hb0.le (by norm_num), le_div_iff₀ (by positivity),
    Real.rpow_add hb0, Real.rpow_one, Real.rpow_natCast]
  calc C * b ^ p₀ * 2 ^ ((p₀ : ℝ) + 1) = b ^ p₀ * (C * 2 ^ ((p₀ : ℝ) + 1)) := by ring
    _ ≤ b ^ p₀ * b := by gcongr

/-- p.grad.regular from the parts of its proof. -/
theorem regularEnergy_of (hO : RegularOutput.Stmt) (hF : RegularFreeEnergy.Stmt)
    (hJ : RegularJetEstimate.Stmt) (hS : RegularSizeEstimate.Stmt)
    (hA : RegularAgreementEstimate.Stmt) : RegularEnergy.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rF, hrF, hF⟩ := hF d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rJ, hrJ, hJ⟩ := hJ d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rS, hrS, hS⟩ := hS d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨rA, hrA, hA⟩ := hA d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨rate, hr, hr1, hr2, hr3, hr4⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ rF ∧ r ≤ rJ ∧ r ≤ rS ∧ r ≤ rA :=
    ⟨min (min rF rJ) (min rS rA), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨rate, hr, fun csp hcsp hcr => ?_⟩
  obtain ⟨L₁, -, hO⟩ := hO d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  obtain ⟨L₂, -, hF⟩ := hF rate hr hr1 csp hcsp
  obtain ⟨L₃, -, hJ⟩ := hJ rate hr hr2 csp hcsp
  obtain ⟨Ctop, hCt, L₄, hL₄, hS⟩ := hS rate hr hr3 csp hcsp hcr
  obtain ⟨L₅, -, hA⟩ := hA rate hr hr4 csp hcsp hcr
  obtain ⟨L₆, hL₆⟩ := exists_nat_gt (16 * Ctop)
  refine ⟨L₁ + L₂ + L₃ + L₄ + L₅ + L₆, by omega, fun L hL hdy hLc => ?_⟩
  replace hO := hO L (by omega) hLc
  replace hF := hF L (by omega) hLc
  replace hJ := hJ L (by omega) hLc
  replace hS := hS L (by omega) hLc
  replace hA := hA L (by omega) hLc
  have hLpos : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hLtop : 16 * Ctop < L := hL₆.trans_le (by exact_mod_cast (by omega : L₆ ≤ L))
  obtain ⟨M, hM, hsize⟩ := increasing_bounds _ hS
  obtain ⟨CA, p₀, hCA, hp₀, hA⟩ := hA M hM
  -- the agreement bound and the exponent
  obtain ⟨M', hM', hCM⟩ := exists_agreement CA hCA
  obtain ⟨CL, hCL, hJ⟩ := hJ M hM M' (p₀ + 1) hM' (by positivity)
  refine ⟨M, M', p₀ + 1, CL, hM, hM', by positivity, hCL, fun Cc ac hCc hac => ?_⟩
  obtain ⟨τ₁, σ₁, ht1, ht1', hs1, hs1', hO⟩ := hO M hM M' (p₀ + 1) Cc ac hM' (by positivity) hCc hac
  obtain ⟨τ₂, σ₂, ht2, -, hs2, -, hF⟩ := hF M hM M' (p₀ + 1) Cc ac hM' (by positivity) hCc hac
  obtain ⟨τ₃, σ₃, ht3, -, hs3, -, hJ⟩ := hJ Cc ac hCc hac
  obtain ⟨τ₅, σ₅, ht5, hs5, -, hA⟩ := hA M' (p₀ + 1) Cc ac CL hM' (by positivity) hCc hac hCL
  -- one size bound for every order
  obtain ⟨τ₄, σ₄, ht4, hs4, hS⟩ := common_radii (fun m tests =>
      ∀ j Ader Ch ch, 0 < Ch → 0 < ch → ∃ b₀ : ℝ,
      ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
      D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → b₀ ≤ D.b →
      D.Input c B a csp M' (p₀ + 1) Cc ac Ch ch vh M Ader j →
      ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → D.outputRegular θ → ∀ K' : Matrix g.Y g.Y ℝ,
        IsScalarHessian (D.output θ) K' →
        (∀ Y Z, |(θ • K' - GridSchur g φ D.incoming.K) Y Z| ≤
          CL / D.b * Real.exp (-rate*siteDist Y Z)) →
        ∀ k, 1 ≤ k → max 4 k = m →
        ∀ V ∈ chart tests.τ, ∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)),
          (∀ i, ‖v i‖ ≤ 1) →
          |jet (remainder K' (D.output θ)) V I v| ≤ M m * Real.exp (-rate*diameter I)) 5 (by
    intro m h4 h9
    obtain ⟨Cl, hCl, hClM, hQ⟩ := hsize m h4 (by omega)
    obtain ⟨Cb, τ', σ', hCb, hτ', hσ', -, hQ⟩ :=
      hQ M' (p₀ + 1) Cc ac CL hM' (by positivity) hCc hac hCL trunc radial
    have hMm := hM m
    refine ⟨min τ' (M m / (8 * Cb)), σ', by positivity, hσ', fun t ht hrad => ?_⟩
    intro j Ader Ch ch hCh hch
    obtain ⟨b₀, Chi, chi, hb₀, hChi, hchi, hQ⟩ :=
      hQ t ht (hrad.mono (min_le_left _ _) le_rfl) j Ader Ch ch hCh hch
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, ∀ b ≥ b₁, Chi * Real.exp (-chi * b) ≤ M m / 8 := by
      have h1 : Filter.Tendsto (fun b : ℝ => Chi * Real.exp (-chi * b)) Filter.atTop (nhds 0) := by
        have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop hchi)).const_mul Chi
        simpa [Function.comp_def] using h2
      obtain ⟨b₁, h⟩ := Filter.eventually_atTop.mp
        (h1.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < M m / 8)))
      exact ⟨b₁, fun b hb => h b hb⟩
    refine ⟨max b₀ b₁, fun g hg D hDφ hDt hDtr hDr hb hin θ h1 h2 hreg K' hK' hKS k hk hkm
      V hV I v hv => ?_⟩
    have h := hQ g hg D hDφ hDt hDtr hDr ((le_max_left _ _).trans hb) hin θ h1 h2 hreg K' hK' hKS
      k hk hkm V hV I v hv
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have e1 : Cb * t.τ ≤ M m / 8 := by
      have := hrad.2.1.trans (min_le_right _ _)
      calc Cb * t.τ ≤ Cb * (M m / (8 * Cb)) := by gcongr
        _ = M m / 8 := by field_simp
    have e2 := hb₁ D.b ((le_max_right _ _).trans hb)
    have e3 : Ctop * M m * (L : ℝ) ^ (3 - (m : ℤ)) ≤ M m / 16 := by
      have hz : (L : ℝ) ^ (3 - (m : ℤ)) ≤ (L : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      calc _ ≤ Ctop * M m * (L : ℝ) ^ (-1 : ℤ) := by gcongr
        _ = M m * (Ctop / L) := by rw [zpow_neg_one]; ring
        _ ≤ M m * (1 / 16) := by
          refine mul_le_mul_of_nonneg_left ?_ hMm.le
          rw [div_le_iff₀ hLpos]; linarith
        _ = _ := by ring
    linarith)
  refine ⟨min (min τ₁ τ₂) (min τ₃ (min τ₄ τ₅)), min (min σ₁ σ₂) (min σ₃ (min σ₄ σ₅)),
    by positivity, (min_le_left _ _).trans (min_le_left _ _) |>.trans_lt ht1', by positivity,
    (min_le_left _ _).trans (min_le_left _ _) |>.trans_lt hs1', fun tests hv hrad => ?_⟩
  intro penCut wallCut j Ader Ch ch hCh hch
  replace hO := hO tests hv (hrad.mono ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_left _ _))) j Ader Ch ch hCh hch
  obtain ⟨b₂, CE, cE, hb₂, hCE, hcE, hF⟩ := hF tests hv
    (hrad.mono ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (min_le_right _ _))) penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨b₃, hb₃, hJ⟩ := hJ tests hv
    (hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))) penCut wallCut j Ader Ch ch hCh hch
  have hS' := hS tests hv
    (hrad.mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨b₅, C₈, hb₅, hC₈, hA⟩ := hA tests hv
    (hrad.mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) j Ader Ch ch hCh hch
  obtain ⟨b₄, hb₄, hS⟩ := common_strength (fun m b₀ =>
      ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
      D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → b₀ ≤ D.b →
      D.Input c B a csp M' (p₀ + 1) Cc ac Ch ch vh M Ader j →
      ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → D.outputRegular θ → ∀ K' : Matrix g.Y g.Y ℝ,
        IsScalarHessian (D.output θ) K' →
        (∀ Y Z, |(θ • K' - GridSchur g φ D.incoming.K) Y Z| ≤
          CL / D.b * Real.exp (-rate*siteDist Y Z)) →
        ∀ k, 1 ≤ k → max 4 k = m →
        ∀ V ∈ chart tests.τ, ∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)),
          (∀ i, ‖v i‖ ≤ 1) →
          |jet (remainder K' (D.output θ)) V I v| ≤ M m * Real.exp (-rate*diameter I))
    (fun m b b' hbb h g hg D e1 e2 e3 e4 hb => h g hg D e1 e2 e3 e4 (hbb.trans hb)) 5
    (fun m h4 h9 => hS' m h4 h9 j Ader Ch ch hCh hch)
  set b₆ : ℝ := C₈ * 2 ^ ((p₀ : ℝ) + 1)
  refine ⟨max (max b₂ b₃) (max b₄ (max b₅ b₆)), CE, cE,
    hb₂.trans ((le_max_left _ _).trans (le_max_left _ _)), hCE, hcE, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDp hDw hb hin θ h1 h2
  have hb1 := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb2 := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb3 := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb4 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hb5 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  obtain ⟨hreg, hrot, K', hK', hKt, hK0⟩ := (hO g hg D hDφ hDt hin).2 θ h1 h2
  have hje := hJ g hg D hDφ hDt hDtr hDr hDp hDw hb2 hin θ h1 h2 K' hK'
  have hSch : ∀ Y Z, |(θ • K' - GridSchur g φ D.incoming.K) Y Z| ≤
      CL / D.b * Real.exp (-rate*siteDist Y Z) := by
    have h := hje.2
    rw [hDφ] at h
    exact h
  have hsz : ∀ V ∈ chart tests.τ, ∀ m, 1 ≤ m → m ≤ 8 →
      ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      |jet (remainder K' (D.output θ)) V I v| ≤ M (max 4 m)*Real.exp (-rate*diameter I) :=
    fun V hV m hm1 hm8 I v hv => hS (max 4 m) (le_max_left _ _) (by omega) g hg D hDφ hDt hDtr
      hDr hb3 hin θ h1 h2 hreg K' hK' hSch m hm1 rfl V hV I v hv
  have hag := hA g hg D hDφ hDt hb4 hin θ h1 h2 hreg K' hK' hSch hsz
  have hbpos : 1 ≤ D.b := hb₂.trans hb1
  have hτpos : 0 < tests.τ := hrad.1
  have hsub : (chart tests.τ : Set (Config g.Y (d+1))) ⊆ chart (2*tests.τ) :=
    fun q hq e => (hq e).trans (by linarith)
  have hsubA : ambientChart (chart tests.τ : Set (Config g.Y (d+1))) ⊆
      ambientChart (chart (2*tests.τ)) := fun v ⟨h, hv⟩ => ⟨h, hsub hv⟩
  have hreg2 := hreg.2
  rw [hDt] at hreg2
  refine ⟨hreg, K', ⟨hreg2.mono hsubA, fun r q hq => hrot r q (hsub hq), hK', ?_⟩, hKt, hK0, hje,
    hF g hg D hDφ hDt hDtr hDr hDp hDw hb1 hin θ h1 h2⟩
  intro m hm1 hm8 I v hv q hq
  have hdiam := exp_rate_le (l := (diameter I : ℝ)) hcr hcsp (Nat.cast_nonneg _)
  refine ⟨(hsz q hq m hm1 hm8 I v hv).trans (mul_le_mul_of_nonneg_left hdiam.1 (hM _).le), ?_⟩
  intro q' hq' i l hql
  refine (hag q hq q' hq' m hm1 hm8 I v hv i l hql).trans ?_
  refine mul_le_mul (exp_rate_le (l := (l : ℝ)) hcr hcsp (Nat.cast_nonneg _)).2 ?_
    (by split_ifs <;> positivity) (Real.exp_pos _).le
  split_ifs with hm
  · exact hCM
  · exact top_order_le hbpos h1 hb5

end SigmaModel
