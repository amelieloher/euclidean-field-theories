module

public import YMFlow.M2.Proofs.FixedField.P3.Part1B
public import YMFlow.M2.Proofs.FixedField.Part2
public import YMFlow.M2.Proofs.FixedField.P1.LWard
public import YMFlow.M2.Proofs.FixedField.P1.Trans
public import YMFlow.M2.Proofs.FixedField.P2.FwWard
public import YMFlow.M2.Proofs.FixedField.P2.JWard
import YMFlow.Lib.Taylor.Taylor24
import YMFlow.Lib.Torus.RAE2

/-!
# l.fixedfield (i): `a_{∞,1} = Tr log 𝒞⁻¹ [t²]`

The density `𝔣_2 = D²ℓ(0) + FwF(D²W°_{∞,1})` satisfies the hypotheses of l.fieldmaxwell: it decays, is
symmetric, has the Ward identity (`P1.ward_ell`, `P2.FwF_ward`), and `K_𝔣 = P₂₂ = D²W_{∞,1}(1) + a D²W_{∞,0}(1)`
at the basis pairs (`dform_eq`, `p22_eq`, `Z.limit_forms`), whose Maxwell coefficient is `a = a_{∞,1}`
(`P1.hmf_limit`). So `a_{∞,1} = 2[t²]𝔣 = Tr log 𝒞⁻¹ [t²]` (`two_coef_eq`).
The radii: `r = min(c₀, η)`, the family `U_*` on the ball `s = s(r)`, all bounds on the ball `ρ = s/2`
(the translation covariance of `log 𝒞` uses the decay of `critHessZ` at the points `|V_e| ≤ ρ < s`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- **l.fixedfield (i)** at fixed radii and a fixed critical family. -/
theorem part_one_core {K : Construction N ε} (hN : 0 < N) (H : HaarChart N) (hFM : FieldMaxwell.Stmt N)
    (hFS : FlowSeries.Stmt N ε K) (hFD : FieldDensity.Stmt N) (hTA : TaylorRules.PartA N)
    {q : ℕ} (hq : 1 ≤ q) (Fd : PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hr8 : 8 * r ≤ K.δ₀)
    (hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (Fd.Winf 0) r₁ r')
    (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hBF : CritField.Body K (Fd.Winf 0) r ρ) (hBC : CritCoeff.Body K (Fd.Winf 0) r ρ)
    (hIII : CriticalField.PartIII K (Fd.Winf 0) r ρ)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K (Fd.Winf 0) r ρ Ustar Cst Lst)
    (hdec : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ ρ) →
      P1.Xf.DecM fun p p' => (critHessZ K (Fd.Winf 0) V (Ustar V) p p' : ℂ))
    (FI : S2.FreeIx K.b N) : Fd.ainf 1 = (CinvOp K (Fd.Winf 0) X).trLog 2 := by
  have h1 : 1 < q + 1 := by omega
  have hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K (Fd.Winf 0) r ρ n c₁ C₁ := fun n => by
    obtain ⟨c₁, C₁, hc₁, hb, -⟩ := hBC.2.1 n
    exact ⟨c₁, C₁, hc₁, hb⟩
  obtain ⟨c₁, C₁, hc₁, hBZ1, hBT1⟩ := hBC.2.1 1
  obtain ⟨c₂, C₂, hc₂, hBZ2, hBT2⟩ := hBC.2.1 2
  obtain ⟨C₃, hC₃, hCmp1⟩ := hBC.2.2.1 1
  obtain ⟨C₄, hC₄, hCmp2⟩ := hBC.2.2.1 2
  obtain ⟨cH, -, hUT⟩ := S1.critT_of_body hρ hBF
  choose UT hUT using hUT
  obtain ⟨P, hP, -, -, -, h22⟩ := Z.limit_forms hFS hq Fd
  obtain ⟨hDens, hDF, -, hDW, -⟩ := hFD.1 _ _ (Fd.Winf ⟨1, h1⟩)
  obtain ⟨cD, M, hcD, hD⟩ := P2.dec2_of_density hDens
  have hS := (hDens 2 (by norm_num)).1
  have hJ := jBound_of hρ hc₁ hBZ1 hfam
  have hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0 := fun g α => P2.smooth_cfL hρ hBZ1 hfam g α
  obtain ⟨t₀, -, hIIIX⟩ := id hIII
  have hIIIF := (hIIIX X hX).2 Ustar Cst Lst hfam
  have hT : ∀ g α, taylorInsert (Lib.Taylor.Gα Ustar g α) (magA1 X) 1 = inner ℝ (lieBasis N α) (magTildeA1 K.b X g) :=
    fun g α => by have := hIIIF.1 g α 1; rw [if_pos rfl] at this; exact this
  obtain ⟨-, -, -, hM1, -⟩ := (hFS q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit
  have hQ : P1.Qp (Wcirc.form (Fd.Winf ⟨1, h1⟩).toLocalTerms 2) (magA1 X) (magA1 X) = 0 := by
    rw [← two_densityCoeff_eq_Qp]
    exact (hFM X hX _ hDens hDW 0 (by rw [hDF]; exact Lib.Torus.hmf_coverForm _ (hM1 ⟨1, h1⟩ (by simp)))).1
  have hKk : ∀ (h h' : Link ℤ) (a a' : Lie N), densityForm (Wcirc.form (Fd.Winf ⟨1, h1⟩).toLocalTerms)
      ![h, h'] ![a, a'] = (Fd.Winf ⟨1, h1⟩).kernel h h' * inner ℝ a a' := fun h h' a a' => by
    rw [hDF]
    exact YMFlow.Lib.Resolvent.coverForm_scalar _ (YMFlow.Lib.OneStep.coverForm_eq_hessian' _)
      (YMFlow.Lib.OneStep.coverForm_summable _) h h' a a'
  have hf := isDensity_dens (fadd_isSymm (P1.ddForm_two_isSymm (P1.smooth_ellB hρ hBZ hfam FI 2))
    (P2.FwF_isSymm hD hcD hJ hS)) (lt_min (half_pos hc₂) (half_pos (lt_min hcD hJ.2.1)))
    (norm_fadd_le (by positivity) (mul_nonneg (Nat.cast_nonneg _) (P2.KW_nonneg hD hJ))
      (norm_Fell_le hρ hc₂.le hBZ hBZ2 hfam FI) (P2.norm_FwF_le hD hcD hJ))
  have hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N),
      (dens (fadd (P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2)
        (P2.FwF (Wcirc.form (Fd.Winf ⟨1, h1⟩).toLocalTerms 2) Ustar K.b)) 2).evalFin ![gradFin φ, A] = 0 :=
    fun φ A => by
      rw [dens_two, evalFin_fadd, P1.ward_ell hN H hBF hBC hr hρ hr8 hcrit hfam FI φ A,
        P2.FwF_ward hD hcD hJ hDW (fun φ g => P2.J_grad hN hBF hIII hr hr8 hρ hfam X hX hsm φ g) φ A, add_zero]
  have hmf := hmf_congr (G := densityForm (dens (fadd (P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2)
    (P2.FwF (Wcirc.form (Fd.Winf ⟨1, h1⟩).toLocalTerms 2) Ustar K.b)))) (fun i i' z α β => ?_)
    (P1.hmf_limit hFS hq Fd)
  · rw [← (hFM X hX _ hf hW _ hmf).1]
    exact two_coef_eq hTA hρ hBZ hc₂ hBZ2 hfam FI X hX
      (fun p p' y y' a a' hp hp' n => (hIIIF.2.1 p p' y y' a a' hp hp' n).2) hD hcD hJ hS hDW hsm hT hQ
  rw [dform_eq hN hρ hBF hBZ hc₂ hBZ2 hfam hdec (fun Lc => hBT2 Lc _ rfl) hC₄ hCmp2 UT (fun Lc => (hUT Lc).crit)
    FI hsm hD hcD hJ rfl hKk, ← p22_eq hN H hP hBF hr hρ hcrit hexp hq UT hUT hfam hc₁ hBZ1
    (fun Lc => hBT1 Lc _ rfl) hC₃ hCmp1 hc₂ (fun Lc => hBT2 Lc _ rfl) hC₄ hCmp2
    (fun p => P1.smooth_Lst hρ hBZ hfam p 2), h22]
  rfl

/-- **l.fixedfield (i)**. -/
theorem part_one {K : Construction N ε} (hCF : CriticalField.Stmt N ε K) (hFM : FieldMaxwell.Stmt N)
    (hFS : FlowSeries.Stmt N ε K) (hFD : FieldDensity.Stmt N) (hHaar : Facts.Haar.ChartStmt N) :
    M2.FixedField.PartI N ε K := by
  intro q hq Fd X hX
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨H⟩ := hHaar.2
  obtain ⟨hTR, hCFq⟩ := hCF
  obtain ⟨c₀, hc₀, hc₀δ, hrad⟩ := hCFq q hq Fd
  obtain ⟨η, hη, hexpη⟩ := YMFlow.Lib.Taylor.expSU_logSU_of_absSU (N := N) hN
  set r := min c₀ η with hrdef
  have hr : 0 < r := lt_min hc₀ hη
  have hr8 : 8 * r ≤ K.δ₀ := by have := min_le_left c₀ η; linarith
  obtain ⟨s, hs, hbody⟩ := hrad r hr (min_le_left _ _)
  obtain ⟨hBFs, hBCs, -⟩ := hbody s hs le_rfl
  have hρ : 0 < s / 2 := half_pos hs
  have hρs : s / 2 ≤ s := half_le_self hs.le
  obtain ⟨hBF, hBC, hIII⟩ := hbody (s / 2) hρ hρs
  have hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s₁, 0 < s₁ ∧ ∀ r'₁, 0 < r'₁ → r'₁ ≤ s₁ →
      CritField.Body K (Fd.Winf 0) r₁ r'₁ := fun r₁ h1 h2 => by
    obtain ⟨s₁, hs₁, hb⟩ := hrad r₁ h1 (h2.trans (min_le_left _ _))
    exact ⟨s₁, hs₁, fun r'₁ a b => (hb r'₁ a b).1⟩
  have hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V := fun V hV =>
    hexpη V (hV.trans (by have := min_le_right c₀ η; linarith))
  obtain ⟨Ustar, Cst, Lst, hfamS⟩ := exists_fam hBFs hBCs
  have hfam : IsCritFamZ K (Fd.Winf 0) r (s / 2) Ustar Cst Lst := fun V hV => hfamS V fun f => (hV f).trans hρs
  obtain ⟨c0, C0, hc0, hBZ0, -⟩ := hBCs.2.1 0
  have hdec : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ s / 2) →
      P1.Xf.DecM fun p p' => (critHessZ K (Fd.Winf 0) V (Ustar V) p p' : ℂ) := fun V hV =>
    P1.decM_of_boundZ hBZ0 hc0 hfamS V fun f => (hV f).trans_lt (half_lt_self hs)
  exact part_one_core hN H hFM hFS hFD hTR.1 hq Fd X hX hr hρ hr8 hcrit hexp hBF hBC hIII hfam hdec (freeIx K)

end YMFlow.M2.Proofs.FixedField.P3
