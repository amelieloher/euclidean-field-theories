module

public import YMFlow.M2.Proofs.FixedField.S4.WSum2
public import YMFlow.M2.Proofs.FixedField.S4.Comb
public import YMFlow.M2.Proofs.FixedField.S3.Tins
public import YMFlow.M2.Proofs.FixedField.S2.InsC3
public import YMFlow.M2.Proofs.FixedField.S1.CritOf
public import YMFlow.M2.Proofs.FixedField.Z.Ident
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Graphs.PD1
public import YMFlow.Lib.Misc.PD1
public import YMFlow.Lib.OneStep.OneStep06
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Misc.Misc14

/-!
# l.fixedfield (ii): `1 - Q'𝒥 = 𝒦`

For `n ≤ 2`: `(1 - Q'𝒥)_n = ins_n(T)` (`ins_T`, with `ins(𝒞) = Cop`, `insC_eq_cop`), `ins_n(T) = (n!)⁻¹ Σ_fs
dirDeriv(T∘exp)(0)[fs, A∘fs] = (n!)⁻¹ Σ_fs Λ(J_∞)(fs, A∘fs)` (`t_lim`) `= 𝒦_n` (`kcoarse_eq`).

The radii: `r = min(c₀, η)` (`c₀` of l.criticalfield, `η` the radius of `exp ∘ log = id`), `r' = s(r)`. The family
`U_*, 𝒞, log 𝒞` is chosen by (i) and (ii) of l.criticalfield; `U_*(1) = 1` by uniqueness (l.image at `t = 0`).

Library lemmas: the indexing `FreeIx` of the free links (`Lib.Graphs.freeEquiv`), the two-anchor bound
(`Lib.Misc.coeff_two_one`), `ad_X` antisymmetric on the free coordinates (`Lib.Taylor.adFree_transpose`),
`D¹W₀(1) = 0` (`Lib.OneStep.coverForm_one_zero`).
-/

@[expose] public section

noncomputable section

open scoped Topology ComplexOrder
open Filter

open YMFlow.Lib.Taylor (abs_one_le crit_one expSU_logSU_of_absSU)

namespace YMFlow.M2.Proofs.FixedField

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A critical family exists (choice in l.criticalfield (i), (ii)). -/
theorem exists_fam {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hF : CritField.Body K W0 r r') (hB : CritCoeff.Body K W0 r r') :
    ∃ (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ),
      IsCritFamZ K W0 r r' Ustar Cst Lst := by
  classical
  obtain ⟨cH, -, hV, -⟩ := hF
  have hex : ∀ V : Field ℤ (SU N), ∃ x : Field ℤ (SU N) × (FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) ×
      (FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ), (∀ f, absSU (V f) ≤ r') →
        IsCfieldZ K W0 r V x.1 x.2.1 ∧ IsLogCfieldZ K W0 r V x.1 x.2.2 := by
    intro V
    by_cases h : ∀ f, absSU (V f) ≤ r'
    · obtain ⟨U, hU⟩ := (hV V h).1.exists
      obtain ⟨C, hC⟩ := (hV V h).2.2.2.2 U hU
      obtain ⟨L, hL⟩ := hB.1 V h U hU
      exact ⟨(U, C, L), fun _ => ⟨hC, hL⟩⟩
    · exact ⟨(1, 0, 0), fun h' => absurd h' h⟩
  choose x hx using hex
  exact ⟨fun V => (x V).1, fun V => (x V).2.1, fun V => (x V).2.2, fun V hV => hx V hV⟩

/-- The free coordinates as pairs (`Lib.Graphs.freeEquiv`). -/
def freeIx (K : Construction N ε) : S2.FreeIx K.b N where
  e := YMFlow.Lib.Graphs.freeEquiv K.b (Lib.Misc.K_b_pos K)
  link _ _ := rfl
  cell y a := YMFlow.Lib.Graphs.cellZ_link K.b (Lib.Misc.K_b_pos K) y a.1

theorem actionForms_one {K : Construction N ε} {q : ℕ} (hq : 1 ≤ q) (Fd : PertFlow K q) (es : Fin 1 → Link ℤ)
    (Xs : Fin 1 → Lie N) : actionForms Fd.Winf 0 1 es Xs = 0 := by
  have h0 : 0 < q + 1 := by omega
  simp only [actionForms]
  rw [dif_pos le_rfl, dif_pos h0, YMFlow.Lib.OneStep.coverForm_one_zero]
  rfl

/-- **l.fixedfield (ii)**. -/
theorem part_two {K : Construction N ε} (hCF : CriticalField.Stmt N ε K) (hFS : FlowSeries.Stmt N ε K)
    (hCov : Covariant.Stmt) (hCO : CovOps.Stmt N ε K) (hHaar : Facts.Haar.ChartStmt N) :
    M2.FixedField.PartII N ε K := by
  intro q hq Fd X hX
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨H⟩ := hHaar.2
  have FI := freeIx K
  have hI : M2.Image.Stmt N ε K := by
    obtain ⟨t₀, ht₀, h1⟩ := YMFlow.Lib.Torus.part_one K
    exact ⟨t₀, ht₀, fun X hX t ht => ⟨fun y i => h1 X hX t ht y i,
      fun _ _ W e Y => YMFlow.Lib.Torus.part_two W X t e Y⟩⟩
  obtain ⟨hTR, hCFq⟩ := hCF
  obtain ⟨c₀, hc₀, -, hrad⟩ := hCFq q hq Fd
  obtain ⟨η, hη, hexpη⟩ := expSU_logSU_of_absSU (N := N) hN
  set r := min c₀ η with hrdef
  have hr : 0 < r := lt_min hc₀ hη
  obtain ⟨s, hs, hbody⟩ := hrad r hr (min_le_left _ _)
  obtain ⟨hBF, hBC, hIII⟩ := hbody s hs le_rfl
  have hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s₁, 0 < s₁ ∧ ∀ r'₁, 0 < r'₁ → r'₁ ≤ s₁ →
      CritField.Body K (Fd.Winf 0) r₁ r'₁ := fun r₁ h1 h2 => by
    obtain ⟨s₁, hs₁, hb⟩ := hrad r₁ h1 (h2.trans (min_le_left _ _))
    exact ⟨s₁, hs₁, fun r'₁ a b => (hb r'₁ a b).1⟩
  have hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V := fun V hV =>
    hexpη V (hV.trans (by have := min_le_right c₀ η; linarith))
  obtain ⟨Ustar, Cst, Lst, hfam⟩ := exists_fam hBF hBC
  have hU1 : Ustar 1 = 1 := by
    obtain ⟨cH, -, hV, -⟩ := hBF
    obtain ⟨⟨U, -, hU⟩, -⟩ := hV 1 (abs_one_le K hs)
    rw [hU _ (hfam 1 (abs_one_le K hs)).1.1, hU _ (crit_one K hI (Fd.Winf 0) hr.le X hX)]
  have hsm : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ s) → ∀ e, absSU (Ustar V e) ≤ r / 2 := by
    obtain ⟨cH, -, hV, -⟩ := hBF
    exact fun V hV' e => (hV V hV').2.1 _ (hfam V hV').1.1 e
  obtain ⟨cH, -, hUT⟩ := S1.critT_of_body hs hBF
  choose UT hUT using hUT
  obtain ⟨P, hP, h02, h13, h24, -⟩ := Z.limit_forms hFS hq Fd
  obtain ⟨c₁, hc₁, hCOX⟩ := hCO q hq Fd
  have hcov := (hCOX X hX).1.2.2.2.2.2.1
  have hsym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Pz, (CinvOp K (Fd.Winf 0) X).IsCovariantWith (adFree X K.b) (adFree X K.b) Pz →
      ∀ k, (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef :=
    ⟨c₁, hc₁, (hCOX X hX).2.2.2.1⟩
  obtain ⟨t₀, -, hIIIX⟩ := hIII
  have hIII' := ((hIIIX X hX).2 Ustar Cst Lst hfam).2.1
  have hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K (Fd.Winf 0) r s n c₁ C₁ := fun n => by
    obtain ⟨c₁, C₁, hc₁, hb, -⟩ := hBC.2.1 n
    exact ⟨c₁, C₁, hc₁, hb⟩
  have hcop := S2.insC_eq_cop hs hTR.2.2.1 FI hBZ hfam X hX
    (fun p p' y y' a a' hp hp' n => (hIII' p p' y y' a a' hp hp' n).1) (fun hc h => YMFlow.Lib.Misc.coeff_two_one hc h) hCov.1 hCov.2.2.2.1 (YMFlow.Lib.Taylor.adFree_transpose X K.b)
    hcov hsym
  funext n y y' a a'
  rw [← S3.ins_T hI hTR hr hs hexp hBF hBC X hX hfam FI hcop n y y' a a', S4.kcoarse_eq Fd.Winf X hX n y y' a a',
    taylorInsert]
  congr 1
  refine tsum_congr fun fs => ?_
  exact S4.t_lim hN H hP hBF hr hs hcrit hexp hBC hfam hU1 hsm UT hUT h02 h13 h24 (actionForms_one hq Fd) FI y y' a a'
    (Nat.lt_succ_iff.1 n.isLt) fs _

end YMFlow.M2.Proofs.FixedField
