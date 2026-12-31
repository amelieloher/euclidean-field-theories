module

public import YMFlow.M2.Proofs.CriticalField.LZ.Two
public import YMFlow.M2.Statements.OneLoop
import YMFlow.Lib.Taylor.PG1
import YMFlow.Lib.Taylor.Taylor13
import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Taylor.Taylor41

/-!
# l.criticalfield (Lemma 11.4)

`proof`: from l.image, x.critfield, x.critcoeff, x.taylorrules, l.covariant (`PartDom`) and x.covops.
* `stmt_of_rest`: the conjuncts `TaylorRules`, `CritField.Body`, `CritCoeff.Body` (with `c₀`, `s` the minima, and
  `c₀ ≤ 2η`, `η` a radius of `exp ∘ log = id` on `SU(N)`), and the first clause of `PartIII` (`Ũ^{(t)}` stationary,
  `Stat.stationary`); the rest is `Rest`, the insertions of part (iii);
* `Rest`: the insertion into `log U_*` (`rest_one`), into `𝒞⁻¹` (`rest_two_a`), into `log 𝒞` (`rest_two_b`, with
  l.covariant `PartDom` and x.covops: `CinvOp` covariant, self-adjoint, with symbol `≥ c₀`), and into `G(U_*, V)`
  (`rest_G`).
-/

@[expose] public section

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The clauses of `PartIII` after the first one (the insertions of `tA^{(1)}`, 11:186, B:81), for one `X`. -/
def Rest (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) (X : Lie N) : Prop :=
  ∀ Ustar Cst Lst, M2.IsCritFamZ K W0 r r' Ustar Cst Lst →
    (∀ (e : Link ℤ) (α : LieIdx N) (n : ℕ),
      M2.taylorInsert (M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1)
          (magA1 X) n =
        if n = 1 then inner ℝ (lieBasis N α) (magTildeA1 K.b X e) else 0) ∧
    (∀ (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      p.1 = (a.1.link y, a.1.2.2) → p'.1 = (a'.1.link y', a'.1.2.2) → ∀ n : Fin 3,
        M2.taylorInsert (M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) (magA1 X) n =
          M2.CinvOp K W0 X n y y' a a' ∧
        M2.taylorInsert (M2.coarseChart (fun V => Lst V p p') 1) (magA1 X) n =
          -((M2.CinvOp K W0 X).logT n y y' a a')) ∧
    ∀ (S S' : Finset (Link ℤ)) (G : Field ℤ (SU N) → Field ℤ (SU N) → ℝ),
      (∀ U U' V V', (∀ e ∈ S, U e = U' e) → (∀ f ∈ S', V f = V' f) → G U V = G U' V') →
      (∀ (U V : Field ℤ (SU N)) (j : ℕ), ContDiffAt ℝ j
        (fun ab : (S → Lie N) × (S' → Lie N) =>
          G (expMul (extendZero S ab.1) U) (expMul (extendZero S' ab.2) V)) 0) →
      ∀ n : ℕ, M2.taylorInsert (M2.coarseChart (fun V => G (Ustar V) V) 1) (magA1 X) n =
        taylorCoeff n fun t => G (magTilde K.b X t) (magField X t)

/-- `PartIII` from l.image (its first clause, `stationary`) and `Rest`. -/
theorem partIII_of_rest (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj)
    (r r' : ℝ) (h : ∀ X : Lie N, ‖X‖ = 1 → Rest K W0 r r' X) : M2.CriticalField.PartIII K W0 r r' := by
  obtain ⟨t₀, ht₀, hs⟩ := Lib.Taylor.stationary K hI
  exact ⟨t₀, ht₀, fun X hX => ⟨fun t ht => hs X hX t ht c Cj W0, h X hX⟩⟩

/-- **The assembly** of l.criticalfield: `c₀` and `s` are the minima of those of x.critfield and x.critcoeff;
the residual is `Rest` (the insertions of part (iii)). -/
theorem stmt_of_rest (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (hCF : M2.CritField.Stmt N ε K)
    (hCC : M2.CritCoeff.Stmt N ε K) (hTR : M2.TaylorRules.Stmt N) {η : ℝ} (hη : 0 < η)
    (hR : ∀ q, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ r r' : ℝ, 0 < r → r ≤ η → 0 < r' →
      M2.CritField.Body K (Fd.Winf 0) r r' → M2.CritCoeff.Body K (Fd.Winf 0) r r' →
        ∀ X : Lie N, ‖X‖ = 1 → Rest K (Fd.Winf 0) r r' X) :
    M2.CriticalField.Stmt N ε K := by
  refine ⟨hTR, fun q hq Fd => ?_⟩
  obtain ⟨c₁, hc₁, hc₁d, h₁⟩ := hCF q hq Fd
  obtain ⟨c₂, hc₂, -, h₂⟩ := hCC q hq Fd
  refine ⟨min (min c₁ c₂) η, lt_min (lt_min hc₁ hc₂) hη, (min_le_left _ _).trans ((min_le_left _ _).trans hc₁d),
    fun r hr hrc => ?_⟩
  obtain ⟨s₁, hs₁, H₁⟩ := h₁ r hr (hrc.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨s₂, hs₂, H₂⟩ := h₂ r hr (hrc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun r' hr' hrs => ?_⟩
  have b₁ := H₁ r' hr' (hrs.trans (min_le_left _ _))
  have b₂ := H₂ r' hr' (hrs.trans (min_le_right _ _))
  exact ⟨b₁, b₂, partIII_of_rest K hI _ r r' (hR q hq Fd r r' hr (hrc.trans (min_le_right _ _)) hr' b₁ b₂)⟩

/-- **l.criticalfield.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Image.Stmt N ε K) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.M2.CritField.Stmt N ε K) →
    (_root_.YMFlow.M2.CritCoeff.Stmt N ε K) → (_root_.YMFlow.M2.TaylorRules.Stmt N) →
    (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) → (_root_.YMFlow.M2.Covariant.Stmt) →
    (_root_.YMFlow.M2.CovOps.Stmt N ε K) → _root_.YMFlow.M2.CriticalField.Stmt N ε K := by
  intro N ε K hI _ hCF hCC hTR _ hCov hCO
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η, hη, hexp⟩ := Lib.Taylor.expSU_logSU_of_absSU hN
  refine stmt_of_rest K hI hCF hCC hTR (η := 2 * η) (by positivity) fun q hq Fd r r' hr hrη hr' b₁ b₂ X hX => ?_
  have hexp' : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V := fun V hV => hexp V (by linarith)
  obtain ⟨c₀, hc₀, hCO'⟩ := hCO q hq Fd
  obtain ⟨hcovs, -, hadjs, hposs, -⟩ := hCO' X hX
  intro Ustar Cst Lst hfam
  refine ⟨fun e α n => Lib.Taylor.rest_one hI hr hr' hexp' b₁ b₂ X hX hfam e α n,
    fun p p' y y' a a' hp hp' n => ⟨Lib.Taylor.rest_two_a hI hr hr' hexp' b₁ b₂ X hX hfam p p' y y' a a' hp hp' n,
      rest_two_b hI hr hr' hexp' b₁ b₂ X hX hCov.2.2.2.2.2.2 hcovs.2.2.2.2.2.1 hadjs.2.2 hc₀ hposs hfam p p' y y'
        a a' hp hp' n⟩,
    fun S S' G hloc hsm n => Lib.Taylor.rest_G hI hTR hr hr' hexp' b₁ b₂ X hX hfam S S' G hloc hsm n⟩

end YMFlow.M2.Proofs.CriticalField
