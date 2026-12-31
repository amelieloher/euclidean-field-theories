module

public import KPZ.Proofs.SHF.Stationary.Proposition.Cauchy
public import KPZ.Proofs.SHF.Stationary.Proposition.CloseUniform
public import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Step 3 of Proposition 4.1: the numbers `Γ_ς` are Cauchy in probability

`paper-shf/sections/04-stationary.tex:148-152`. Under (e.hypH) along `φ` for a set `F ∋ s`,
for `t > s` and `g ≥ 0` continuous with compact support, the expressions (e.J) with one piece
`Γ_ς = (ν_s •_ς Z_{s+ς,t})(g)` (`gam`) are Cauchy in probability as `ς → 0+`: by Lemma 4.5(iii)
twice, `(Γ^{(k)}_ς, Γ^{(k)}_{ς'}) → (Γ_ς, Γ_{ς'})` in law, and by (e.close) (`close_uniform`) and
the portmanteau theorem, `P[|Γ_ς - Γ_{ς'}| > δ] ≤ ε` for `ς, ς' ≤ ς₀`. Conditional on
`Pieces.Stmt` (Lemma 4.5, proved as `KPZ.SHF.pieces`).

* `Hyp`: (e.hypH) for the times `F`, jointly with a family `Y`;
* `gam`: the one-piece expression `(ν_s •_ς Z_{s+ς,t})(g)` as a real number;
* `pieces_one`: Lemma 4.5(iii) for one piece, as a new variable of the hypothesis;
* `prob_lt_abs_sub_le`: the portmanteau bound for the difference of two coordinates;
* `cauchy_gam`: the Cauchy property.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- (e.hypH) along `φ` for the times `F`, jointly with a family `Y` indexed by `J`. -/
public abbrev Hyp (S : StationarySequence η (unitLength η (thetaStar η))) (φ : ℕ → ℕ)
    (F : Set ℝ≥0) {J : Type} (Yk : ∀ k, J → S.Ω (φ k) → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (Y : J → Ω → ℝ) : Prop :=
  FddTendsto (fun k => S.P (φ k))
    (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
    P (Sum.elim Y (basicObsOn F ν Z))

/-- The one-piece expression `Γ_ς = (ν_s •_ς Z_{s+ς,t})(g)` of (e.J), as a real number. -/
@[expose] public noncomputable def gam {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) (s : ℝ≥0)
    (ς t : ℝ) (g : C_c(Plane, ℝ)) : Ω → ℝ :=
  piecesValue ν Z s [(ς, (s : ℝ) + ς, t)] g

/-- The one-piece list `[(ς, s + ς, t)]` is admissible after `s` (copied from
`CloseUniform.lean`, where it is private to the module). -/
public theorem isPieceList_single {s : ℝ≥0} {ς t : ℝ} (hς : 0 < ς) (hst : (s : ℝ) + ς < t) :
    IsPieceList s [(ς, (s : ℝ) + ς, t)] := by
  refine ⟨Or.inl rfl, ?_, List.pairwise_singleton _ _⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨hς, by simp only; linarith, hst⟩

variable {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ} {F : Set ℝ≥0}
  {s : ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
  {Y : J → Ω → ℝ}

/-- **Lemma 4.5(iii) for one piece**: `Γ_ς < ∞` almost surely, and `Γ^{(k)}_ς → Γ_ς` jointly
with the hypothesis, as a new variable. -/
public theorem pieces_one (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ) (hs : s ∈ F)
    (hZ : IsRandomFlow Z) (hyp : Hyp S φ F Yk P ν Z Y) {ς t : ℝ} (hς : 0 < ς)
    (hst : (s : ℝ) + ς < t) (g : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    (∀ᵐ ω ∂P, piecesENN ν Z s [(ς, (s : ℝ) + ς, t)] g ω < ⊤) ∧
    Hyp S φ F (J := Unit ⊕ J)
      (fun k => Sum.elim (fun _ => gam (fun t => S.measure (φ k) t) (S.kernels (φ k)) s ς t g)
        (Yk k)) P ν Z (Sum.elim (fun _ => gam ν Z s ς t g) Y) := by
  obtain ⟨-, h⟩ := hP η S hS.v_le hS.side_ge φ hφ F s hs J Yk Ω P ν Z Y hZ hyp g hg
  obtain ⟨-, hfin, hconv, -⟩ := h _ (isPieceList_single hς hst)
  exact ⟨hfin, hconv⟩

/-- **Portmanteau for a difference**: if `X_k → Y` in finite-dimensional law and
`P_k[λ < |X_k(i) - X_k(j)|] ≤ ε` for all `k`, then `P[λ < |Y(i) - Y(j)|] ≤ ε`. -/
public theorem prob_lt_abs_sub_le {I : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {X : ∀ k, I → Ωk k → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y' : I → Ω' → ℝ} (h : FddTendsto Pk X P' Y') (i j : I) {lam : ℝ} {ε : ℝ≥0∞}
    (hk : ∀ k, Pk k {ω | lam < |X k i ω - X k j ω|} ≤ ε) :
    P' {ω | lam < |Y' i ω - Y' j ω|} ≤ ε := by
  have hU : IsOpen {v : Fin 2 → ℝ | lam < |v 0 - v 1|} :=
    isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_apply 1)).abs
  have := TendstoInDistribution.measure_preimage_open_le_iSup (h 2 ![i, j]) hU
  refine this.trans (iSup_le fun k => ?_)
  exact hk k

/-- **Step 3, the numbers** (`04-stationary.tex:148-152`): `Γ_ς` is Cauchy in probability as
`ς → 0+`, for `t > s`, `s ∈ F`, `g ≥ 0`. -/
public theorem cauchy_gam (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ) (hs : s ∈ F)
    (hZ : IsRandomFlow Z) (hyp : Hyp S φ F Yk P ν Z Y) {t : ℝ} (hst : (s : ℝ) < t)
    (g : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    CauchyInProb P (fun ς => gam ν Z s ς t g) := by
  intro δ hδ ε hε
  obtain ⟨ς₀, hς₀, hcl⟩ := close_uniform hP hS hφ hs hZ hyp hst g hg (half_pos hδ) (half_pos hε)
  have hts : 0 < (t - s) / 2 := half_pos (sub_pos.2 hst)
  refine ⟨min ς₀ ((t - s) / 2), lt_min hς₀ hts, fun ς ς' hς hςle hς' hς'le => ?_⟩
  have hlt : ∀ r, r ≤ min ς₀ ((t - s) / 2) → (s : ℝ) + r < t := fun r hr => by
    have := hr.trans (min_le_right _ _); linarith
  obtain ⟨-, h1⟩ := pieces_one hP hS hφ hs hZ hyp hς (hlt ς hςle) g hg
  obtain ⟨-, h2⟩ := pieces_one hP hS hφ hs hZ h1 hς' (hlt ς' hς'le) g hg
  refine (prob_lt_abs_sub_le h2 (Sum.inl (Sum.inr (Sum.inl ()))) (Sum.inl (Sum.inl ()))
    fun k => ?_)
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hA := hcl ς hς (hςle.trans (min_le_left _ _)) k
  have hB := hcl ς' hς' (hς'le.trans (min_le_left _ _)) k
  calc S.P (φ k) {ω | δ < |gam (fun t => S.measure (φ k) t) (S.kernels (φ k)) s ς t g ω -
        gam (fun t => S.measure (φ k) t) (S.kernels (φ k)) s ς' t g ω|}
      ≤ S.P (φ k) ({ω | δ / 2 < |measurePairing (S.measure (φ k) t ω) g -
          piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
            [(ς, (s : ℝ) + ς, t)] g ω|} ∪
          {ω | δ / 2 < |measurePairing (S.measure (φ k) t ω) g -
          piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
            [(ς', (s : ℝ) + ς', t)] g ω|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, mem_union, gam] at hω ⊢
        by_contra hc
        simp only [not_or, not_lt] at hc
        have := abs_sub_le (piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
            [(ς, (s : ℝ) + ς, t)] g ω) (measurePairing (S.measure (φ k) t ω) g)
          (piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
            [(ς', (s : ℝ) + ς', t)] g ω)
        rw [abs_sub_comm (piecesValue _ _ _ _ _ _) (measurePairing _ _)] at this
        linarith
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans (add_le_add hA hB)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end KPZ.SHF.StationaryProof
