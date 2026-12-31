module

public import KPZ.Proofs.SHF.Stationary.Proposition.EvolTests
public import KPZ.Proofs.SHF.Stationary.Pieces.Fdd
import KPZ.Proofs.SHF.Stationary.Proposition.Tight
import KPZ.Proofs.SHF.Stationary.Proposition.StartIndep

/-!
# Step 3 of Proposition 4.1: the measures at later times converge jointly

`paper-shf/sections/04-stationary.tex:152` ((e.conv.g)) and `:162` ("The same argument for
finitely many times at once gives (e.hypH) for every finite `F`"). If (e.hypH) holds for a set
`F ∋ 0`, jointly with a family `Y`, and at the time `t` the measure `ν_t` is the almost sure limit
of the pairings of `ν_0 •_{ς_m} Z_{ς_m,t}` along some `ς_m → 0` (`IsEvolAt`), then
`ν^{(k)}_t(g) → ν_t(g)` jointly (`add_time`, by Lemma 4.5(iii), (e.close) and Billingsley's
Theorem 3.2 in the form `PiecesProof.fddTendsto_new_of_approx`); for a signed test through its
two parts (`add_time_signed`, `fddTendsto_lin_index`); and for finitely many at once
(`hyp_iterate`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

section Lin

variable {I I' : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Combinations of two coordinates.** If `X → Y` in finite-dimensional law, so does every
family whose coordinates are `X(a i) - c_i X(b i)` (and the same for `Y`). -/
public theorem fddTendsto_lin_index {X : ∀ k, I → Ωk k → ℝ} {Y : I → Ω' → ℝ}
    (h : FddTendsto Pk X P' Y) (a b : I' → I) (c : I' → ℝ) {X' : ∀ k, I' → Ωk k → ℝ}
    {Y' : I' → Ω' → ℝ} (hX : ∀ k i ω, X' k i ω = X k (a i) ω - c i * X k (b i) ω)
    (hY : ∀ i ω, Y' i ω = Y (a i) ω - c i * Y (b i) ω) : FddTendsto Pk X' P' Y' := by
  intro n j
  have h2 := h (n + n) (Fin.append (a ∘ j) (b ∘ j))
  let L : (Fin (n + n) → ℝ) → (Fin n → ℝ) := fun v i =>
    v (Fin.castAdd n i) - c (j i) * v (Fin.natAdd n i)
  have hL : Continuous L := continuous_pi fun i =>
    (continuous_apply _).sub (continuous_const.mul (continuous_apply _))
  have := h2.continuous_comp hL
  have e1 : ∀ k, (L ∘ fun ω i => X k (Fin.append (a ∘ j) (b ∘ j) i) ω) =
      fun ω i => X' k (j i) ω := by
    intro k; funext ω i
    simp only [L, Function.comp_apply, Fin.append_left, Fin.append_right, hX]
  have e2 : (L ∘ fun ω i => Y (Fin.append (a ∘ j) (b ∘ j) i) ω) = fun ω i => Y' (j i) ω := by
    funext ω i
    simp only [L, Function.comp_apply, Fin.append_left, Fin.append_right, hY]
  simp only [e1, e2] at this
  exact this

end Lin

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {F : Set ℝ≥0} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}

/-- At the time `t`, `ν_t` is the almost sure limit of the pairings of `ν_0 •_{ς_m} Z_{ς_m,t}`
along a sequence `ς_m → 0`. -/
@[expose] public def IsEvolAt (P : Measure Ω) (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (t : ℝ≥0) : Prop :=
  ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t) ∧
    Tendsto ς atTop (𝓝 0) ∧ ∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
      Tendsto (fun m => measurePairing (joinAt ν Z 0 (ς m) t ω) g) atTop
        (𝓝 (measurePairing (ν t ω) g))

/-- Reindexing the extra family of the hypothesis. -/
public theorem hyp_reindex {J J' : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Y : J → Ω → ℝ}
    {Yk' : ∀ k, J' → S.Ω (φ k) → ℝ} {Y' : J' → Ω → ℝ} (σ : J' → J)
    (hk : ∀ k j, Yk' k j = Yk k (σ j)) (h : ∀ j, Y' j = Y (σ j))
    (hyp : Hyp S φ F Yk P ν Z Y) : Hyp S φ F Yk' P ν Z Y' := by
  have := PiecesProof.fddTendsto_comp hyp (Sum.map σ id)
  have e1 : (fun k => Sum.elim (Yk' k)
      (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k)))) = fun k i =>
      Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k)))
        (Sum.map σ id i) := by
    funext k i
    rcases i with j | b
    · exact hk k j
    · rfl
  have e2 : Sum.elim Y' (basicObsOn F ν Z) = fun i =>
      Sum.elim Y (basicObsOn F ν Z) (Sum.map σ id i) := by
    funext i
    rcases i with j | b
    · exact h j
    · rfl
  change FddTendsto _ (fun k => Sum.elim (Yk' k)
      (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k)))) _
    (Sum.elim Y' (basicObsOn F ν Z))
  rw [e1, e2]
  exact this

/-- The pairing with a measure that is locally finite is the difference of the pairings with
the two parts of the test. -/
public theorem pairing_pos_sub_neg (μ : Measure Plane) [IsLocallyFiniteMeasure μ]
    (g : C_c(Plane, ℝ)) :
    measurePairing μ g = measurePairing μ (posPart g) - 1 * measurePairing μ (posPart (-g)) := by
  have hi : ∀ f : C_c(Plane, ℝ), Integrable f μ := fun f =>
    (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
  rw [one_mul, measurePairing, measurePairing, measurePairing, ← integral_sub (hi _) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [posPart_apply, CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply]
  rcases le_total (g x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

variable {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Y : J → Ω → ℝ}

/-- **A new time, nonnegative test**: under (e.hypH) for `F ∋ 0`, if `t ∈ F` or `ν_t` is the
limit of the joins (`IsEvolAt`), then `ν^{(k)}_t(g) → ν_t(g)` jointly with the hypothesis. -/
public theorem add_time (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ) (h0 : 0 ∈ F)
    (hZ : IsRandomFlow Z) {t : ℝ≥0} (ht : t ∈ F ∨ IsEvolAt P ν Z t) {g : C_c(Plane, ℝ)}
    (hg : ∀ x, 0 ≤ g x) (hyp : Hyp S φ F Yk P ν Z Y) :
    Hyp S φ F (J := Unit ⊕ J)
      (fun k => Sum.elim (fun _ ω => measurePairing (S.measure (φ k) t ω) g) (Yk k)) P ν Z
      (Sum.elim (fun _ ω => measurePairing (ν t ω) g) Y) := by
  rcases ht with htF | ⟨ς, hς0, hςt, hςlim, hconv⟩
  · exact PiecesProof.fddTendsto_new_of_old Yk _ Y _ hyp (Sum.inr (Sum.inl ⟨(t, g), htF⟩))
  have hst : ((0 : ℝ≥0) : ℝ) < t := by
    have := hςt 0; have := hς0 0; linarith
  refine PiecesProof.fddTendsto_new_of_approx
    (fun k ω => measurePairing (S.measure (φ k) t ω) g) (fun ω => measurePairing (ν t ω) g)
    Yk _ Y _ (fun m k => gam (fun t => S.measure (φ k) t) (S.kernels (φ k)) 0 (ς m) t g)
    (fun m => gam ν Z 0 (ς m) t g)
    (fun m => (pieces_one hP hS hφ h0 hZ hyp (hς0 m) (hςt m) g hg).2) ?_ ?_ ?_
  · filter_upwards [hconv] with ω hω
    simpa only [gam_eq_pairing hg] using hω g
  · intro δ hδ ε hε
    obtain ⟨ς₀, hς₀, hcl⟩ := close_uniform hP hS hφ h0 hZ hyp hst g hg (half_pos hδ) hε
    filter_upwards [(tendsto_order.1 hςlim).2 ς₀ hς₀] with m hm
    refine Eventually.of_forall fun k => (measure_mono fun ω hω => ?_).trans
      (hcl (ς m) (hς0 m) hm.le k)
    simp only [mem_ofPred_eq, gam] at hω ⊢
    rw [abs_sub_comm]
    linarith
  · intro k
    exact ((measurable_integral_measure (map_continuous g).measurable).comp
      (measurable_heightMeasure (S.stationary (φ k)).measurable _ _)).aemeasurable

/-- **A new time, any test**, through the two parts of the test; `ν_t` locally finite. -/
public theorem add_time_signed (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (h0 : 0 ∈ F) (hZ : IsRandomFlow Z) {t : ℝ≥0} (ht : t ∈ F ∨ IsEvolAt P ν Z t)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (ν t ω)) (g : C_c(Plane, ℝ))
    (hyp : Hyp S φ F Yk P ν Z Y) :
    Hyp S φ F (J := Unit ⊕ J)
      (fun k => Sum.elim (fun _ ω => measurePairing (S.measure (φ k) t ω) g) (Yk k)) P ν Z
      (Sum.elim (fun _ ω => measurePairing (ν t ω) g) Y) := by
  have h1 := add_time hP hS hφ h0 hZ ht (posPart_nonneg g) hyp
  have h2 := add_time hP hS hφ h0 hZ ht (posPart_nonneg (-g)) h1
  have hlk : ∀ k ω, IsLocallyFiniteMeasure (S.measure (φ k) t ω) := fun k ω => by
    unfold StationarySequence.measure heightMeasure
    exact IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
  let a : (Unit ⊕ J) ⊕ BasicObsOn F → (Unit ⊕ (Unit ⊕ J)) ⊕ BasicObsOn F :=
    Sum.elim (Sum.elim (fun _ => Sum.inl (Sum.inr (Sum.inl ()))) fun j => Sum.inl (Sum.inr
      (Sum.inr j))) Sum.inr
  let b : (Unit ⊕ J) ⊕ BasicObsOn F → (Unit ⊕ (Unit ⊕ J)) ⊕ BasicObsOn F :=
    Sum.elim (Sum.elim (fun _ => Sum.inl (Sum.inl ())) fun j => Sum.inl (Sum.inr
      (Sum.inr j))) Sum.inr
  let c : (Unit ⊕ J) ⊕ BasicObsOn F → ℝ := Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0
  refine fddTendsto_lin_index h2 a b c ?_ ?_
  · rintro k ((_ | j) | q) ω
    · have := hlk k ω
      exact pairing_pos_sub_neg _ g
    · simp [a, b, c]
    · simp [a, b, c]
  · rintro ((_ | j) | q) ω
    · have := hlf ω
      exact pairing_pos_sub_neg _ g
    · simp [a, b, c]
    · simp [a, b, c]

/-- **Finitely many new variables at once**: if one new variable of a family `A_i` can always be
added to (e.hypH), then finitely many can. -/
public theorem hyp_iterate {I : Type} (Ak : I → ∀ k, S.Ω (φ k) → ℝ) (A : I → Ω → ℝ)
    (hadd : ∀ i {J : Type} (Yk : ∀ k, J → S.Ω (φ k) → ℝ) (Y : J → Ω → ℝ),
      Hyp S φ F Yk P ν Z Y →
      Hyp S φ F (J := Unit ⊕ J) (fun k => Sum.elim (fun _ => Ak i k) (Yk k)) P ν Z
        (Sum.elim (fun _ => A i) Y)) :
    ∀ (n : ℕ) (e : Fin n → I) {J : Type} (Yk : ∀ k, J → S.Ω (φ k) → ℝ) (Y : J → Ω → ℝ),
      Hyp S φ F Yk P ν Z Y →
      Hyp S φ F (J := Fin n ⊕ J) (fun k => Sum.elim (fun l => Ak (e l) k) (Yk k)) P ν Z
        (Sum.elim (fun l => A (e l)) Y) := by
  intro n
  induction n with
  | zero =>
    intro e J Yk Y hyp
    have hk : ∀ k (j : Fin 0 ⊕ J), Sum.elim (fun l => Ak (e l) k) (Yk k) j =
        Yk k (Sum.elim Fin.elim0 id j) := by
      intro k j
      rcases j with l | j
      · exact l.elim0
      · rfl
    have hY : ∀ j : Fin 0 ⊕ J, Sum.elim (fun l => A (e l)) Y j = Y (Sum.elim Fin.elim0 id j) := by
      intro j
      rcases j with l | j
      · exact l.elim0
      · rfl
    exact hyp_reindex (Sum.elim Fin.elim0 id) hk hY hyp
  | succ n ih =>
    intro e J Yk Y hyp
    have h2 := ih (e ∘ Fin.succ) _ _ (hadd (e 0) Yk Y hyp)
    refine hyp_reindex (Sum.elim (fun l => Fin.cases (Sum.inr (Sum.inl ()))
      (fun l' => Sum.inl l') l) fun j => Sum.inr (Sum.inr j)) (fun k j => ?_) (fun j => ?_) h2
    · rcases j with l | j
      · refine Fin.cases ?_ (fun l' => ?_) l <;> rfl
      · rfl
    · rcases j with l | j
      · refine Fin.cases ?_ (fun l' => ?_) l <;> rfl
      · rfl

end KPZ.SHF.StationaryProof
