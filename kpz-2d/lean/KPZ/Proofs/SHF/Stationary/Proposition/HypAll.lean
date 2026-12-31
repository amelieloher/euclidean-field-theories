module

public import KPZ.Proofs.SHF.Stationary.Proposition.Joint

/-!
# Step 3 of Proposition 4.1: (e.hypH) for all times, and the convergence of Theorem A(iii)

`paper-shf/sections/04-stationary.tex:162`: "The same argument for finitely many times at once
gives (e.hypH) for every finite `F`. … that of the integrals of `p_b(y - ·)` is Lemma 4.5(iv)."

* `hyp_univ`: if (e.hypH) holds for `F = {0}` and every later time is a limit of joins
  (`IsEvolAt`), then (e.hypH) holds for all times at once (`F = univ`; convergence in
  finite-dimensional law only sees finitely many times);
* `add_heat`: the heat masses `∫ p_b(y - x) ν_{s}(dx)` are new variables (Lemma 4.5(iv) for
  `b > 0`; zero for `b ≤ 0`);
* `stationaryObs_tendsto`: the convergence of all the observables of Theorem A(iii).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- A finite subfamily that agrees pointwise with a finite subfamily of a convergent family
converges. -/
public theorem tendsto_of_pointwise {I I' : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ∀ k, I → Ωk k → ℝ}
    {Y : I → Ω' → ℝ} (h : FddTendsto Pk X P' Y) {n : ℕ} (σ : Fin n → I)
    {X' : ∀ k, I' → Ωk k → ℝ} {Y' : I' → Ω' → ℝ} (j : Fin n → I')
    (hX : ∀ k i ω, X' k (j i) ω = X k (σ i) ω) (hY : ∀ i ω, Y' (j i) ω = Y (σ i) ω) :
    TendstoInDistribution (fun k ω i => X' k (j i) ω) atTop (fun ω i => Y' (j i) ω) Pk P' := by
  have e1 : (fun k ω i => X' k (j i) ω) = fun k ω i => X k (σ i) ω := by
    funext k ω i; exact hX k i ω
  have e2 : (fun ω i => Y' (j i) ω) = fun ω i => Y (σ i) ω := by
    funext ω i; exact hY i ω
  rw [e1, e2]
  exact h n σ

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}

/-- The measure pairings of the prelimit, indexed by `(t, g)`. -/
@[expose] public noncomputable def pairK (S : StationarySequence η (unitLength η (thetaStar η)))
    (φ : ℕ → ℕ) (p : ℝ≥0 × C_c(Plane, ℝ)) (k : ℕ) (ω : S.Ω (φ k)) : ℝ :=
  measurePairing (S.measure (φ k) p.1 ω) p.2

/-- The measure pairings of the limit, indexed by `(t, g)`. -/
@[expose] public noncomputable def pairL (ν : ℝ≥0 → Ω → Measure Plane)
    (p : ℝ≥0 × C_c(Plane, ℝ)) (ω : Ω) : ℝ :=
  measurePairing (ν p.1 ω) p.2

/-- The heat masses of the prelimit, indexed by `(t, b, y)`. -/
@[expose] public noncomputable def heatK (S : StationarySequence η (unitLength η (thetaStar η)))
    (φ : ℕ → ℕ) (p : ℝ≥0 × ℝ × Plane) (k : ℕ) (ω : S.Ω (φ k)) : ℝ :=
  (heatMass p.2.1 (S.measure (φ k) p.1 ω) p.2.2).toReal

/-- The heat masses of the limit, indexed by `(t, b, y)`. -/
@[expose] public noncomputable def heatL (ν : ℝ≥0 → Ω → Measure Plane) (p : ℝ≥0 × ℝ × Plane)
    (ω : Ω) : ℝ :=
  (heatMass p.2.1 (ν p.1 ω) p.2.2).toReal

/-- **(e.hypH) for all times at once.** -/
public theorem hyp_univ (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (hZ : IsRandomFlow Z) (hlf : ∀ t ω, IsLocallyFiniteMeasure (ν t ω))
    (hev : ∀ t : ℝ≥0, 0 < t → IsEvolAt P ν Z t) {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
    {Y : J → Ω → ℝ} (hyp : Hyp S φ {0} Yk P ν Z Y) : Hyp S φ univ Yk P ν Z Y := by
  have h0 : (0 : ℝ≥0) ∈ ({0} : Set ℝ≥0) := rfl
  have hadd : ∀ (p : ℝ≥0 × C_c(Plane, ℝ)) {J : Type} (Yk : ∀ k, J → S.Ω (φ k) → ℝ)
      (Y : J → Ω → ℝ), Hyp S φ {0} Yk P ν Z Y →
      Hyp S φ {0} (J := Unit ⊕ J) (fun k => Sum.elim (fun _ => pairK S φ p k) (Yk k)) P ν Z
        (Sum.elim (fun _ => pairL ν p) Y) := by
    intro p J Yk Y hyp
    have ht : p.1 ∈ ({0} : Set ℝ≥0) ∨ IsEvolAt P ν Z p.1 := by
      rcases eq_or_ne p.1 0 with h | h
      · exact Or.inl h
      · exact Or.inr (hev p.1 (pos_iff_ne_zero.2 h))
    exact add_time_signed hP hS hφ h0 hZ ht (hlf p.1) p.2 hyp
  intro n j
  let e : Fin n → ℝ≥0 × C_c(Plane, ℝ) := fun l =>
    Sum.elim (fun _ => ((0 : ℝ≥0), (0 : C_c(Plane, ℝ))))
      (Sum.elim (fun q => q.1) fun _ => ((0 : ℝ≥0), (0 : C_c(Plane, ℝ)))) (j l)
  have H := hyp_iterate (F := {0}) (pairK S φ) (pairL ν) hadd n e Yk Y hyp
  let σ : Fin n → (Fin n ⊕ J) ⊕ BasicObsOn {0} := fun l =>
    Sum.elim (fun jj => Sum.inl (Sum.inr jj))
      (Sum.elim (fun _ => Sum.inl (Sum.inl l)) fun r => Sum.inr (Sum.inr r)) (j l)
  refine tendsto_of_pointwise H σ j (fun k i ω => ?_) (fun i ω => ?_)
  · rcases hj : j i with jj | q | r
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr]
    · simp only [σ, e, hj, Sum.elim_inl, Sum.elim_inr, basicObsOn, pairK]
    · simp only [σ, hj, Sum.elim_inr, basicObsOn]
  · rcases hj : j i with jj | q | r
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr]
    · simp only [σ, e, hj, Sum.elim_inl, Sum.elim_inr, basicObsOn, pairL]
    · simp only [σ, hj, Sum.elim_inr, basicObsOn]

/-- The heat masses with `b ≤ 0` vanish. -/
theorem heatMass_of_nonpos {b : ℝ} (hb : b ≤ 0) (μ : Measure Plane) (y : Plane) :
    heatMass b μ y = 0 := by
  have : ∀ x, ENNReal.ofReal (heatKernel b (y - x)) = 0 := fun x => by
    refine ENNReal.ofReal_of_nonpos ?_
    unfold heatKernel
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (by nlinarith [Real.pi_pos]))
      (Real.exp_pos _).le
  simp [heatMass, this]

variable {F : Set ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Y : J → Ω → ℝ}

/-- **The heat masses are new variables** (Lemma 4.5(iv) for `b > 0`). -/
public theorem add_heat (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ) (hZ : IsRandomFlow Z)
    (p : ℝ≥0 × ℝ × Plane) (hp : p.1 ∈ F) (hyp : Hyp S φ F Yk P ν Z Y) :
    Hyp S φ F (J := Unit ⊕ J) (fun k => Sum.elim (fun _ => heatK S φ p k) (Yk k))
      P ν Z (Sum.elim (fun _ => heatL ν p) Y) := by
  rcases lt_or_ge 0 p.2.1 with hb | hb
  · obtain ⟨-, h⟩ := hP η S hS.v_le hS.side_ge φ hφ F p.1 hp J Yk Ω P ν Z Y hZ hyp 0
      (fun _ => le_rfl)
    have hpl : IsPieceList p.1 [(1, (p.1 : ℝ) + 1, (p.1 : ℝ) + 2)] :=
      isPieceList_single one_pos (by linarith)
    exact ((h _ hpl).2.2.2 p.2.1 p.2.2 hb).2
  · -- the new variable is `0 = X(r) - X(r)` for a flow test `r`
    let r : BasicObsOn F := Sum.inr ⟨⟨(0, 1, 0), zero_lt_one⟩, le_rfl⟩
    let a : (Unit ⊕ J) ⊕ BasicObsOn F → J ⊕ BasicObsOn F :=
      Sum.elim (Sum.elim (fun _ => Sum.inr r) Sum.inl) Sum.inr
    let c : (Unit ⊕ J) ⊕ BasicObsOn F → ℝ := Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0
    refine fddTendsto_lin_index hyp a a c ?_ ?_
    · rintro k ((_ | jj) | q) ω
      · simp [a, c, heatK, heatMass_of_nonpos hb]
      · simp [a, c]
      · simp [a, c]
    · rintro ((_ | jj) | q) ω
      · simp [a, c, heatL, heatMass_of_nonpos hb]
      · simp [a, c]
      · simp [a, c]

/-- **The convergence of Theorem A(iii)** (and P4.1(iii)): from (e.hypH) for all times, the
measure pairings, the heat masses and the flow pairings converge jointly. -/
public theorem stationaryObs_tendsto (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (hZ : IsRandomFlow Z)
    (hyp : Hyp S φ univ (J := Empty) (fun _ => Empty.elim) P ν Z Empty.elim) :
    FddTendsto (fun k => S.P (φ k))
      (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (stationaryObs ν Z) := by
  intro n j
  let e : Fin n → ℝ≥0 × ℝ × Plane := fun l =>
    Sum.elim (fun _ => ((0 : ℝ≥0), (0 : ℝ), (0 : Plane)))
      (Sum.elim (fun p => p) fun _ => ((0 : ℝ≥0), (0 : ℝ), (0 : Plane))) (j l)
  have H := hyp_iterate (F := univ) (heatK S φ) (heatL ν)
    (fun p _ Yk Y hyp => add_heat hP hS hφ hZ p (mem_univ _) hyp) n e _ _ hyp
  let σ : Fin n → (Fin n ⊕ Empty) ⊕ BasicObsOn univ := fun l =>
    Sum.elim (fun q => Sum.inr (Sum.inl ⟨q, mem_univ _⟩))
      (Sum.elim (fun _ => Sum.inl (Sum.inl l)) fun r => Sum.inr (Sum.inr r)) (j l)
  refine tendsto_of_pointwise H σ j (fun k i ω => ?_) (fun i ω => ?_)
  · rcases hj : j i with q | p | r
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr, basicObsOn, stationaryObs]
    · simp only [σ, e, hj, Sum.elim_inl, Sum.elim_inr, stationaryObs, heatK]
    · simp only [σ, hj, Sum.elim_inr, basicObsOn, stationaryObs]
  · rcases hj : j i with q | p | r
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr, basicObsOn, stationaryObs]
    · simp only [σ, e, hj, Sum.elim_inl, Sum.elim_inr, stationaryObs, heatL]
    · simp only [σ, hj, Sum.elim_inr, basicObsOn, stationaryObs]

end KPZ.SHF.StationaryProof
