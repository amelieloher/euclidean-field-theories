module

public import SigmaModel.Proofs.Step.WindowRetained.EnergyTermsPath
public import SigmaModel.Proofs.Tools.Jet.Composition

/-! Convert bounds on the three elementary fields to common bounds for all the
quadratic energy vector readouts, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {E I J O H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [Fintype J] [Fintype O] [Fintype H] {n : ℕ}

omit [Fintype O] [Fintype H] in
theorem energy_vector_jets (D : E → EnergyData I J O H n) (a : E) (K R : ℝ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (h : QuadraticEnergyPath D a K R) :
    let S := R + (1 + Fintype.card I) * K * R + (1 + Fintype.card J) * K * R +
      Fintype.card (Fin 2 × J) * K * ((1 + Fintype.card J) * K * R);
    EnergyVectorJets D a K S := by
  intro S
  have h₁ : (1 + Fintype.card I) * K * R ≤ S := by
    dsimp [S]
    nlinarith only [hR, show 0 ≤ (1 + (Fintype.card J : ℝ)) * K * R by positivity,
      show 0 ≤ (Fintype.card (Fin 2 × J) : ℝ) * K *
        ((1 + Fintype.card J) * K * R) by positivity]
  have h₂ : (1 + Fintype.card J) * K * R ≤ S := by
    dsimp [S]
    nlinarith only [hR, show 0 ≤ (1 + (Fintype.card I : ℝ)) * K * R by positivity,
      show 0 ≤ (Fintype.card (Fin 2 × J) : ℝ) * K *
        ((1 + Fintype.card J) * K * R) by positivity]
  have h₃ : Fintype.card (Fin 2 × J) * K * ((1 + Fintype.card J) * K * R) ≤ S := by
    dsimp [S]
    exact le_add_of_nonneg_left (by positivity)
  have h₄ : R ≤ S := by
    dsimp [S]
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨fun t => (h.kernel t).2.2.2.1, fun t => (h.kernel t).2.2.2.2,
    h.isoM,h.isoN,fun i => (h.fine_jet hK hR i).mono h₁,
    fun i => (h.coarse_jet hK hR i).mono h₂, ?_,
    fun i => (h.zw_jet hK hR i).mono h₃, fun i => (h.normal_jet hK hR i).mono h₃,
    fun i => (h.obs i).mono h₄⟩
  intro i
  simpa only [h.zeta_eq] using (h.coarse_jet hK hR i).mono h₂

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  (X : StepOn 𝕜 n G G') (B : Finset G') (V : D → Config G' n)
  (q : D → Config G n) (a : D) (K R : ℝ)

/-- The actual quadratic branch has fixed coefficients. The input masks do not
enter its retained vector or scalar readouts. -/
theorem quad_energy_path
    (hc : |Real.sqrt X.S.c₀| ≤ K)
    (hr : ∀ e f : X.edges B, |X.ker.root e f| ≤ K)
    (hr' : ∀ e f : X.T'.bondsIn B, |X.ker.root' e f| ≤ K)
    (hm : ∀ i j, |(X.quad B (q a) (V a)).isoM i j| ≤ K)
    (hn : ∀ i j, |(X.quad B (q a) (V a)).isoN i j| ≤ K)
    (hgrad : ∀ e : X.edges B,
      LiftFlatScore.JetAt 8 (fun t => X.T.diff (q t) e) a R)
    (hgrad' : ∀ e : X.T'.bondsIn B,
      LiftFlatScore.JetAt 8 (fun t => X.T'.diff (V t) e) a R)
    (hobs : ∀ Y : B, LiftFlatScore.JetAt 8
      (fun t => (V t Y : Amb n) - X.chosen (fun _ => none) (q t) Y) a R) :
    QuadraticEnergyPath (fun t => X.quad B (q t) (V t)) a K R :=
  ⟨fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩, fun _ => ⟨rfl,rfl⟩, hc,hr,hr',hm,hn,hgrad,hgrad',hobs⟩

/-- The physical row is the fine vector or the observation vector minus its
carried output. -/
theorem physical_path_jet (hR : 0 ≤ R)
    (h : EnergyVectorJets (fun t => X.quad B (q t) (V t)) a K R)
    (i : RowOf G ⊕ G') :
    LiftFlatScore.JetAt 8 (fun t => X.phys B (q t) (V t) i) a (2 * R) := by
  cases i with
  | inl e =>
    by_cases he : e.2 ∈ X.edges B
    · simp only [StepOn.phys, dite_eq_left he]
      exact ((h.fine (e.1,⟨e.2,he⟩)).sub (h.carried (Sum.inl (e.1,⟨e.2,he⟩)))).mono
        (by ring_nf; rfl)
    · simp only [StepOn.phys, dite_eq_right he]
      exact (LiftFlatScore.JetAt.const 8 (0 : Amb n) a).mono (by simpa)
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys, dite_eq_left hY]
      exact ((h.obs ⟨Y,hY⟩).sub (h.carried (Sum.inr ⟨Y,hY⟩))).mono (by ring_nf; rfl)
    · simp only [StepOn.phys, dite_eq_right hY]
      exact (LiftFlatScore.JetAt.const 8 (0 : Amb n) a).mono (by simpa)

end SigmaModel.WindowRetained
