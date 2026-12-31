module

public import SigmaModel.Statements.Stiff.RegularAssembly
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Limit

/-!
# RegularFreeEnergy (P2:L2602–2604, L2697)

The limit of the wall index in `RegularWallFreeEnergy`. The limit of the unnormalised
integrals is `ConditionalWallLimit` with constant test. The support condition there and the
positive limit are in `RegularOutput`. The family of `RegularFamily` gives the smoothness of the
free energies in the coarse field and the convexity of the modified potentials. These four
statements are hypotheses.
-/

public section

open MeasureTheory Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology

namespace SigmaModel

/-- `RegularFreeEnergy` from the statements it uses. -/
theorem RegularFreeEnergy.proof_of (hW : RegularWallFreeEnergy.Stmt)
    (hL : ConditionalWallLimit.Stmt) (hO : RegularOutput.Stmt) (hF : RegularFamily.Stmt) :
    RegularFreeEnergy.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rate₀, hr, hW⟩ := hW d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cstar, hcstar, hF⟩ := hF d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨area, harea, hL⟩ := hL d hd
  refine ⟨rate₀, hr, fun rate _ hrate csp hcsp => ?_⟩
  obtain ⟨L₁, hL₁, hW⟩ := hW csp hcsp
  obtain ⟨L₂, -, hF⟩ := hF csp hcsp
  obtain ⟨L₃, -, hO⟩ := hO d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨max L₁ (max L₂ L₃), by omega, fun L hLL h8 M hM M' p Cc ac hM' hp hCc hac => ?_⟩
  obtain ⟨τ₁, σ₁, hτ₁, hτ₁1, hσ₁, hσ₁1, hW⟩ :=
    hW L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₂, σ₂, hτ₂, -, hσ₂, -, hF⟩ := hF L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₃, σ₃, hτ₃, -, hσ₃, -, hO⟩ := hO L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min τ₁ (min τ₂ τ₃), min σ₁ (min σ₂ σ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃),
    (min_le_left _ _).trans_lt hτ₁1, lt_min hσ₁ (lt_min hσ₂ hσ₃),
    (min_le_left _ _).trans_lt hσ₁1,
    fun tests htests hrad penCut wallCut j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₁, C, c₁, hb₁, hC, hc₁, N₁, -, hW⟩ := hW tests htests
    (hrad.mono (min_le_left _ _) (min_le_left _ _)) penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨b₂, -, N₂, -, hF⟩ := hF tests htests
    (hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))) penCut wallCut j Ader Ch ch hCh hch
  have hO := hO tests htests
    (hrad.mono ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) j Ader Ch ch hCh hch
  refine ⟨max b₁ b₂, C, c₁, hb₁.trans (le_max_left _ _), hC, hc₁, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDp hDw hb hin θ hθ1 hθ2 V hV E hE m hm1 hm7 I v hv
  have hbpos : 0 < D.b := by linarith [(le_max_left b₁ b₂).trans hb]
  obtain ⟨hgeo, houts⟩ := hO g hg D hDφ hDt hin
  have hreg := (houts θ hθ1 hθ2).1
  have hτ0 : 0 < D.tests.τ := by rw [hDt]; exact hrad.1
  have hτ1 : D.tests.τ < 1 := by
    rw [hDt]; exact (hrad.2.1.trans (min_le_left _ _)).trans_lt hτ₁1
  have hV' : V ∈ chart (2*tests.τ) := hDt ▸ hV
  have hfam : ∀ N : Option ℕ, (∀ n, N = some n → N₂ ≤ n) →
      ∃ U : Set (g.Y × Fin (d+1) → ℝ), fieldCoord V ∈ U ∧
        EuclidFamily U (D.ambientFamily V E N) (cstar/(L : ℝ)^2) := fun N hN =>
    (hF g hg D hDφ hDt hDtr hDr hDp hDw ((le_max_right _ _).trans hb) hin V hV' E hE N hN).1
  -- the limit of the unnormalised integrals
  have hsupp : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2) := by
    intro W hW' q hq
    rw [hDt] at hW' hq ⊢
    exact ((hgeo W hW').2 q hq).1
  have hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ
      < D.tests.τ/32 := by
    rw [hDt]; exact (hgeo V hV').1
  have hconv : ∃ (γ : ℝ) (n₀ : ℕ), 0 < γ ∧ ∀ n ≥ n₀, EuclidPotential (D.WM V E n) γ := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    refine ⟨cstar/(L : ℝ)^2, N₂, by positivity, fun n hn => ?_⟩
    obtain ⟨U, hU, hf⟩ := hfam (some n) fun k hk => by cases hk; exact hn
    have h := hf.2.1 _ hU
    rwa [RegularFreeEnergy.ambientFamily_fieldCoord,
      RegularFreeEnergy.family_some_self D hE] at h
  have hone : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ))) (ambientChart Set.univ) := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun w hw => ?_
    obtain ⟨h0, -⟩ := hw
    rw [normalizedExtension, dite_eq_left h0]
  have hlim := fun (k : ℕ) (hk : k ≤ 8) (I' : Fin k → g.Y) (v' : Fin k → Amb (d+1)) =>
    hL g D c B a csp M' p Cc ac Ch ch vh M Ader j hin hsupp V hV E hE hcen
      (RegularFreeEnergy.norm_q D hE hτ0 hτ1) hconv _ hone k hk I' v'
  have hjet := RegularFreeEnergy.tendsto_jet_logIntegral D (V := V) (E := E) (θ := θ)
    (A := area ^ Fintype.card g.X) (γ := cstar/(L : ℝ)^2) (N₀ := N₂) (m := m) hE hbpos hτ0 hτ1
    (by linarith) (pow_pos harea _) hV hreg
    (fun n hn => hfam (some n) fun k hk => by cases hk; exact hn) (by omega) I v
    (fun k hk σ => by
      have h := hlim k (by omega) (I ∘ σ) (v ∘ σ)
      simp only [one_mul] at h
      exact h)
  -- the comparison, uniform in the wall index
  have hwall : ∀ᶠ n in atTop,
      |jet (D.logIntegral V E (some n)) V I v - jet (D.logIntegral V E none) V I v| ≤
        C * Real.exp (-c₁*D.b - rate₀*diameter I) :=
    eventually_atTop.2 ⟨N₁, fun n hn => hW g hg D hDφ hDt hDtr hDr hDp hDw
      ((le_max_left _ _).trans hb) hin V hV' E hE n hn m hm1 hm7 I v hv⟩
  have hbound := le_of_tendsto (hjet.sub_const (jet (D.logIntegral V E none) V I v)).abs hwall
  -- the jet of the difference
  have hsub : jet (fun V' => θ * D.output θ V' - D.logIntegral V E none V') V I v =
      jet (fun V' => θ * D.output θ V') V I v - jet (D.logIntegral V E none) V I v := by
    have e : normalizedExtension (fun V' => θ * D.output θ V' - D.logIntegral V E none V') =
        normalizedExtension (fun V' => θ * D.output θ V') -
          normalizedExtension (D.logIntegral V E none) := by
      funext w
      simp only [normalizedExtension, Pi.sub_apply]
      split_ifs <;> simp
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun V' => θ * D.output θ V'))
        (fun y => (V y : Amb (d+1))) := by
      have e' : normalizedExtension (fun V' => θ * D.output θ V') =
          fun w => θ * normalizedExtension (D.output θ) w := by
        funext w
        simp only [normalizedExtension]
        split_ifs <;> simp
      rw [e']
      exact contDiffAt_const.mul (hreg.2.contDiffAt
        ((CompactLocalCentres.isOpen_ambientChart _
          (CompactLocalCentres.isOpen_chart _)).mem_nhds
          (CompactLocalCentres.ambientChart_coe _ V hV)))
    obtain ⟨U, hU, hf⟩ := hfam none (by simp)
    have h2 := RegularFreeEnergy.contDiffAt_logIntegral D hbpos hU hf
    unfold jet
    rw [e, iteratedFDeriv_sub_apply (h1.of_le (by exact_mod_cast le_top))
      (h2.of_le (by exact_mod_cast le_top))]
    rfl
  rw [hsub]
  refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
  have h := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) (diameter I))
  linarith

end SigmaModel
