module

public import SigmaModel.Statements.Stiff.Locality
public import SigmaModel.Statements.Stiff.RegularAssembly
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Stiff.RegularAgreement.Jets
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Limit
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# RegularOutputLocality from its parts, P2:L2692–2697
The limit of the wall index, and the choice of constants: the difference between the output energy
and the regular free energy has two bounds at two fields, one with a loss of a power of b and one
which is exponentially small in b. Their geometric mean is absorbed by the threshold for b.
-/

public section

open MeasureTheory Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology

namespace SigmaModel

/-- The limit of the wall index, from the statements on the conditional integral. -/
theorem OutputJetLimit.proof_of (hL : ConditionalWallLimit.Stmt) (hO : RegularOutput.Stmt)
    (hF : RegularFamily.Stmt) : OutputJetLimit.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  obtain ⟨cstar, hcstar, hF⟩ := hF d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨area, harea, hL⟩ := hL d hd
  obtain ⟨L₂, hL₂, hF⟩ := hF csp hcsp
  obtain ⟨L₃, -, hO⟩ := hO d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨max L₂ L₃, by omega, fun L hLL h8 M hM M' p Cc ac hM' hp hCc hac => ?_⟩
  obtain ⟨τ₂, σ₂, hτ₂, hτ₂1, hσ₂, hσ₂1, hF⟩ :=
    hF L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₃, σ₃, hτ₃, -, hσ₃, -, hO⟩ := hO L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min τ₂ τ₃, min σ₂ σ₃, lt_min hτ₂ hτ₃, (min_le_left _ _).trans_lt hτ₂1,
    lt_min hσ₂ hσ₃, (min_le_left _ _).trans_lt hσ₂1,
    fun tests htests hrad penCut wallCut j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₂, hb₂, N₂, -, hF⟩ := hF tests htests
    (hrad.mono (min_le_left _ _) (min_le_left _ _)) penCut wallCut j Ader Ch ch hCh hch
  have hO := hO tests htests (hrad.mono (min_le_right _ _) (min_le_right _ _)) j Ader Ch ch hCh hch
  refine ⟨b₂, hb₂, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDp hDw hb hin θ hθ1 hθ2 V hV E hE m hm1 hm8 I v
  have hbpos : 0 < D.b := by linarith
  obtain ⟨hgeo, houts⟩ := hO g hg D hDφ hDt hin
  have hreg := (houts θ hθ1 hθ2).1
  have hτ0 : 0 < D.tests.τ := by rw [hDt]; exact hrad.1
  have hτ1 : D.tests.τ < 1 := by
    rw [hDt]; exact (hrad.2.1.trans (min_le_left _ _)).trans_lt hτ₂1
  have hV' : V ∈ chart (2*D.tests.τ) := by rw [hDt]; exact hV
  have hfam : ∀ N : Option ℕ, (∀ n, N = some n → N₂ ≤ n) →
      ∃ U : Set (g.Y × Fin (d+1) → ℝ), fieldCoord V ∈ U ∧
        EuclidFamily U (D.ambientFamily V E N) (cstar/(L : ℝ)^2) := fun N hN =>
    (hF g hg D hDφ hDt hDtr hDr hDp hDw hb hin V hV E hE N hN).1
  have hsupp : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2) := by
    intro W hW' q hq
    rw [hDt] at hW' hq ⊢
    exact ((hgeo W hW').2 q hq).1
  have hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ
      < D.tests.τ/32 := by
    rw [hDt]; exact (hgeo V hV).1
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
    hL g D c B a csp M' p Cc ac Ch ch vh M Ader j hin hsupp V hV' E hE hcen
      (RegularFreeEnergy.norm_q D hE hτ0 hτ1) hconv _ hone k hk I' v'
  exact RegularFreeEnergy.tendsto_jet_logIntegral D (V := V) (E := E) (θ := θ)
    (A := area ^ Fintype.card g.X) (γ := cstar/(L : ℝ)^2) (N₀ := N₂) (m := m) hE hbpos hτ0 hτ1
    (by linarith) (pow_pos harea _) hV' hreg
    (fun n hn => hfam (some n) fun k hk => by cases hk; exact hn) (by omega) I v
    (fun k hk σ => by
      have h := hlim k (by omega) (I ∘ σ) (v ∘ σ)
      simp only [one_mul] at h
      exact h)

namespace RegularOutputLocality

/-- The jet of a difference of functions which are smooth near the field. -/
theorem jet_sub {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ} (F G : Config X n → ℝ)
    (q : Config X n) (hF : ContDiffAt ℝ m (normalizedExtension F) (fun x => (q x : Amb n)))
    (hG : ContDiffAt ℝ m (normalizedExtension G) (fun x => (q x : Amb n)))
    (I : Fin m → X) (v : Fin m → Amb n) :
    jet (fun p => F p - G p) q I v = jet F q I v - jet G q I v := by
  have e : normalizedExtension (fun p => F p - G p) =
      normalizedExtension F - normalizedExtension G := by
    funext w
    simp only [normalizedExtension, Pi.sub_apply]
    split_ifs <;> simp
  unfold jet
  rw [e, iteratedFDeriv_sub_apply hF hG]
  rfl

/-- A ball on which the fields agree lies within the distance to the changed set. -/
theorem le_changedDist {R n : ℕ} {V V' : Config (Site R R) n} (h : V ≠ V') {Y : Site R R}
    {l : ℕ} (hl : ∀ Z, siteDist Z Y ≤ l → V Z = V' Z) : (l : ℝ) ≤ changedDist V V' Y := by
  obtain ⟨Z₀, hZ₀⟩ := Function.ne_iff.1 h
  have : Nonempty {Z // V Z ≠ V' Z} := ⟨⟨Z₀, hZ₀⟩⟩
  refine le_ciInf fun Z => ?_
  by_contra hlt
  refine Z.2 (hl Z.1 ?_)
  rw [Bg.PathGeometry.dist_comm]
  have := not_le.1 hlt
  exact_mod_cast this.le

/-- The threshold for the geometric mean of the two bounds. -/
theorem exists_threshold (C₁ C₂ X c : ℝ) (P : ℕ) (hX : 0 < X) (hc : 0 < c) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, 2 * C₁ * Real.exp (-c*b) * (C₂ * b^P + X) ≤ X^2 := by
  have h1 : Tendsto (fun b : ℝ => (c*b)^P * Real.exp (-(c*b))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun b : ℝ => Real.exp (-(c*b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h3 : Tendsto (fun b : ℝ => 2 * C₁ * C₂ / c^P * ((c*b)^P * Real.exp (-(c*b))) +
      2 * C₁ * X * Real.exp (-(c*b))) atTop (𝓝 0) := by
    simpa using (h1.const_mul (2 * C₁ * C₂ / c^P)).add (h2.const_mul (2 * C₁ * X))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (h3.eventually (Iic_mem_nhds (by positivity : 0 < X^2)))
  refine ⟨b₀, fun b hb => (le_of_eq ?_).trans (hb₀ b hb)⟩
  have hcP : c^P ≠ 0 := (pow_pos hc P).ne'
  rw [mul_pow, neg_mul]
  field_simp

/-- A quantity with two bounds is at most the root of their product. -/
theorem le_of_two_bounds {s A E X r q : ℝ} (hs : 0 ≤ s) (h1 : s ≤ A) (h2 : s ≤ E * Real.exp (-r*q))
    (hX : 0 ≤ X) (hAE : A * E ≤ X^2) : s ≤ X * Real.exp (-(r/2)*q) := by
  have hA : 0 ≤ A := hs.trans h1
  refine le_of_sq_le_sq ?_ (by positivity)
  calc s^2 = s * s := sq s
    _ ≤ A * (E * Real.exp (-r*q)) := mul_le_mul h1 h2 hs hA
    _ = A * E * Real.exp (-r*q) := by ring
    _ ≤ X^2 * Real.exp (-r*q) := mul_le_mul_of_nonneg_right hAE (Real.exp_nonneg _)
    _ = (X * Real.exp (-(r/2)*q))^2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

/-- The two comparisons at two fields. The numbers x are derivatives of the output energy and the
numbers a those of the regular free energy. -/
theorem combine {x₀ x₁ a₀ a₁ A E X r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hX : 0 ≤ X)
    (h₀ : |x₀ - a₀| ≤ A) (h₁ : |x₁ - a₁| ≤ A) (hx : |x₁ - x₀| ≤ E * Real.exp (-r*q))
    (ha : |a₁ - a₀| ≤ X * Real.exp (-r*q)) (hAE : 2 * A * (E + X) ≤ X^2) :
    |x₁ - x₀| ≤ 2*X*Real.exp (-(r/2)*q) := by
  set s := |(x₁ - a₁) - (x₀ - a₀)| with hsdef
  have hs1 : s ≤ 2*A := (abs_sub _ _).trans (by linarith)
  have hs2 : s ≤ (E + X) * Real.exp (-r*q) := by
    have e : (x₁ - a₁) - (x₀ - a₀) = (x₁ - x₀) - (a₁ - a₀) := by ring
    rw [hsdef, e, add_mul]
    exact (abs_sub _ _).trans (add_le_add hx ha)
  have hs3 : s ≤ X * Real.exp (-(r/2)*q) := le_of_two_bounds (abs_nonneg _) hs1 hs2 hX hAE
  have hexp : Real.exp (-r*q) ≤ Real.exp (-(r/2)*q) := Real.exp_le_exp.2 (by nlinarith)
  have e : x₁ - x₀ = ((x₁ - a₁) - (x₀ - a₀)) + (a₁ - a₀) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_left hexp hX
  linarith

/-- The output energy and its multiples are smooth at the fields of the larger chart. -/
theorem smooth_output {g : Grid} {d : ℕ} {D : ConditionalData g d} {θ : ℝ}
    (hout : D.outputRegular θ) {W : Config g.Y (d+1)} (hW : W ∈ chart (2*D.tests.τ)) (m : ℕ) :
    ContDiffAt ℝ m (normalizedExtension (D.output θ)) (fun y => (W y : Amb (d+1))) ∧
      ContDiffAt ℝ m (normalizedExtension (fun U => θ * D.output θ U))
        (fun y => (W y : Amb (d+1))) := by
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart (n := d+1) (R := g.coarse) (2*D.tests.τ))
  have h : ContDiffAt ℝ m (normalizedExtension (D.output θ)) (fun y => (W y : Amb (d+1))) :=
    (hout.2.contDiffAt (ho.mem_nhds (CompactLocalCentres.ambientChart_coe _ W hW))).of_le
      (by exact_mod_cast le_top)
  refine ⟨h, ?_⟩
  have e : normalizedExtension (fun U => θ * D.output θ U) =
      fun w => θ * normalizedExtension (D.output θ) w := by
    funext w
    simp only [normalizedExtension]
    split_ifs <;> simp
  rw [e]
  exact contDiffAt_const.mul h

/-- The comparison with the regular free energy at one field. -/
theorem compare_one {g : Grid} {d : ℕ} {D : ConditionalData g d} {θ C c₁ r₀ : ℝ} (hC : 0 ≤ C)
    (hr : 0 ≤ r₀) (hout : D.outputRegular θ) (hA : RegularFreeEnergyError D θ C c₁ r₀)
    {W : Config g.Y (d+1)} (hW : W ∈ chart (2*D.tests.τ)) {E : Frame d g.X}
    (hE : Stiff.IsFrame (D.pred W) E)
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (D.logIntegral W E none))
      (fun y => (W y : Amb (d+1)))) {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (I : Fin m → g.Y)
    (v : Fin m → Amb (d+1)) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |jet (fun U => θ * D.output θ U) W I v - jet (D.logIntegral W E none) W I v| ≤
      C * Real.exp (-c₁*D.b) := by
  have h := hA W hW E hE m hm1 hm7 I v hv
  rw [jet_sub (fun U => θ * D.output θ U) (D.logIntegral W E none) W (smooth_output hout hW m).2
    (hs.of_le (by exact_mod_cast le_top))] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have : 0 ≤ r₀ * (diameter I : ℝ) := by positivity
  linarith

/-- Removal of the factor θ. -/
theorem remove_factor {g : Grid} {d : ℕ} {D : ConditionalData g d} {θ Z : ℝ} (hθ : 1/2 ≤ θ)
    (hout : D.outputRegular θ) {V V' : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    (hV' : V' ∈ chart (2*D.tests.τ)) {m : ℕ} (I : Fin m → g.Y) (v : Fin m → Amb (d+1))
    (h : |jet (fun U => θ * D.output θ U) V' I v - jet (fun U => θ * D.output θ U) V I v| ≤ Z) :
    |jet (D.output θ) V I v - jet (D.output θ) V' I v| ≤ 2*Z := by
  rw [RegularAgreement.jet_const_mul θ _ V I v (smooth_output hout hV m).1,
    RegularAgreement.jet_const_mul θ _ V' I v (smooth_output hout hV' m).1, ← mul_sub, abs_mul,
    abs_of_pos (by linarith : (0:ℝ) < θ), abs_sub_comm] at h
  have := mul_le_mul_of_nonneg_right hθ
    (abs_nonneg (jet (D.output θ) V I v - jet (D.output θ) V' I v))
  linarith

end RegularOutputLocality

open RegularOutputLocality in
/-- The locality of the output energy from the interpolated free energies, the comparison with the
regular free energy at one field, and the limit of the wall index. -/
theorem regularOutputLocality_of (hP : PairFreeEnergy.Stmt) (hA : RegularFreeEnergy.Stmt)
    (hT : OutputJetLimit.Stmt) : RegularOutputLocality.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨χ₁⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨χ₂⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨r, hr, hP⟩ := hP d hd φ hφ c B a vh hc hB ha hvh χ₁ χ₂
  obtain ⟨r₀, hr₀, hA⟩ := hA d hd φ hφ c B a vh hc hB ha hvh χ₁ χ₂
  replace hA := hA r₀ hr₀ le_rfl
  replace hT := hT d hd φ hφ c B a vh hc hB ha hvh χ₁ χ₂
  refine ⟨r/2, half_pos hr, fun csp hcsp => ?_⟩
  obtain ⟨L₁, hL₁, hP⟩ := hP csp hcsp
  obtain ⟨L₂, -, hA⟩ := hA csp hcsp
  obtain ⟨L₃, -, hT⟩ := hT csp hcsp
  refine ⟨max L₁ (max L₂ L₃), by omega, fun L hL h8 M hM => ?_⟩
  obtain ⟨K, hK, hP⟩ := hP L (by omega) h8 M hM
  refine ⟨4*K, by positivity, fun M' p Cc ac hM' hp hCc hac => ?_⟩
  obtain ⟨τ₁, σ₁, hτ₁, hτ₁1, hσ₁, hσ₁1, hP⟩ := hP M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₂, σ₂, hτ₂, -, hσ₂, -, hA⟩ := hA L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₃, σ₃, hτ₃, -, hσ₃, -, hT⟩ := hT L (by omega) h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min τ₁ (min τ₂ τ₃), min σ₁ (min σ₂ σ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃),
    lt_min hσ₁ (lt_min hσ₂ hσ₃), (min_le_left _ _).trans_lt hσ₁1,
    fun tests ht hrad j Ader Ch ch hCh hch => ?_⟩
  have hσ0 : 0 < tests.σ := hrad.2.2.1
  obtain ⟨χ₃⟩ := CompactPassProfileExists.proof (2*tests.σ^2) (4*tests.σ^2)
    (by nlinarith [sq_pos_of_pos hσ0])
  obtain ⟨χ₄⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨b₁, C₂, P, hb₁, hC₂, hP⟩ := hP tests ht
    (hrad.mono (min_le_left _ _) (min_le_left _ _)) χ₃ χ₄ j Ader Ch ch hCh hch
  obtain ⟨b₂, C₁, c₁, -, hC₁, hc₁, hA⟩ := hA tests ht
    (hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))) χ₃ χ₄ j Ader Ch ch hCh hch
  obtain ⟨b₃, -, hT⟩ := hT tests ht
    (hrad.mono ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) χ₃ χ₄ j Ader Ch ch hCh hch
  set X := K*(1+M') with hXdef
  have hX : 0 < X := by positivity
  obtain ⟨b₄, hb₄⟩ := exists_threshold C₁ C₂ X c₁ P hX hc₁
  refine ⟨max b₁ (max b₂ (max b₃ b₄)), hb₁.trans (le_max_left _ _), ?_⟩
  intro g hg D hDφ hDt hb hin θ hθ1 hθ2 hout V hV V' hV' m hm1 hm7 I v hv i l hag
  obtain ⟨hb1, hb'⟩ := max_le_iff.1 hb
  obtain ⟨hb2, hb''⟩ := max_le_iff.1 hb'
  obtain ⟨hb3, hb4⟩ := max_le_iff.1 hb''
  have hbpos : 0 < D.b := by linarith
  by_cases hVV : V = V'
  · rw [hVV, sub_self, abs_zero]
    positivity
  subst hDt
  -- the fixed profiles replace those of `D`, on which the output does not depend
  set D' : ConditionalData g d :=
    ⟨D.φ, D.tests, D.b, D.incoming, D.centres, D.Z, χ₁, χ₂, χ₃, χ₄⟩ with hD'
  have hin' : D'.Input c B a csp M' p Cc ac Ch ch vh M Ader j := hin
  have hout' : D'.outputRegular θ := hout
  have hsub : ∀ W : Config g.Y (d+1), W ∈ chart (3*D.tests.τ/2) → W ∈ chart (2*D.tests.τ) :=
    fun W hW e => (hW e).trans_le (by linarith [hrad.1])
  have hV2 := hsub V hV
  have hV2' := hsub V' hV'
  obtain ⟨E₀, E₁, hE₀, hE₁, hs₀, hs₁, hP⟩ := hP g hg D' hDφ rfl rfl rfl HEq.rfl rfl hb1 hin'
    V hV2 V' hV2'
  obtain ⟨hP₀, hP₁⟩ := hP m hm1 hm7 I v hv i
  set q := changedDist V V' (I i) with hq
  have hlq : (l : ℝ) ≤ q := le_changedDist hVV hag
  have h₀ := compare_one (D := D') hC₁.le hr₀.le hout'
    (hA g hg D' hDφ rfl rfl rfl HEq.rfl rfl hb2 hin' θ hθ1 hθ2) hV2 hE₀ hs₀ hm1 hm7 I v hv
  have h₁ := compare_one (D := D') hC₁.le hr₀.le hout'
    (hA g hg D' hDφ rfl rfl rfl HEq.rfl rfl hb2 hin' θ hθ1 hθ2) hV2' hE₁ hs₁ hm1 hm7 I v hv
  -- the bound with a loss of a power, in the limit
  have t₀ := hT g hg D' hDφ rfl rfl rfl HEq.rfl rfl hb3 hin' θ hθ1 hθ2 V hV2 E₀ hE₀ m hm1
    (by omega) I v
  have t₁ := hT g hg D' hDφ rfl rfl rfl HEq.rfl rfl hb3 hin' θ hθ1 hθ2 V' hV2' E₁ hE₁ m hm1
    (by omega) I v
  have hlim := le_of_tendsto' (t₁.sub t₀).abs hP₁
  have hq0 : 0 ≤ q := (Nat.cast_nonneg l).trans hlq
  have hx := combine hr hq0 hX.le h₀ h₁ hlim hP₀
    (by rw [← mul_assoc]; exact hb₄ D.b hb4)
  have hw := remove_factor (D := D') hθ1 hout' hV2 hV2' I v hx
  have hl : Real.exp (-(r/2)*q) ≤ Real.exp (-(r/2)*l) := Real.exp_le_exp.2 (by nlinarith)
  change |jet (D.output θ) V I v - jet (D.output θ) V' I v| ≤ _ at hw
  refine hw.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2*X)) (by norm_num)).trans_eq ?_)
  rw [hXdef]
  ring

end SigmaModel
