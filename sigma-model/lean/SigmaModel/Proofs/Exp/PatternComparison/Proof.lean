module

public import SigmaModel.Statements.Exp.ProductStages
import SigmaModel.Statements.Exp.AssemblyWeights
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# PatternGaussianComparison

Pointwise cancellation of the affine and stationary squares, graph Jacobians and reference
normalizations, in the product identity (L1421–L1469, L1494–L1499).
-/

public section

open Classical Finset MeasureTheory

namespace SigmaModel

namespace ExpPatternComparison

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

omit [Fintype G] in
private theorem choice_mem (m : Finset (Mark G G'))
    (σ : X.drawn univ m → Option X.g.block) (Y : G') (k : Lattice)
    (h : X.choice univ m σ Y = some k) : k ∈ X.g.block := by
  unfold StepOn.choice at h
  split at h
  · rename_i hY
    cases hs : σ ⟨Y, hY⟩ with
    | none => simp [hs] at h
    | some t =>
      simp [hs] at h
      exact h ▸ t.property
  · simp at h

omit [Fintype G] in
private theorem choice_restrict (m : Finset (Mark G G'))
    (σ : X.drawn univ m → Option X.g.block) :
    (fun Y => if X.Near m 14 (X.g.blockPlace (X.T'.lift Y)) then X.choice univ m σ Y
      else none) = X.choice univ m σ := by
  funext Y
  by_cases h : X.Near m 14 (X.g.blockPlace (X.T'.lift Y))
  · simp [h]
  · simp [h, StepOn.choice, StepOn.drawn]

private theorem free_fixed_partition (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (m : Finset (Mark G G')) :
    X.fixed univ m ∪ X.free univ m = (univ : Finset G) ∧
      Disjoint (X.fixed univ m) (X.free univ m) := by
  have hsites : X.sites univ = (univ : Finset G) := by
    ext x
    obtain ⟨⟨Y, k⟩, hx⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
    rw [ObsEnergy.blockSiteEquiv_apply] at hx
    simp only [mem_univ, iff_true]
    change x ∈ univ.biUnion (fun Y => X.g.block.image (X.T.siteOf X.g X.T' Y))
    exact mem_biUnion.mpr ⟨Y, mem_univ _, mem_image.mpr ⟨k.val, k.property, hx⟩⟩
  rw [StepOn.fixed, StepOn.free, hsites]
  constructor
  · ext x
    by_cases h : X.Near m 3 (X.T.sitePlace x) <;> simp [h]
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2

private theorem exp_cast (r : ℝ) :
    NormedSpace.exp (r : 𝕜) = (Real.exp r : 𝕜) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal r).symm

omit [Fintype G] [Fintype G'] in
private theorem second_one {z : ℝ} (h : z < (2 * X.Kc * X.u) ^ 2) :
    X.cutB z = 1 := by
  have hab : (2 * X.Kc * X.u) ^ 2 ≤ (3 * X.Kc * X.u) ^ 2 := by
    nlinarith [sq_nonneg (X.Kc * X.u)]
  have hq : (z - (2 * X.Kc * X.u) ^ 2) /
      ((3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hab)
  simp [StepOn.cutB, Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos hq]

omit [Fintype G] [Fintype G'] in
private theorem old_factor (h : ∀ x ∈ X.free s.B s.m,
    X.turnSq s.V s.q x < (2 * X.Kc * X.u) ^ 2)
    (P : Finset G) (J : Finset (EdgeOf G)) :
    X.factor s (.old P J) = X.K P J s.q := by
  have hatt : X.att s (X.place (.old P J)) = 1 := by
    exact prod_eq_one fun x hx => second_one X (h x (mem_filter.mp hx).1)
  simp [StepOn.factor, hatt]

omit [Fintype G] [Fintype G'] in
private theorem inner_pos_of_cap (x : G) (h : X.turnSq s.V s.q x < 1) :
    0 < inner ℝ (X.parent s.V x : Amb n) (s.q x) := by
  unfold StepOn.turnSq at h
  rw [norm_sub_sq_real, real_inner_comm] at h
  have h₁ : ‖(s.q x : Amb n)‖ = 1 := by simp
  have h₂ : ‖(X.parent s.V x : Amb n)‖ = 1 := by simp
  rw [h₁, h₂] at h
  linarith

omit [Fintype G] [Fintype G'] in
private theorem jacobian_cancel (h : ∀ x ∈ X.free s.B s.m, X.turnSq s.V s.q x < 1) :
    Real.exp (∑ x ∈ X.free s.B s.m,
      X.beyond s.m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x)))) *
        (∏ x ∈ X.free s.B s.m, (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹) =
      ∏ x ∈ X.free s.B s.m,
        (X.within s.m 14 (X.T.sitePlace x)
          ((inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹ - 1) + 1) := by
  rw [Real.exp_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro x hx
  have hp := inner_pos_of_cap X s x (h x hx)
  by_cases hn : X.Near s.m 14 (X.T.sitePlace x)
  · simp [StepOn.beyond, StepOn.within, hn]
  · simp [StepOn.beyond, StepOn.within, hn, Real.exp_log hp, hp.ne']

private theorem volume_cancel (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (m : Finset (Mark G G')) (ha : gaussVol n X.b ≠ 0) :
    gaussVol n X.b ^ (X.free univ m).card * Real.exp (∑ x ∈ X.free univ m, X.nu univ m x) =
      (gaussVol n X.b ^ Fintype.card G * Real.exp (∑ x : G, X.nuFree n (X.T.lift x))) *
        ((gaussVol n X.b)⁻¹ ^ (X.fixed univ m).card *
          Real.exp (- ∑ x ∈ X.fixed univ m, X.nuFree n (X.T.lift x) +
            ∑ x ∈ X.free univ m, (X.nu univ m x - X.nuFree n (X.T.lift x)))) := by
  obtain ⟨hUnion, hDisj⟩ := free_fixed_partition X hg hc m
  have hcard := card_union_of_disjoint hDisj
  rw [hUnion, card_univ] at hcard
  have hsum := sum_union (f := fun x => X.nuFree n (X.T.lift x)) hDisj
  rw [hUnion] at hsum
  have hpow : gaussVol n X.b ^ Fintype.card G *
      (gaussVol n X.b)⁻¹ ^ (X.fixed univ m).card = gaussVol n X.b ^ (X.free univ m).card := by
    rw [hcard, pow_add, inv_pow, mul_comm (gaussVol n X.b ^ (X.fixed univ m).card),
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
  calc
    _ = (gaussVol n X.b ^ Fintype.card G * (gaussVol n X.b)⁻¹ ^ (X.fixed univ m).card) *
        Real.exp ((∑ x : G, X.nuFree n (X.T.lift x)) +
          (- ∑ x ∈ X.fixed univ m, X.nuFree n (X.T.lift x) +
            ∑ x ∈ X.free univ m, (X.nu univ m x - X.nuFree n (X.T.lift x)))) := by
      rw [hpow, hsum, sum_sub_distrib]
      congr 2
      ring
    _ = _ := by rw [Real.exp_add]; ring

omit [Fintype G] in
private theorem total_split :
    X.total s univ = X.total s {.loc, .tail, .poly 0, .poly 1} +
      X.total s {.smooth} + X.total s {.mat 0, .mat 1, .mat 2, .res} := by
  let A : Finset TermKind := {.loc, .tail, .poly 0, .poly 1}
  let B : Finset TermKind := {.smooth}
  let C : Finset TermKind := {.mat 0, .mat 1, .mat 2, .res}
  have hAB : Disjoint A B := by decide
  have hABC : Disjoint (A ∪ B) C := by decide
  have hU : A ∪ B ∪ C = univ := by decide
  change X.total s univ = X.total s A + X.total s B + X.total s C
  unfold StepOn.total
  rw [← hU, sum_union hABC, sum_union hAB]

omit [Fintype G] [Fintype G'] in
private theorem scalar_cancel
    (kin out assigned aff res logj tests jac nearJac freeVol refVol fixedVol norm : ℝ)
    (vin vout smooth loc previous mat total old : 𝕜)
    (hk : (kin : 𝕜) = ((out + assigned + aff - res + logj : ℝ) : 𝕜) + loc)
    (hs : -smooth = previous) (ht : total = loc + previous + mat)
    (hj : Real.exp logj * jac = nearJac)
    (hv : NormedSpace.exp vout = NormedSpace.exp vin * ((refVol * norm : ℝ) : 𝕜))
    (hf : freeVol = refVol * fixedVol) :
    (freeVol : 𝕜) *
      (((tests * Real.exp kin : ℝ) : 𝕜) * NormedSpace.exp (vin - smooth) * old *
        (norm : 𝕜) * (Real.exp aff : 𝕜)⁻¹ * ((Real.exp res * jac : ℝ) : 𝕜) *
        NormedSpace.exp mat) =
      ((Real.exp out : 𝕜) * NormedSpace.exp vout) *
        (((tests * fixedVol * Real.exp assigned * nearJac : ℝ) : 𝕜) *
          NormedSpace.exp total * old) := by
  have ha : (Real.exp aff : 𝕜) ≠ 0 := by simp
  have hr : (Real.exp res : 𝕜) ≠ 0 := by simp
  have hkin : (Real.exp kin : 𝕜) =
      (Real.exp out : 𝕜) * (Real.exp assigned : 𝕜) * (Real.exp aff : 𝕜) *
        (Real.exp res : 𝕜)⁻¹ * (Real.exp logj : 𝕜) * NormedSpace.exp loc := by
    rw [← exp_cast, hk, NormedSpace.exp_add, exp_cast]
    simp only [sub_eq_add_neg, Real.exp_add, Real.exp_neg, RCLike.ofReal_mul,
      RCLike.ofReal_inv]
  rw [hf, hv, ht, ← hj, sub_eq_add_neg vin smooth, hs]
  simp only [RCLike.ofReal_mul, hkin, NormedSpace.exp_add]
  calc
    _ = ((Real.exp aff : 𝕜) * (Real.exp aff : 𝕜)⁻¹) *
        ((Real.exp res : 𝕜) * (Real.exp res : 𝕜)⁻¹) *
        (((Real.exp out : 𝕜) * (NormedSpace.exp vin * ((refVol : 𝕜) * (norm : 𝕜)))) *
          (((tests : 𝕜) * (fixedVol : 𝕜) * (Real.exp assigned : 𝕜) *
            ((Real.exp logj : 𝕜) * (jac : 𝕜))) *
            (NormedSpace.exp loc * NormedSpace.exp previous * NormedSpace.exp mat) * old)) := by
      ring
    _ = _ := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hr, mul_one, one_mul]

private theorem property_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

end ExpPatternComparison

open ExpPatternComparison in
theorem PatternGaussianComparison.proof : PatternGaussianComparison.Stmt := by
  intro hSupport _hReference hVolume hExponent hCut n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have h₁ := (hSupport n Cl hn hCl).and hn₂ (hVolume n Cl hn hCl)
    (property_mono _) (property_mono _)
  have h₂ := h₁.and hn₂ (hExponent.1 n Cl hn hCl)
    ((property_mono _).and (property_mono _)) (property_mono _)
  have h₃ := h₂.and hn₂ (hExponent.2 n Cl hn hCl)
    (((property_mono _).and (property_mono _)).and (property_mono _)) (property_mono _)
  have h₄ := h₃.and hn₂ (hCut n Cl hn hCl)
    ((((property_mono _).and (property_mono _)).and (property_mono _)).and
      (property_mono _)) (property_mono _)
  obtain ⟨power, L₀, P₀, h⟩ := h₄
  refine ⟨power, L₀, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, fun H hH k hk X₀ hData₀ => ?_⟩
  intro 𝕜 _ G G' _ _ X r δ κ hData hReg _ _ vol V m Γ _hΓ hmarks σ q
  obtain ⟨⟨⟨⟨hSupport, hVolume⟩, hKin⟩, hSmooth⟩, hCut⟩ :=
    h H hH k hk X₀ hData₀ 𝕜 G G' X r δ κ hData hReg
  have hg : X.g.IsLawful := by
    rw [← hData] at hData₀
    obtain ⟨_, _, _, _, hker, _⟩ := hData₀.kernels
    exact hker.grid.lawful
  let s : StepState n G G' := ⟨univ, m, V, q⟩
  let A := X.choice univ m σ
  let act := Γ.biUnion Prod.snd
  have ht : X.IsTested s univ := fun f _ => hmarks f
  have hA : ∀ Y k, A Y = some k → k ∈ X.g.block := choice_mem X m σ
  have hc := hCut s act A rfl ht hA
  rw [show (fun Y => if X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) then A Y else none)
      = A from choice_restrict X m σ] at hc
  change X.freeVolume univ m * X.freeNoiseIntegrand s (X.fixedPatternTest vol V m Γ A) =
    X.productPrefactor vol V *
      ((X.marked s act A : 𝕜) * ((∏ α ∈ Γ, X.factor s (.old α.1 α.2)) * X.opened s))
  rw [mul_comm (∏ α ∈ Γ, X.factor s (.old α.1 α.2)) (X.opened s),
    ← mul_assoc (X.marked s act A : 𝕜) (X.opened s)]
  by_cases hz : X.allTests s act A = 0
  · have hp : X.patternIntegrand vol V m Γ A q = 0 := by
      simp only [StepOn.patternIntegrand,
        show X.allTests ⟨univ, m, V, q⟩ (Γ.biUnion Prod.snd) A = 0 from hz,
        zero_mul, RCLike.ofReal_zero]
    have hm : (X.marked s act A : 𝕜) * X.opened s = 0 := by
      rw [hc, hz]
      simp
    simp [StepOn.freeNoiseIntegrand, StepOn.fixedPatternTest, show s.q = q from rfl, hp, hm]
  · obtain ⟨hcap, _⟩ := hSupport s act A rfl ht hA hz
    have hActive : X.IsActive s act A := ⟨rfl, ht, hA, hz, fun x hx => (hcap x hx).2.1⟩
    have hkin := hKin s act A hActive
    have hsmooth := hSmooth s act A hActive
    have hfirst : ∏ x ∈ X.free s.B s.m, X.cutA (X.turnSq s.V s.q x) = 1 :=
      prod_eq_one fun x hx => (hcap x hx).2.2
    rw [hfirst, mul_one] at hc
    simp_rw [old_factor X s (fun x hx => (hcap x hx).2.1)]
    let kin := -X.b * X.T.energy X.S X.lvl X.u q - X.T.polySum X.sym X.poly X.b X.u q -
      X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2
    let out := -X.b * X.T'.energy X.S (X.lvl + 1) X.u' V
    let assigned := -X.b * X.assigned s A
    let aff := -(X.b / 2) * ∑ h ∈ X.rows s.B s.m, ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2
    let res := -(X.b / 2) * ∑ h ∈ X.rows s.B s.m, ‖X.resid s h‖ ^ 2
    let logj := ∑ x ∈ X.free s.B s.m, X.beyond s.m 14 (X.T.sitePlace x)
      (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x)))
    let jac := ∏ x ∈ X.free s.B s.m, (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹
    let nearJac := ∏ x ∈ X.free s.B s.m, (X.within s.m 14 (X.T.sitePlace x)
      ((inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹ - 1) + 1)
    let fv := gaussVol n X.b ^ (X.free univ m).card *
      Real.exp (∑ x ∈ X.free univ m, X.nu univ m x)
    let rv := gaussVol n X.b ^ Fintype.card G *
      Real.exp (∑ x : G, X.nuFree n (X.T.lift x))
    let base := -∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
      ∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x))
    let fixedVol := (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card * Real.exp base
    let norm := (outNorm n X.b)⁻¹ ^ Fintype.card G'
    let sm := ∑ o, ∑ P, ∑ E, if X.T.Short X.u E q then X.F o P E q else 0
    let loc := X.total s {.loc, .tail, .poly 0, .poly 1}
    let previous := X.total s {.smooth}
    let mat := X.total s {.mat 0, .mat 1, .mat 2, .res}
    let total := X.total s univ
    let old := ∏ α ∈ Γ, X.K α.1 α.2 q
    have hk' : (kin : 𝕜) = ((out + assigned + aff - res + logj : ℝ) : 𝕜) + loc := by
      change (kin : 𝕜) = _ at hkin
      rw [hkin]
      congr 2
      dsimp only [out, assigned, aff, res, logj, s]
      rw [sum_sub_distrib]
      ring
    have hj : Real.exp logj * jac = nearJac := jacobian_cancel X s (fun x hx => (hcap x hx).1)
    have hv : NormedSpace.exp (X.volOut n vol * Fintype.card G') =
        NormedSpace.exp (vol * Fintype.card G) * ((rv * norm : ℝ) : 𝕜) := hVolume vol
    have ha : gaussVol n X.b ≠ 0 := by
      intro hzero
      have he := hv
      have hcard : Fintype.card G ≠ 0 := Fintype.card_ne_zero
      simp [rv, hzero, zero_pow hcard] at he
      exact (NormedSpace.isUnit_exp _).ne_zero he
    have hf : fv = rv * fixedVol := volume_cancel X hg hReg.coarse m ha
    have hm : (X.marked s act A : 𝕜) * X.opened s =
        ((X.allTests s act A * fixedVol * Real.exp assigned * nearJac : ℝ) : 𝕜) *
          NormedSpace.exp total := by
      rw [hc, ← RCLike.ofReal_mul]
      congr 2
      dsimp only [fixedVol, base, assigned, nearJac]
      rw [show -X.b * X.assigned s A - (∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x)) +
          (∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) =
          (-X.b * X.assigned s A) + (- (∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x)) +
          ∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) by ring,
        Real.exp_add]
      ring
    rw [hm]
    unfold StepOn.freeNoiseIntegrand StepOn.fixedPatternTest StepOn.patternIntegrand
      StepOn.freeVolume StepOn.freeAffineFactor StepOn.productPrefactor
    simp only [← RCLike.ofReal_pow]
    change (fv : 𝕜) *
        (((X.allTests s act A * Real.exp kin : ℝ) : 𝕜) *
          NormedSpace.exp (vol * Fintype.card G - sm) * old * (norm : 𝕜) *
          (Real.exp aff : 𝕜)⁻¹ * ((Real.exp res * jac : ℝ) : 𝕜) * NormedSpace.exp mat) =
      ((Real.exp out : 𝕜) * NormedSpace.exp (X.volOut n vol * Fintype.card G')) *
        (((X.allTests s act A * fixedVol * Real.exp assigned * nearJac : ℝ) : 𝕜) *
          NormedSpace.exp total * old)
    exact scalar_cancel kin out assigned aff res logj _ jac nearJac fv rv fixedVol norm
      _ _ sm loc previous mat total old hk' hsmooth (total_split X s) hj hv hf

end SigmaModel

