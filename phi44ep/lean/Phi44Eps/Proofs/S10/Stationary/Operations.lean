module

public import Phi44Eps.Proofs.S10.Stationary.Laws
public import Phi44Eps.Statements.S10.LatticeOperations
import Phi44Eps.Proofs.S10.LatticeOperations.Contact
import Phi44Eps.Proofs.S10.LatticeOperations.Join
import Phi44Eps.Proofs.S10.LatticeOperations.Jump
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Series.Kernel

/-!
# The operations of the flow against functions of polynomial growth

Paper `paper/phi44eps.tex`, lines 1801–1815. For nonnegative weights the jumps, the joins and the contacts are images of positive measures (`LatticeOperations.Stmt` in the encoding of signed measures). So the sums of
their weights against a function `F` of configurations modulo translations are integrals against products of `μ_{n,R}`, `P_R` and `K_R`, whenever these converge absolutely.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedStationary

open LatticeOps

/-- The configuration `x/R`. -/
@[expose] noncomputable def unitPoints {m : ℕ} (R : ℝ) (x : Fin m → Site) : Fin m → Space := fun i => scaledSite R (x i)

/-- The positive measure `∑ₓ w(x) δ_{[x/R]}`. -/
@[expose] noncomputable def shapeLaw {m : ℕ} (R : ℝ) (w : (Fin m → Site) → ℝ) : Measure (Fin m → Space) :=
  law (fun x : PinnedFamily Site m => w x.1) fun x => unitPoints R x.1

/-- The positive measure `∑ₓ q(x) δ_{x/R}`. -/
@[expose] noncomputable def pointLaw (R : ℝ) (q : Site → ℝ) : Measure Space := law q (scaledSite R)

variable {m : ℕ} {R : ℝ}

private theorem edge_eq (i : Fin m) (v : Space) : edgeShift {i} v = Pi.single i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [edgeShift]
  · simp [edgeShift, hj]

private theorem pin_test {F : (Fin (m + 1) → Space) → ℝ} (hF : ∀ (z : Fin (m + 1) → Space) (c : Space), F (fun i => z i + c) = F z) (z : Fin (m + 1) → Space) : F (pinConfig z) = F z := by
  have h : pinConfig z = fun i => z i + -z 0 := by
    funext i
    simp only [pinConfig, sub_eq_add_neg]
  rw [h]
  exact hF z (-z 0)

/-- A sum against a function of configurations, from the identity of measures. -/
private theorem hasSum_of_law {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} {φ : Y → Fin (m + 1) → Space} (hφ : Measurable φ) {w : (Fin (m + 1) → Site) → ℝ} (h0 : ∀ x, 0 ≤ w x)
    (h : shapeLaw R w = ρ.map fun y => pinConfig (φ y)) {F : (Fin (m + 1) → Space) → ℝ} (hF : Continuous F) (hinv : ∀ (z : Fin (m + 1) → Space) (c : Space), F (fun i => z i + c) = F z)
    (hi : Integrable (fun y => F (φ y)) ρ) : HasSum (fun x : PinnedFamily Site (m + 1) => w x.1 * F (unitPoints R x.1)) (∫ y, F (φ y) ∂ρ) := by
  have hm : AEMeasurable (fun y => pinConfig (φ y)) ρ := (measurable_pinConfig.comp hφ).aemeasurable
  have h1 : Integrable F (shapeLaw R w) := by
    rw [h, integrable_map_measure hF.aestronglyMeasurable hm]
    exact hi.congr (Filter.Eventually.of_forall fun y => (pin_test hinv _).symm)
  have h2 := integral_law (fun x : PinnedFamily Site (m + 1) => h0 x.1) h1
  have h3 : ∫ z, F z ∂shapeLaw R w = ∫ y, F (φ y) ∂ρ := by
    rw [h, integral_map hm hF.aestronglyMeasurable]
    simp only [pin_test hinv]
  rw [← h3]
  exact h2

/-! ### Jumps -/

private theorem measurable_jump (i : Fin m) : Measurable fun p : (Fin m → Space) × Space => p.1 + Pi.single i p.2 :=
  measurable_fst.add ((measurable_pi_iff.2 fun j => by
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp [hj]))

/-- A jump of the point `i` with the law of weights `q`. -/
theorem jump_hasSum (hm : 0 < m) {w : (Fin m → Site) → ℝ} {q : Site → ℝ} (hw : IsShapeWeight w) (hw0 : ∀ x, 0 ≤ w x) (hq : Summable q) (hq0 : ∀ x, 0 ≤ q x) (i : Fin m)
    {F : (Fin m → Space) → ℝ} (hF : Continuous F) (hinv : ∀ (z : Fin m → Space) (c : Space), F (fun i => z i + c) = F z)
    (hi : Integrable (fun p : (Fin m → Space) × Space => F (p.1 + Pi.single i p.2)) ((shapeLaw R w).prod (pointLaw R q))) :
    HasSum (fun x : PinnedFamily Site m => jumpShape q i w x.1 * F (unitPoints R x.1)) (∫ p, F (p.1 + Pi.single i p.2) ∂(shapeLaw R w).prod (pointLaw R q)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨hs, h⟩ := jump_operation R w q i hw hq.abs
  have h0 (x) : 0 ≤ jumpShape q i w x := tsum_nonneg fun _ => mul_nonneg (hq0 _) (hw0 _)
  have hp := summable_mul_abs hw.2 hq.abs
  refine hasSum_of_law (measurable_jump i) h0 ?_ hF hinv hi
  have e1 : (shapeLaw R w).prod (pointLaw R q) = law (fun k : PinnedFamily Site (m + 1) × Site => w k.1.1 * q k.2) fun k => (unitPoints R k.1.1, scaledSite R k.2) :=
    law_prod (fun x : PinnedFamily Site (m + 1) => hw0 x.1) hw.2 hq.abs _ _
  rw [e1]
  refine Eq.trans ?_ (law_map _ _ (measurable_pinConfig.comp (measurable_jump i))).symm
  refine law_ext (fun x => h0 _) (fun k => mul_nonneg (hw0 _) (hq0 _)) hs.2 hp ?_
  refine h.trans ?_
  change (signedConv (atoms (fun x : PinnedFamily Site (m + 1) => w x.1) fun x => unitPoints R x.1) ((atoms q (scaledSite R)).map _)).map _ = _
  rw [atoms_map hq.abs _ (measurable_edgeShift _), atoms_conv hw.2 hq.abs, atoms_map hp _ measurable_pinConfig]
  simp only [edge_eq]
  rfl

/-! ### Joins -/

/-- The join of two measures with the heat kernel of the lattice. -/
theorem join_hasSum (hm : 0 < m) {l l' : ℕ} (B : Finset (Fin m)) (h : #B + 1 = l) (h' : #Bᶜ + 1 = l') {w : (Fin l → Site) → ℝ} {w' : (Fin l' → Site) → ℝ} (hw : IsShapeWeight w)
    (hw' : IsShapeWeight w') (hw0 : ∀ x, 0 ≤ w x) (hw0' : ∀ x, 0 ≤ w' x) {F : (Fin m → Space) → ℝ} (hF : Continuous F)
    (hinv : ∀ (z : Fin m → Space) (c : Space), F (fun i => z i + c) = F z) (hi : Integrable F (measureJoin (latticeHeatLaw R) B (shapeLaw R w) (shapeLaw R w'))) :
    HasSum (fun x : PinnedFamily Site m => joinShape R B (fun x => w (listSubset B h x)) (fun x => w' (listSubset Bᶜ h' x)) x.1 * F (unitPoints R x.1))
      (∫ z, F z ∂measureJoin (latticeHeatLaw R) B (shapeLaw R w) (shapeLaw R w')) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨hs, hj⟩ := join_operation R B h h' w w' hw hw'
  have hK := FlowSeries.smoothingKernel_nonneg R
  have hKs := summable_smoothingKernel R
  have h0 (x) : 0 ≤ joinShape R B (fun x => w (listSubset B h x)) (fun x => w' (listSubset Bᶜ h' x)) x := tsum_nonneg fun _ => mul_nonneg (hK _) (mul_nonneg (hw0 _) (hw0' _))
  have hp := summable_mul_abs hw.2 hw'.2
  refine hasSum_of_law (φ := id) measurable_id h0 ?_ hF hinv hi
  have e1 : measureJoin (latticeHeatLaw R) B (shapeLaw R w) (shapeLaw R w') =
      law (fun k : (PinnedFamily Site l × PinnedFamily Site l') × Site => w k.1.1.1 * w' k.1.2.1 * smoothingKernel R k.2)
        fun k => joinPoints B (unitPoints R k.1.1.1) (unitPoints R k.1.2.1) (scaledSite R k.2) := by
    change (((shapeLaw R w).prod (shapeLaw R w')).prod (law (smoothingKernel R) (scaledSite R))).map _ = _
    rw [shapeLaw, shapeLaw, law_prod (fun x => hw0 _) hw.2 hw'.2, law_prod (fun k => mul_nonneg (hw0 _) (hw0' _)) hp hKs, law_map _ _ (measurable_joinPoints B)]
  simp only [id]
  rw [e1, law_map _ _ measurable_pinConfig,
    ← law_equiv _ _ (Equiv.prodComm Site (PinnedFamily Site l × PinnedFamily Site l')), shapeLaw]
  have hq := summable_mul_abs hKs hp
  refine law_ext (fun x => h0 _) (fun k => mul_nonneg (mul_nonneg (hw0 _) (hw0' _)) (hK _)) hs.2 (hq.congr fun k => by rw [mul_comm]; rfl) ?_
  refine hj.trans ?_
  change (signedJoin (latticeHeatLaw R) B (atoms (fun x : PinnedFamily Site l => w x.1) fun x => unitPoints R x.1) (atoms (fun x : PinnedFamily Site l' => w' x.1) fun x => unitPoints R x.1)).map _ = _
  rw [atoms_join R B hw.2 hw'.2, atoms_map hq _ measurable_pinConfig]
  congr 1
  funext k
  exact mul_comm _ _

/-! ### Contacts -/

/-- The contact of a measure with the heat kernel of the lattice. The density `k_R` is replaced by `k`, with a uniform error `δ`. -/
theorem contact_hasSum (hR : 0 < R) (hm : 0 < m) {w : (Fin (m + 2) → Site) → ℝ} (hw : IsShapeWeight w) (hw0 : ∀ x, 0 ≤ w x) {δ : ℝ}
    (hδ : ∀ x : Site, |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ δ) {F : (Fin m → Space) → ℝ} (hF : Continuous F)
    (hi : Integrable (fun z : Fin (m + 2) → Space => F fun i => z (Fin.castAdd 2 i)) (shapeLaw R w))
    (hk : Integrable (fun z : Fin (m + 2) → Space => spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * F fun i => z (Fin.castAdd 2 i)) (shapeLaw R w)) :
    ∃ T : ℝ, HasSum (fun x : PinnedFamily Site m =>
        contactShape R (fun x : Option (Option (Fin m)) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) x.1 * F (unitPoints R x.1)) T ∧
      |T - ∫ z, spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * F (fun i => z (Fin.castAdd 2 i)) ∂shapeLaw R w| ≤ δ * ∫ z, |F fun i => z (Fin.castAdd 2 i)| ∂shapeLaw R w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨hs, hc⟩ := contact_operation hR w hw
  obtain ⟨ht, he⟩ := trace_latticeMeasure (l := m + 1) hR hw.2
  have hK := FlowSeries.smoothingKernel_nonneg R
  have h3 : 0 ≤ R ^ 3 := by positivity
  have h0 (x) : 0 ≤ contactShape R (fun x : Option (Option (Fin (m + 1))) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) x :=
    tsum_nonneg fun _ => mul_nonneg (mul_nonneg h3 (hK _)) (hw0 _)
  have hv0 (y : PinnedFamily Site (m + 1 + 2)) : 0 ≤ w y.1 * (R ^ 3 * smoothingKernel R (y.1 (Fin.natAdd (m + 1) 0) - y.1 (Fin.natAdd (m + 1) 1))) :=
    mul_nonneg (hw0 _) (mul_nonneg h3 (hK _))
  have hlaw := law_ext (fun x : PinnedFamily Site (m + 1) => h0 x.1) hv0 hs.2 ht (hc.trans he)
  -- the sum over the configurations with two more points
  have s1 := integral_law (fun x : PinnedFamily Site (m + 1 + 2) => hw0 x.1) hi
  have s2 := integral_law (fun x : PinnedFamily Site (m + 1 + 2) => hw0 x.1) hk
  have s3 := integral_law (fun x : PinnedFamily Site (m + 1 + 2) => hw0 x.1) hi.abs
  let G (y : PinnedFamily Site (m + 1 + 2)) : ℝ := F fun i => scaledSite R (y.1 (Fin.castAdd 2 i))
  let d (y : PinnedFamily Site (m + 1 + 2)) : ℝ := R ^ 3 * smoothingKernel R (y.1 (Fin.natAdd (m + 1) 0) - y.1 (Fin.natAdd (m + 1) 1)) -
    spaceHeatKernel 1 (scaledSite R (y.1 (Fin.natAdd (m + 1) 0)) - scaledSite R (y.1 (Fin.natAdd (m + 1) 1)))
  have hd (y) : |d y| ≤ δ := by
    dsimp only [d]
    rw [← scaledSite_sub]
    exact hδ _
  have hb (y : PinnedFamily Site (m + 1 + 2)) : ‖w y.1 * (d y * G y)‖ ≤ δ * (w y.1 * |G y|) := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hw0 _), mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd y) (abs_nonneg _)) (hw0 _)
  have hbs : HasSum (fun y : PinnedFamily Site (m + 1 + 2) => δ * (w y.1 * |G y|)) (δ * ∫ z, |F fun i => z (Fin.castAdd 2 i)| ∂shapeLaw R w) := s3.mul_left δ
  have s4 : Summable fun y : PinnedFamily Site (m + 1 + 2) => w y.1 * (d y * G y) := .of_norm_bounded hbs.summable hb
  have s5 := s4.hasSum.add s2
  have e5 (y : PinnedFamily Site (m + 1 + 2)) : w y.1 * (d y * G y) + w y.1 * (spaceHeatKernel 1 (unitPoints R y.1 (Fin.natAdd (m + 1) 0) - unitPoints R y.1 (Fin.natAdd (m + 1) 1)) *
      F fun i => unitPoints R y.1 (Fin.castAdd 2 i)) = w y.1 * (R ^ 3 * smoothingKernel R (y.1 (Fin.natAdd (m + 1) 0) - y.1 (Fin.natAdd (m + 1) 1))) * G y := by
    simp only [d, G, unitPoints]
    ring
  replace s5 := s5.congr_fun fun y => (e5 y).symm
  have hint := integrable_law hv0 (fun (y : PinnedFamily Site (m + 1 + 2)) j => scaledSite R (y.1 (Fin.castAdd 2 j))) hF.measurable s5.summable.abs
  have s6 := integral_law hv0 hint
  rw [← hlaw] at hint
  have s7 := integral_law (fun x : PinnedFamily Site (m + 1) => h0 x.1) hint
  rw [hlaw, s6.unique s5] at s7
  refine ⟨_, s7, ?_⟩
  exact (le_of_eq (congrArg abs (add_sub_cancel_right _ _))).trans (tsum_of_norm_bounded hbs hb)

/-! ### The law of a sum of two displacements -/

theorem pointLaw_conv {p q : Site → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hps : Summable p) (hqs : Summable q) :
    pointLaw R (siteConv p q) = (pointLaw R p).conv (pointLaw R q) := by
  have e1 : (pointLaw R p).conv (pointLaw R q) = law (fun k : Site × Site => p k.1 * q k.2) fun k => scaledSite R k.1 + scaledSite R k.2 := by
    rw [Measure.conv, pointLaw, pointLaw, law_prod hp hps.abs hqs.abs, law_map _ _ measurable_add]
  rw [e1]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [pointLaw, lintegral_law _ _ hf, lintegral_law _ _ hf, ENNReal.tsum_prod']
  have h1 (x : Site) : ENNReal.ofReal (siteConv p q x) = ∑' y, ENNReal.ofReal (p y) * ENNReal.ofReal (q (x - y)) := by
    have hs : Summable fun y => p y * q (x - y) :=
      (hps.mul_right (∑' z, q z)).of_nonneg_of_le (fun y => mul_nonneg (hp _) (hq _)) fun y => mul_le_mul_of_nonneg_left (hqs.le_tsum _ fun z _ => hq z) (hp y)
    rw [siteConv, ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hp _) (hq _)) hs]
    exact tsum_congr fun y => ENNReal.ofReal_mul (hp y)
  simp only [h1]
  refine (Present.tsum_conv (fun y => ENNReal.ofReal (p y)) (fun y => ENNReal.ofReal (q y)) fun x => f (scaledSite R x)).trans (tsum_congr fun y => tsum_congr fun z => ?_)
  rw [ENNReal.ofReal_mul (hp y), scaledSite_add]

end Phi44Eps.Proofs.FixedStationary
