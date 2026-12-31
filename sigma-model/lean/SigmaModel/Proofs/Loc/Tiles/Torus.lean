module

public import SigmaModel.Proofs.Loc.Reflection.Bare
public import SigmaModel.Proofs.Loc.Reflection.Product
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Model.Literal.PartitionPositive

/-! Torus symmetries and normalization for `LocTileMoment` (L3220–L3239).
The translation reindexing follows sigma-model's
`SigmaModel/Proofs/Excess/Replacement/CountOneSide.lean`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocTileProof

variable {n t w W : ℕ}

theorem measurable_tileView (o : Site t w) (s r : Bool) :
    Measurable (locTileView (n := n) W o s r) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_mirrorTile {a b : ℕ} (o : Site t w) (z : Site (2 * a) (2 * b)) :
    Measurable (locMirrorTile (n := n) W o z) :=
  measurable_tileView _ _ _

variable [NeZero t] [NeZero w]

theorem measurable_weight (β : ℝ) :
    Measurable (fun q : Config (Site t w) n => ENNReal.ofReal (Real.exp (-torusEnergy β q))) :=
  ((continuous_energyOn β (Finset.univ : Finset (Site t w))).neg.rexp).measurable.ennreal_ofReal

private theorem preserve_weight (β : ℝ)
    {R : Config (Site t w) n → Config (Site t w) n}
    (hR : MeasurePreserving R (productUnif (Site t w) n) (productUnif (Site t w) n))
    (hE : ∀ q, torusEnergy β (R q) = torusEnergy β q) :
    MeasurePreserving R (torusLaw β t w n) (torusLaw β t w n) := by
  let D (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hm := LocReflectionProof.map_density hR (measurable_weight β)
    (fun q => by change D (R q) = D q; simp [D, hE])
  refine ⟨hR.measurable, ?_⟩
  change (normalize ((productUnif (Site t w) n).withDensity D)).map R = _
  unfold normalize
  rw [Measure.map_smul, hm]
  · rfl
  · exact hR.measurable.aemeasurable

theorem preserve_reflection (hn : 0 < n) (β : ℝ) (o : Site t w) (d : Fin 2) :
    MeasurePreserving (fun q : Config (Site t w) n => q ∘ locBondReflection o d)
      (torusLaw β t w n) (torusLaw β t w n) := by
  have hi : Function.Involutive (locBondReflection o d) := by
    fin_cases d <;> intro x <;> ext <;> simp [locBondReflection]
  exact preserve_weight β (LocReflectionProof.product_reflect hn hi)
    (LocReflectionProof.energy_reflect β o d)

theorem preserve_translation (hn : 0 < n) (β : ℝ) (c : Site t w) :
    MeasurePreserving (fun q : Config (Site t w) n => fun x => q (c + x))
      (torusLaw β t w n) (torusLaw β t w n) := by
  let _ := isProbabilityMeasure_sphUnif hn
  let e : Equiv.Perm (Site t w) := Equiv.addLeft c
  apply preserve_weight β
  · let E := MeasurableEquiv.piCongrLeft (fun _ : Site t w => Sph n) e.symm
    have hh (q : Config (Site t w) n) (x : Site t w) : E q x = q (c + x) := by
      change Equiv.piCongrLeft (fun _ : Site t w => Sph n) e.symm q x = q (e x)
      simpa only [Equiv.symm_apply_apply] using
        Equiv.piCongrLeft_apply_apply (fun _ : Site t w => Sph n) e.symm q (e x)
    rw [show (fun (q : Config (Site t w) n) x => q (c + x)) = E from
      funext fun q => funext fun x => (hh q x).symm]
    exact measurePreserving_piCongrLeft (fun _ : Site t w => sphUnif n) e.symm
  · intro q
    simp only [torusEnergy, energyOn, bondsMeeting_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← Equiv.sum_comp e (fun x => bondEnergy β q x i)]
    simp only [bondEnergy, e, Equiv.coe_addLeft, add_assoc]

/-- The unnormalized integral against the bare spin law. -/
@[expose] noncomputable def torusNumerator (β : ℝ)
    (f : Config (Site t w) n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (Real.exp (-torusEnergy β q)) * f q ∂productUnif (Site t w) n

private theorem weight_mass (hn : 3 ≤ n) (β : ℝ) :
    (∫⁻ q : Config (Site t w) n, ENNReal.ofReal (Real.exp (-torusEnergy β q))
      ∂productUnif (Site t w) n) = ENNReal.ofReal (partitionFn β t w n) :=
  (ofReal_integral_eq_lintegral_ofReal (PartitionPositive.proof n (by omega) β t w).1
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

theorem lintegral_torusLaw (hn : 3 ≤ n) (β : ℝ)
    {f : Config (Site t w) n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂torusLaw β t w n) =
      (ENNReal.ofReal (partitionFn β t w n))⁻¹ * torusNumerator β f := by
  rw [torusLaw, normalize, lintegral_smul_measure, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, weight_mass hn,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weight β) hf]
  rfl

theorem integral_torusLaw (hn : 3 ≤ n) (β : ℝ)
    {f : Config (Site t w) n → ℝ} (hf : Measurable f) (hf₀ : ∀ q, 0 ≤ f q) :
    (∫ q, f q ∂torusLaw β t w n) =
      (torusNumerator β (fun q => ENNReal.ofReal (f q))).toReal / partitionFn β t w n := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable,
    lintegral_torusLaw hn β hf.ennreal_ofReal, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (PartitionPositive.proof n (by omega) β t w).2.le, div_eq_inv_mul]


private theorem cast_rev {m : ℕ} (i : Fin W) :
    ((W - 1 - i.val : ℕ) : ZMod m) = (W : ZMod m) - 1 - i.val := by
  have hi := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]

theorem lintegral_tileView (hn : 0 < n) (β : ℝ) (o : Site t w) (s r : Bool)
    (g : Config (Fin W × Fin W) n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ q, g (locTileView W o s r q) ∂torusLaw β t w n) =
      ∫⁻ q, g (locTileView W 0 false false q) ∂torusLaw β t w n := by
  let μ := torusLaw β t w n
  let c : Site t w := o + ((if s then (W : ZMod t) else 0), (if r then (W : ZMod w) else 0))
  let T (q : Config (Site t w) n) := fun x => q (c + x)
  let A (q : Config (Site t w) n) := if s then q ∘ locBondReflection 0 0 else q
  let B (q : Config (Site t w) n) := if r then q ∘ locBondReflection 0 1 else q
  have hA : MeasurePreserving A μ μ := by
    cases s <;> simp only [A, Bool.false_eq_true, ↓reduceIte]
    · exact MeasurePreserving.id μ
    · exact preserve_reflection hn β 0 0
  have hB : MeasurePreserving B μ μ := by
    cases r <;> simp only [B, Bool.false_eq_true, ↓reduceIte]
    · exact MeasurePreserving.id μ
    · exact preserve_reflection hn β 0 1
  have hT : MeasurePreserving T μ μ := preserve_translation hn β c
  have hview (q : Config (Site t w) n) :
      locTileView W o s r q = locTileView W 0 false false (B (A (T q))) := by
    funext i
    cases s <;> cases r <;> apply congrArg q <;> apply Prod.ext <;>
      simp [c, locBondReflection, cast_rev] <;> ring
  simp only [hview]
  exact ((hB.comp hA).comp hT).lintegral_comp (hg.comp (measurable_tileView 0 false false))

/-- Reflect a local test within its own square. -/
@[expose] def tileFlip (s r : Bool) (q : Config (Fin W × Fin W) n) : Config (Fin W × Fin W) n :=
  fun i => q (if s then i.1.rev else i.1, if r then i.2.rev else i.2)

theorem measurable_tileFlip (s r : Bool) : Measurable (@tileFlip n W s r) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [NeZero t] [NeZero w] in
theorem tileFlip_view (o : Site t w) (s r : Bool) (q : Config (Site t w) n) :
    tileFlip s r (locTileView W o false false q) = locTileView W o s r q := by
  funext i
  have h₁ : W - (i.1.val + 1) = W - 1 - i.1.val := by omega
  have h₂ : W - (i.2.val + 1) = W - 1 - i.2.val := by omega
  cases s <;> cases r <;> simp [tileFlip, locTileView, Fin.val_rev, h₁, h₂]

theorem tileFlip_involutive (s r : Bool) : Function.Involutive (@tileFlip n W s r) := by
  intro q
  funext i
  cases s <;> cases r <;> simp [tileFlip]

end SigmaModel.LocTileProof
