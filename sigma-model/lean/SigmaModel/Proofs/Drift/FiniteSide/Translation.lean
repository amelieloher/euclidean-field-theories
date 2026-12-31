module

public import SigmaModel.Defs.Observations

/-!
# Translation invariance of the level density in `DriftFiniteSide`

The origin in L334–L337 can be averaged over the torus when applying
the pairwise Hessian identity of L2304–L2308.
-/

public section

namespace SigmaModel.DriftFiniteSide

open MeasureTheory

private def fineShift (L w : ℕ) (c : Site w w) : Site (L * w) (L * w) :=
  (((L * c.1.val : ℕ) : ZMod (L * w)), ((L * c.2.val : ℕ) : ZMod (L * w)))

private theorem blockSite_add {L w : ℕ} [NeZero w] (c x : Site w w)
    (k : Fin L × Fin L) : blockSite (c + x) k = fineShift L w c + blockSite x k := by
  have h (y z : ZMod w) (d : ℕ) :
      ((L * (y + z).val + d : ℕ) : ZMod (L * w)) =
        ((L * y.val : ℕ) : ZMod (L * w)) + ((L * z.val + d : ℕ) : ZMod (L * w)) := by
    rw [ZMod.val_add, ← Nat.mul_mod_mul_left, Nat.cast_add, ZMod.natCast_mod, Nat.mul_add]
    push_cast
    ring
  exact Prod.ext (h c.1 x.1 k.1.val) (h c.2 x.2 k.2.val)

theorem obsStep_translate {n L w : ℕ} [NeZero L] [NeZero w]
    (hn : 0 < n) (φ : ℝ → ℝ) (b : ℝ)
    (f : Config (Site (L * w) (L * w)) n → ℝ)
    (hf : ∀ a q, f (q ∘ Equiv.addLeft a) = f q)
    (c : Site w w) (q : Config (Site w w) n) :
    obsStep φ L w b f (q ∘ Equiv.addLeft c) = obsStep φ L w b f q := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let d : Equiv.Perm (Site (L * w) (L * w)) := Equiv.addLeft (fineShift L w c)
  let D := MeasurableEquiv.piCongrLeft (fun _ : Site (L * w) (L * w) => Sph n) d.symm
  have hD : MeasurePreserving D (productUnif (Site (L * w) (L * w)) n)
      (productUnif (Site (L * w) (L * w)) n) :=
    measurePreserving_piCongrLeft (fun _ : Site (L * w) (L * w) => sphUnif n) d.symm
  have hDq (r : Config (Site (L * w) (L * w)) n) :
      D r = r ∘ d := by
    funext x
    change Equiv.piCongrLeft (fun _ : Site (L * w) (L * w) => Sph n) d.symm r x = r (d x)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Site (L * w) (L * w) => Sph n) d.symm r (d x)
  let H (r : Config (Site (L * w) (L * w)) n) :=
    f r * ∏ Y, blockDensity φ b (fun k => r (blockSite Y k)) (q (c + Y))
  change (∫ r, H r ∂productUnif (Site (L * w) (L * w)) n) = _
  rw [← hD.integral_comp D.measurableEmbedding H]
  unfold obsStep
  congr 1
  funext r
  simp only [H, Function.comp_apply, hDq, d, Equiv.coe_addLeft, ← blockSite_add]
  change f (r ∘ Equiv.addLeft (fineShift L w c)) * _ = _
  rw [hf]
  exact congrArg (fun z : ℝ => f r * z) (Equiv.prod_comp (Equiv.addLeft c)
    (fun x : Site w w => blockDensity φ b (fun k => r (blockSite x k)) (q x)))

theorem obsIter_preserves_translation {n L : ℕ} [NeZero L]
    (hn : 0 < n) (φ : ℝ → ℝ) (j : ℕ) :
    ∀ (w : ℕ) [NeZero w] (b : ℕ → ℝ)
      (f : Config (Site (obsSide L w j) (obsSide L w j)) n → ℝ),
      (∀ a q, f (q ∘ Equiv.addLeft a) = f q) →
      ∀ a q, obsIter φ L w j b f (q ∘ Equiv.addLeft a) = obsIter φ L w j b f q := by
  induction j with
  | zero => intro w _ b f hf a q; exact hf a q
  | succ j ih =>
    intro w _ b f hf a q
    simp only [obsIter]
    exact ih w (fun i => b (i + 1)) (obsStep φ L (obsSide L w j) (b 0) f)
      (obsStep_translate hn φ _ f hf) a q

private theorem microscopic_translation {n w : ℕ} [NeZero w] (β : ℝ)
    (c : Site w w) (q : Config (Site w w) n) :
    torusEnergy β (q ∘ Equiv.addLeft c) = torusEnergy β q := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (show (∑ x, bondEnergy β (q ∘ Equiv.addLeft c) x i) =
    ∑ x, bondEnergy β q ((Equiv.addLeft c) x) i by
      simp only [bondEnergy, Function.comp_apply, Equiv.coe_addLeft, add_assoc]).trans
    (Equiv.sum_comp (Equiv.addLeft c) (fun x => bondEnergy β q x i))

theorem levelPotential_translate {n L w : ℕ} [NeZero L] [NeZero w]
    (hn : 0 < n) (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ)
    (a : Site w w) (q : Config (Site w w) n) :
    levelPotential φ L w β j b (q ∘ Equiv.addLeft a) = levelPotential φ L w β j b q := by
  unfold levelPotential
  rw [obsIter_preserves_translation hn φ j w b _ (fun c r => by rw [microscopic_translation β c])]

end SigmaModel.DriftFiniteSide
