module

public import SigmaModel.Proofs.Excess.Replacement.CountReplace
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Excess.HilbertSchmidt.CountHS

/-! `CountOneSide`, L7295–L7305. Recenter each torus so the test square is read
from the initial strip, then project the common ground-state replacement onto it. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

private theorem torusEnergy_translate {t w n : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (c : Site t w) (q : Config (Site t w) n) :
    torusEnergy β (q ∘ Equiv.addLeft c) = torusEnergy β q := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft c) (fun x => bondEnergy β q x i)]
  simp only [bondEnergy, Function.comp_apply, Equiv.coe_addLeft, add_assoc]

private theorem torusLaw_translate {t w n : ℕ} [NeZero t] [NeZero w] (hn : 0 < n)
    (β : ℝ) (c : Site t w) :
    MeasurePreserving (fun q : Config (Site t w) n => q ∘ Equiv.addLeft c)
      (torusLaw β t w n) (torusLaw β t w n) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let e : Equiv.Perm (Site t w) := Equiv.addLeft c
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site t w => Sph n) e.symm
  let T (q : Config (Site t w) n) := q ∘ e
  let d (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hE : (E : Config (Site t w) n → Config (Site t w) n) = T := by
    funext q x
    change Equiv.piCongrLeft (fun _ : Site t w => Sph n) e.symm q x = q (e x)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Site t w => Sph n) e.symm q (e x)
  have hT : MeasurePreserving T (productUnif (Site t w) n) (productUnif (Site t w) n) := by
    rw [← hE]
    exact measurePreserving_piCongrLeft (fun _ : Site t w => sphUnif n) e.symm
  have hd : Measurable d :=
    (continuous_energyOn β (Finset.univ : Finset (Site t w))).neg.rexp.measurable.ennreal_ofReal
  have hcomp : d ∘ T = d := funext fun q => by
    simp only [Function.comp_apply, d, T, e, torusEnergy_translate]
  have hmap := Bg.LawTower.map_withDensity_comp hT hd
  rw [hcomp] at hmap
  refine ⟨hT.measurable, ?_⟩
  change (normalize ((productUnif (Site t w) n).withDensity d)).map T = normalize _
  rw [Bg.LawTower.normalize_map _ hT.measurable, hmap]

private theorem square_offsets {o : Site 0 0} {s : ℕ} (x : square o s) :
    ∃ k : Fin s × Fin s, x.val = o + ((k.1.val : ZMod 0), (k.2.val : ZMod 0)) := by
  obtain ⟨⟨i, j⟩, hij, hx⟩ := Finset.mem_image.mp x.property
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  exact ⟨(⟨i, Finset.mem_range.mp hi⟩, ⟨j, Finset.mem_range.mp hj⟩), hx.symm⟩

private def stripSquare {n a w : ℕ} (o : Site 0 0) {s : ℕ} (ha : s ≤ a + 1) (hw : s ≤ w)
    (q : Fin (a + 1) → Config (Fin w) n) (x : square o s) : Sph n :=
  let k := (square_offsets x).choose
  q (k.1.castLE ha) (k.2.castLE hw)

private theorem reduceSite_offset (t w : ℕ) (o : Site 0 0) (i j : ℕ) :
    Bg.reduceSite t w ![coordInt (o + ((i : ZMod 0), (j : ZMod 0))).1,
        coordInt (o + ((i : ZMod 0), (j : ZMod 0))).2] =
      Bg.reduceSite t w ![coordInt o.1, coordInt o.2] + ((i : ZMod t), (j : ZMod w)) := by
  have hcast (m : ℕ) (u : ZMod 0) : ((coordInt u : ℤ) : ZMod m) = ZMod.cast u :=
    ZMod.intCast_cast u
  change (((coordInt (o.1 + (i : ZMod 0)) : ℤ) : ZMod t),
      ((coordInt (o.2 + (j : ZMod 0)) : ℤ) : ZMod w)) = _
  change _ = (((coordInt o.1 : ℤ) : ZMod t) + i, ((coordInt o.2 : ℤ) : ZMod w) + j)
  simp only [hcast, ZMod.cast_add (Nat.dvd_zero t), ZMod.cast_add (Nat.dvd_zero w),
    ZMod.cast_natCast (Nat.dvd_zero t), ZMod.cast_natCast (Nat.dvd_zero w)]

private theorem measurable_stripSquare {n a w : ℕ} (o : Site 0 0) {s : ℕ}
    (ha : s ≤ a + 1) (hw : s ≤ w) : Measurable (stripSquare (n := n) o ha hw) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem measurable_countStripRestrict {n a b w : ℕ} :
    Measurable (countStripRestrict (n := n) (a := a) (b := b) (w := w)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

private theorem countRectMarginal_strip {n a b w : ℕ} [NeZero (a + b)] [NeZero w]
    (hn : 0 < n) (β : ℝ) (o : Site 0 0) {s : ℕ} (ha : s ≤ a + 1) (hw : s ≤ w) :
    countRectMarginal (n := n) (t := a + b) (w := w) β (square o s) =
      Measure.map (stripSquare o ha hw)
        (Measure.map (countStripRestrict (a := a) (b := b)) (torusLaw β (a + b) w n)) := by
  let c := Bg.reduceSite (a + b) w ![coordInt o.1, coordInt o.2]
  let T (q : Config (Site (a + b) w) n) := q ∘ Equiv.addLeft c
  let f := stripSquare (n := n) o ha hw
  let G (q : Config (Site (a + b) w) n) (x : square o s) :=
    q (Bg.reduceSite (a + b) w ![coordInt x.val.1, coordInt x.val.2])
  have hT : MeasurePreserving T (torusLaw β (a + b) w n) (torusLaw β (a + b) w n) :=
    torusLaw_translate hn β c
  have hG : G = (f ∘ countStripRestrict (a := a) (b := b)) ∘ T := by
    funext q x
    let k := (square_offsets x).choose
    have hk : x.val = o + ((k.1.val : ZMod 0), (k.2.val : ZMod 0)) :=
      (square_offsets x).choose_spec
    change q (Bg.reduceSite (a + b) w ![coordInt x.val.1, coordInt x.val.2]) =
      q (c + ((k.1.val : ZMod (a + b)), (k.2.val : ZMod w)))
    rw [hk, reduceSite_offset]
  have hf : Measurable f := measurable_stripSquare o ha hw
  have hs := measurable_countStripRestrict (n := n) (a := a) (b := b) (w := w)
  change Measure.map G _ = _
  rw [hG, ← Measure.map_map (hf.comp hs) hT.measurable, hT.map_eq, ← Measure.map_map hf hs]

private theorem onePeriod_bound
    {n w a : ℕ} {β : ℝ} [NeZero w] (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w)
    (ha : 1 ≤ a) (D : CountSpectrum n β w) (ψ : C(Config (Fin w) n, ℝ))
    (hψ : D.IsGroundState ψ) (t : ℕ) [NeZero t] (ht : 3 ≤ t) (hat : a < t)
    (o : Site 0 0) {s : ℕ} (hs : s ≤ a + 1) (hsw : s ≤ w) :
    let projected := Measure.map (stripSquare o hs hsw) (D.openStrip a ψ)
    IsProbabilityMeasure projected ∧
      Bg.tv (countRectMarginal (n := n) (t := t) (w := w) β (square o s)) projected ≤
        ENNReal.ofReal (D.closingError a (t - a)) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, t = a + b := ⟨t - a, by omega⟩
  obtain ⟨hp, he⟩ :=
    CountReplace.proof n hn β hβ a b w ht hw ha (by omega) D ψ hψ
  have hf := measurable_stripSquare (n := n) o hs hsw
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hp, ?_⟩
  rw [Nat.add_sub_cancel_left, countRectMarginal_strip (by omega) β o hs hsw]
  exact (Bg.TotalVariation.map _ _ hf).trans he

private theorem probability_rectMarginal {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 0 < n) (β : ℝ) (A : Finset (Site 0 0)) :
    IsProbabilityMeasure (countRectMarginal (n := n) (t := t) (w := w) β A) := by
  let : IsProbabilityMeasure (torusLaw β t w n) := isProbabilityMeasure_torusLaw hn β t w
  have hf : Measurable (fun (q : Config (Site t w) n) (x : A) =>
      q (Bg.reduceSite t w ![coordInt x.val.1, coordInt x.val.2])) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

theorem CountOneSide.proof : CountOneSide.Stmt := by
  intro n hn β hβ R U w _ _ _ hR hRU _ hRw _ D o s hs
  let a := R / 3
  have ha : 1 ≤ a := by omega
  have hsa : s ≤ a + 1 := by omega
  have hsw : s ≤ w := by omega
  obtain ⟨ψ, hψ, _⟩ := CountHS.proof n hn β hβ w (by omega) D
  have hr := onePeriod_bound hn hβ (by omega) ha D ψ hψ R (by omega)
    (by omega) o hsa hsw
  have hu := onePeriod_bound hn hβ (by omega) ha D ψ hψ U (by omega)
    (by omega) o hsa hsw
  let μ : ProbabilityMeasure (Config (square o s) n) :=
    ⟨countRectMarginal (t := R) (w := w) β _, probability_rectMarginal (by omega) β _⟩
  let ν : ProbabilityMeasure (Config (square o s) n) :=
    ⟨Measure.map (stripSquare o hsa hsw) (D.openStrip a ψ), hr.1⟩
  let ξ : ProbabilityMeasure (Config (square o s) n) :=
    ⟨countRectMarginal (t := U) (w := w) β _, probability_rectMarginal (by omega) β _⟩
  have htri := (Bg.TotalVariation.proof _ _ μ ν ξ μ ξ).2.2.2.1
  have hsym := (Bg.TotalVariation.proof _ _ ν ξ ξ μ ξ).2.2.1
  exact htri.trans (add_le_add hr.2 (hsym.trans_le hu.2))

end

end SigmaModel
