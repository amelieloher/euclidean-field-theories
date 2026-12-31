module

public import SigmaModel.Proofs.Screen.Connection.Connection
public import SigmaModel.Proofs.Screen.Decay.FiniteSlices
public import SigmaModel.Proofs.Screen.Decay.SpinCoordinates
public import SigmaModel.Proofs.Cluster.Chains.Selection
public import SigmaModel.Proofs.Cluster.Joint.Selection
public import SigmaModel.Proofs.Cluster.Reversal.ScreenReversal
public import SigmaModel.Proofs.Cluster.Local.BadLocal
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# ScreenDecayAtGrid
L6169–L6190: selection probability, cancellation on disconnected slices, and
the reduction from a coordinate product to the spin inner product.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel
namespace ScreenDecay

private theorem uniform_probability (V : Type) [Fintype V] :
    IsProbabilityMeasure (screenUniforms V) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold screenUniforms
  infer_instance

private theorem selection_bound {n a b t w S : ℕ}
    [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (hT : ScreeningTorus a b S t w)
    (β ε δ : ℝ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hsmall : 2 * ε + δ ≤ (1 / 50 : ℝ) ^ (31 ^ 2 : ℕ))
    (o : Site t w) (η : Config (Site t w) n)
    (hbad : ScreenBadVertexBound (torusLaw β t w n) siteMaxDist
      (fun q (v : Site a b) => screenBadWitness hn β ε o S η q v) (ENNReal.ofReal δ))
    (e : Site a b ≃ Fin (Fintype.card (Site a b))) (g : ScreenLabels (Site a b)) :
    let G := screenGrid o S Finset.univ
    let F := fun σ => screenLogWeight hn β o S η σ
    let W := fun σ => screenIncrement e (F σ)
    let base := fun q => screenRotate hn o S G g true (G.restrict q)
    let p := fun q => screenSelectProb (W (base q)) g
    ∀ V : Finset (Site a b),
      MeasurableSet {z : Config (Site t w) n × (Site a b → ℝ) |
        V ⊆ screenSelected (p z.1) z.2} ∧
      ((torusLaw β t w n).prod (screenUniforms (Site a b)))
        {z | V ⊆ screenSelected (p z.1) z.2} ≤ (1 / 50 : ℝ≥0∞) ^ V.card := by
  classical
  intro G F W base p
  have := isProbabilityMeasure_torusLaw (n := n) (by omega) β t w
  have ha : 3 ≤ a := by have := hT.2.1; omega
  have hb : 3 ≤ b := by have := hT.2.2.1; omega
  have hbase : Measurable base :=
    ((ScreenLabelAction.proof.2 n a b t w S hn o G g).1 true).measurable.comp
      (Measurable.of_eval fun v => measurable_pi_apply (v : Site t w))
  have hF (l : ScreenLabels (Site a b)) : Measurable fun σ => F σ l := by
    let : MeasurableSpace (ScreenLabels (Site a b)) := ⊤
    have hp : Measurable (fun σ : Config G n => ((η, σ), l)) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    have hlog : Measurable (fun p : (Config (Site t w) n × Config G n) ×
        ScreenLabels (Site a b) => screenLogWeight hn β o S p.1.1 p.1.2 p.2) :=
      ScreenLogWeightMeasurable.proof n a b t w S hn β o
    simpa only [Function.comp_def, F] using hlog.comp hp
  have hW (v : Site a b) (l : ScreenLabels (Site a b)) :
      Measurable (fun σ : Config G n => W σ v l) := by
    change Measurable fun σ : Config G n => screenIncrement e (F σ) v l
    unfold screenIncrement
    exact (Finset.measurable_sum _ fun k _ => (hF _).sub (hF _)).div_const _
  have hp (v : Site a b) : Measurable (fun q : Config (Site t w) n => p q v) :=
    ((ScreenSelectionMeasurable.proof W hW).1 v g).comp hbase
  have hp01 (q : Config (Site t w) n) (v : Site a b) : 0 ≤ p q v ∧ p q v ≤ 1 :=
    (ScreenSelectionWeight.proof (W (base q))).1 v g
  refine ScreenAllSelected.proof a b ha hb (torusLaw β t w n) p
    (fun q v => screenBadWitness hn β ε o S η q v) (ENNReal.ofReal (2 * ε))
    (ENNReal.ofReal δ) hbad hp hp01 ?_ ?_
  · intro q v hgood
    have hlocal := (ScreenBadLocal.proof n a b t w S hn hT β ε o v η).2.2.2.2 q g
    have hnot : ¬ screenBadAt (F (base q)) ε v := fun h => hgood (hlocal h)
    obtain ⟨hinv, hdecomp⟩ := ScreenLabelEnergy.proof n a b t w S hn hT β o η (base q)
    have hw := (ScreenIncrement.proof a b ha hb e (F (base q))
      hinv hdecomp).2.2.2 v ε hε.le hnot
    exact ENNReal.ofReal_le_ofReal
      ((ScreenSelectionWeight.proof (W (base q))).2.1 v ε hε.le hw g)
  · rw [← ENNReal.ofReal_add (by positivity) hδ]
    exact (ENNReal.ofReal_le_ofReal hsmall).trans (by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 50)]
      have h : ENNReal.ofReal (1 / 50 : ℝ) = (1 / 50 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [h])

private theorem disconnected_slices {n a b t w S : ℕ}
    [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (hT : ScreeningTorus a b S t w)
    (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
    (e : Site a b ≃ Fin (Fintype.card (Site a b))) (x y : Site t w)
    (J : Finset (Site a b))
    (hJ : ¬ screenConnects screenUnitBall J (screenCorners (screenOwner a b o S x))
      (screenCorners (screenOwner a b o S y))) :
    let G := screenGrid o S Finset.univ
    let F := fun σ => screenLogWeight hn β o S η σ
    let W := fun σ => screenIncrement e (F σ)
    let base := fun g q => screenRotate hn o S G g true (G.restrict q)
    let sel := fun g (p : Config (Site t w) n × (Site a b → ℝ)) =>
      screenSelected (screenSelectProb (W (base g p.1)) g) p.2
    let μ := (torusLaw β t w n).prod (screenUniforms (Site a b))
    (∑ g, ∫ p in {p | sel g p = J}, screenSpinProduct hn x y p.1 ∂μ) = 0 := by
  classical
  intro G F W base sel μ
  let f := screenSpinProduct hn x y
  let D : ℝ := Fintype.card (ScreenLabels (Site a b))
  let slice := fun g σ => Real.exp (F σ 0) / D * screenPosteriorWeight (W σ) J g *
    (∫ q, f q ∂(screenSpinFiber hn β o S η σ g))
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Fintype.card_pos
  have hs (g : ScreenLabels (Site a b)) :
      MeasurableSet {p | sel g p = J} ∧ Integrable (slice g) (productUnif G n) ∧
      (∫ p in {p | sel g p = J}, f p.1 / D ∂μ) =
        ∫ σ, slice g σ ∂productUnif G n := by
    obtain ⟨hm, hi, he⟩ := ScreenJointSelection.proof n a b t w S hn hT β o η e g J
      Set.univ f MeasurableSet.univ (spinProduct_measurable hn x y)
      ⟨1, spinProduct_abs_le hn x y⟩
    have hm' : MeasurableSet {p : Config (Site t w) n × (Site a b → ℝ) |
        base g p.1 ∈ Set.univ ∧ sel g p = J} := hm
    have he' : (∫ p, {p | base g p.1 ∈ Set.univ ∧ sel g p = J}.indicator
        (fun p => f p.1 / D) p ∂μ) = ∫ σ in Set.univ, slice g σ ∂productUnif G n := he
    rw [integral_indicator hm', Measure.restrict_univ] at he'
    simp only [Set.mem_univ, true_and] at hm' he'
    exact ⟨hm', hi, he'⟩
  have hz : (∑ g, ∫ σ, slice g σ ∂productUnif G n) = 0 := by
    rw [← integral_finsetSum _ (fun g _ => (hs g).2.1)]
    have he (σ : Config G n) : ∑ g, slice g σ = 0 := by
      simp only [slice, mul_assoc, ← Finset.mul_sum]
      rw [ScreenReversal.proof n a b t w S hn hT β o η e σ J x y hJ, mul_zero]
    simp only [he, integral_zero]
  have hscale (g : ScreenLabels (Site a b)) :
      (∫ p in {p | sel g p = J}, f p.1 ∂μ) =
        D * ∫ σ, slice g σ ∂productUnif G n := by
    have he := (hs g).2.2
    rw [integral_div] at he
    rw [← he]
    field_simp
  change (∑ g, ∫ p in {p | sel g p = J}, f p.1 ∂μ) = 0
  simp only [hscale, ← Finset.mul_sum, hz, mul_zero]

private theorem first_integral_bound {n a b t w S : ℕ}
    [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (hT : ScreeningTorus a b S t w)
    (β ε δ : ℝ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hsmall : 2 * ε + δ ≤ (1 / 50 : ℝ) ^ (31 ^ 2 : ℕ))
    (o : Site t w) (η : Config (Site t w) n)
    (hbad : ScreenBadVertexBound (torusLaw β t w n) siteMaxDist
      (fun q (v : Site a b) => screenBadWitness hn β ε o S η q v) (ENNReal.ofReal δ))
    (C c : ℝ) (hC : 0 < C)
    (hconn : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : Ω → Finset (Site a b)),
      (∀ V : Finset (Site a b), MeasurableSet {q | V ⊆ J q} ∧
        μ {q | V ⊆ J q} ≤ (1 / 50 : ℝ≥0∞) ^ V.card) →
      ∀ x y : Site t w,
      let A := {q | screenConnects screenUnitBall (J q)
        (screenCorners (screenOwner a b o S x)) (screenCorners (screenOwner a b o S y))}
      MeasurableSet A ∧ μ A ≤ ENNReal.ofReal (C * Real.exp (-c * (siteDist x y : ℝ) / S)))
    (x y : Site t w) :
    |∫ q, screenSpinProduct hn x y q ∂torusLaw β t w n| ≤
      C * Real.exp (-c * (siteDist x y : ℝ) / S) := by
  classical
  let e := Fintype.equivFin (Site a b)
  let G := screenGrid o S Finset.univ
  let F := fun (σ : Config G n) => screenLogWeight (a := a) (b := b) hn β o S η σ
  let W := fun σ => screenIncrement e (F σ)
  let base := fun (g : ScreenLabels (Site a b)) (q : Config (Site t w) n) =>
    screenRotate hn o S G g true (G.restrict q)
  let Ω := Config (Site t w) n × (Site a b → ℝ)
  let sel := fun g (p : Ω) => screenSelected (screenSelectProb (W (base g p.1)) g) p.2
  let P := fun J => screenConnects screenUnitBall J
    (screenCorners (screenOwner a b o S x)) (screenCorners (screenOwner a b o S y))
  let μ₀ := torusLaw β t w n
  let ν := screenUniforms (Site a b)
  let μ := μ₀.prod ν
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_torusLaw (by omega) β t w
  have : IsProbabilityMeasure ν := uniform_probability _
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let f := screenSpinProduct hn x y
  let B := C * Real.exp (-c * (siteDist x y : ℝ) / S)
  have hm (g : ScreenLabels (Site a b)) (J : Finset (Site a b)) :
      MeasurableSet {p | sel g p = J} := by
    have h := (ScreenJointSelection.proof n a b t w S hn hT β o η e g J Set.univ f
      MeasurableSet.univ (spinProduct_measurable hn x y) ⟨1, spinProduct_abs_le hn x y⟩).1
    change MeasurableSet {p : Ω | base g p.1 ∈ Set.univ ∧ sel g p = J} at h
    simpa only [Set.mem_univ, true_and] using h
  have hcancel (J : Finset (Site a b)) (hJ : ¬ P J) :
      (∑ g, ∫ p in {p | sel g p = J}, f p.1 ∂μ) = 0 :=
    disconnected_slices hn hT β o η e x y J hJ
  have hprob (g : ScreenLabels (Site a b)) : μ {p | P (sel g p)} ≤ ENNReal.ofReal B :=
    (hconn Ω μ (sel g) (selection_bound hn hT β ε δ hε hδ hsmall o η hbad e g) x y).2
  have h := finite_slice_bound μ (fun p : Ω => f p.1)
    ((spinProduct_measurable hn x y).comp measurable_fst)
    (fun p => spinProduct_abs_le hn x y p.1) sel P hm hcancel B (by dsimp [B]; positivity) hprob
  have he : (∫ p : Ω, f p.1 ∂μ) = ∫ q, f q ∂μ₀ := by
    change (∫ p, f p.1 ∂μ₀.prod ν) = _
    simpa using (integral_prod_mul (μ := μ₀) (ν := ν) f (fun _ => (1 : ℝ)))
  rw [he] at h
  exact h

end ScreenDecay

theorem ScreenDecayAtGrid.proof : ScreenDecayAtGrid.Stmt := by
  intro n hn
  obtain ⟨C, c, hC, hc, hconn⟩ := ScreenConnectionBound.proof
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨n * C, c, mul_pos hnpos hC, hc, ?_⟩
  intro a b t w S _ _ _ _ hT β ε δ _ hε hδ hsmall o η hbad x y
  have h := ScreenDecay.first_integral_bound hn hT β ε δ hε hδ hsmall o η hbad C c hC
    (fun Ω _ μ _ J hj x y => hconn Ω μ a b t w S hT J hj o x y) x y
  rw [ScreenDecay.dot_eq_first hn β η x y, abs_mul, abs_of_pos hnpos, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hnpos.le

end SigmaModel
