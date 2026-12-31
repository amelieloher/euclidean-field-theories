module

public import SigmaModel.Proofs.Cluster.Grid.Marginal
public import SigmaModel.Proofs.Cluster.Grid.LabelAction
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# ScreenLogWeightMeasurable
Joint measurability for the rotated grid density's log weight in L6151.
-/

public section

open MeasureTheory

namespace SigmaModel

private theorem measurable_log_rotated {A B L : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable L] {d : A × B → ℝ} (hd : Measurable d) {R : L → B → B}
    (hR : ∀ g, Measurable (R g)) :
    letI : MeasurableSpace L := ⊤
    Measurable (fun p : (A × B) × L => Real.log (d (p.1.1, R p.2 p.1.2))) := by
  let : MeasurableSpace L := ⊤
  let : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  apply measurable_from_prod_countable_left
  intro g
  exact Real.measurable_log.comp (hd.comp (measurable_fst.prodMk ((hR g).comp measurable_snd)))

theorem ScreenLogWeightMeasurable.proof : ScreenLogWeightMeasurable.Stmt := by
  intro n a b t w S _ _ _ _ hn β o
  let G := screenGrid o S Finset.univ
  let d (p : Config (Site t w) n × Config G n) := screenGridDensity β Finset.univ G p.1 p.2
  let R (g : ScreenLabels (Site a b)) := screenRotate hn o S G g false
  have hd : Measurable d :=
    (ScreenGridMarginal.proof n t w hn β Finset.univ G (Finset.subset_univ G)).1
  have hr : ∀ g, Measurable (R g) := fun g =>
    ((ScreenLabelAction.proof.2 n a b t w S hn o G g).1 false).measurable
  change letI : MeasurableSpace (ScreenLabels (Site a b)) := ⊤
    Measurable (fun p : (Config (Site t w) n × Config G n) × ScreenLabels (Site a b) =>
      Real.log (d (p.1.1, R p.2 p.1.2)))
  exact measurable_log_rotated hd hr

end SigmaModel
