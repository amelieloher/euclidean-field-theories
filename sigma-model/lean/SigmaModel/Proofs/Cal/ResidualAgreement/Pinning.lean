module

public import SigmaModel.Proofs.Cal.ResidualAgreement.Mixture
public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Cal.ReverseMGF.Residual
import SigmaModel.Proofs.Cal.EntropyTransfer.Variation

/-!
# Fixing the exterior at the centres for CalResidualAgreement

P2:L4693. The residual law is a mixture of its admissible pinned laws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Cal SigmaModel.Stiff

namespace SigmaModel.CalResidualAgreement

theorem measurableSet_pinnedAdmissible {g : Grid} {n : ℕ} (B : Finset g.Y) (t : Tests)
    (S : Config g.Y n → Config g.X n) (V : Config g.Y n) :
    MeasurableSet {a | pinnedAdmissible B t S V a} := by
  rw [show {a | pinnedAdmissible B t S V a} =
    ⋂ x : fixedSites g B, {a | ‖(a x : Amb n) - (S V x.val : Amb n)‖ ≤ 2 * t.σ} by
      ext a
      simp [pinnedAdmissible]]
  refine MeasurableSet.iInter fun x => (isClosed_le ?_ continuous_const).measurableSet
  fun_prop

variable {s : Schedule} {hs : s.Valid} {r : Rules} {D : Chain s hs} {i : Fin s.J}

theorem window_tv_pinned (B : Finset (s.grid hs true i).Y)
    (V : Level s true i.succ)
    (a₀ : Config (fixedSites (s.grid hs true i) B) s.n)
    (K : Kernel (Level s true i.succ × Config (fixedSites (s.grid hs true i) B) s.n)
      (Level s true i.castSucc)) [IsMarkovKernel K] [IsProbabilityMeasure (residual D r i V)]
    (ha : ∀ᵐ q ∂residual D r i V, CalReverseMGF.Admissible ((D.laws true).centres i V) r.t.σ q)
    (ha₀ : pinnedAdmissible B r.t ((D.laws true).centres i) V a₀)
    (hK : ∀ a, pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      K (V, a) = pinned D r i B V a)
    (hdis : (residual D r i V).map (fun q => (CalReverseMGF.fixedRead B q, q)) =
      ((residual D r i V).map (CalReverseMGF.fixedRead B)) ⊗ₘ
        (K.comap (fun a => (V,a)) measurable_prodMk_left))
    {Y : Type*} [MeasurableSpace Y] {read : Level s true i.castSucc → Y} (hm : Measurable read)
    {e : ℝ} (he : 0 ≤ e)
    (hbound : ∀ a, pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      (Bg.tv ((pinned D r i B V a).map read) ((pinned D r i B V a₀).map read)).toReal ≤ e) :
    Bg.tv ((residual D r i V).map read)
      ((pinned D r i B V a₀).map read) ≤ ENNReal.ofReal e := by
  let f : Level s true i.castSucc → Config (fixedSites (s.grid hs true i) B) s.n :=
    CalReverseMGF.fixedRead B
  let μ := (residual D r i V).map f
  let L := K.comap (fun a => (V,a)) measurable_prodMk_left
  let ν := (pinned D r i B V a₀).map read
  have hf : Measurable f := CalReverseMGF.measurable_fixedRead B
  have : IsProbabilityMeasure μ :=
    CalEntropyTransfer.isProbabilityMeasure_map' (residual D r i V) hf
  have : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel (K.comap _ measurable_prodMk_left))
  have hν : ν = (K (V,a₀)).map read := by rw [hK a₀ ha₀]
  have : IsProbabilityMeasure ν := hν ▸ CalEntropyTransfer.isProbabilityMeasure_map' _ hm
  have hfibre : ∀ᵐ a ∂μ, pinnedAdmissible B r.t ((D.laws true).centres i) V a :=
    (ae_map_iff hf.aemeasurable (measurableSet_pinnedAdmissible B r.t _ _)).mpr
      (ha.mono fun q hq x => hq x.val)
  have htv : ∀ᵐ a ∂μ, Bg.tv ((L a).map read) ν ≤ ENNReal.ofReal e := by
    filter_upwards [hfibre] with a hadm
    have hLa : L a = pinned D r i B V a := (Kernel.comap_apply _ _ _).trans (hK a hadm)
    have : IsProbabilityMeasure ((L a).map read) :=
      CalEntropyTransfer.isProbabilityMeasure_map' _ hm
    exact (ENNReal.le_ofReal_iff_toReal_le (CalEntropyTransfer.tv_ne_top _ _) he).mpr
      (by simpa only [hLa] using hbound a hadm)
  have hmap : ((μ ⊗ₘ L).map (read ∘ Prod.snd)) = (residual D r i V).map read := by
    have hd : (residual D r i V).map (fun q => (f q,q)) = μ ⊗ₘ L := hdis
    rw [← hd]
    exact Measure.map_map (hm.comp measurable_snd) (hf.prodMk measurable_id)
  exact hmap ▸ tv_map_snd_compProd_le μ L hm ν htv

end SigmaModel.CalResidualAgreement
