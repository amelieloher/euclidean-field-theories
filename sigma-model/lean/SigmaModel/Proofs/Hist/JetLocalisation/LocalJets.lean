module

public import SigmaModel.Proofs.Hist.JetInsertion.Local
public import SigmaModel.Proofs.Hist.Insertion.Affine

/-! Equality of jets of the local insertion factors, P2:L2260–2264. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact Filter
open scoped Topology

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [Fintype J] [LinearOrder J] [NeZero R] in
/-- Jets in fixed directions agree when the normalized scalar function only reads
a patch on which the two states agree. -/
theorem subsetJet_congr_of_local {f : State X Y n → ℝ} (hf : SmoothOn f Set.univ)
    {A : Finset (Site R R)}
    (hlocal : ∀ r r', d.Agree A r r' → f r = f r') {r r' : State X Y n}
    (h : d.Agree A r r') (I : Fin m → X ⊕ Y) (w : Fin m → Amb n) (K : Finset (Fin m)) :
    subsetJet f r I w K = subsetJet f r' I w K := by
  classical
  open HistoryJetInsertion in
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (ext f) (nonzero X Y n) := by
    unfold SmoothOn at hf
    rwa [ambientChart_univ] at hf
  open HistoryJetInsertion in
  have hslice : slice f r I w =ᶠ[𝓝 (0 : Fin m → ℝ)] slice f r' I w := by
    have ht (q : State X Y n) : ∀ᶠ t in 𝓝 (0 : Fin m → ℝ),
        amb q + sliceMap I w t ∈ nonzero X Y n := by
      apply ((continuous_const.add (sliceMap I w).continuous).continuousAt).preimage_mem_nhds
      change nonzero X Y n ∈ 𝓝 (amb q + sliceMap I w 0)
      rw [map_zero, add_zero]
      exact isOpen_nonzero.mem_nhds (amb_mem q)
    filter_upwards [ht r, ht r'] with t ht ht'
    rw [slice, slice, ext_of_mem f ht, ext_of_mem f ht']
    apply hlocal
    intro z hz
    have he : hat ((amb r + sliceMap I w t) z) = hat ((amb r' + sliceMap I w t) z) := by
      rw [Pi.add_apply, Pi.add_apply]
      exact congrArg hat (congrArg (fun v : Amb n => v + sliceMap I w t z)
        (congrArg Subtype.val (h z hz)))
    cases z <;> exact Subtype.ext he
  open HistoryJetInsertion in
  rw [subsetJet_eq_probMixedJet hsm, subsetJet_eq_probMixedJet hsm, probMixedJet, probMixedJet,
    (hslice.iteratedFDeriv ℝ K.card).eq_of_nhds]

theorem subsetJet_localWeight_congr {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (g : d.Word) (hg : g.IsHistory d.cap)
    (hsm : SmoothOn (d.localWeight g) Set.univ) {r r' : State X Y n}
    (h : d.Agree g.sites r r') (I : Fin m → X ⊕ Y) (w : Fin m → Amb n) (K : Finset (Fin m)) :
    subsetJet (d.localWeight g) r I w K = subsetJet (d.localWeight g) r' I w K :=
  subsetJet_congr_of_local hsm (fun _ _ ha => HistoryJetInsertion.localWeight_congr hp hg ha)
    h I w K

end SigmaModel.HistoryJetLocalisation
