module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Log
import SigmaModel.Proofs.Prob.MixedJets.Log
import SigmaModel.Proofs.Compact.Minimum.Chart
import SigmaModel.Proofs.Hist.Insertion.Affine
import SigmaModel.Proofs.Hist.InverseSupport.Main
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.PartitionSmooth.Proof

/-!
# `HistoryLogPolynomial` (b.hist.mixed-product, P2:L2293–2296)

The logarithm coefficient is the partition polynomial of the normalized subjets. The
partition function is read along the affine family of ambient states in the labelled
directions, where `ProbMixedLog` applies. Smoothness of the partition function is
`HistoryPartitionSmooth` and its positivity is `HistoryNormalisation`.
-/

public section

open Filter Set SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel

namespace HistoryLogPolynomial

private theorem jet_reindex {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m k : ℕ} (h : k = m) (e : Fin k → Fin m)
    (he : ∀ i, e i = Fin.cast h i) (f : E → G) (x : E) (w : Fin m → E) :
    iteratedFDeriv ℝ k f x (fun i => w (e i)) = iteratedFDeriv ℝ m f x w := by
  subst h
  have : e = id := funext he
  subst this
  rfl

private theorem mixedJet_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {F : E → ℝ} {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O) (L : (Fin m → ℝ) →L[ℝ] E) (A : Finset (Fin m)) :
    probMixedJet A (fun t => F (x + L t)) 0 =
      iteratedFDeriv ℝ A.card F x fun i => L (Pi.single (A.orderEmbOfFin rfl i) 1) := by
  have hx0 : x + L 0 = x := by simp
  unfold probMixedJet
  rw [HistoryAffine.iteratedFDeriv_comp_affine hO
    (hF.of_le (WithTop.coe_le_coe.2 le_top)) x L 0 (by rw [hx0]; exact hx), hx0]

end HistoryLogPolynomial

open HistoryLogPolynomial in
/-- b.hist.mixed-product, P2:L2293–2296. -/
theorem HistoryLogPolynomial.proof : HistoryLogPolynomial.Stmt := by
  have hNorm := HistoryNormalisation.proof
  have hSmooth := HistoryPartitionSmooth.proof_of HistoryInverseSupport.proof hNorm
  intro n hn C P c₀ cPath hC hc₀ hcPath R hR _ X Y J _ _ _ _ _ _ d hd hs E hE r hr m I v hI
  have hZs := ((hSmooth n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs).1 E hE).1
  have hZ1 : 1 ≤ d.Z E r :=
    ((hNorm n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE).2.2.2.2.2 r hr).2.1
  have hZ0 : 0 < d.Z E r := by linarith
  set F : (X ⊕ Y → Amb n) → ℝ := normalizedExtension (d.Z E ∘ splitState) with hFdef
  set O : Set (X ⊕ Y → Amb n) := ambientChart (splitState ⁻¹' d.chart) with hOdef
  set x : X ⊕ Y → Amb n := fun z => (joinState r z : Amb n) with hxdef
  have hOo : IsOpen O := by
    refine CompactMinimumTools.isOpen_ambientChart (hd.domains.1.preimage ?_)
    exact (continuous_pi fun a => continuous_apply (Sum.inl a)).prodMk
      (continuous_pi fun a => continuous_apply (Sum.inr a))
  have hsplit : splitState (joinState r) = r := rfl
  have hx : x ∈ O :=
    CompactMinimumTools.chart_ambient_coe _ (q := joinState r) (by
      change splitState (joinState r) ∈ d.chart
      rw [hsplit]; exact hr)
  have hFx : F x = d.Z E r := by
    rw [hFdef, hxdef, CompactMinimumTools.normalizedExtension_coe, Function.comp_apply, hsplit]
  set w : Fin m → X ⊕ Y → Amb n := fun j => Pi.single (I j) (v j) with hw
  set L : (Fin m → ℝ) →L[ℝ] (X ⊕ Y → Amb n) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight (w j) with hLdef
  have hL : ∀ k, L (Pi.single k 1) = w k := by
    intro k
    simp [hLdef, Pi.single_apply, ite_smul]
  set g : (Fin m → ℝ) → ℝ := fun t => F (x + L t) with hg
  have hg0 : g 0 = d.Z E r := by simp [hg, hFx]
  have hnorm : d.normalizedJet E r I v = fun b => probMixedJet b g 0 / g 0 := by
    funext A
    rw [hg0, hg, mixedJet_affine hOo hx hZs L A]
    simp only [hL]
    rfl
  have hlogF : normalizedExtension ((fun r => Real.log (d.Z E r)) ∘ splitState) =
      fun y => Real.log (F y) := by
    funext y
    rw [hFdef]
    unfold normalizedExtension
    split_ifs
    · rfl
    · exact Real.log_zero.symm
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  have he : ∀ i, (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl i = Fin.cast hcard i :=
    fun i => (congrFun (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _)
      (Fin.cast_strictMono hcard)) i).symm
  have hlog : d.logJet E r I v = probMixedJet Finset.univ (Real.log ∘ g) 0 := by
    have h := mixedJet_affine (m := m) (F := fun y => Real.log (F y)) (x := x)
      (O := O ∩ F ⁻¹' Ioi 0) (hZs.continuousOn.isOpen_inter_preimage hOo isOpen_Ioi)
      ⟨hx, show 0 < F x by rw [hFx]; exact hZ0⟩
      ((hZs.mono inter_subset_left).log fun y hy => (show 0 < F y from hy.2).ne') L
      Finset.univ
    rw [show Real.log ∘ g = fun t => Real.log (F (x + L t)) from rfl, h]
    simp only [hL]
    rw [jet_reindex hcard _ he _ x w, ← hlogF]
    rfl
  have hgs : ContDiffAt ℝ (Finset.univ : Finset (Fin m)).card g 0 := by
    have h0 : x + L 0 = x := by simp
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) F (x + L 0) := by
      rw [h0]
      exact hZs.contDiffAt (hOo.mem_nhds hx)
    exact (h1.comp 0 (contDiff_const.add L.contDiff).contDiffAt).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := hI.1; omega⟩, Finset.mem_univ _⟩
  rw [hlog, hnorm]
  exact ProbMixedLog.proof (Fin m) Finset.univ g 0 hne hgs (by rw [hg0]; exact hZ0)

end SigmaModel
