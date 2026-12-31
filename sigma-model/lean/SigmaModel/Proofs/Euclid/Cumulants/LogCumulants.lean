module

public import SigmaModel.Statements.Euclid.Parameters
import SigmaModel.Proofs.Euclid.Cumulants.GibbsMoments
import SigmaModel.Proofs.Euclid.Cumulants.LogPartition
import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Moments

/-! Proof of EuclidLogCumulants, P2:L2610–2614. -/

public section

open Finset Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel

namespace EuclidCumulants

open Bg.Cumulants

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    {γ b : ℝ} {J : Type*} [DecidableEq J]

local notation "P" => (κ → ℝ)

private theorem logPartition_axis (hb : 0 < b) (hW : EuclidFamily U W γ)
    {t : P} (ht : t ∈ U) (label : J → κ) {s : Finset J} (hs : s.Nonempty)
    (a : J) (ha : a ∉ s) :
    HasDerivAt (fun u : ℝ =>
      logPartition (-b) (blockMoment b W label (t + u • Pi.single (label a) 1)) s)
      (logPartition (-b) (blockMoment b W label t) (insert a s)) 0 := by
  have h := hasDerivAt_logPartition ha hs
    (fun u => blockMoment b W label (t + u • Pi.single (label a) 1)) 0 (-b)
      (fun Q B hB => by
        have hn : ∀ C ∈ B, a ∉ C := fun C hC h => ha (Q.le (hB hC) h)
        simpa only [zero_smul, add_zero] using blockMoment_axis hb hW ht label a B hn)
  simpa only [zero_smul, add_zero] using h

private theorem partial_logPartition (hb : 0 < b) (hW : EuclidFamily U W γ)
    (label : J → κ) (l : List J) (hn : l.Nodup) (hne : l ≠ []) :
    ∀ t ∈ U, euclidParamPartial (fun u => euclidFreeEnergy b (W u)) (l.map label) t =
      logPartition (-b) (blockMoment b W label t) l.toFinset := by
  let L : P → ℝ := fun u => euclidFreeEnergy b (W u)
  obtain ⟨hL, h1⟩ := EuclidLogDerivative.proof d γ b U W hb hW
  change ∀ t ∈ U, euclidParamPartial L (l.map label) t = _
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    intro t ht
    by_cases hl : l = []
    · subst l
      simp only [List.map_cons, List.map_nil, euclidParamPartial, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, logPartition_singleton, L]
      rw [h1 t ht (label a)]
      simp [blockMoment, blockPotentialJet]
    · have ha : a ∉ l.toFinset := by
        simpa using (List.nodup_cons.mp hn).1
      have hs : l.toFinset.Nonempty := by
        cases l with
        | nil => contradiction
        | cons c l => exact ⟨c, by simp⟩
      have he := ih (List.nodup_cons.mp hn).2 hl
      let line (u : ℝ) : P := t + u • Pi.single (label a) 1
      have hline : Tendsto line (nhds 0) (nhds t) := by
        have hc : Continuous line := by fun_prop
        have h := (hc.continuousAt (x := (0 : ℝ))).tendsto
        simpa [line] using h
      have hEq : (fun u => euclidParamPartial L (l.map label) (line u)) =ᶠ[nhds 0]
          (fun u => logPartition (-b) (blockMoment b W label (line u)) l.toFinset) :=
        (hline.eventually (hW.1.1.mem_nhds ht)).mono (fun u hu => he (line u) hu)
      have h := hasDerivAt_axis hW.1.1 (partial_smooth hW.1.1 hL (l.map label))
        ht (label a)
      have h' := logPartition_axis hb hW ht label hs a ha
      change HasDerivAt (fun u => euclidParamPartial L (l.map label) (line u)) _ 0 at h
      change HasDerivAt (fun u => logPartition (-b) (blockMoment b W label (line u))
        l.toFinset) _ 0 at h'
      have h'' := h'.congr_of_eventuallyEq hEq
      simpa only [List.map_cons, List.toFinset_cons, euclidParamPartial] using h.unique h''

end EuclidCumulants

open EuclidCumulants Bg.Cumulants

theorem EuclidLogCumulants.proof : EuclidLogCumulants.Stmt := by
  classical
  intro ι κ _ _ _ _ d γ b U W hb hW t ht m label hm
  have hμ := (EuclidNormalize.proof d γ b (W t) hb (hW.2.1 t ht)).2.2.1
  let _ := hμ
  constructor
  · intro Q s
    apply memLp_one_iff_integrable.mp
    simpa only [blockPotentialJet, ENNReal.coe_one] using
      (memLp_finsetProd (fun (B : Q.parts) p =>
        blockJet_memLp hb hW ht label B.val p) s 1)
  · let l : List (Fin m) := List.ofFn id
    have hn : l.Nodup := by simp [l, List.nodup_ofFn, Function.injective_id]
    have hne : l ≠ [] := by
      intro h
      have h' := congrArg List.length h
      simp [l] at h'
      omega
    have hl : l.toFinset = Finset.univ := by
      ext i
      simp [l, List.mem_ofFn]
    have hmap : l.map label = List.ofFn label := by simp [l, List.map_ofFn]
    have h := partial_logPartition hb hW label l hn hne t ht
    rw [hl, hmap, logPartition] at h
    rw [h]
    apply sum_congr rfl
    intro Q _
    congr 1
    change subsetCumulant (fun B => ∫ z, ∏ C ∈ B, blockPotentialJet W label C t z
      ∂euclidLaw b (W t)) Q.parts = _
    simpa only [blockPotentialJet] using subsetCumulant_eq_jointCumulant (euclidLaw b (W t))
      (fun B => blockPotentialJet W label B t) Q.parts

end SigmaModel
