module

public import Phi44.Proofs.S12.Transfers.WeightedEvolution

/-!
# Multiplication by the array weight

The conjugated product is the original product between multiplication
by the weight at the final level and division by the weight at the first,
as in Proposition 12.3, paper line 4090.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Phi44.Proofs.Transfers

/-- Weight conjugation preserves the regularity needed to form the link operators. -/
public theorem bounded_weightedLink (Ch : ObservationChain) (J : Ch.LinkFamily)
    (hJ : BoundedLink Ch J) (w : TorusSite (Ch.side 0) → ℝ) :
    BoundedLink Ch (weightedLink Ch w J) := by
  refine ⟨?_, ?_⟩
  · intro i hi u v
    exact (hJ.measurable i hi u v).const_mul _
  · intro i hi
    obtain ⟨B, hB, hBound⟩ := hJ.bounded i hi
    let K := ∑ u : TorusSite (Ch.extSide i), ∑ v : TorusSite (Ch.extSide (i + 1)),
      |rowWeight Ch w (i + 1) v / rowWeight Ch w i u|
    have hK : 0 ≤ K := by positivity
    refine ⟨K * B, mul_nonneg hK hB, fun z x u v => ?_⟩
    change |(rowWeight Ch w (i + 1) v / rowWeight Ch w i u) * J i z x u v| ≤ _
    rw [abs_mul]
    refine mul_le_mul ?_ (hBound z x u v) (abs_nonneg _) hK
    calc
      _ ≤ ∑ y, |rowWeight Ch w (i + 1) y / rowWeight Ch w i u| :=
        single_le_sum (fun y _ => abs_nonneg (rowWeight Ch w (i + 1) y / rowWeight Ch w i u)) (mem_univ v)
      _ ≤ K := single_le_sum (f := fun u => ∑ y, |rowWeight Ch w (i + 1) y / rowWeight Ch w i u|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)

/-- The locally conjugated links telescope to the weight on the last row. -/
public theorem weighted_linkUp (Ch : ObservationChain) (J : Ch.LinkFamily)
    (w : TorusSite (Ch.side 0) → ℝ) (hw : ∀ u, 0 < w u) (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (φ : TorusField (Ch.extSide (e + d))) (y : TorusSite (Ch.extSide (e + d))) :
    Ch.linkUp (weightedLink Ch w J) e d h (fun ψ (_ : Unit) u => (rowWeight Ch w e u : ℂ) * F ψ u) φ () y =
      (rowWeight Ch w (e + d) y : ℂ) * Ch.linkUp J e d h (fun ψ (_ : Unit) => F ψ) φ () y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ObservationChain.linkUp, ObservationChain.linkUp, ObservationChain.linkStepExt,
      ObservationChain.linkStepExt, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
    change (∑ u, (weightedLink Ch w J (e + d) φ ψ u y : ℂ) *
        Ch.linkUp (weightedLink Ch w J) e d (by omega)
          (fun x (_ : Unit) u => (rowWeight Ch w e u : ℂ) * F x u) ψ () u) =
      (rowWeight Ch w (e + d + 1) y : ℂ) *
        ∑ u, (J (e + d) φ ψ u y : ℂ) * Ch.linkUp J e d (by omega) (fun x (_ : Unit) => F x) ψ () u
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have hpos : (rowWeight Ch w (e + d) u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw _).ne'
    rw [ih (by omega) ψ u]
    change (↑((rowWeight Ch w (e + d + 1) y / rowWeight Ch w (e + d) u) * J (e + d) φ ψ u y) : ℂ) *
        ((rowWeight Ch w (e + d) u : ℂ) * _) = _
    push_cast
    field_simp [hpos]

/-- The weighted row bound for an array whose entries are square integrable,
including representatives measurable only almost everywhere. -/
public theorem weighted_row_memLp (Ch : ObservationChain) (R : BackwardKernels Ch)
    (J : Ch.LinkFamily) (LJ : BoundedLink Ch J)
    (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) z,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h z) ∧
        ∃ B : ℝ≥0∞, B < ∞ ∧ Ch.stepLawUp e (d + 1) h z ≤ B • Ch.extLaw e)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : 2 ≤ Ch.b)
    (hU : ∀ p d (h : p + d ≤ Ch.M + 1)
      (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ),
      (∀ u, MemLp (fun x => F x u) 2 (Ch.extLaw p)) →
      ∀ φ : TorusField (Ch.extSide (p + d)),
        vectorSq (Ch.linkUp J p d h (fun x (_ : Unit) => F x) φ ()) ≤
          ENNReal.ofReal (K * (Ch.extEll (p + d) / Ch.extEll p) ^ 2) *
            Ch.condSqUp p d h (fun x => vectorSq (F x)) φ)
    (w : TorusSite (Ch.side 0) → ℝ) (hw : ∀ u, 0 < w u)
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (hE : ∀ i < e + (d + 1), ∀ z x v,
      vectorSq (act (weightedLink Ch w J i z x - J i z x)ᵀ v) ≤
        ENNReal.ofReal ((L * (Ch.extEll i / Ch.extEll (e + (d + 1)))) ^ 2) * vectorSq v)
    (F : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hF : ∀ u, MemLp (fun x => F x u) 2 (Ch.extLaw e)) (z : TorusField (Ch.extSide (e + (d + 1)))) :
    vectorSq (fun y => (rowWeight Ch w (e + (d + 1)) y : ℂ) *
      Ch.linkUp J e (d + 1) h (fun x (_ : Unit) => F x) z () y) ≤
      ENNReal.ofReal ((Real.sqrt K * Real.exp (2 * Real.sqrt K * L)) ^ 2 *
        (Ch.extEll (e + (d + 1)) / Ch.extEll e) ^ 2) *
          Ch.condSqUp e (d + 1) h (fun x => vectorSq (fun u => (rowWeight Ch w e u : ℂ) * F x u)) z := by
  let G (x : TorusField (Ch.extSide e)) (u : TorusSite (Ch.extSide e)) :=
    (hF u).aestronglyMeasurable.mk (fun x => F x u) x
  have hFG (u : TorusSite (Ch.extSide e)) :
      (fun x => F x u) =ᵐ[Ch.extLaw e] fun x => G x u :=
    (hF u).aestronglyMeasurable.ae_eq_mk
  have hGG : F =ᵐ[Ch.extLaw e] G := (ae_all_iff.2 hFG).mono fun _ hh => funext hh
  let Gw : rowSpace Ch e := ⟨fun x u => (rowWeight Ch w e u : ℂ) * G x u, fun u =>
    ⟨(hF u).aestronglyMeasurable.stronglyMeasurable_mk.measurable.const_mul _,
      ((hF u).ae_eq (hFG u)).const_mul _⟩⟩
  have hInput :
      (fun x => vectorSq (fun u => (rowWeight Ch w e u : ℂ) * F x u)) =ᵐ[Ch.extLaw e]
      (fun x => vectorSq (Gw.val x)) := by
    exact hGG.mono fun x hx => congrArg (fun v => vectorSq (fun u => (rowWeight Ch w e u : ℂ) * v u)) hx
  have hOutput : (fun x (_ : Unit) => F x) =ᵐ[Ch.extLaw e] (fun x (_ : Unit) => G x) :=
    hGG.mono fun x hx => funext fun _ => hx
  rw [(condSqUp_congr_ae Ch hDom e hInput (d + 1) h).2 (by omega),
    (linkUp_congr_ae Ch hDom J e hOutput (d + 1) h).2 (by omega)]
  have he := weighted_rows Ch R J LJ (weightedLink Ch w J) (bounded_weightedLink Ch J LJ w) hK hL hb hU
    e (d + 1) h hE Gw z
  have hh (y : TorusSite (Ch.extSide (e + (d + 1)))) :
      Ch.linkUp (weightedLink Ch w J) e (d + 1) h (fun x (_ : Unit) => Gw.val x) z () y =
        (rowWeight Ch w (e + (d + 1)) y : ℂ) * Ch.linkUp J e (d + 1) h (fun x (_ : Unit) => G x) z () y :=
    weighted_linkUp Ch J w hw e (d + 1) h G z y
  rwa [funext hh] at he

end Phi44.Proofs.Transfers
