module

public import KPZ.Proofs.Foundations.Flow.KernelBound.ExpJet
public import KPZ.Proofs.Foundations.Flow.KernelBound.Version
import Mathlib.Data.List.OfFn

/-!
# Countable samples of the box and its derivatives

A countable dense set determines the bounds of a smooth field on a closed box.
The coordinate derivative limits preserve pointwise almost-sure agreement, so
these bounds can be taken from a modification measurable for the interval noise.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A dense sequence in the closed coordinate box. -/
def boxSample {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    Icc (0 : Fin N → ℝ) (fun _ => L) :=
  have : Nonempty (Icc (0 : Fin N → ℝ) (fun _ => L)) :=
    ⟨⟨0, le_rfl, fun _ => hL⟩⟩
  denseSeq _ n

/-- The box samples are dense in the box. -/
theorem denseRange_boxSample {L : ℝ} (hL : 0 ≤ L) :
    DenseRange (boxSample (N := N) hL) := by
  let : Nonempty (Icc (0 : Fin N → ℝ) (fun _ => L)) := ⟨boxSample hL 0⟩
  exact denseRange_denseSeq _

/-- A coordinate jet preserves pointwise almost-sure equality of two versions. -/
theorem ae_jetField_congr {F G : (Fin N → ℝ) × Ω → ℝ}
    (h : ∀ z, ∀ᵐ ω ∂P, F (z, ω) = G (z, ω)) (α : List (Fin N)) (z : Fin N → ℝ) :
    ∀ᵐ ω ∂P, jetField F α (z, ω) = jetField G α (z, ω) := by
  induction α generalizing z with
  | nil => exact h z
  | cons i α ih =>
    filter_upwards [ih z, ae_all_iff.2 fun n : ℕ =>
      ih (z + ((n : ℝ) + 1)⁻¹ • Pi.single i 1)] with ω h0 hn
    simp only [jetField, measurableCoordinateDeriv]
    congr 1
    funext n
    rw [hn n, h0]

/-- The supremum over all sampled coordinate derivatives through order `j`. -/
@[expose] def sampledJetSup {L : ℝ} (hL : 0 ≤ L) (j : ℕ)
    (F : (Fin N → ℝ) × Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ u : JetIndices N j,
    ‖jetField F (List.ofFn u.2) ((boxSample (N := N) hL n : Fin N → ℝ), ω)‖ₑ

/-- The countable derivative supremum is measurable for the field's sample sigma-algebra. -/
theorem measurable_sampledJetSup {L : ℝ} (hL : 0 ≤ L) (j : ℕ)
    {F : (Fin N → ℝ) × Ω → ℝ} (hF : Measurable F) :
    Measurable (sampledJetSup hL j F) := by
  unfold sampledJetSup
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro u
  exact ((measurable_jetField hF (List.ofFn u.2)).comp
    (measurable_prodMk_left (x := (boxSample (N := N) hL n : Fin N → ℝ)))).enorm

/-- The sampled jet bounds are the same for pointwise almost-sure versions. -/
theorem ae_sampledJetSup_congr {L : ℝ} (hL : 0 ≤ L) (j : ℕ)
    {F G : (Fin N → ℝ) × Ω → ℝ}
    (h : ∀ z, ∀ᵐ ω ∂P, F (z, ω) = G (z, ω)) :
    sampledJetSup hL j F =ᵐ[P] sampledJetSup hL j G := by
  have he := ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun u : JetIndices N j =>
    ae_jetField_congr h (List.ofFn u.2) (boxSample (N := N) hL n : Fin N → ℝ)
  filter_upwards [he] with ω hω
  simp only [sampledJetSup, hω]

omit [MeasurableSpace Ω] in
/-- A sampled coordinate derivative is bounded by the supremum of the operator norms. -/
theorem sampledJetSup_le_boxDerivSup {L : ℝ} (hL : 0 ≤ L) (j : ℕ)
    {F : (Fin N → ℝ) × Ω → ℝ} (ω : Ω)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => F (x, ω))) :
    sampledJetSup hL j F ω ≤ boxDerivSup j L (fun x => F (x, ω)) := by
  unfold sampledJetSup
  refine iSup_le fun n => iSup_le fun u => ?_
  have hlen : (List.ofFn u.2).length ≤ j := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ u.1.isLt
  rw [jetField_eq F ω hF, coordinateDeriv_eq_iteratedFDeriv _ hF]
  unfold boxDerivSup
  refine le_trans ?_
    (le_iSup_of_le (boxSample (N := N) hL n : Fin N → ℝ) (le_iSup_of_le (boxSample hL n).2
      (le_iSup_of_le (List.ofFn u.2).length (le_iSup_of_le
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)) le_rfl))))
  rw [← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ (b := fun _ => 1) fun _ => ?_).trans_eq ?_
  · simp only [Pi.norm_single, norm_one, le_refl]
  · rw [Finset.prod_const_one, mul_one]

omit [MeasurableSpace Ω] in
/-- All operator norms on the box are bounded by the sampled coordinate supremum
times the number of ordered coordinate tuples. -/
theorem norm_iteratedFDeriv_le_sampledJetSup {L : ℝ} (hL : 0 ≤ L) (j : ℕ)
    {F : (Fin N → ℝ) × Ω → ℝ} (ω : Ω)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => F (x, ω)))
    (hfin : sampledJetSup hL j F ω ≠ ∞)
    {z : Fin N → ℝ} (hz : z ∈ Icc (0 : Fin N → ℝ) (fun _ => L)) {k : ℕ} (hk : k ≤ j) :
    ‖iteratedFDeriv ℝ k (fun x => F (x, ω)) z‖ ≤
      (Fintype.card (JetIndices N j) : ℝ) * (sampledJetSup hL j F ω).toReal := by
  classical
  let S := (sampledJetSup hL j F ω).toReal
  let g (x : Fin N → ℝ) := F (x, ω)
  let i : Fin (j + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hcoord (u : Fin k → Fin N) : ‖iteratedFDeriv ℝ k g z (fun a => Pi.single (u a) 1)‖ ≤ S := by
    let G (q : Icc (0 : Fin N → ℝ) (fun _ => L)) := ‖coordinateDeriv (List.ofFn u) g q‖
    have hc : Continuous G :=
      ((contDiff_coordinateDeriv _ hF).continuous.comp continuous_subtype_val).norm
    have hclosed : IsClosed {q | G q ≤ S} := isClosed_le hc continuous_const
    have hd (n : ℕ) : G (boxSample hL n) ≤ S := by
      have hh : ‖jetField F (List.ofFn u) ((boxSample (N := N) hL n : Fin N → ℝ), ω)‖ₑ ≤
          sampledJetSup hL j F ω := by
        unfold sampledJetSup
        exact le_iSup_of_le n (le_iSup_of_le (⟨i, u⟩ : JetIndices N j) le_rfl)
      rw [jetField_eq F ω hF, ← ofReal_norm] at hh
      exact (ENNReal.toReal_mono hfin hh).trans_eq' (ENNReal.toReal_ofReal (norm_nonneg _))
    have hz' : G ⟨z, hz⟩ ≤ S :=
      closure_minimal (range_subset_iff.mpr hd) hclosed (denseRange_boxSample hL ⟨z, hz⟩)
    have he (k' : ℕ) (hl : (List.ofFn u).length = k') :
        coordinateDeriv (List.ofFn u) g z = iteratedFDeriv ℝ k' g z
          (fun a => Pi.single ((List.ofFn u).get (Fin.cast hl.symm a)) 1) := by
      subst k'
      exact coordinateDeriv_eq_iteratedFDeriv _ hF _
    have he' := he k List.length_ofFn
    simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] at he'
    simpa only [G, he'] using hz'
  refine (opNorm_le_sum_coordinate _).trans ?_
  have hcard : Fintype.card (Fin k → Fin N) ≤ Fintype.card (JetIndices N j) :=
    Fintype.card_le_of_injective (fun u => (⟨i, u⟩ : JetIndices N j))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  calc
    _ ≤ ∑ _u : Fin k → Fin N, S := Finset.sum_le_sum fun u _ => hcoord u
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ENNReal.toReal_nonneg

end KPZ.Foundations.KernelProof
