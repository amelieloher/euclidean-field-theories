module

public import YMFlow.M2.Proofs.FormalTorus.PU.Subst
import YMFlow.Lib.Majorant.Majorant01

/-!
# x.formaltorus, helper: the push-forward of `∂_x f` and of the bracket `f_{[x]}`

`∂_{x'}(q_*P) = Σ_{x over x'} q_*(∂_x P)` and `(q_*P)_{[x']} = Σ_{x over x'} q_*(P_{[x]})`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co Fi' Co' A : Type} (qF : Fi → Fi') (qC : Co → Co')

/-- The push-forward of a family of kernels, one for each degree. -/
def PF (P : MFam Fi Co N) : MFam Fi' Co' N := fun d => PA qF qC fun _ : Unit => P d

theorem SA_unit {d : ℕ} {F : MKern Fi Co N d} (hF : Summable F) : SA fun _ : Unit => F :=
  (Equiv.punitProd (Fin d → MSlot Fi Co N)).summable_iff.2 hF

theorem PA_unit {d : ℕ} (F : MKern Fi Co N d) (t : Fin d → MSlot Fi' Co' N) :
    PA qF qC (fun _ : Unit => F) t = ∑' s, pk (qt qF qC s = t) (F s) :=
  (Equiv.punitProd (Fin d → MSlot Fi Co N)).tsum_eq fun s => pk (qt qF qC s = t) (F s)

/-- The fine links over `x'`. -/
abbrev Ov (x' : Fi') : Type := {x : Fi // qF x = x'}

theorem cons_injective (α : LieIdx N) {d : ℕ} (x' : Fi') :
    Injective fun p : Ov qF x' × (Fin d → MSlot Fi Co N) =>
      (Fin.cons (Sum.inl p.1.1, α) p.2 : Fin (d + 1) → MSlot Fi Co N) := by
  rintro ⟨x, s⟩ ⟨y, s'⟩ h
  have h0 := congrFun h 0
  simp only [Fin.cons_zero, Prod.mk.injEq, Sum.inl.injEq, and_true] at h0
  have hs : s = s' := funext fun k => by simpa using congrFun h k.succ
  rw [hs, Subtype.ext h0]

theorem SA_dfine {P : MFam Fi Co N} {d : ℕ} (hP : Summable (P (d + 1))) (x' : Fi') (α : LieIdx N) :
    SA fun x : Ov qF x' => MFam.dfine P x.1 α d := by
  have h := SA_sym (SA_unit hP)
  have h' : Summable (P (d + 1)).sym := (Equiv.punitProd (Fin (d + 1) → MSlot Fi Co N)).summable_iff.1 h
  exact (h'.comp_injective (cons_injective qF α x')).mul_left _

theorem PA_dfine {P : MFam Fi Co N} {d : ℕ} (hP : Summable (P (d + 1))) (x' : Fi') (α : LieIdx N) :
    PA qF qC (fun x : Ov qF x' => MFam.dfine P x.1 α d) = MFam.dfine (PF qF qC P) x' α d := by
  funext t
  show _ = ((d : ℝ) + 1) * (PA qF qC fun _ : Unit => P (d + 1)).sym (Fin.cons (Sum.inl x', α) t)
  rw [← PA_sym qF qC (SA_unit hP), PA_unit]
  unfold PA MFam.dfine
  simp only [pk_mul]
  rw [tsum_mul_left, ← (cons_injective qF α x').tsum_eq
    (f := fun s => pk (qt qF qC s = Fin.cons (Sum.inl x', α) t) ((P (d + 1)).sym s))]
  · refine congrArg _ (tsum_congr fun p => ?_)
    have e : (qt qF qC (Fin.cons (Sum.inl p.1.1, α) p.2 : Fin (d + 1) → MSlot Fi Co N) =
        Fin.cons (Sum.inl x', α) t) = (qt qF qC p.2 = t) := by
      rw [qt_cons, show qm qF qC ((Sum.inl p.1.1, α) : MSlot Fi Co N) = (Sum.inl x', α) by simp [qm, p.1.2]]
      exact propext ⟨fun h => (Fin.cons_inj.1 h).2, fun h => by rw [h]⟩
    rw [e]
  · intro s hs
    by_cases h : qt qF qC s = Fin.cons (Sum.inl x', α) t
    · obtain ⟨x, s', hx, -, rfl⟩ := eq_cons_of_qt qF qC h
      exact ⟨(⟨x, hx⟩, s'), rfl⟩
    · exact absurd (pk_neg h _) hs

/-- The exchange of the integral over `[0, 1]` with a push-forward. -/
theorem integral_PA [Countable A] [Countable Fi] [Countable Co] {d : ℕ} (F : ℝ → A → MKern Fi Co N d)
    (U : A × (Fin d → MSlot Fi Co N) → ℝ≥0∞) (hU : ∑' p, U p ≠ ⊤)
    (hFU : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ p, ‖F ϑ p.1 p.2‖ₑ ≤ U p)
    (hi : ∀ p : A × (Fin d → MSlot Fi Co N), IntervalIntegrable (fun ϑ => F ϑ p.1 p.2) volume 0 1) (t : Fin d → MSlot Fi' Co' N) :
    PA qF qC (fun a s => ∫ ϑ in (0 : ℝ)..1, F ϑ a s) t = ∫ ϑ in (0 : ℝ)..1, PA qF qC (F ϑ) t := by
  have hb : ∀ p : A × (Fin d → MSlot Fi Co N), ∀ ϑ ∈ Set.uIoc (0 : ℝ) 1,
      ‖pk (qt qF qC p.2 = t) (F ϑ p.1 p.2)‖ ≤ (U p).toReal := fun p ϑ hϑ => by
    rw [Set.uIoc_of_le zero_le_one] at hϑ
    rw [Real.norm_eq_abs]
    refine (abs_pk_le _ _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (Lib.Majorant.enorm_le_iff_norm_le_toReal (ENNReal.ne_top_of_tsum_ne_top hU p)).1 (hFU ϑ ⟨hϑ.1.le, hϑ.2⟩ p)
  have hi' : ∀ p : A × (Fin d → MSlot Fi Co N),
      IntervalIntegrable (fun ϑ => pk (qt qF qC p.2 = t) (F ϑ p.1 p.2)) volume 0 1 := fun p => by
    by_cases h : qt qF qC p.2 = t
    · simpa only [pk_pos h] using hi p
    · simp only [pk_neg h]; exact intervalIntegrable_const
  have hs : Summable fun p => (U p).toReal := ENNReal.summable_toReal hU
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun (p : A × (Fin d → MSlot Fi Co N)) ϑ => pk (qt qF qC p.2 = t) (F ϑ p.1 p.2))
    (f := fun ϑ => PA qF qC (F ϑ) t) (fun p _ => (U p).toReal)
    (fun p => by rw [Set.uIoc_of_le zero_le_one]; exact (hi' p).1.aestronglyMeasurable)
    (fun p => ae_of_all _ fun ϑ hϑ => hb p ϑ hϑ) (ae_of_all _ fun _ _ => hs) intervalIntegrable_const
    (ae_of_all _ fun ϑ hϑ => (Summable.of_norm_bounded hs fun p => hb p ϑ hϑ).hasSum)
  rw [← key.tsum_eq]
  unfold PA
  refine tsum_congr fun p => ?_
  by_cases h : qt qF qC p.2 = t
  · simp only [pk_pos h]
  · simp only [pk_neg h, intervalIntegral.integral_zero]

end YMFlow.M2.Proofs.FormalTorus.PU
