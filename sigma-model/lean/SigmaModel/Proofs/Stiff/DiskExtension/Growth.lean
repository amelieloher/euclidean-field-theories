module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Polynomial growth of all jets (P2:L2789–2796)

A quadratic form plus a smooth function read through a truncation of the sites has
derivatives of all orders with polynomial growth.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Finset

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A function on an open set read through a map with bounded jets and relatively compact
range has bounded jets. -/
theorem bounded_jets_comp {f : F → G} {Q : E → F} {t K : Set F} (ht : IsOpen t)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f t) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hK : IsCompact K)
    (hKt : K ⊆ t) (hQK : ∀ w, Q w ∈ K)
    (hb : ∀ i : ℕ, 1 ≤ i → ∃ B : ℝ, ∀ w, ‖iteratedFDeriv ℝ i Q w‖ ≤ B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖iteratedFDeriv ℝ n (fun v => f (Q v)) w‖ ≤ C := by
  have hn (i : ℕ) : ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hfi (i : ℕ) : ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
    have h : ContinuousOn (iteratedFDeriv ℝ i f) t :=
      (hf.continuousOn_iteratedFDerivWithin (hn i) ht.uniqueDiffOn).congr
        fun y hy => (iteratedFDerivWithin_of_isOpen i ht hy).symm
    exact hK.exists_bound_of_continuousOn (h.mono hKt)
  choose A hA using hfi
  have hB (i : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ (1 ≤ i → ∀ w, ‖iteratedFDeriv ℝ i Q w‖ ≤ B) := by
    by_cases hi : 1 ≤ i
    · obtain ⟨B, hB⟩ := hb i hi
      exact ⟨max 1 B, le_max_left _ _, fun _ w => (hB w).trans (le_max_right _ _)⟩
    · exact ⟨1, le_rfl, fun h => absurd h hi⟩
  choose B hB1 hB using hB
  set C : ℝ := ∑ i ∈ range (n+1), |A i| with hC
  set D : ℝ := ∑ i ∈ range (n+1), B i with hD
  have hD0 : ∀ i ∈ range (n+1), 0 ≤ B i := fun i _ => zero_le_one.trans (hB1 i)
  refine ⟨n.factorial * C * D ^ n, ?_, fun w => ?_⟩
  · have : 0 ≤ D := sum_nonneg hD0
    positivity
  have hD1 : 1 ≤ D :=
    (hB1 0).trans (single_le_sum (f := B) hD0 (mem_range.mpr (Nat.succ_pos n)))
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := f) (f := Q) (s := Set.univ)
    (t := t) (n := n) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (C := C) (D := D) (x := w) hf
    hQ.contDiffOn (hn n) ht.uniqueDiffOn uniqueDiffOn_univ (fun v _ => hKt (hQK v))
    (Set.mem_univ w) (fun i hi => ?_) (fun i hi hin => ?_)
  · rwa [iteratedFDerivWithin_univ] at h
  · rw [iteratedFDerivWithin_of_isOpen i ht (hKt (hQK w))]
    refine (hA i _ (hQK w)).trans ((le_abs_self _).trans ?_)
    exact single_le_sum (f := fun i => |A i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (by omega))
  · rw [iteratedFDerivWithin_univ]
    refine (hB i hi w).trans ?_
    refine (single_le_sum (f := B) hD0 (mem_range.mpr (by omega))).trans ?_
    exact le_self_pow₀ hD1 (by omega)

/-- A compactly supported smooth map applied to every site has bounded jets. -/
theorem bounded_jets_sites {X : Type*} [Fintype X] [DecidableEq X] {c : E → F}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hs : HasCompactSupport c) (i : ℕ) :
    ∃ B : ℝ, ∀ w : X → E, ‖iteratedFDeriv ℝ i (fun v x => c (v x)) w‖ ≤ B := by
  have hn : ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨C, hC⟩ := (hs.iteratedFDeriv i).exists_bound_of_continuous
    (hc.continuous_iteratedFDeriv hn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun w => ?_⟩
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : X → E => fun x => c (v x)) :=
    contDiff_pi.mpr fun x => hc.comp (contDiff_apply ℝ E x)
  refine ContinuousMultilinearMap.opNorm_le_bound hC0 fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  set L : (X → E) →L[ℝ] E := ContinuousLinearMap.proj x with hL
  set P : (X → F) →L[ℝ] F := ContinuousLinearMap.proj x with hP
  have h1 := P.iteratedFDeriv_comp_left (f := fun v : X → E => fun x => c (v x)) (x := w)
    hsm.contDiffAt hn
  have h2 := L.iteratedFDeriv_comp_right (f := c) hc w hn
  have h3 : (P ∘ fun v : X → E => fun x => c (v x)) = c ∘ L := rfl
  have h4 : P ((iteratedFDeriv ℝ i (fun v : X → E => fun x => c (v x)) w) m) =
      iteratedFDeriv ℝ i c (L w) (fun j => L (m j)) := by
    rw [h3, h2] at h1
    exact (congrArg (fun T => T m) h1).symm
  change ‖P ((iteratedFDeriv ℝ i (fun v : X → E => fun x => c (v x)) w) m)‖ ≤ _
  rw [h4]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul (hC _)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (m j) x)
    (prod_nonneg fun _ _ => norm_nonneg _) hC0

/-- The jets of a quadratic form grow at most quadratically. -/
theorem quadratic_growth (B : F →L[ℝ] F →L[ℝ] G) (L : E →L[ℝ] F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ n (fun v => B (L v) (L v)) z‖ ≤
      C * (1 + ‖z‖) ^ 2 := by
  have hjet (i : ℕ) (z : E) : ‖iteratedFDeriv ℝ i L z‖ ≤ ‖L‖ * (1 + ‖z‖) := by
    have h1 : ‖L‖ ≤ ‖L‖ * (1 + ‖z‖) :=
      le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg z])
    rcases i with _ | _ | i
    · rw [norm_iteratedFDeriv_zero]
      refine (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    · rw [zero_add, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
        ContinuousLinearMap.fderiv]
      exact h1
    · have h : fderiv ℝ L = fun _ => L := funext fun v => L.fderiv
      rw [← norm_iteratedFDeriv_fderiv, h, iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  refine ⟨‖B‖ * (∑ i ∈ range (n+1), (n.choose i : ℝ)) * ‖L‖ ^ 2, by positivity, fun z => ?_⟩
  have h := B.norm_iteratedFDeriv_le_of_bilinear (f := L) (g := L) (N := (n : WithTop ℕ∞))
    L.contDiff L.contDiff z (n := n) le_rfl
  refine h.trans ?_
  have h2 : ∑ i ∈ range (n+1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i L z‖ *
      ‖iteratedFDeriv ℝ (n - i) L z‖ ≤
      (∑ i ∈ range (n+1), (n.choose i : ℝ)) * (‖L‖ * (1 + ‖z‖)) ^ 2 := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hjet i z) (hjet _ z) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg B)).trans_eq ?_
  ring

end SigmaModel.CentreDiskExtension
