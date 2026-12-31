module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! # Restricting regular families to chosen supports (L7062)
A support-dependent mask preserves locality, rotation bounds and weighted budgets. -/

public section

namespace SigmaModel.CountApprox

variable {G : Type} [AddCommGroup G] {n : ℕ}
variable {T : Periods G} {r M : ℕ} {u p p' D c : ℝ}

open Classical in
/-- Keep smooth coefficients on a prescribed set of supports. -/
@[expose] noncomputable def maskSmooth (keep : Finset G → Prop) (F : TermFamily ℂ n G) :
    TermFamily ℂ n G :=
  fun o P E => if keep P then F o P E else 0

open Classical in
/-- Keep signed weights on a prescribed set of supports. -/
@[expose] noncomputable def maskCover (keep : Finset G → Prop) (K : WeightFamily ℂ n G) :
    WeightFamily ℂ n G :=
  fun P E => if keep P then K P E else 0

open Classical in
private theorem masked_sum {ι : Type} (keep : ι → Prop) (w w' N : ι → ℝ)
    (S : Finset ι) (D c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ k, keep k → w' k ≤ c * w k)
    (hN : ∀ R : Finset ι, R ⊆ S → ∑ k ∈ R, w k * N k ≤ D) :
    (∑ k ∈ S, w' k * (if keep k then max (N k) 0 else 0)) ≤ c * D := by
  classical
  let R := S.filter (fun k => keep k ∧ 0 ≤ N k)
  have he : (∑ k ∈ S, w' k * (if keep k then max (N k) 0 else 0)) =
      ∑ k ∈ R, w' k * N k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : keep k <;> by_cases hn : 0 ≤ N k
    · simp [hk, hn]
    · simp [hk, hn, max_eq_right (le_of_not_ge hn)]
    · simp [hk]
    · simp [hk]
  rw [he]
  calc
    _ ≤ ∑ k ∈ R, c * (w k * N k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw k hk'.1) hk'.2
    _ = c * ∑ k ∈ R, w k * N k := by rw [Finset.mul_sum]
    _ ≤ c * D := mul_le_mul_of_nonneg_left (hN R (Finset.filter_subset _ _)) hc

/-- Restrict a smooth family and change its load exponent with a uniform weight ratio. -/
theorem maskSmooth_regular {keep : Finset G → Prop} {F : TermFamily ℂ n G}
    (h : F.IsRegular T r M u p D) (hc : 0 ≤ c)
    (hw : ∀ P, keep P → Real.exp (p' * T.load M P) ≤ c * Real.exp (p * T.load M P)) :
    (maskSmooth keep F).IsRegular T r M u p' (c * D) := by
  classical
  refine ⟨h.scale_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro o P E hne
    by_cases hk : keep P
    · exact h.supp o P E (by simpa [maskSmooth, hk] using hne)
    · simp [maskSmooth, hk] at hne
  · intro o P E
    by_cases hk : keep P
    · simpa [maskSmooth, hk] using h.isLocal o P E
    · simp [maskSmooth, hk, DependsOn]
  · intro o P E g q
    by_cases hk : keep P <;> simp [maskSmooth, hk, h.invariant]
  · intro o P E q hq m A
    by_cases hk : keep P
    · simpa [maskSmooth, hk] using h.smooth o P E q hq m A
    · simpa [maskSmooth, hk] using
        (contDiffAt_const : ContDiffAt ℝ r (fun _ : Fin m → ℝ => (0 : ℂ)) 0)
  · obtain ⟨N, hN, hs⟩ := h.bound
    refine ⟨fun o P E => if keep P then max (N o P E) 0 else 0, ?_, ?_⟩
    · intro o P E
      by_cases hk : keep P
      · simpa [maskSmooth, hk] using Tools.jetLe_mono (hN o P E) (le_max_left _ 0)
      · simp only [maskSmooth, hk, ite_false]
        exact Tools.jetLe_zero (T := T) (r := r) (u := u) (o := o) (E := E)
    · intro o S
      apply masked_sum (ι := Finset G × Finset (EdgeOf G)) (fun k => keep k.1)
        (fun k => Real.exp (p * T.load M k.1)) _ _ S D c hc
      · exact fun k => hw k.1
      · exact fun R _ => hs o R

/-- Restrict a cover family and change its load exponent with a uniform weight ratio. -/
theorem maskCover_regular {keep : Finset G → Prop} {K : WeightFamily ℂ n G}
    (h : K.IsRegular T M u p D) (hc : 0 ≤ c)
    (hw : ∀ P, keep P → Real.exp (p' * T.load M P) ≤ c * Real.exp (p * T.load M P)) :
    (maskCover keep K).IsRegular T M u p' (c * D) := by
  classical
  refine ⟨h.scale_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro P E
    by_cases hk : keep P
    · simpa [maskCover, hk] using h.measurable P E
    · simp only [maskCover, hk, ite_false]
      exact measurable_const
  · intro P E
    by_cases hk : keep P
    · simpa [maskCover, hk] using h.isLocal P E
    · simp [maskCover, hk, DependsOn]
  · intro P E q hne
    by_cases hk : keep P
    · exact h.active P E q (by simpa [maskCover, hk] using hne)
    · simp [maskCover, hk] at hne
  · intro P E g q
    by_cases hk : keep P <;> simp [maskCover, hk, h.invariant]
  · obtain ⟨N, hN, hs⟩ := h.bound
    refine ⟨fun P E => if keep P then max (N P E) 0 else 0, ?_, ?_⟩
    · intro P E q
      by_cases hk : keep P
      · simpa [maskCover, hk] using (hN P E q).trans (le_max_left _ 0)
      · simp [maskCover, hk]
    · intro x S hx
      apply masked_sum (ι := Finset G × Finset (EdgeOf G)) (fun k => keep k.1)
        (fun k => Real.exp (p * T.load M k.1)) _ _ S D c hc
      · exact fun k => hw k.1
      · exact fun R hR => hs x R (fun k hk => hx k (hR hk))

end SigmaModel.CountApprox
