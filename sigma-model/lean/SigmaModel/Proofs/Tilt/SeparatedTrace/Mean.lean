module

public import SigmaModel.Proofs.Tilt.SeparatedTrace.Laplacian
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Scales

/-!
# The spatial mean of the coefficient norm in one experiment (P2:L5398–5416)

For one experiment and one tilted law: the coefficient norm of the moment discrepancy has spatial
mean bounded by the error of the separated trace estimate, plus the positive parts at the profiles
of the cone inequality, plus the discrepancies of the moments of lower degree.
-/

public section

open MeasureTheory MvPolynomial SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltSeparatedTrace

open Cal

theorem mean_bound {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
    {E : Reference D true} (hE : E.Valid r) (T : Measure (Run s true)) [IsProbabilityMeasure T]
    (hT : T ≪ E.P) (l : ℕ) (hl : l ≤ s.J) (A : Finset (Site 0 0)) {m : ℕ} (hm : 0 < m)
    (hcard : A.card ≤ m) (S : Finset (s.LevelSite true (Fin.last s.J))) {Ct At M : ℝ}
    (hCt : 0 ≤ Ct) (htr : TraceEstimate r E (levelAt s l hl) (m+1) Ct At M)
    (hsep : ∀ x : s.LevelSite true (Fin.last s.J), ∀ a c : A, a ≠ c →
      (D.b (levelAt s l hl).val)^At ≤
      siteDist (placed s.L l x a.1 : s.LevelSite true (levelAt s l hl)) (placed s.L l x c.1))
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hbB : ((D.b (levelAt s l hl).val) ^ spinNu s.n 1) ^ m ≤ B)
    (hbK : ((D.b (levelAt s l hl).val) ^ spinNu s.n 1) ^ m *
      (D.b (levelAt s l hl).val)^(-M) ≤ K)
    {ι : Type*} (U : Finset ι) (u : ι → A × Fin s.n → ℝ) {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcone : ∀ Q : MvPolynomial (A × Fin s.n) ℝ, Q.IsHomogeneous m →
      rotorCoeffNorm Q ≤ Cc * ((∑ v ∈ U, max (eval (u v) Q) 0) +
        ∑ a, rotorCoeffNorm (profileLaplacian a Q)))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hpos : ∀ v ∈ U, positiveGap E.P (E.T0 T) S
      (fun x z => runTest hs l hl A (u v) x z ^ m) ≤ δ₁)
    (hlow : ∀ k < m, ∀ w : Fin k → A × Fin s.n, meanGap E.P (E.T0 T) S
      (fun x z => ∏ j, runProfile hs l hl A x z (w j)) ≤ δ₂) :
    (∑ x ∈ S, rotorCoeffNorm (momentPolynomial E.P (E.T0 T) (runProfile hs l hl A x) m)) /
        S.card ≤
      Cc * ((m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * s.n) ^ (m - 2) * (2 * Ct * K)) +
        Cc * (U.card * δ₁) +
        Cc * ((m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * s.n) ^ (m - 2) * (B * Ct)) *
          (Fintype.card (Σ k : Fin m, (Fin k.val → A × Fin s.n)) * δ₂) := by
  set N : ℝ := (m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * s.n) ^ (m - 2) with hNdef
  have hN : 0 ≤ N := by positivity
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hT0 : IsProbabilityMeasure (E.T0 T) :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT (Fin.last s.J)).1
  let g : (Σ k : Fin m, (Fin k.val → A × Fin s.n)) → s.LevelSite true (Fin.last s.J) → ℝ :=
    fun w x => |gap E.P (E.T0 T) fun z => ∏ j, runProfile hs l hl A x z (w.2 j)|
  rw [← Finset.card_univ]
  refine mean_le_of_sitewise S U Finset.univ _
    (fun v x => max (eval (u v) (momentPolynomial E.P (E.T0 T) (runProfile hs l hl A x) m)) 0) g
    (mul_nonneg hCc (mul_nonneg hN (mul_nonneg (by linarith) hK))) hCc
    (mul_nonneg hCc (mul_nonneg hN (mul_nonneg hB hCt))) hδ₁ hδ₂ (fun x _ => ?_)
    (fun v hv => ?_) (fun w _ => hlow w.1.val w.1.isLt w.2)
  · have hG0 : 0 ≤ ∑ w, g w x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have htrace := sum_rotorCoeffNorm_laplacian_le hE T hT (levelAt s l hl)
      (fun c : A => placed s.L l x c.1) hm (by simpa using hcard) hCt htr (hsep x)
      (runProfile hs l hl A x) (fun _ _ _ => rfl) hG0
      (fun k hk w => Finset.single_le_sum (f := fun v => g v x) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (⟨⟨k, hk⟩, w⟩ : Σ k : Fin m, (Fin k.val → A × Fin s.n))))
      hB hK hbB hbK
    refine (hcone _ (momentPolynomial_isHomogeneous _ _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_right htrace _) hCc).trans (le_of_eq ?_)
    rw [← hNdef]
    ring
  · refine le_of_eq_of_le ?_ (hpos v hv)
    unfold positiveGap
    refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
    rw [eval_momentPolynomial _ _ (integrable_runProfile_word hs l hl A x E.P)
      (integrable_runProfile_word hs l hl A x (E.T0 T))]
    rfl

end SigmaModel.TiltSeparatedTrace
